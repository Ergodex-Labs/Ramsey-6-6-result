#!/usr/bin/env python3
"""Verify the two Ramsey upper bounds from graph counts and exact rational certificates."""

import argparse
import gzip
import hashlib
import os
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use ordinary Python 3.10 or later with assertions enabled.")

from check_dual import verify_dual_file

ROOT = Path(__file__).resolve().parent
CASES = (
    (81, "r56_n81", "R_5_6_le_81", (1722, 308, 185, 87),
     Fraction(1437226358112449149916958531, 665665000000000000000000000000000)),
    (144, "r66_n144", "R_6_6_le_144", (7194, 280, 624, 233),
     Fraction(14022183626730058466334173851848316600619,
              96011400337978125000000000000000000000000000000)),
)


def fingerprint(stream):
    h = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1 << 20), b""):
        h.update(chunk)
    return h.digest()


def mathematical_lines(stream):
    """Expose all graph and dual data, excluding the auxiliary factorization of each Z."""
    for line in stream:
        yield line
        if line == b"BLOCKS\n":
            break
    else:
        raise ValueError("Missing BLOCKS section")
    for line in stream:
        keyword, name, dim, denominator, bits = line.split()
        assert keyword == b"BLOCK" and int(bits) >= -1
        yield b" ".join((keyword, name, dim, denominator)) + b"\n"
        yield next(stream)  # The integer upper triangle of Z, in full.
        next(stream)
        if int(bits) == -1:
            next(stream)  # The second line of an LDL factorization.


def bind_replay(path, compressed):
    """Accept any valid PSD factorization for the exact same rational problem and dual."""
    with gzip.open(compressed, "rb") as bundled, path.open("rb") as rebuilt:
        if fingerprint(bundled) == fingerprint(rebuilt):
            return
    archived = path.with_suffix(".bundled")
    with gzip.open(compressed, "rb") as bundled, archived.open("wb") as out:
        shutil.copyfileobj(bundled, out)
    from itertools import zip_longest
    with archived.open("rb") as bundled, path.open("rb") as rebuilt:
        assert all(a == b for a, b in zip_longest(mathematical_lines(bundled),
                                                  mathematical_lines(rebuilt))), (
            f"The reconstructed rows, multipliers, contractions or Z matrices differ in {path.name}")
    # The full backend checked the rebuilt witness. Validate the alternative archived factors too.
    verify_dual_file(archived)
    print(f"{path.name}: mathematical transcript matches with independently checked PSD factors.", flush=True)


def verify_columns(path, result):
    """Check the fixed integer linear form against the rational dual, one coordinate at a time."""
    with path.open(encoding="ascii") as source:
        def read_constant(name):
            key, value = source.readline().split()
            assert key == name, f"Expected {name} in {path.name}"
            return int(value)

        scale = read_constant("scale")
        required = read_constant("required")
        maximum = read_constant("maximum")
        assert scale > 0 and required == scale * result["rhs"]
        assert source.readline().split() == ["index", "lower", "upper", "coefficient"]
        box_maximum = 0
        for j in range(result["n_vars"]):
            index, lower, upper, coefficient = map(int, source.readline().split())
            assert index == j, f"Unexpected column at index {j} in {path.name}"
            assert lower == result["lb"][j] and upper == result["ub"][j], f"Bounds differ at column {j}"
            assert coefficient == scale * result["a"][j], f"Coefficient differs at column {j}"
            box_maximum += max(coefficient * lower, coefficient * upper)
        assert not source.read(), f"Unexpected extra columns in {path.name}"
    assert box_maximum == maximum == scale * result["upper"]
    assert required > maximum


def verify_transcripts(folder, rebuild):
    for n, name, statement, dimensions, expected_gap in CASES:
        path = folder / (name + ".dual")
        compressed = ROOT / "certs/replay" / (path.name + ".gz")
        if rebuild:
            bind_replay(path, compressed)
        else:
            with gzip.open(compressed, "rb") as archived, path.open("wb") as out:
                shutil.copyfileobj(archived, out)
        result = verify_dual_file(path, with_profile=True)
        assert result["theorem"] == statement and result["gap"] == expected_gap
        assert tuple(result[k] for k in ("n_vars","n_eq","n_le","n_blocks")) == dimensions
        verify_columns(compressed.with_name(name + ".columns.tsv"), result)
        if n == 81:
            assert result["rhs"] > Fraction(1, 10**6) and result["upper"] == 0
        else:
            assert result["rhs"] > Fraction(1, 10**7) and result["upper"] < Fraction(1, 10**12)
        print(f"Order {n}: {dimensions[-1]} PSD blocks, {dimensions[0]} columns; "
              f"required = {result['rhs']}, box maximum = {result['upper']}, gap = {result['gap']}.", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=("full", "quick", "sources"), nargs="?", default="full")
    ap.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 1))
    args = ap.parse_args()
    if args.workers < 1:
        ap.error("--workers must be positive")
    if args.mode == "sources":
        from lib.public_files import check_sources
        check_sources(ROOT)
        return
    with tempfile.TemporaryDirectory(prefix="ramsey144-") as tmp:
        folder = Path(tmp)
        if args.mode == "full":
            subprocess.run([sys.executable, "-B", str(ROOT / "verify_all.py"), "--workers",
                            str(args.workers), "--export-transcripts", str(folder)], check=True)
        verify_transcripts(folder, args.mode == "full")
    if args.mode == "full":
        print("Full graph replay passed. Both reconstructed transcripts match the distributed witnesses.")
    else:
        print("Both exact dual replays passed. Run full to derive their graph coefficients and prerequisites.")


if __name__ == "__main__":
    main()
