"""Compare the distributed graph6 records with McKay's internet distribution."""

import gzip
import hashlib
import pathlib
import shutil
import tarfile
import tempfile
import urllib.request
from concurrent.futures import ThreadPoolExecutor

BASE = "https://users.cecs.anu.edu.au/~bdm/data/"


def digest(stream):
    h = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1 << 20), b""):
        h.update(chunk)
    return h.digest()


def local_digest(path):
    with (gzip.open(path, "rb") if path.suffix == ".gz" else path.open("rb")) as f:
        return digest(f)


def check_sources(root):
    def compare(path):
        # The order-24 file is uncompressed on the author's server.
        name = path.name if path.name != "r45_24.g6.gz" else "r45_24.g6"
        with urllib.request.urlopen(BASE + name, timeout=90) as response:
            if name.endswith(".gz"):
                with gzip.GzipFile(fileobj=response) as stream:
                    actual = digest(stream)
            else:
                actual = digest(response)
        if actual != local_digest(path):
            raise ValueError(f"Public graph6 data differ for {name}")
    files = sorted((root / "data/bdm").glob("*.g6*"))
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, files))
    slices = {p.name.removesuffix(".gz"): p for p in (root / "data/r45extreme").glob("*.g6*")}
    requested = set(slices)
    with tempfile.TemporaryFile() as tmp:
        with urllib.request.urlopen(BASE + "r45extreme.tar.gz", timeout=90) as response:
            shutil.copyfileobj(response, tmp)
        tmp.seek(0)
        with tarfile.open(fileobj=tmp, mode="r:gz") as public:
            for member in public:
                name = pathlib.PurePosixPath(member.name).name
                if not member.isfile() or not name.endswith(".g6"):
                    continue
                if name not in requested:
                    continue
                if name not in slices:
                    raise ValueError(f"Repeated public slice {name}")
                if digest(public.extractfile(member)) != local_digest(slices.pop(name)):
                    raise ValueError(f"Public graph6 data differ for {name}")
    if slices:
        raise ValueError(f"Missing public slices: {sorted(slices)}")
    print(f"Public graph6 bytes match for {len(files)} individual files and all {len(requested)} bundled slice files.")
