# Statement on part of Ergodex AI, Inc.

The following result shows that the Ramsey number $R(6,6) \le 144$. For comparison, the upper bound in Radziszowski’s *Small Ramsey Numbers* survey moved from [165 in 1994](https://www.combinatorics.org/files/Surveys/ds1/ds1v1-1994.pdf) to [Angeltveit and McKay’s bound of 160 in the April 2026 edition](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=7).

We later learned of related unpublished work. Norin, Turcotte and Volec [announced an upper bound of 147 in 2022](https://www.mff.cuni.cz/en/kam/teaching-and-seminars/noon-lectures/2022/10112022) using flag algebras. [Daniel Brosch and Sven Polak](https://slides.danielbrosch.com/MoebiusMumbai/#/24) report 155 at level 7 of their SDP hierarchy and 147 at level 8, with the latter pending verification.

The result is a side finding found by our experiments benchmarking medium-sized Gemini Neon swarms on a moderately-sized cloud VM, and the finding was then converted to a writeup by GPT 6.2 Astra. The authors are not practicing mathematicians and stress that the finding is relevant not for its mathematical contribution (the swarm pushed existing ideas with superhuman stamina), but for what it implies re : the space of possibilities when easily accessible LLM-based agents are orchestrated well. The end-to-end cost for all of the work was on the order of low thousands of dollars.

We also get an improved bound R(5,6) <= 81 as an intermediate step.

We believe this result should cause major updates in terms of what agent swarms, pointed at the right problems, can do in the hands of people, given some ability and taste, even without access to internal models, large swarms, and insider access at frontier labs. Despite massive movements in other areas of math over 2026, Ramsey numbers R(n,k) for n,k <= 10 have moved relatively sluggishly, and generally not by as large a number - efforts by GDM in early April 2026 moved well known R values by only 1-3 points. We believe this points to major AI capabilities overhangs.

We would like to cite and highlight the work of Brosch and Polak which is in a related vein. The above text was human written, and every other piece of content in the repo was AI generated.

# Two finite Ramsey bounds

Proof and verification software by EDexMath.

Read [the six-page paper](proof.pdf) first. It proves that every two-coloring of 144 vertices has a monochromatic six-clique, deriving the 81-vertex bound for a red five-clique or a blue six-clique along the way. The first four pages give the argument and its two numerical contradictions. The last two pages specify the finite calculation and its public inputs. The editable source is [proof.tex](proof.tex).

## Proof outline

Suppose a two-coloring of $K_{144}$ has no monochromatic $K_6$. Counts of small subgraphs in that coloring must satisfy a semidefinite program (SDP), as in [Lidický and Pfender’s flag-algebra approach to small Ramsey numbers](https://doi.org/10.1137/18M1169473). [Brosch and Polak](https://slides.danielbrosch.com/MoebiusMumbai/#/23) credit Jan Volec with the idea of strengthening such an SDP with recursive neighborhood constraints. The proof uses [McKay’s Ramsey graph catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) to constrain the possible neighborhoods. Following [Angeltveit and McKay’s gluing argument for $R(5,5)$](https://doi.org/10.1002/jgt.70029), it matches pairs of neighborhoods along their common vertices and rules out pairs that force a forbidden clique. With these constraints, exact SDP certificates give $R(5,6)\le 81$ and then $R(6,6)\le 144$. [Radziszowski’s *Small Ramsey Numbers* survey, Table Ib](https://www.cs.rit.edu/~spr/ElJC/sur.pdf#page=7), records the earlier upper bound of 160.

The proof uses published coverage of the graph catalogues in the ranges listed on page 5 of the paper. The verifier checks the graph properties and numerical inequalities it uses on the bundled records, then checks the gluing searches and coefficients of the two final certificates.

## Verify the result

From the extracted directory, on Linux with Python 3.10 or later and a C++17 compiler, run

```sh
python3 verify.py full --workers 16
```

This is the complete replay. It derives all new local bounds in order, rebuilds the graph coefficients of both headline certificates, checks the rational witnesses and compares all rows, multipliers, matrix contractions and dual matrices with the supplied transcripts. Equivalent factorizations of the same positive semidefinite matrix are accepted after exact validation. A second enumeration of roots and motifs checks all 308 + 401 headline counting equations and all 1,722 + 7,194 coordinate intervals. All graph data and proof-specific source are local. GCC with OpenMP parallelizes the gluing searches. The full computation takes substantially longer on a machine with few cores. No solver, Python package installation, previously computed Ramsey result from another archive, or network connection is needed for this command.

For a first numerical check, run

```sh
python3 verify.py quick
```

This uses only Python. It checks both sets of dual multipliers, all 320 dual matrices and both strict comparisons, and checks every coefficient of both linear forms against the distributed integer tables. It takes the two matrix contractions from the distributed transcripts. The full command independently constructs those contractions from graph counts.

## What is proved where

The paper derives the degree intervals 35–40 and 63–80, the counting identities, and the certificate inequality. The full Python/C++ replay derives the graph coefficients from enumeration, gluing and double counting, then verifies the two exact numerical contradictions. Both reconstructed transcripts must agree with the supplied witnesses.

The full calculation uses 8,321 LP certificates and 91 SDP certificates including the two final ones. It checks five named gluing lemmas using four search programs. The order-24 graphs with at least 128 edges form a subset of the larger star family, saving a separate enumeration of 419,977,351 overlap identifications. The LP count omits 2,403 repetitions of precisely the same integer inequality on the same domain. The proof begins with neither target-family upper bound in the registry.

## Inputs and inspection

The published starting inequalities are listed on page 5 of the paper. The other external mathematical input is coverage of the cited public census files over the ranges used. The distribution includes the graph6 data, an independent check on all 110 starting edge intervals, the original rational multipliers and the reconstruction code. Every new inequality used to pass from these inputs to 81 and 144 is checked locally. The published upper bound 46 and the order-24 census are available in [Angeltveit and McKay's paper](https://doi.org/10.1002/jgt.70029) and [the authors' order-24 census paper](https://doi.org/10.1002/jgt.22235).

To compare all 58 individual graph files and 64 bundled files from the extreme-edge collection with the author's current distribution, run `python3 verify.py sources`. This optional command uses the internet. It compares decompressed graph6 bytes. The two files labelled “some” contain examples used to test the implementation. [Public graph catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

- [Model specification](model-specification.md) gives the local counting identities, gluing classes, lifted inequalities and eight families of square matrices.
- [Verification order](MANIFEST.json) lists every proof input with its size and SHA-256, together with the order of the local certificates. The hashes check distribution integrity.
- [Direct counting check](lib/counting_rows.py) gives a second derivation of the headline equalities and coordinate intervals. [Folded model](lib/r66_m8_comp_audit.py) constructs the 144-vertex rows and square contractions.
- [The small numerical checker](check_dual.py) contains the arithmetic behind the quick replay. The tab-separated tables give the positive scale, required value, box maximum and every scaled coefficient. [81-vertex table](certs/replay/r56_n81.columns.tsv) · [144-vertex table](certs/replay/r66_n144.columns.tsv)
- A second expansion by subset inclusion–exclusion checks all 340,760 coefficients of the 13 near-clique blocks, nine opposite-color shell blocks, and six cubic or quartic integer-weight blocks. Run `python3 tests/square_expansion.py --workers 6`. [Square expansion check](tests/square_expansion.py)
- [Negative tests](tests/negative_tests.py) exercise scope checks, modified coefficients, malformed witnesses and disabled assertions. Run `python3 tests/negative_tests.py . --workers 4`.

The PDF can be rebuilt with `tectonic proof.tex` or two passes of `pdflatex proof.tex`.
