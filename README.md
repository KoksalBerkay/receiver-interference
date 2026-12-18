# A logarithmic approximation for minimum maximum receiver interference

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007) · [Zenodo DOI 10.5281/zenodo.25372869](https://doi.org/10.5281/zenodo.25372869) · [GitHub](https://github.com/KoksalBerkay/receiver-interference)

The paper gives a deterministic polynomial-bit-time $O(\log n)$ approximation
(explicitly $62 \lceil \log_2 n \rceil \operatorname{OPT}$) for a reciprocally
connected network with minimum **maximum receiver interference**, allowing
asymmetric thresholds without a triangle inequality. A bidirectional connection
requires both sites to reach one another. The logarithmic guarantee is a factor
relative to the best possible network, not an absolute interference bound.
The continuum extension concerns fixed-dimensional Euclidean inputs and counts
closed-ball depth over all locations in $\mathbb{R}^d$.

## Read and reproduce

- **Paper:** [paper/Denktas - A logarithmic approximation for minimum maximum receiver interference.pdf](paper/Denktas%20-%20A%20logarithmic%20approximation%20for%20minimum%20maximum%20receiver%20interference.pdf);
  editable AMS-LaTeX source and bibliography in [paper/paper.tex](paper/paper.tex)
  and [paper/references.bib](paper/references.bib).
- **Lean 4:** [lean/Main.lean](lean/Main.lean) (Lean 4.36.0, `Init` only;
  axiom audit recorded in [AXIOMS.txt](AXIOMS.txt)): verifies finite expectation
  bounds, exact rational product and conditional choices, local systematic
  interval accounting, contraction, cumulative charge, and the radius-union
  inequality. All 10 transitive audits use only standard Lean axioms, with no
  `sorry`s. The LP construction from topology, solver and runtime, full graph
  reconstruction, and continuum geometry remain mathematical proofs in the paper.
- **Independent arithmetic checks:** [tests/check_rounding.py](tests/check_rounding.py),
  independent checks with exact rational arithmetic (6,093 systematic outcomes
  and 1,400 exact conditional choices).

With Lean 4.36.0 on `PATH` (or set `LEAN=/path/to/lean`) and Python 3:

    ./check.sh

To rebuild the PDF from `paper/` with TeX Live (AMS, Latin Modern, `microtype`,
`hyperref`) or Tectonic:

    cd paper && pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex

See [Bilò and Proietti (2008), §9](https://doi.org/10.1016/j.tcs.2008.03.004)
for the original question on receiver interference under simple connectivity.
