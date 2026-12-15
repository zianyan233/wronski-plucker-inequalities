# Quadratic Plücker inequalities for the Wronski map

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25236224.svg)](https://doi.org/10.5281/zenodo.25236224)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent research preprint · 15 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source problem](TARGET.md) · [Proof checks](REVIEW.md) · [Verification scope](STATUS.md)

## Problem Source

Steven N. Karp and Kevin Purbhoo, [*Universal Plücker coordinates for the Wronski map and positivity in real Schubert calculus*](https://doi.org/10.1090/jams/1087), *Journal of the American Mathematical Society* ([AMS Early View](https://mathjournals.org/cgi-bin/mstrack/accepted_papers/jams)). [§5.6, Problem 5.28, p. 69 in the authors’ version](https://arxiv.org/pdf/2309.04645v2#page=69) asks for polynomial inequalities in Plücker coordinates characterizing when all Wronskian zeros are real and nonpositive.

## Result

The [preprint](paper/main.pdf) gives three equivalent tests: coordinate-resolved quadratic inequalities at pairs of points, a finite family of positive-semidefinite quadratic matrices with sign conditions, and a mixed Toeplitz-minor criterion. The two-point weights are individually sharp and may be strengthened on each Schubert cell. The criteria handle projective rescaling, degree drops, and zero or repeated roots.

The extra terms distinguish planes that have identical Wronskians. The claim is about the individual-coordinate inequalities, not novelty of the scalar real-rootedness criteria or the separate Problem 5.26.

## Verification

[Lean source](lean/Probe.lean) · [Splitting proof](lean/PluckerSplits.lean) · [Axiom log](lean/Probe.log) · [Exact Python replay](verification/verify.log)

Lean 4.33.1 proves the nonzero scalar two-point criterion, its pullback to weighted monomial data, and the refined inequality and converse under explicit finite data. It also proves that complex polynomials split using the minimum-modulus argument in the separate bridge. The representation-theoretic construction of the data, sharpness, finite matrix criterion, and mixed Toeplitz-minor argument are proved in the paper. All five reported declarations use only `propext`, `Classical.choice` and `Quot.sound`.

With Python 3.10+, Elan and the pinned dependencies, run from the repository root:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verification/verify.py | diff -u verification/verify.log -
cd lean
sh verify.sh
```

If Mathlib's matching cache is not installed, run `lake exe cache get` inside `lean/` first. The verification script compiles `PluckerSplits.lean`, then checks `Probe.lean` with the compiled bridge on its search path. To regenerate the PDF, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice in `paper/`.

## Provenance

AI tools assisted the research, writing, formalization and internal checking. The preprint has not undergone external peer review and is not a JAMS publication. See [citation metadata](CITATION.cff) and the [MIT license](LICENSE).
