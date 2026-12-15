STATUS: SOLVED

[Problem 5.28](https://arxiv.org/pdf/2309.04645v2#page=69) of Karp and Purbhoo, [JAMS, DOI 10.1090/jams/1087](https://doi.org/10.1090/jams/1087), is answered by the polynomial inequalities in Theorems 1 and 3 and the mixed-minor criterion in Corollary 4. The tests allow arbitrary complex projective lifts, degree drops and multiple zeros. The work is a proposed proof pending external review.

- [Locked target](TARGET.md) records the 2026 Early View metadata, public text used for the quotation and prior-work search. No claim of absolute priority is made.
- [Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Adversarial self-review](REVIEW.md)
- [Exact checks](verification/verify.py) reproduced [the log](verification/verify.log) with zero disagreements on 4,007 rational planes.
- [Lean 4.33.1 + Mathlib](lean/Plucker.lean) built successfully under the shared lock with no placeholders. All five [axiom reports](lean/build.log) contain only standard axioms. The formal proof covers the scalar equivalence and linear pullback. The refined estimate takes the projection data of Lemma 2 as hypotheses. The geometric identification, construction of these data, sharpness, finite matrix and Toeplitz results are justified in the paper.

Suggested repository name is `wronski-plucker-inequalities`. No publication or remote repository action was taken.
