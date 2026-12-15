# Quadratic Plücker inequalities for the Wronski map

Yuanhongde Wang · 15 December 2026 · [Preprint](paper/main.pdf) · [TeX](paper/main.tex) · [Lean](lean/Plucker.lean) · [Adversarial review](REVIEW.md)

**Which polynomial spaces have Wronskians with only real nonpositive zeros?** We give three equivalent tests in Plücker coordinates. They apply to the full complex Grassmannian, including Wronskians of lower degree and those with repeated or zero roots.

The source is Steven N. Karp and Kevin Purbhoo, [*Universal Plücker coordinates for the Wronski map and positivity in real Schubert calculus*](https://doi.org/10.1090/jams/1087), *Journal of the American Mathematical Society*, Early View record (2026). [Problem 5.28, §5.6, p. 69](https://arxiv.org/pdf/2309.04645v2#page=69) asks for polynomial inequalities. [Target and literature check](TARGET.md)

## Result

Let $P$ be the Wronskian in the scaling induced by the chosen Plücker coordinates. The simplest test compares two values. Whenever $\operatorname{Re}w\le\operatorname{Re}z$ and $|w|\le |z|$, require $|P(w)|^2\le |P(z)|^2$. This is quadratic because each evaluation is linear in the coordinates. Every factor $u+r$ with $r\ge0$ obeys the comparison. A root off the specified ray would force a whole interval of real roots.

The stronger test in Theorem 1 quantifies how much the squared modulus must increase. Write $D=((m-d)^d)$ and let $f^{\mu/\lambda}$ count standard tableaux. For $k=|\lambda|$ define

$$
q_\lambda(w)=\frac{f^\lambda}{k!}\sum_{\lambda\subseteq\mu\subseteq D}
\frac{f^{\mu/\lambda}}{(|\mu|-k)!}\Delta_\mu w^{|\mu|-k},
\qquad
L_\lambda=\binom{|D|}{k}\frac{f^\lambda f^{D/\lambda}}{f^D}.
$$

Here $P=q_\varnothing$. For every pair as above the exact criterion is

$$
|P(z)|^2\ge\sum_{\lambda\subseteq D}
\frac{(|z|^2-|w|^2)^{|\lambda|}}{L_\lambda}\,|q_\lambda(w)|^2.
$$

Each reciprocal weight is sharp with the others fixed. At $w=0$ the summands test individual Plücker coordinates. The proof uses character projections to express $q_\lambda$ as a nonnegative combination of products obtained by removing $k$ labelled factors of $P$.

| Test | What to check |
| --- | --- |
| [Theorem 1](paper/main.pdf#page=2) | Homogeneous real quadratic inequalities for pairs $w,z$, invariant under complex projective rescaling |
| [Theorem 3](paper/main.pdf#page=3) | A nonnegative Plücker lift and $N=d(m-d)$ explicit real symmetric matrices with quadratic entries. At most $N(N+1)/2$ scalar polynomial inequalities suffice beyond the signs |
| [Corollary 4](paper/main.pdf#page=5) | Toeplitz minors with one row replaced by a shifted $q_\lambda$, subject to the stated gaps and signs |

Three planes in $\mathrm{Gr}(2,5)$ have the same Wronskian $(x+1)^2(x+3)^2$. The order-two bounds on their common Schubert cell are **97, 82 and 89** at zero. The derivative-only bound is $22^2/6$ for all three. See [§3](paper/main.pdf#page=4) for the basis matrices.

## Exact replay

From the repository root, using Python 3.10+ and its standard library, run

```sh
python3 -B verification/verify.py > /tmp/plucker-replay.log
diff -u verification/verify.log /tmp/plucker-replay.log
```

The [verifier](verification/verify.py) computes a determinant of derivatives independently of the tableau formula. It compares the finite test against square-free Sturm counts over 4,007 rational planes. Of these, 375 satisfy the signs and fail the matrix test. It also checks 102 equality cases, 693 two-point comparisons and 18,816 mixed minors. [Expected log](verification/verify.log)

## Lean 4 and Mathlib

Lean 4.33.1 and Mathlib v4.33.1 are pinned in [lean/](lean/). With Elan installed, fetch the cache on first use, then run the verification script.

```sh
./lean/locked.sh lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.Order.Interval.Set.Infinite Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp
./lean/verify.sh
```

The scripts use the shared directory lock `/tmp/math-sprint-lean-build.lock`. The [build log](lean/build.log) reports only `propext`, `Classical.choice` and `Quot.sound` for the five audited theorems.

| Lean declaration | Scope |
| --- | --- |
| `quadratic_criterion`, `plucker_criterion` | The two-point equivalence for every nonzero complex polynomial and its pullback to arbitrary weighted monomial sums |
| `contraction` | The weighted quadratic estimate for finite arrays |
| `refined_bound` | Necessity of the stronger inequality for a monic factorization with the projection data of Lemma 2 supplied explicitly |
| `refined_suffices` | The reverse implication from the empty partition and positive denominators |

The Wronskian formula comes from Karp–Purbhoo, Proposition 2.7. The construction of the projection data, sharpness, the finite matrix criterion and the Toeplitz result are written proofs. The formalization does not include the representation theory or a construction of the Grassmannian.

## Paper and attribution

Rebuild the six-page PDF with a standard TeX Live installation.

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

This AI-assisted preprint has not been externally peer reviewed. [Citation](CITATION.cff) · [MIT license](LICENSE) · [Status](STATUS.md)
