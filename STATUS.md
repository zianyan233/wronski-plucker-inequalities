# Verification scope

## Lean 4.33.1

The [exact accepted source](lean/Probe.lean), [axiom log](lean/Probe.log), and [verification receipt](lean/receipt.json) cover the following five declarations. Only `propext`, `Classical.choice` and `Quot.sound` are reported.

| Declaration in `Plucker` | Statement |
| --- | --- |
| `quadratic_criterion` | A nonzero complex polynomial has all roots in the nonpositive real ray exactly when its squared norm is monotone under the two-point order. |
| `plucker_criterion` | The same equivalence for nonzero weighted homogeneous coordinate data, expressed as a weighted sum of monomials. |
| `contraction` | Finite stochastic splitting with unit column sums, row-mass bounds and matched exponents contracts the weighted quadratic mass. |
| `refined_bound` | For a root factorization on the ray and explicit splitting data, the coordinate-resolved two-point inequality holds. |
| `refined_suffices` | If the indexed sum contains the ordinary polynomial as its degree-zero term with weight one, the refined inequality forces the root condition. |

The [splitting dependency](lean/PluckerSplits.lean) proves complex polynomial splitting via an attained minimum of the modulus and an explicit monomial root. It is compiled separately before the main proof. The [toolchain](lean/lean-toolchain) pins Lean 4.33.1 and the [manifest](lean/lake-manifest.json) pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The actual Wronski-coordinate identification and representation-theoretic construction of the splitting data, as well as sharpness, the finite matrix criterion and the Toeplitz-minor characterization, are [paper arguments](paper/main.pdf). They are not claimed to be Lean theorems.

## Exact replay

The [Python verifier](verification/verify.py) compares the finite matrix criterion against independent square-free Sturm counts on 4,007 rational planes. It also runs 8,540 tableau-mass comparisons, 102 equality cases, 693 two-point comparisons and 18,816 mixed minors. See the [replay log](verification/verify.log). The finite checks do not prove the unbounded statements.
