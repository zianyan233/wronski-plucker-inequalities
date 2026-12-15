module

public import PluckerSplits
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Two-point quadratic tests. The polynomial criterion and its linear pullback
are unconditional. The partition refinement below takes the finite projection
weights as input. Their representation-theoretic construction is in the paper.
-/

noncomputable section
open Polynomial Complex
@[expose] public section

namespace Plucker

def Ray (z : ℂ) : Prop := z.im = 0 ∧ z.re ≤ 0

def Below (w z : ℂ) : Prop := w.re ≤ z.re ∧ normSq w ≤ normSq z

def Good (p : ℂ[X]) : Prop := ∀ z : ℂ, p.IsRoot z → Ray z

def Test (p : ℂ[X]) : Prop :=
  ∀ w z : ℂ, Below w z → normSq (p.eval w) ≤ normSq (p.eval z)

theorem factor_bound {w z r : ℂ} (h : Below w z) (hr : Ray r) :
    normSq (w - r) + (normSq z - normSq w) ≤ normSq (z - r) := by
  have hs := mul_nonneg (sub_nonneg.mpr h.1) (neg_nonneg.mpr hr.2)
  simp only [normSq_apply, sub_re, sub_im, hr.1]
  nlinarith

theorem product_bound {w z : ℂ} (h : Below w z) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, Ray r) :
    normSq (s.map (w - ·)).prod ≤ normSq (s.map (z - ·)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, normSq_mul]
    have hf := factor_bound h (hs r (by simp))
    exact mul_le_mul (by linarith [h.2])
      (ih fun a ha => hs a (Multiset.mem_cons_of_mem ha))
      (normSq_nonneg _) (normSq_nonneg _)

theorem necessity {p : ℂ[X]} (hp : p ≠ 0) (hg : Good p) : Test p := by
  intro w z h
  have hs := complex_splits p
  rw [hs.eval_eq_prod_roots w, hs.eval_eq_prod_roots z, normSq_mul, normSq_mul]
  exact mul_le_mul_of_nonneg_left
    (product_bound h _ fun r hr => hg r ((mem_roots hp).mp hr)) (normSq_nonneg _)

theorem interval_of_not_ray {z : ℂ} (h : ¬Ray z) :
    -‖z‖ < min 0 z.re := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro he
    apply h
    simp [Ray, he])
  refine lt_min (neg_neg_of_pos hn) ?_
  by_contra! he
  apply h
  have ht := mul_nonneg (show 0 ≤ -‖z‖ - z.re by linarith)
    (show 0 ≤ ‖z‖ - z.re by linarith)
  exact ⟨by nlinarith [Complex.sq_norm_sub_sq_re z, sq_nonneg z.im], by linarith⟩

theorem sufficiency {p : ℂ[X]} (hp : p ≠ 0) (ht : Test p) : Good p := by
  intro z hz
  by_contra bad
  apply hp
  apply p.eq_zero_of_infinite_isRoot
  apply ((Set.Ioo_infinite (interval_of_not_ray bad)).image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨t, ⟨hl, hu⟩, rfl⟩
  obtain ⟨h0, hre⟩ := lt_min_iff.mp hu
  have hw : Below (t : ℂ) z := by
    refine ⟨by simpa using hre.le, ?_⟩
    rw [normSq_apply, ofReal_re, ofReal_im, normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hm := ht _ _ hw
  rw [show p.eval z = 0 from hz, map_zero] at hm
  exact normSq_eq_zero.mp (le_antisymm hm (normSq_nonneg _))

theorem quadratic_criterion (p : ℂ[X]) (hp : p ≠ 0) : Good p ↔ Test p :=
  ⟨necessity hp, sufficiency hp⟩

/-- For the Wronski map take the partitions in the rectangle as ι,
size as d, and the tableau number divided by the size factorial as c. -/
def form {ι : Type*} [Fintype ι] (d : ι → ℕ) (c Δ : ι → ℂ) : ℂ[X] :=
  ∑ i, C (c i * Δ i) * X ^ d i

theorem eval_form {ι : Type*} [Fintype ι] (d : ι → ℕ) (c Δ : ι → ℂ) (z : ℂ) :
    (form d c Δ).eval z = ∑ i, c i * Δ i * z ^ d i := by
  simp [form, eval_finsetSum]

theorem plucker_criterion {ι : Type*} [Fintype ι] (d : ι → ℕ) (c Δ : ι → ℂ)
    (hp : form d c Δ ≠ 0) :
    Good (form d c Δ) ↔ ∀ w z : ℂ, Below w z →
      normSq (∑ i, c i * Δ i * w ^ d i) ≤ normSq (∑ i, c i * Δ i * z ^ d i) := by
  rw [quadratic_criterion _ hp]
  simp only [Test, eval_form]

section Contraction
variable {α β : Type*} (A : Finset α) (B : Finset β)
open Finset

/-- Weighted one-row inequality with the unused mass assigned value zero. -/
theorem row_bound (a x : β → ℝ) (M : ℝ) (hM : 0 < M)
    (ha : ∀ b ∈ B, 0 ≤ a b) (hm : ∑ b ∈ B, a b ≤ M) :
    (∑ b ∈ B, a b * x b) ^ 2 / M ≤ ∑ b ∈ B, a b * x b ^ 2 := by
  let s := ∑ b ∈ B, a b * x b
  have h : ∑ b ∈ B, (2 * (a b * x b) * (s/M)) ≤
      ∑ b ∈ B, (a b * x b ^ 2 + a b * (s/M)^2) := by
    apply sum_le_sum
    intro b hb
    nlinarith [mul_nonneg (ha b hb) (sq_nonneg (x b - s/M))]
  rw [← sum_mul, ← mul_sum, sum_add_distrib, ← sum_mul] at h
  have h' := h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hm (sq_nonneg (s/M))) _)
  change s ^ 2 / M ≤ _
  have ht : 2 * s * (s/M) - M * (s/M)^2 = s^2/M := by
    field_simp
    ring
  rw [← ht]
  exact sub_le_iff_le_add.mpr h'

theorem complex_row_bound (a : β → ℝ) (x : β → ℂ) (M : ℝ) (hM : 0 < M)
    (ha : ∀ b ∈ B, 0 ≤ a b) (hm : ∑ b ∈ B, a b ≤ M) :
    normSq (∑ b ∈ B, (a b : ℂ) * x b) / M ≤ ∑ b ∈ B, a b * normSq (x b) := by
  simpa only [normSq_apply, re_sum, im_sum, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero, mul_add, sum_add_distrib, add_div, pow_two]
    using add_le_add (row_bound B a (fun b => (x b).re) M hM ha hm)
      (row_bound B a (fun b => (x b).im) M hM ha hm)

/-- Weights a i b split column b among rows, with row mass at most L i.
The exponents match on the support. -/
theorem contraction (a : α → β → ℝ) (L : α → ℝ) (k : α → ℕ) (j : β → ℕ)
    (ha : ∀ i ∈ A, ∀ b ∈ B, 0 ≤ a i b)
    (hcol : ∀ b ∈ B, ∑ i ∈ A, a i b = 1)
    (hL : ∀ i ∈ A, 0 < L i)
    (hrow : ∀ i ∈ A, ∑ b ∈ B, a i b ≤ L i)
    (hs : ∀ i ∈ A, ∀ b ∈ B, a i b ≠ 0 → k i = j b)
    (x : β → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ A, t ^ k i * (normSq (∑ b ∈ B, (a i b : ℂ) * x b) / L i) ≤
      ∑ b ∈ B, t ^ j b * normSq (x b) := by
  calc
    _ ≤ ∑ i ∈ A, t ^ k i * (∑ b ∈ B, a i b * normSq (x b)) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (complex_row_bound B (a i) x (L i) (hL i hi) (ha i hi) (hrow i hi))
        (pow_nonneg ht _)
    _ = ∑ i ∈ A, ∑ b ∈ B, a i b * (t ^ j b * normSq (x b)) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      by_cases he : a i b = 0
      · simp [he]
      rw [hs i hi b hb he, mul_left_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [← sum_mul, hcol b hb, one_mul]

end Contraction

section Refined
open Finset
variable {ι α : Type*} [DecidableEq ι]

/-- The subset expansion, indexed by the factors deleted. -/
theorem deletion_bound (U : Finset ι) (r : ι → ℂ) (hr : ∀ i ∈ U, Ray (r i))
    (w z : ℂ) (hw : Below w z) :
    ∑ S ∈ U.powerset, (normSq z - normSq w) ^ S.card *
      normSq (∏ i ∈ U \ S, (w - r i)) ≤ normSq (∏ i ∈ U, (z - r i)) := by
  let t := normSq z - normSq w
  have ht : 0 ≤ t := sub_nonneg.mpr hw.2
  have h : ∏ i ∈ U, (t + normSq (w - r i)) ≤ ∏ i ∈ U, normSq (z - r i) := by
    refine prod_le_prod (fun i _ => add_nonneg ht (normSq_nonneg _)) ?_
    intro i hi
    rw [add_comm]
    exact factor_bound hw (hr i hi)
  rw [prod_add (fun _ => t) (fun i => normSq (w - r i)) U] at h
  simpa only [t, prod_const, map_prod] using h

/-- The precise finite data required from the character formula.
Its columns are indexed by subsets of the set of root labels. -/
structure SplitData (U : Finset ι) (r : ι → ℂ) (A : Finset α)
    (k : α → ℕ) (L : α → ℝ) (q : α → ℂ → ℂ) where
  a : α → Finset ι → ℝ
  nonneg : ∀ i ∈ A, ∀ S ∈ U.powerset, 0 ≤ a i S
  col : ∀ S ∈ U.powerset, ∑ i ∈ A, a i S = 1
  row : ∀ i ∈ A, ∑ S ∈ U.powerset, a i S ≤ L i
  support : ∀ i ∈ A, ∀ S ∈ U.powerset, a i S ≠ 0 → k i = S.card
  expand : ∀ i ∈ A, ∀ w : ℂ, q i w =
    ∑ S ∈ U.powerset, (a i S : ℂ) * ∏ j ∈ U \ S, (w - r j)

def RefinedTest (p : ℂ[X]) (A : Finset α) (k : α → ℕ)
    (L : α → ℝ) (q : α → ℂ → ℂ) : Prop :=
  ∀ w z : ℂ, Below w z →
    ∑ i ∈ A, (normSq z - normSq w) ^ k i * (normSq (q i w) / L i) ≤
      normSq (p.eval z)

/-- Necessity for any factorization and system of projection weights. -/
theorem refined_bound {U : Finset ι} {r : ι → ℂ} {A : Finset α}
    {k : α → ℕ} {L : α → ℝ} {q : α → ℂ → ℂ}
    (hL : ∀ i ∈ A, 0 < L i) (D : SplitData U r A k L q)
    (hr : ∀ i ∈ U, Ray (r i)) (p : ℂ[X])
    (hp : ∀ z : ℂ, p.eval z = ∏ i ∈ U, (z - r i)) :
    RefinedTest p A k L q := by
  intro w z hw
  rw [hp z]
  refine le_trans ?_ (deletion_bound U r hr w z hw)
  refine le_trans (le_of_eq ?_) (contraction A U.powerset D.a L k Finset.card
    D.nonneg D.col hL D.row D.support (fun S => ∏ i ∈ U \ S, (w - r i))
    _ (sub_nonneg.mpr hw.2))
  apply sum_congr rfl
  intro i hi
  rw [D.expand i hi]

/-- The reverse implication needs only the empty partition. -/
theorem refined_suffices {p : ℂ[X]} {A : Finset α} {k : α → ℕ} {L : α → ℝ}
    {q : α → ℂ → ℂ} (hp : p ≠ 0) (hL : ∀ i ∈ A, 0 < L i)
    (e : α) (he : e ∈ A) (hk : k e = 0) (hl : L e = 1)
    (hq : ∀ w : ℂ, q e w = p.eval w) (h : RefinedTest p A k L q) :
    Good p := by
  apply sufficiency hp
  intro w z hw
  refine le_trans ?_ (h w z hw)
  have ht : 0 ≤ normSq z - normSq w := sub_nonneg.mpr hw.2
  have hn : ∀ i ∈ A, 0 ≤ (normSq z - normSq w) ^ k i * (normSq (q i w) / L i) :=
    fun i hi => mul_nonneg (pow_nonneg ht _) (div_nonneg (normSq_nonneg _) (hL i hi).le)
  simpa only [hk, hl, hq, pow_zero, one_mul, div_one] using single_le_sum hn he

end Refined

#print axioms Plucker.quadratic_criterion
#print axioms Plucker.plucker_criterion
#print axioms Plucker.contraction
#print axioms Plucker.refined_bound
#print axioms Plucker.refined_suffices
end Plucker
