module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Polynomial Filter Set
open scoped Topology

namespace Plucker

/-- Fundamental theorem of algebra via a minimum of the polynomial norm.
This proof needs neither complex integration nor an algebraic-closure instance. -/
private theorem min_modulus_root {p : ℂ[X]} (hp : 0 < p.natDegree) :
    ∃ z, p.IsRoot z := by
  obtain ⟨z, hmin⟩ := p.exists_forall_norm_le
  by_cases hz : p.eval z = 0
  · exact ⟨z, hz⟩
  exfalso
  let a : ℂ := p.eval z
  have ha : a ≠ 0 := hz
  let q : ℂ[X] := p.comp (X + C z) - C a
  have heval (w : ℂ) : q.eval w = p.eval (w + z) - a := by
    simp only [q, eval_sub, eval_C, eval_comp, eval_add, eval_X]
  have hq0 : q.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, heval, zero_add]
    exact sub_self a
  have hq : q ≠ 0 := by
    intro hzero
    have hconst : p = C a := Polynomial.funext fun w => by
      have hh := heval (w - z)
      rw [hzero, eval_zero, sub_add_cancel] at hh
      simpa only [eval_C] using sub_eq_zero.mp hh.symm
    rw [hconst, natDegree_C] at hp
    exact (Nat.lt_irrefl _) hp
  let k : ℕ := q.natTrailingDegree
  have hk : k ≠ 0 := natTrailingDegree_ne_zero.mpr ⟨hq, hq0⟩
  obtain ⟨r, hr⟩ : (X : ℂ[X]) ^ k ∣ q :=
    X_pow_dvd_iff.mpr fun _j hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  let b : ℂ := r.eval 0
  have hb : b ≠ 0 := by
    have hh : q.coeff k ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hq
    rw [hr, coeff_X_pow_mul'] at hh
    simpa [b, coeff_zero_eq_eval_zero] using hh
  let u : ℂ := (-a / b) ^ ((k : ℂ)⁻¹)
  have hu : u ^ k = -a / b := Complex.cpow_nat_inv_pow _ hk
  have hub : u ^ k * b = -a := by rw [hu, div_mul_cancel₀ _ hb]
  have hvb (t : ℝ) : (((t : ℂ) * u) ^ k) * b = -((t : ℂ) ^ k * a) := by
    rw [mul_pow, mul_assoc, hub, mul_neg]
  let g (t : ℝ) : ℝ := ‖r.eval ((t : ℂ) * u) - b‖
  have hc : Continuous g :=
    ((r.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm
  have hg0 : g 0 < ‖b‖ := by
    simpa [g, b] using (norm_pos_iff.mpr hb)
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), g t < ‖b‖ :=
    hc.continuousAt.eventually_lt continuousAt_const hg0
  have hlt1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds zero_lt_one
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, ht1, hsmall⟩ :=
    (hpos.and ((hlt1.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  let v : ℂ := (t : ℂ) * u
  have huv : v ^ k * b = -((t : ℂ) ^ k * a) := hvb t
  have hvnorm : ‖v‖ ^ k * ‖b‖ = t ^ k * ‖a‖ := by
    have hh := congrArg (fun c : ℂ => ‖c‖) huv
    simpa only [norm_mul, norm_pow, norm_neg, Complex.norm_of_nonneg ht0.le] using hh
  have htpow : 0 < t ^ k := pow_pos ht0 _
  have htpow_le : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
  have hvprod : 0 < ‖v‖ ^ k * ‖b‖ := by
    rw [hvnorm]
    exact mul_pos htpow (norm_pos_iff.mpr ha)
  have hvpos : 0 < ‖v‖ ^ k := pos_of_mul_pos_left hvprod (norm_nonneg b)
  have he : p.eval (v + z) = a * ((1 - t ^ k : ℝ) : ℂ) + v ^ k * (r.eval v - b) := by
    have hh := heval v
    rw [hr, eval_mul, eval_pow, eval_X] at hh
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    linear_combination -hh + huv
  have hdecr : ‖p.eval (v + z)‖ < ‖a‖ := calc
    _ ≤ ‖a * ((1 - t ^ k : ℝ) : ℂ)‖ + ‖v ^ k * (r.eval v - b)‖ := by
      rw [he]
      exact norm_add_le _ _
    _ = (1 - t ^ k) * ‖a‖ + ‖v‖ ^ k * ‖r.eval v - b‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_of_nonneg (sub_nonneg.mpr htpow_le)]
      ring
    _ < (1 - t ^ k) * ‖a‖ + ‖v‖ ^ k * ‖b‖ := by
      exact add_lt_add_right (mul_lt_mul_of_pos_left hsmall hvpos) _
    _ = ‖a‖ := by rw [hvnorm]; ring
  exact (not_lt_of_ge (hmin (v + z))) hdecr

/-- Exact interface used by the two-point inequality, without exporting analytic imports. -/
public theorem complex_splits (p : ℂ[X]) : p.Splits := by
  obtain ⟨q, _, hdeg, hroots⟩ := exists_prod_multiset_X_sub_C_mul p
  have hqdeg : q.natDegree = 0 := by
    by_contra hn
    obtain ⟨z, hz⟩ := min_modulus_root (Nat.pos_of_ne_zero hn)
    have hq0 : q ≠ 0 := by
      intro h
      exact hn (by simp [h])
    have hm := (mem_roots hq0).mpr hz
    rw [hroots] at hm
    exact Multiset.notMem_zero _ hm
  have hcard : p.roots.card = p.natDegree := by simpa [hqdeg] using hdeg
  exact splits_iff_exists_multiset.mpr
    ⟨p.roots, (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm⟩

end Plucker
