module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import RealRooted.Basic.Coefficients
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# Signs of Newton-type coefficients of a split polynomial

If `p` is a monic polynomial with nonnegative coefficients that splits over the reals, then its
reflection, rescaled by a nonpositive factor, is a product of linear factors `1 - r z` with
`r ≥ 0`. We show that a power series `N` satisfying `U * N = U - η X U'` for this product `U`
has only nonnegative coefficients.

Source: RealRooted #2415, comment of 29 November 2026,
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721; ported from
https://github.com/silverdolphin863/realrooted-cubic-threshold (commit e6460452).
-/

public section

namespace RealRooted.ExponentialRows

open PowerSeries

/-- The reflection of a monic split polynomial, with the variable scaled by `-η`, is the product
of the factors `1 - (-η r) X` over its zeros `r`, counted with multiplicity. -/
private theorem signed_reflected_factorization {p : Polynomial ℝ} (hp : p.Splits)
    (hm : p.Monic) (η : ℝ) :
    rescale (-η) ((Polynomial.reflect p.natDegree p : Polynomial ℝ) : ℝ⟦X⟧) =
      (p.roots.map fun r => (1 : ℝ⟦X⟧) - C (-η * r) * X).prod := by
  let rs := p.roots
  have hpdeg : p.natDegree = rs.card := hp.natDegree_eq_card_roots
  have hprod : p = (rs.map fun r => Polynomial.X - Polynomial.C r).prod :=
    hp.eq_prod_roots_of_monic hm
  change _ = (rs.map _).prod
  rw [hpdeg, hprod]
  clear hprod hpdeg hm hp
  clear_value rs
  induction rs using Multiset.induction_on with
  | empty => simp [Polynomial.reflect_one]
  | cons r rs ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [Nat.add_comm rs.card 1, Polynomial.reflect_mul _ _ (by simp)
      (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card rs).le,
      Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C]
    simp only [pow_one, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, map_mul, map_sub, map_one, rescale_X, ih]
    have hC : rescale (-η) (C r) = C r := by
      ext n
      cases n <;> simp [coeff_C]
    rw [hC]
    ring

private theorem prod_geometric_log {v : Multiset ℝ} (hv : ∀ r ∈ v, 0 ≤ r) :
    let U : ℝ⟦X⟧ := (v.map fun r => (1 : ℝ⟦X⟧) - C r * X).prod
    ∃ L : ℝ⟦X⟧, (∀ k, 0 ≤ coeff k L) ∧ derivative U + U * L = 0 := by
  induction v using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons r v ih =>
    obtain ⟨L, hL, hU⟩ := ih (fun x hx => hv _ (Multiset.mem_cons_of_mem hx))
    let g : ℝ⟦X⟧ := rescale r (mk 1)
    have hg : g * (1 - C r * X) = 1 := by
      simpa only [g, map_mul, map_sub, map_one, rescale_X] using
        congrArg (rescale r) (mk_one_mul_one_sub_eq_one ℝ)
    have hr := hv _ (Multiset.mem_cons_self _ _)
    refine ⟨C r * g + L, ?_, ?_⟩
    · intro k
      rw [map_add, coeff_C_mul, show coeff k g = r ^ k by simp [g, coeff_rescale]]
      exact add_nonneg (mul_nonneg hr (pow_nonneg hr _)) (hL _)
    · simp only [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, map_sub,
        derivative_C, derivative_one, derivative_X, smul_eq_mul, mul_zero, mul_one]
      linear_combination (1 - C r * X) * hU +
        C r * (v.map (fun a => (1 : ℝ⟦X⟧) - C a * X)).prod * hg

/-- Let `p` be monic with nonnegative coefficients and only real zeros, let `0 ≤ η`, and let `U`
be the reflection of `p` in degree `p.natDegree` with the variable scaled by `-η`. If
`U * N = U - η X U'`, then every coefficient of `N` is nonnegative. The coefficient of
`X ^ (k + 1)` in `N` is `η ^ (k + 2)` times the `(k + 1)`-st power sum of the negated zeros of
`p`. -/
theorem newton_coeff_nonneg_of_splits {p : Polynomial ℝ} (hp : p.Splits)
    (hm : p.Monic) (hc : RealRooted.HasNonnegCoeffs p) {η : ℝ} (hη : 0 ≤ η)
    {N : ℝ⟦X⟧}
    (heq : let U : ℝ⟦X⟧ := rescale (-η) ((Polynomial.reflect p.natDegree p : Polynomial ℝ) : ℝ⟦X⟧)
      U * N = U - C η * X * derivative U) (k : ℕ) : 0 ≤ coeff k N := by
  let v := p.roots.map (fun r => -η * r)
  let U : ℝ⟦X⟧ := (v.map fun r => (1 : ℝ⟦X⟧) - C r * X).prod
  have hfactor :
      rescale (-η) ((Polynomial.reflect p.natDegree p : Polynomial ℝ) : ℝ⟦X⟧) = U := by
    simpa only [U, v, Multiset.map_map, Function.comp_def] using
      signed_reflected_factorization hp hm η
  dsimp only at heq
  rw [hfactor] at heq
  have hv : ∀ r ∈ v, 0 ≤ r := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη)
      (RealRooted.roots_nonpos_of_hasNonnegCoeffs hc _ hz)
  obtain ⟨L, hL, hlog⟩ := prod_geometric_log hv
  change derivative U + U * L = 0 at hlog
  have hU₀ : constantCoeff U = 1 := by
    simp [U, map_multiset_prod, Multiset.map_map]
  have hUne : U ≠ 0 := fun hh => by simp [hh] at hU₀
  have hN : N = 1 + C η * (X * L) := by
    apply mul_left_cancel₀ hUne
    linear_combination heq - C η * X * hlog
  rw [hN, map_add, coeff_C_mul]
  apply add_nonneg (by rw [coeff_one]; split <;> norm_num) (mul_nonneg hη _)
  cases k with
  | zero => simp
  | succ k => simpa only [coeff_succ_X_mul] using hL k

end RealRooted.ExponentialRows
