module

public import RealRooted.DerivativeProduct.Associative
import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.DiamondEndpointSimplicity
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
/-!
# Root-sum bounds for quadratic generalized diamond squares

At an endpoint level, the quartic self-product has an endpoint root. Its other three roots
lie in `[-1,0]`, giving the two root-sum inequalities used in the `β ≥ 1` refinement.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
quadratic-kernel refinement.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem betaProduct_quadratic_self (β A B D : ℝ) :
    betaProduct β (C A * X ^ 2 + C B * X + C D) (C A * X ^ 2 + C B * X + C D) =
      C (A ^ 2 + 4 * A ^ 2 / β + 2 * A ^ 2 / (β * (β + 1))) * X ^ 4 +
        C (2 * A * B + (4 * A * B + 4 * A ^ 2) / β +
          4 * A ^ 2 / (β * (β + 1))) * X ^ 3 +
        C (B ^ 2 + 2 * A * D + (B ^ 2 + 4 * A * B) / β +
          2 * A ^ 2 / (β * (β + 1))) * X ^ 2 +
        C (2 * B * D + B ^ 2 / β) * X + C (D ^ 2) := by
  rw [betaProduct, derivProduct_eq_sum_range (N := 3) (by compute_degree!)]
  apply Polynomial.funext
  intro x
  norm_num [Finset.sum_range_succ, Function.iterate_succ_apply, betaCoeff,
    ascPochhammer_succ_eval, derivative_add, derivative_mul, derivative_pow,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- The quartic self-product root sum of a real quadratic is independent of its constant
coefficient. The identity includes repeated roots. -/
theorem roots_sum_betaProduct_self_quadratic {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hd : g.natDegree = 2) (hs : (betaProduct β g g).Splits) :
    g.coeff 2 * (β + 3) * (betaProduct β g g).roots.sum =
      -(2 * g.coeff 1 * (β + 1) + 4 * g.coeff 2) := by
  have hA : g.coeff 2 ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by lia))
  have heq := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hd.le)
  have hprod := betaProduct_quadratic_self β (g.coeff 2) (g.coeff 1) (g.coeff 0)
  rw [← heq] at hprod
  have hc4 : (betaProduct β g g).coeff 4 =
      (g.coeff 2) ^ 2 * (β + 2) * (β + 3) / (β * (β + 1)) := by
    rw [hprod]
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      ite_true, ite_false, add_zero, zero_add]
    field_simp
    ring
  have hc3 : (betaProduct β g g).coeff 3 =
      (2 * g.coeff 2 * g.coeff 1 * (β + 1) + 4 * (g.coeff 2) ^ 2) *
        (β + 2) / (β * (β + 1)) := by
    rw [hprod]
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      ite_true, ite_false, add_zero, zero_add]
    field_simp
    ring
  have hd4 : (betaProduct β g g).natDegree = 4 := by
    rw [betaProduct, natDegree_derivProduct natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero β)
      (betaCoeff_nonneg hβ) (ne_zero_of_natDegree_gt (n := 0) (by lia))
      (ne_zero_of_natDegree_gt (n := 0) (by lia)), hd]
  have hc4ne : (betaProduct β g g).coeff 4 ≠ 0 := by
    rw [hc4]
    positivity
  have hsum := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff, hd4, ite_eq_right (by norm_num : ¬ (4 : ℕ) = 0)] at hsum
  have hroot : (betaProduct β g g).roots.sum =
      -(betaProduct β g g).coeff 3 / (betaProduct β g g).coeff 4 := by
    apply (eq_div_iff hc4ne).mpr
    rw [leadingCoeff, hd4] at hsum
    norm_num only at hsum
    linarith
  rw [hroot, hc4, hc3]
  have hb1 : β + 1 ≠ 0 := by positivity
  have hb2 : β + 2 ≠ 0 := by positivity
  have hb3 : β + 3 ≠ 0 := by positivity
  field_simp

private theorem roots_sum_ge_neg_three {p : ℝ[X]} (hp : IsRealRootedIn (Icc (-1) 0) p)
    (hd : p.natDegree = 4) (hz : p.IsRoot 0) : -3 ≤ p.roots.sum := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((mem_roots hp.ne_zero).mpr hz)
  have hc : t.card = 3 := by
    have := hp.splits.natDegree_eq_card_roots
    rw [hd, ht, Multiset.card_cons] at this
    lia
  have hsum := Multiset.card_nsmul_le_sum (s := t) (a := (-1 : ℝ))
    (fun x hx ↦ (hp.mem_of_mem_roots (ht ▸ Multiset.mem_cons_of_mem hx)).1)
  rw [ht, Multiset.sum_cons, zero_add]
  simpa [hc, nsmul_eq_mul] using hsum

private theorem roots_sum_le_neg_one {p : ℝ[X]} (hp : IsRealRootedIn (Icc (-1) 0) p)
    (hz : p.IsRoot (-1)) : p.roots.sum ≤ -1 := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((mem_roots hp.ne_zero).mpr hz)
  have hsum := Multiset.sum_le_card_nsmul t (0 : ℝ)
    (fun x hx ↦ (hp.mem_of_mem_roots (ht ▸ Multiset.mem_cons_of_mem hx)).2)
  rw [ht, Multiset.sum_cons]
  simpa only [smul_zero, add_le_iff_nonpos_right] using hsum

/-- Endpoint self-square tests force the vertex of a positive-leading quadratic into the
admissible interval when `β ≥ 1`. Only the two endpoint source levels are needed here. -/
theorem quadratic_derivative_roots_mem_Icc_of_endpoint_tests
    {β : ℝ} (hβ : 1 ≤ β) {g : ℝ[X]} (hd : g.natDegree = 2)
    (hg : 0 < g.coeff 2)
    (h0 : (betaProduct β (g - C (g.eval 0)) (g - C (g.eval 0))).Splits)
    (h1 : (betaProduct β (g - C (g.eval (-1))) (g - C (g.eval (-1)))).Splits) :
    ∀ x ∈ g.derivative.roots, x ∈ Icc (-1) 0 := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hne (r : ℝ) : g - C r ≠ 0 := by
    intro h
    have he := congrArg natDegree h
    rw [natDegree_sub_C, hd, natDegree_zero] at he
    norm_num at he
  have hloc0 := isRealRootedIn_betaProduct_self_of_splits hβpos (hne _) h0
  have hloc1 := isRealRootedIn_betaProduct_self_of_splits hβpos (hne _) h1
  have hd4 (r : ℝ) : (betaProduct β (g - C r) (g - C r)).natDegree = 4 := by
    rw [betaProduct, natDegree_derivProduct natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero β)
      (betaCoeff_nonneg hβpos) (hne r) (hne r), natDegree_sub_C, hd]
  have hz0 : (betaProduct β (g - C (g.eval 0)) (g - C (g.eval 0))).IsRoot 0 := by
    rw [IsRoot.def, betaProduct, eval_derivProduct_of_eval_eq_zero
      (w := X * (X + 1)) (e := 0) (by simp)]
    simp only [eval_sub, eval_C, sub_self, mul_zero]
  have hz1 : (betaProduct β (g - C (g.eval (-1))) (g - C (g.eval (-1)))).IsRoot (-1) := by
    rw [IsRoot.def, betaProduct, eval_derivProduct_of_eval_eq_zero
      (w := X * (X + 1)) (e := -1) (by norm_num)]
    simp only [eval_sub, eval_C, sub_self, mul_zero]
  have hsum0 := roots_sum_betaProduct_self_quadratic hβpos
    (g := g - C (g.eval 0)) (by rw [natDegree_sub_C, hd]) h0
  have hsum1 := roots_sum_betaProduct_self_quadratic hβpos
    (g := g - C (g.eval (-1))) (by rw [natDegree_sub_C, hd]) h1
  simp only [coeff_sub, coeff_C, OfNat.ofNat_ne_zero, one_ne_zero, ite_false,
    sub_zero] at hsum0 hsum1
  have hlo := roots_sum_ge_neg_three hloc0 (hd4 _) hz0
  have hhi := roots_sum_le_neg_one hloc1 hz1
  have hmul0 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ g.coeff 2 * (β + 3) by positivity)
  have hmul1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ g.coeff 2 * (β + 3) by positivity)
  rw [hsum0] at hmul0
  rw [hsum1] at hmul1
  have hB : 0 ≤ g.coeff 1 := by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hβ)]
  have hBA : g.coeff 1 ≤ 2 * g.coeff 2 := by
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hβ)]
  intro x hx
  have heq := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hd.le)
  have hder : g.derivative = C (2 * g.coeff 2) * X + C (g.coeff 1) := by
    conv_lhs => rw [heq]
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
      derivative_C, mul_one, map_mul, map_ofNat]
    norm_num only [C_ofNat]
    ring
  have he : 2 * g.coeff 2 * x + g.coeff 1 = 0 := by
    have hr := (mem_roots (derivative_ne_zero.mpr (by lia))).mp hx
    rw [hder] at hr
    simpa only [IsRoot.def, eval_add, eval_mul, eval_C, eval_X] using hr
  constructor <;> nlinarith

end RealRooted
