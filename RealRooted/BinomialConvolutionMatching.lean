module

public import RealRooted.EvenDerivative.Basic
public import RealRooted.PFPolynomial
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.ProperPosition
import RealRooted.EvenDerivative.Preserver
import RealRooted.EvenDerivative.Interlacing
public import RealRooted.Hermite.Heat
import RealRooted.Linear
import RealRooted.DerivativeProduct.PoissonPower
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The quadratic derivative map from weighted matchings

The operator in RealRooted #2360 is an even-derivative operator followed by
dilation. We reuse the general even-derivative preservation theorem; its
test polynomials are backward-heat images of monomials and hence split in
every degree. This gives an alternative structural proof of the preservation
and directed-interlacing assertions in the weighted-matching extension.
No assertion of simple roots is made.
-/

@[expose] public section

open Polynomial Finset
open Set (Iic)

noncomputable section

namespace RealRooted

/-- The quadratic derivative map `A_{a,b}`: an even-derivative operator followed
by dilation. The factor `X ^ k` is multiplied after differentiation. -/
def matchingDerivativeMap (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (Polynomial.aeval (C a * X) : ℝ[X] →ₐ[ℝ] ℝ[X]).toLinearMap.comp
    (evenDerivativeLinearMap (fun k => (b / a) ^ k / k.factorial))

/-- The existing even-derivative operator realizes the matching derivative map. -/
theorem matchingDerivativeMap_apply (a b : ℝ) (p : ℝ[X]) :
    matchingDerivativeMap a b p =
      (evenDerivativeOperator (fun k => (b / a) ^ k / k.factorial) p).comp (C a * X) := by
  rfl

/-- The finite derivative formula for the matching map, with the multiplication
by `(b X) ^ k` performed after evaluating the derivative at `a X`. -/
theorem matchingDerivativeMap_eq_sum {a : ℝ} (ha : a ≠ 0) (b : ℝ) (p : ℝ[X]) :
    matchingDerivativeMap a b p = ∑ k ∈ range (p.natDegree / 2 + 1),
      C ((k.factorial : ℝ)⁻¹) * (C b * X) ^ k *
        ((derivative^[2 * k]) p).comp (C a * X) := by
  rw [matchingDerivativeMap_apply, evenDerivativeOperator, Polynomial.sum_comp]
  apply sum_congr rfl
  intro k _
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
  have hs : (b / a) ^ k / k.factorial * a ^ k = (k.factorial : ℝ)⁻¹ * b ^ k := by
    rw [div_eq_mul_inv, mul_right_comm, ← mul_pow, div_mul_cancel₀ _ ha]
    ring
  calc
    _ = C ((b / a) ^ k / k.factorial * a ^ k) * X ^ k *
        ((derivative^[2 * k]) p).comp (C a * X) := by rw [map_mul]; ring
    _ = _ := by rw [hs, map_mul]; ring

/-- The matching-map test polynomials are backward-heat images of monomials. -/
theorem evenDerivativeTest_eq_gaussianHeat (c : ℝ) (n : ℕ) :
    evenDerivativeTest (fun k => c ^ k / k.factorial) n = gaussianHeat (-c) (X ^ n) := by
  rw [gaussianHeat_eq_sum_even, natDegree_X_pow]
  calc
    _ = ∑ k ∈ range (n / 2 + 1), C ((-c) ^ k / k.factorial) *
        (derivative^[2 * k]) (X ^ n) := by
      rw [evenDerivativeTest]
      apply sum_congr rfl
      intro k _
      rw [iterate_derivative_X_pow_eq_C_mul]
      have hs : (-c) ^ k / (k.factorial : ℝ) =
          (-1 : ℝ) ^ k * (c ^ k / k.factorial) := by rw [neg_pow]; ring
      rw [hs, ← mul_assoc, ← C_mul]
    _ = _ := by
      apply sum_subset (range_mono (by lia : n / 2 + 1 ≤ n + 1))
      intro k _ hk
      have hnk : n < 2 * k := by simp only [mem_range, not_lt] at hk; lia
      rw [iterate_derivative_eq_zero (by rwa [natDegree_X_pow]), mul_zero]

/-- All matching-map tests split when the quadratic coefficient is nonnegative. -/
theorem splits_evenDerivativeTest_exp {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (evenDerivativeTest (fun k => c ^ k / k.factorial) n).Splits := by
  rw [evenDerivativeTest_eq_gaussianHeat]
  exact gaussianHeat_splits (neg_nonpos.mpr hc) ((Splits.X).pow n)

/-- The matching derivative map preserves PF polynomials in every degree. -/
theorem IsPFPolynomial.matchingDerivativeMap {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : IsPFPolynomial p) : IsPFPolynomial (matchingDerivativeMap a b p) := by
  rw [matchingDerivativeMap_apply]
  have hc : 0 ≤ b / a := div_nonneg hb ha.le
  have h := isPFPolynomial_evenDerivativeOperator
    (by simp : (b / a) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1)
    (fun k => div_nonneg (pow_nonneg hc k) (Nat.cast_nonneg _))
    (splits_evenDerivativeTest_exp hc p.natDegree) hp le_rfl
  simpa only [map_zero, add_zero] using h.comp_C_mul_X_add_C ha (le_refl 0)

/-- Dilation and the even-derivative map retain nonvanishing. -/
theorem matchingDerivativeMap_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    {p : ℝ[X]} (hp : p ≠ 0) : matchingDerivativeMap a b p ≠ 0 := by
  rw [matchingDerivativeMap_apply]
  exact (comp_C_mul_X_eq_zero_iff (by simpa using ha)).not.mpr
    (evenDerivativeOperator_ne_zero (by simp) hp)

/-- The matching derivative map sends every polynomial rooted in `(-∞,0]`
to a nonzero polynomial rooted in the same ray, with either leading sign. -/
theorem IsRealRootedIn.matchingDerivativeMap {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : IsRealRootedIn (Iic 0) p) :
    IsRealRootedIn (Iic 0) (matchingDerivativeMap a b p) := by
  obtain ⟨c, hc, q, hq, hq0, rfl⟩ := Poisson.exists_isPFPolynomial_of_isRealRootedIn_Iic hp
  rw [linearMap_C_mul]
  have h := hq.matchingDerivativeMap ha hb
  exact (show IsRealRootedIn (Iic 0) (RealRooted.matchingDerivativeMap a b q) from
    ⟨matchingDerivativeMap_ne_zero ha.ne' b hq0, h.splits, h.roots_nonpos⟩).C_mul hc

/-- The matching derivative map preserves directed weak interlacing of
positive-leading polynomials rooted in the nonpositive ray. -/
theorem StrictInterl.matchingDerivativeMap {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) :
    StrictInterl (matchingDerivativeMap a b f) (matchingDerivativeMap a b g) := by
  rw [matchingDerivativeMap_apply, matchingDerivativeMap_apply]
  have hc : 0 ≤ b / a := div_nonneg hb ha.le
  exact (strictInterl_evenDerivativeOperator (by simp)
    (fun k => div_nonneg (pow_nonneg hc k) (Nat.cast_nonneg _))
    (splits_evenDerivativeTest_exp hc g.natDegree) hfg hf hg le_rfl).comp_C_mul_X ha

/-- The matching derivative map preserves zero-aware directed PF interlacing. -/
theorem Interl.matchingDerivativeMap {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl (RealRooted.matchingDerivativeMap a b f) (RealRooted.matchingDerivativeMap a b g) := by
  rcases hfg with rfl | rfl | hfg
  · exact Or.inl (map_zero _)
  · exact Or.inr (Or.inl (map_zero _))
  · exact (hfg.matchingDerivativeMap ha hb hf.hasNonnegCoeffs hg.hasNonnegCoeffs).toInterl

/-- The matching derivative map allows one extra root of either sign on a
PF input. This is the one-positive-root assertion of the matching extension. -/
theorem splits_matchingDerivativeMap_X_add_C_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : IsPFPolynomial p) (r : ℝ) :
    (matchingDerivativeMap a b ((X + C r) * p)).Splits := by
  rw [matchingDerivativeMap_apply]
  have hc : 0 ≤ b / a := div_nonneg hb ha.le
  have h := splits_evenDerivativeOperator_X_add_C_mul (by simp)
    (fun k => div_nonneg (pow_nonneg hc k) (Nat.cast_nonneg _))
    (splits_evenDerivativeTest_exp hc (p.natDegree + 1)) hp r le_rfl
  exact h.comp_of_natDegree_le_one_of_invertible (by rw [natDegree_C_mul_X _ ha.ne'])
    (by rw [leadingCoeff_C_mul_X]; exact invertibleOfNonzero ha.ne')

/-- Every split input with at most one positive root, counted with multiplicity,
has split matching-map image. Either leading-coefficient sign is allowed. -/
theorem splits_matchingDerivativeMap_of_pos_roots_le_one {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) {f : ℝ[X]} (hf : f.Splits)
    (hcard : (f.roots.filter (0 < ·)).card ≤ 1) :
    (matchingDerivativeMap a b f).Splits := by
  by_cases hf0 : f = 0
  · rw [hf0, map_zero]
    exact Splits.zero
  by_cases hn : ∀ r ∈ f.roots, r ≤ 0
  · exact (IsRealRootedIn.matchingDerivativeMap ha hb
      (show IsRealRootedIn (Iic 0) f from ⟨hf0, hf, hn⟩)).splits
  push Not at hn
  obtain ⟨r, hr, hrpos⟩ := hn
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr ((mem_roots hf0).mp hr))
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hf0 hq
  have hqs : q.Splits := (splits_mul (X_sub_C_ne_zero r) hq0).mp (hq ▸ hf) |>.2
  have hqroot : IsRealRootedIn (Iic 0) q := by
    refine ⟨hq0, hqs, fun y hy => ?_⟩
    have hc := hcard
    rw [hq, roots_mul (mul_ne_zero (X_sub_C_ne_zero r) hq0), roots_X_sub_C,
      Multiset.singleton_add, Multiset.filter_cons_of_pos _ hrpos, Multiset.card_cons] at hc
    have hempty : q.roots.filter (0 < ·) = 0 := Multiset.card_eq_zero.mp (by lia)
    by_contra hypos
    have hmem : y ∈ q.roots.filter (0 < ·) := Multiset.mem_filter.mpr ⟨hy, lt_of_not_ge hypos⟩
    rw [hempty] at hmem
    exact Multiset.notMem_zero y hmem
  obtain ⟨c, hc, p, hp, _, hqp⟩ := Poisson.exists_isPFPolynomial_of_isRealRootedIn_Iic hqroot
  rw [hq, hqp, show (X - C r) * (C c * p) = C c * ((X + C (-r)) * p) by
    rw [C_neg]; ring, linearMap_C_mul]
  exact (splits_matchingDerivativeMap_X_add_C_mul ha hb hp (-r)).C_mul c

end RealRooted
