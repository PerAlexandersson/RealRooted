module

public import RealRooted.BinomialConvolutionMatching
import RealRooted.RootVieta
public import RealRooted.HermiteBiehler.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The exact source set of the matching derivative map

For `a > 0` and `b > 0`, the matching derivative map
`A_{a,b} f(x) = ∑ₖ (b x)ᵏ / k! · f^{(2k)}(a x)` sends every `J`-rooted polynomial to a
real-rooted polynomial if and only if `J ⊆ (-∞, 0]`. This is the exact source-set statement
of the weighted-matching extension in RealRooted #2360.

Sufficiency is `IsRealRootedIn.matchingDerivativeMap`. For necessity we test the powers
`(u - r)^{2m}`. The issue factors their images through the zeros of the Hermite polynomial
`He_{2m}`. We use the equivalent reduced polynomial
`M_m(v) = ∑_{i ≤ m} (2m)! / ((2i)! (m - i)!) vⁱ`, with `X^m M_m = A_{1,1}(u^{2m})`;
its zeros are the numbers `-2 h²`, where `h` runs over the zeros of `He_{2m}`.

* If `M_m(v) = 0` and `(a x - r)² = v b x`, then `x` is a zero of `A_{a,b}((u - r)^{2m})`.
  When `-4 a r < b v < 0` this quadratic in `x` has no real solutions, so the image does not
  split.
* The two lowest coefficients of `M_m` give `∑ 1/|v| = m/2` and `∑ 1/v² = m(2m+1)/12`, hence a
  zero with `1/|v| ≥ (2m+1)/6`. This is the issue's bound `min h² ≤ 3/(2m+1)`.

Thus every `r > 0` fails in each even degree `2m ≥ 2` with `3 b < 2 a (2m+1) r`.
-/

@[expose] public section

open Polynomial Finset
open Set (Iic)

noncomputable section

namespace RealRooted

/-- The reduced matching polynomial `M_m(v) = ∑_{i ≤ m} (2m)! / ((2i)! (m - i)!) vⁱ`.
It satisfies `X^m M_m = A_{1,1}(u^{2m})`, and `M_m(-2x²)` is a constant multiple of the
Hermite polynomial `He_{2m}(x)`. -/
def matchingReducedPoly (m : ℕ) : ℝ[X] :=
  ∑ i ∈ range (m + 1),
    C (((2 * m).factorial : ℝ) / ((2 * i).factorial * (m - i).factorial)) * X ^ i

/-- The coefficients of the reduced matching polynomial. -/
theorem coeff_matchingReducedPoly (m k : ℕ) :
    (matchingReducedPoly m).coeff k =
      if k ≤ m then ((2 * m).factorial : ℝ) / ((2 * k).factorial * (m - k).factorial)
      else 0 := by
  simp only [matchingReducedPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff]

/-- The reduced matching polynomial, indexed by the derivative order `k = m - i`. -/
theorem matchingReducedPoly_eq_sum_reflect (m : ℕ) :
    matchingReducedPoly m = ∑ k ∈ range (m + 1),
      C (((2 * m).descFactorial (2 * k) : ℝ) / k.factorial) * X ^ (m - k) := by
  rw [matchingReducedPoly, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by lia, Nat.sub_sub_self hk]
  congr 2
  have hf := Nat.factorial_mul_descFactorial (show 2 * k ≤ 2 * m by lia)
  rw [show 2 * m - 2 * k = 2 * (m - k) by lia] at hf
  rw [← hf, Nat.cast_mul]
  have : ((2 * (m - k)).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The reduced matching polynomial is the matching image of `u^{2m}` divided by `X^m`. -/
theorem X_pow_mul_matchingReducedPoly (m : ℕ) :
    X ^ m * matchingReducedPoly m = matchingDerivativeMap 1 1 (X ^ (2 * m)) := by
  rw [matchingDerivativeMap_eq_sum one_ne_zero, natDegree_X_pow,
    show 2 * m / 2 = m by lia, matchingReducedPoly_eq_sum_reflect, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [iterate_derivative_X_pow_eq_C_mul, map_one, one_mul, comp_X]
  rw [show X ^ m * (C (((2 * m).descFactorial (2 * k) : ℝ) / k.factorial) * X ^ (m - k)) =
      C (((2 * m).descFactorial (2 * k) : ℝ) / k.factorial) * X ^ (m + (m - k)) by
    rw [pow_add]; ring, show m + (m - k) = k + (2 * m - 2 * k) by lia, pow_add]
  rw [div_eq_mul_inv, map_mul]
  ring

/-- The reduced matching polynomial is monic of degree `m`; its top coefficient is one. -/
theorem coeff_matchingReducedPoly_self (m : ℕ) : (matchingReducedPoly m).coeff m = 1 := by
  rw [coeff_matchingReducedPoly, ite_eq_left le_rfl, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_self (by positivity)]

/-- The reduced matching polynomial is nonzero. -/
theorem matchingReducedPoly_ne_zero (m : ℕ) : matchingReducedPoly m ≠ 0 := fun h => by
  simpa [h] using coeff_matchingReducedPoly_self m

/-- The reduced matching polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_matchingReducedPoly (m : ℕ) :
    HasNonnegCoeffs (matchingReducedPoly m) := fun k => by
  rw [coeff_matchingReducedPoly]
  split_ifs <;> positivity

/-- The constant coefficient of the reduced matching polynomial is `(2m)! / m!`. -/
theorem coeff_zero_matchingReducedPoly (m : ℕ) :
    (matchingReducedPoly m).coeff 0 = ((2 * m).factorial : ℝ) / m.factorial := by
  simp [coeff_matchingReducedPoly]

/-- The reduced matching polynomial splits, with negative zeros. -/
theorem splits_matchingReducedPoly (m : ℕ) : (matchingReducedPoly m).Splits := by
  have h := (IsPFPolynomial.matchingDerivativeMap one_pos zero_le_one
    (isPFPolynomial_X_pow (2 * m))).splits
  rw [← X_pow_mul_matchingReducedPoly] at h
  exact h.of_dvd (mul_ne_zero (pow_ne_zero _ X_ne_zero) (matchingReducedPoly_ne_zero m))
    (dvd_mul_left _ _)

/-- First coefficient ratio: `M_m'(0) = (m/2) M_m(0)`. -/
theorem coeff_one_matchingReducedPoly (m : ℕ) :
    (matchingReducedPoly m).coeff 1 = (matchingReducedPoly m).coeff 0 * (m / 2) := by
  rcases m with _ | j
  · simp [coeff_matchingReducedPoly]
  · simp only [coeff_matchingReducedPoly, show 1 ≤ j + 1 by lia, zero_le, ite_true,
      Nat.add_sub_cancel, Nat.sub_zero, mul_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      one_mul, Nat.factorial_succ (n := j), show (2 : ℕ) = 1 + 1 from rfl,
      Nat.factorial_succ (n := 1)]
    push_cast
    field_simp
    ring

/-- Second coefficient ratio: the `v²` coefficient is `m(m-1)/24` times the constant one. -/
theorem coeff_two_matchingReducedPoly (m : ℕ) :
    (matchingReducedPoly m).coeff 2 =
      (matchingReducedPoly m).coeff 0 * (m * (m - 1) / 24) := by
  rcases m with _ | _ | j
  · simp [coeff_matchingReducedPoly]
  · simp [coeff_matchingReducedPoly]
  · simp only [coeff_matchingReducedPoly, show 2 ≤ j + 1 + 1 by lia, zero_le, ite_true,
      Nat.sub_zero, show j + 1 + 1 - 2 = j by lia, Nat.factorial_succ (j + 1),
      Nat.factorial_succ j]
    norm_num [Nat.factorial]
    field_simp

/-- **Hermite root bound, reduced form.** For `m ≥ 1` the reduced matching polynomial has a
zero `v < 0` with `(2m+1)/6 ≤ -1/v`. Its two lowest coefficients give `∑ 1/|v| = m/2` and
`∑ 1/v² = m(2m+1)/12`; the largest `1/|v|` is at least the ratio of these sums. -/
theorem exists_mem_roots_matchingReducedPoly {m : ℕ} (hm : 0 < m) :
    ∃ v ∈ (matchingReducedPoly m).roots, v < 0 ∧ (2 * m + 1 : ℝ) / 6 ≤ -(1 / v) := by
  set p := matchingReducedPoly m with hp
  have hcard := (splits_matchingReducedPoly m).natDegree_eq_card_roots.symm
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (matchingReducedPoly_ne_zero m)
  have h0 : 0 < p.coeff 0 := by rw [hp, coeff_zero_matchingReducedPoly]; positivity
  have hneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (hasNonnegCoeffs_matchingReducedPoly m) h0.ne'
  have hnz : ∀ ξ ∈ p.roots, ξ ≠ 0 := fun ξ hξ => (hneg ξ hξ).ne
  have h1 := RootVieta.poly_sum p hcard hlc hnz
  have h2 := RootVieta.poly_sum_sq p hcard hlc hnz
  rw [hp, coeff_one_matchingReducedPoly, mul_div_cancel_left₀ _ h0.ne'] at h1
  rw [hp, coeff_two_matchingReducedPoly, mul_div_cancel_left₀ _ h0.ne', ← hp, ← h1] at h2
  by_contra hcon
  push Not at hcon
  have hne : p.roots ≠ 0 := by
    intro h
    rw [h, Multiset.map_zero, Multiset.sum_zero] at h1
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hlt : (p.roots.map fun ξ => (1 / ξ) ^ 2).sum <
      (p.roots.map fun ξ => (2 * m + 1 : ℝ) / 6 * -(1 / ξ)).sum := by
    refine Multiset.sum_lt_sum_of_nonempty hne fun ξ hξ => ?_
    have hpos : 0 < -(1 / ξ) := by rw [neg_pos, one_div_neg]; exact hneg ξ hξ
    have := hcon ξ hξ (hneg ξ hξ)
    nlinarith
  rw [Multiset.sum_map_mul_left, ← h1] at hlt
  nlinarith

/-- **Reduction to the reduced matching polynomial.** If `(a x - r)² = v b x` at a complex
point `x`, then `A_{a,b}((u - r)^{2m})(x) = (b x)^m M_m(v)`. -/
theorem eval_complexify_matchingDerivativeMap_X_sub_C_pow {a b r v : ℝ} (ha : a ≠ 0)
    (m : ℕ) {x : ℂ} (hx : ((a : ℂ) * x - r) ^ 2 = v * b * x) :
    (complexify (matchingDerivativeMap a b ((X - C r) ^ (2 * m)))).eval x =
      ((b : ℂ) * x) ^ m * (((matchingReducedPoly m).eval v : ℝ) : ℂ) := by
  rw [matchingDerivativeMap_eq_sum ha, (monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C,
    mul_one, show 2 * m / 2 = m by lia, matchingReducedPoly_eq_sum_reflect, complexify,
    eval_map, eval_finsetSum, eval₂_finsetSum, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [iterate_derivative_X_sub_pow, nsmul_eq_mul, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_X, eval₂_comp, eval₂_sub, eval₂_natCast, eval_mul, eval_C, eval_pow, eval_X,
    Complex.ofRealHom_eq_coe]
  rw [show 2 * m - 2 * k = 2 * (m - k) by lia, pow_mul, hx,
    show ((b : ℂ) * x) ^ m = ((b : ℂ) * x) ^ k * ((b : ℂ) * x) ^ (m - k) by
      rw [← pow_add, Nat.add_sub_cancel' hk]]
  push_cast
  ring

/-- **Exact obstruction at a reduced zero.** Let `a, b, r > 0` and let `v` be a zero of `M_m`
with `-4 a r < b v < 0`. Then `A_{a,b}((u - r)^{2m})` does not split: it vanishes at a
nonreal solution of `(a x - r)² = v b x`. -/
theorem not_splits_matchingDerivativeMap_of_mem_roots {a b r v : ℝ} (ha : 0 < a) (hb : 0 < b)
    {m : ℕ} (hv : v ∈ (matchingReducedPoly m).roots) (hv0 : v < 0)
    (hvr : -(4 * a * r) < b * v) :
    ¬ (matchingDerivativeMap a b ((X - C r) ^ (2 * m))).Splits := by
  intro hs
  set p := 2 * a * r + v * b
  have hD : v * b * (4 * a * r + v * b) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by linarith)
  set q := √(-(v * b * (4 * a * r + v * b)))
  have hq : q ^ 2 = -(v * b * (4 * a * r + v * b)) := Real.sq_sqrt (by linarith)
  have hd : discrim ((a : ℂ) ^ 2) (-p) (r ^ 2) = (q * Complex.I) * (q * Complex.I) := by
    have hq' : (q : ℂ) ^ 2 = -(v * b * (4 * a * r + v * b)) := by exact_mod_cast hq
    rw [discrim]
    push_cast [p]
    linear_combination hq' - (q : ℂ) ^ 2 * Complex.I_sq
  set x : ℂ := (-(-(p : ℂ)) + q * Complex.I) / (2 * (a : ℂ) ^ 2)
  have hquad := (quadratic_eq_zero_iff (pow_ne_zero 2 (by exact_mod_cast ha.ne')) hd x).mpr
    (Or.inl rfl)
  have hx : ((a : ℂ) * x - r) ^ 2 = v * b * x := by
    push_cast [p] at hquad
    linear_combination hquad
  have hroot : (complexify (matchingDerivativeMap a b ((X - C r) ^ (2 * m)))).IsRoot x := by
    rw [IsRoot.def, eval_complexify_matchingDerivativeMap_X_sub_C_pow ha.ne' m hx,
      (mem_roots (matchingReducedPoly_ne_zero m)).mp hv, Complex.ofReal_zero, mul_zero]
  obtain ⟨t, ht⟩ := hs.mem_range_of_isRoot
    (matchingDerivativeMap_ne_zero ha.ne' b (pow_ne_zero _ (X_sub_C_ne_zero r))) hroot
  rw [← ht, Complex.ofRealHom_eq_coe] at hx
  have hxt : (a * t - r) ^ 2 = v * b * t := by exact_mod_cast hx
  nlinarith [sq_nonneg (2 * a ^ 2 * t - p), sq_nonneg a, mul_pos ha ha]

/-- **Every positive source root fails in high even degree.** For `a, b > 0`, `m ≥ 1` and
`3 b < 2 a (2m+1) r` (which forces `r > 0`), the matching image of `(u - r)^{2m}` does not split. -/
theorem not_splits_matchingDerivativeMap_X_sub_C_pow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    {m : ℕ} (hm0 : 0 < m) (hm : 3 * b < 2 * a * (2 * m + 1) * r) :
    ¬ (matchingDerivativeMap a b ((X - C r) ^ (2 * m))).Splits := by
  obtain ⟨v, hv, hv0, hvb⟩ := exists_mem_roots_matchingReducedPoly hm0
  refine not_splits_matchingDerivativeMap_of_mem_roots ha hb hv hv0 ?_
  have hw : 0 < -v := neg_pos.mpr hv0
  have hinv : -(1 / v) * -v = 1 := by rw [neg_mul_neg, one_div, inv_mul_cancel₀ hv0.ne]
  have h6 : (2 * m + 1 : ℝ) * -v ≤ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right hvb hw.le]
  have hm1 : (0 : ℝ) < 2 * m + 1 := by positivity
  by_contra hcon
  nlinarith [mul_le_mul_of_nonneg_left h6 hb.le, mul_le_mul_of_nonneg_left
    (le_of_not_gt hcon) hm1.le]

/-- **Exact source set of the matching derivative map** (RealRooted #2360). For `a, b > 0`,
`A_{a,b}` sends every `J`-rooted polynomial to a split polynomial iff `J ⊆ (-∞, 0]`. -/
theorem forall_splits_matchingDerivativeMap_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (J : Set ℝ) :
    (∀ p, IsRealRootedIn J p → (matchingDerivativeMap a b p).Splits) ↔ J ⊆ Iic 0 := by
  refine ⟨fun h r hr => ?_, fun hJ p hp => (IsRealRootedIn.matchingDerivativeMap ha hb.le
    (hp.mono hJ)).splits⟩
  by_contra hpos
  have hr0 : 0 < r := lt_of_not_ge hpos
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * b / (4 * a * r))
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [Nat.cast_zero] at hm
      exact absurd hm (not_lt.mpr (by positivity))
    · exact h
  refine not_splits_matchingDerivativeMap_X_sub_C_pow ha hb hm0 ?_
    (h _ ⟨pow_ne_zero _ (X_sub_C_ne_zero r), (Splits.X_sub_C r).pow _, fun s hs => ?_⟩)
  · rw [div_lt_iff₀ (by positivity)] at hm
    nlinarith [mul_pos ha hr0]
  · rw [roots_pow, roots_X_sub_C, Multiset.mem_nsmul] at hs
    rw [Multiset.mem_singleton.mp hs.2]
    exact hr

end RealRooted
