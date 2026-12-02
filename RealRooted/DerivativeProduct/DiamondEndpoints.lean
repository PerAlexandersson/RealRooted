module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.DiamondInterlacing
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.WagnerRightSum
import RealRooted.WagnerX.AffineFactors
import RealRooted.WeightedSum
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.BigOperators.Group.Finset.Shift
import Mathlib.Tactic

/-!
# The diamond endpoint identity

Multiplication of both inputs by `X + 1`, followed by multiplication of the output by `X`,
agrees with multiplication of both inputs by `X`, followed by multiplication by `X + 1`.
The proof telescopes the derivative sum using the factorial coefficient recurrence.

Source: RealRooted issue #2368, Lemma 1.
-/

public section

open Polynomial Finset Set

namespace RealRooted

private theorem iterate_derivative_affine_mul (a : ℝ) (u : ℝ[X]) (k : ℕ) :
    (derivative^[k]) ((X + C a) * u) =
      (X + C a) * (derivative^[k]) u + (k : ℝ[X]) * (derivative^[k - 1]) u := by
  rw [add_mul, iterate_map_add, mul_comm X u, iterate_derivative_mul_X,
    iterate_derivative_C_mul, nsmul_eq_mul]
  ring

private theorem betaCoeff_one_succ_mul (j : ℕ) :
    betaCoeff 1 (j + 1) * ((j + 1 : ℕ) : ℝ) ^ 2 = betaCoeff 1 j := by
  have h := betaCoeff_recurrence (β := 1) one_pos j
  simp only [betaCoeff_one, inv_one, one_mul, mul_one] at h
  push_cast
  nlinarith [h]

private theorem diamond_endpoint_term (u v : ℝ[X]) (k : ℕ) :
    X * (C (betaCoeff 1 k) * (X * (X + 1)) ^ k *
        (derivative^[k]) ((X + 1) * u) * (derivative^[k]) ((X + 1) * v)) -
      (X + 1) * (C (betaCoeff 1 k) * (X * (X + 1)) ^ k *
        (derivative^[k]) (X * u) * (derivative^[k]) (X * v)) =
      X * (X + 1) * (C (betaCoeff 1 k) * (X * (X + 1)) ^ k *
        (derivative^[k]) u * (derivative^[k]) v) -
      C (betaCoeff 1 k * (k : ℝ) ^ 2) * (X * (X + 1)) ^ k *
        (derivative^[k - 1]) u * (derivative^[k - 1]) v := by
  have hp1 (p : ℝ[X]) : (derivative^[k]) ((X + 1) * p) =
      (X + 1) * (derivative^[k]) p + (k : ℝ[X]) * (derivative^[k - 1]) p := by
    simpa only [C_1] using iterate_derivative_affine_mul 1 p k
  have hp0 (p : ℝ[X]) : (derivative^[k]) (X * p) =
      X * (derivative^[k]) p + (k : ℝ[X]) * (derivative^[k - 1]) p := by
    simpa only [C_0, add_zero] using iterate_derivative_affine_mul 0 p k
  rw [hp1 u, hp1 v, hp0 u, hp0 v, map_mul, map_pow, map_natCast]
  ring

/-- The diamond endpoint identity, valid for arbitrary polynomials (issue #2368, Lemma 1). -/
theorem X_mul_betaProduct_one_X_add_one_mul (u v : ℝ[X]) :
    X * betaProduct 1 ((X + 1) * u) ((X + 1) * v) =
      (X + 1) * betaProduct 1 (X * u) (X * v) := by
  let M := u.natDegree + 1
  have huM : u.natDegree < M := Nat.lt_succ_self _
  have hplus : ((X + 1) * u).natDegree < M + 1 := by
    have := natDegree_mul_le (p := (X + 1 : ℝ[X])) (q := u)
    have hx : (X + 1 : ℝ[X]).natDegree = 1 := by simp
    rw [hx] at this
    dsimp [M]
    lia
  have hzero : (X * u).natDegree < M + 1 := by
    have := natDegree_mul_le (p := (X : ℝ[X])) (q := u)
    rw [natDegree_X] at this
    dsimp [M]
    lia
  have hshift :
      (∑ k ∈ range (M + 1),
        C (betaCoeff 1 k * (k : ℝ) ^ 2) * (X * (X + 1)) ^ k *
          (derivative^[k - 1]) u * (derivative^[k - 1]) v) =
      ∑ k ∈ range (M + 1),
        X * (X + 1) * (C (betaCoeff 1 k) * (X * (X + 1)) ^ k *
          (derivative^[k]) u * (derivative^[k]) v) := by
    refine Finset.sum_range_shift M (by simp) ?_ fun j => ?_
    · rw [iterate_derivative_eq_zero huM, mul_zero, zero_mul, mul_zero]
    · rw [betaCoeff_one_succ_mul, Nat.add_sub_cancel]
      ring
  apply sub_eq_zero.mp
  rw [betaProduct, betaProduct, derivProduct_eq_sum_range hplus,
    derivProduct_eq_sum_range hzero, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [diamond_endpoint_term]
  rw [Finset.sum_sub_distrib, hshift, sub_self]

/-- Positive leading coefficients are preserved by diamond multiplication. -/
theorem HasPosLeadingCoeff.betaProduct_one {u v : ℝ[X]}
    (hu : HasPosLeadingCoeff u) (hv : HasPosLeadingCoeff v) :
    HasPosLeadingCoeff (betaProduct 1 u v) :=
  leadingCoeff_derivProduct_pos natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hu.ne_zero hv.ne_zero hu hv

private theorem betaProduct_one_affine_corners (u v : ℝ[X]) (a b : ℝ) :
    betaProduct 1 ((X + C a) * u) ((X + C b) * v) =
      weightedSum [((1 - a) * (1 - b), betaProduct 1 (X * u) (X * v)),
        (a * (1 - b), betaProduct 1 ((X + 1) * u) (X * v)),
        ((1 - a) * b, betaProduct 1 (X * u) ((X + 1) * v)),
        (a * b, betaProduct 1 ((X + 1) * u) ((X + 1) * v))] := by
  have h (p : ℝ[X]) (c : ℝ) :
      (X + C c) * p = C (1 - c) * (X * p) + C c * ((X + 1) * p) := by
    simp only [map_sub, map_one]
    ring
  calc
    _ = betaProduct 1
        (C (1 - a) * (X * u) + C a * ((X + 1) * u))
        (C (1 - b) * (X * v) + C b * ((X + 1) * v)) := congrArg₂ _ (h u a) (h v b)
    _ = _ := by
      simp only [betaProduct_add_left, betaProduct_add_right, betaProduct_C_mul_left,
        betaProduct_C_mul_right, weightedSum_cons, weightedSum_nil, map_mul]
      ring

/-- Moving one root in each input to zero gives a common upper interlacer for all four
corners and their convex combinations (issue #2368, Lemma 2). -/
theorem strictInterl_betaProduct_one_affine_mul_X_mul {u v : ℝ[X]} {a b : ℝ}
    (hu : IsRealRootedIn (Icc (-1) 0) u) (hv : IsRealRootedIn (Icc (-1) 0) v)
    (hupos : HasPosLeadingCoeff u) (hvpos : HasPosLeadingCoeff v)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictInterl (betaProduct 1 ((X + C a) * u) ((X + C b) * v))
      (betaProduct 1 (X * u) (X * v)) := by
  have hX : IsRealRootedIn (Icc (-1 : ℝ) 0) (X : ℝ[X]) :=
    IsRealRootedIn.X (by norm_num)
  have h1 : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + 1 : ℝ[X]) := by
    simpa using IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
  have hXu := hX.mul hu
  have hXv := hX.mul hv
  have h1u := h1.mul hu
  have h1v := h1.mul hv
  have h00 := betaProduct_isRealRootedIn_Icc one_pos hXu hXv
  have hroot : (betaProduct 1 (X * u) (X * v)).IsRoot 0 := by
    rw [IsRoot.def, betaProduct, eval_derivProduct_of_eval_eq_zero (by simp), betaCoeff_zero]
    simp
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hroot
  simp only [C_0, sub_zero] at hR
  have hRroot : IsRealRootedIn (Icc (-1 : ℝ) 0) R :=
    (IsRealRootedIn.mul_iff.mp (hR ▸ h00)).2
  have h11eq : betaProduct 1 ((X + 1) * u) ((X + 1) * v) = (X + 1) * R := by
    apply mul_left_cancel₀ (X_ne_zero : (X : ℝ[X]) ≠ 0)
    rw [X_mul_betaProduct_one_X_add_one_mul, hR]
    ring
  have hlinear : StrictInterl (X + 1 : ℝ[X]) X := by
    simpa using (StrictInterl.X_add_C_iff (a := 0) (b := 1)).mpr zero_le_one
  have h11 : StrictInterl (betaProduct 1 ((X + 1) * u) ((X + 1) * v))
      (betaProduct 1 (X * u) (X * v)) := by
    rw [h11eq, hR]
    simpa only [mul_comm R] using hlinear.mul_common_factor hRroot.ne_zero hRroot.splits
  have h10 : StrictInterl (betaProduct 1 ((X + 1) * u) (X * v))
      (betaProduct 1 (X * u) (X * v)) := by
    simpa only [betaProduct_comm, mul_comm u] using
      (hlinear.mul_common_factor hu.ne_zero hu.splits).betaProduct_one hXv
  have h01 : StrictInterl (betaProduct 1 (X * u) ((X + 1) * v))
      (betaProduct 1 (X * u) (X * v)) := by
    simpa only [mul_comm v] using
      (hlinear.mul_common_factor hv.ne_zero hv.splits).betaProduct_one hXu
  have hpos (c : ℝ) (p : ℝ[X]) (hp : HasPosLeadingCoeff p) :
      HasPosLeadingCoeff ((X + C c) * p) := by
    change 0 < ((X + C c) * p).leadingCoeff
    simpa only [leadingCoeff_mul, leadingCoeff_X_add_C, one_mul] using
      (show 0 < p.leadingCoeff from hp)
  have hXupos : HasPosLeadingCoeff (X * u) := by simpa using hpos 0 u hupos
  have hXvpos : HasPosLeadingCoeff (X * v) := by simpa using hpos 0 v hvpos
  have h1upos : HasPosLeadingCoeff ((X + 1) * u) := by simpa using hpos 1 u hupos
  have h1vpos : HasPosLeadingCoeff ((X + 1) * v) := by simpa using hpos 1 v hvpos
  rw [betaProduct_one_affine_corners]
  apply StrictInterl.weightedSum_right_of_nonneg
  · intro ap hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl | rfl | rfl
    · exact mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    · exact mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
    · exact mul_nonneg (sub_nonneg.mpr ha.2) hb.1
    · exact mul_nonneg ha.1 hb.1
  · intro ap hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl | rfl | rfl
    · exact StrictInterl.refl h00.ne_zero h00.splits
    · exact h10
    · exact h01
    · exact h11
  · intro ap hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl | rfl | rfl
    · exact HasPosLeadingCoeff.betaProduct_one hXupos hXvpos
    · exact HasPosLeadingCoeff.betaProduct_one h1upos hXvpos
    · exact HasPosLeadingCoeff.betaProduct_one hXupos h1vpos
    · exact HasPosLeadingCoeff.betaProduct_one h1upos h1vpos
  · by_cases ha1 : a = 1
    · by_cases hb1 : b = 1
      · exact ⟨(a * b, betaProduct 1 ((X + 1) * u) ((X + 1) * v)), by simp,
          by simp [ha1, hb1]⟩
      · exact ⟨(a * (1 - b), betaProduct 1 ((X + 1) * u) (X * v)), by simp,
          mul_pos (by rw [ha1]; exact one_pos)
            (sub_pos.mpr (lt_of_le_of_ne hb.2 hb1))⟩
    · by_cases hb1 : b = 1
      · exact ⟨((1 - a) * b, betaProduct 1 (X * u) ((X + 1) * v)), by simp,
          mul_pos (sub_pos.mpr (lt_of_le_of_ne ha.2 ha1))
            (by rw [hb1]; exact one_pos)⟩
      · exact ⟨((1 - a) * (1 - b), betaProduct 1 (X * u) (X * v)), by simp,
          mul_pos (sub_pos.mpr (lt_of_le_of_ne ha.2 ha1))
            (sub_pos.mpr (lt_of_le_of_ne hb.2 hb1))⟩

end RealRooted
