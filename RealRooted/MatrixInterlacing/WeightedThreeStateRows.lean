module

public import RealRooted.MatrixInterlacing.WeightedThreeState
import RealRooted.PFPolynomial
import RealRooted.QuadraticInterlacingClosure
import RealRooted.Wronskian.WeakForward
import RealRooted.AffineFamily

/-!
# Rows of the weighted three-state recurrence

This module completes the row consequences of the three-state construction from
issue #2088.  First, the middle coordinates of consecutive normalized states
interlace by Wagner's common-left cone.  We then rescale the parameters to give
the family with arbitrary positive geometric parameter `c`.

The matrix input is based on Brändén, *Unimodality, log-concavity,
real-rootedness and beyond*, Section 8, Theorem 8.5.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Consecutive middle coordinates of the normalized three-state recurrence
weakly interlace. -/
theorem weightedThreeState_P_interl_succ
    {b alpha d eta : ℝ} (hb : 0 ≤ b) (halpha : 0 ≤ alpha) (hd : 0 ≤ d)
    (heta : eta ≤ d) (hdb : d ≤ b) (halpha_b : alpha ≤ b) (n : ℕ) :
    Interl (weightedThreeState b alpha d eta n).P
      (weightedThreeState b alpha d eta (n + 1)).P := by
  have hstate := weightedThreeState_interlacing hb halpha hd heta hdb halpha_b n
  have hPD : Interl (weightedThreeState b alpha d eta n).P
      (weightedThreeState b alpha d eta n).D :=
    hstate.interl_of_le (i := ⟨1, by simp [WeightedThreeState.toList]⟩)
      (j := ⟨2, by simp [WeightedThreeState.toList]⟩) (by change (1 : ℕ) ≤ 2; norm_num)
  have hPP : Interl (weightedThreeState b alpha d eta n).P
      (weightedThreeState b alpha d eta n).P :=
    hstate.interl_of_le (i := ⟨1, by simp [WeightedThreeState.toList]⟩) le_rfl
  exact interl_add_right_of_common_left_of_nonneg hPP hPD
    (hstate.nonnegCoeffs _ (by simp [WeightedThreeState.toList]))
    (hstate.nonnegCoeffs _ (by simp [WeightedThreeState.toList]))

/-- The normalized middle coordinate has constant coefficient one. -/
theorem weightedThreeState_P_coeff_zero (b alpha d eta : ℝ) (n : ℕ) :
    (weightedThreeState b alpha d eta n).P.coeff 0 = 1 := by
  have hPD : (weightedThreeState b alpha d eta n).P.coeff 0 = 1 ∧
      (weightedThreeState b alpha d eta n).D.coeff 0 = 0 := by
    induction n with
    | zero => simp [weightedThreeState]
    | succ n ih =>
        simp only [weightedThreeState, weightedThreeStateStep]
        simp [ih.1, ih.2]
  exact hPD.1

/-- The constant Wronskian of an affine nonnegative pair is its coefficient cross product. -/
private lemma affine_cross_nonneg_of_interl {u v U V : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : Interl (C u * X + C v) (C U * X + C V)) : u * V ≤ U * v := by
  rcases h with h | h | h
  · have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one,
      add_zero, coeff_zero] at hcoeff
    simp [hcoeff, mul_nonneg hU hv]
  · have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero,
      zero_add, coeff_zero] at hcoeff
    simp [hcoeff, mul_nonneg hU hv]
  · have hW := wronskian_eval_nonneg_of_strictInterl
      ((hasNonnegCoeffs_affine_linear hU hV).pos_leadingCoeff h.2.1.1)
      ((hasNonnegCoeffs_affine_linear hu hv).pos_leadingCoeff h.1.1) h 0
    norm_num [Polynomial.wronskian] at hW
    linarith

/-- The weighted three-state matrix preserves all zero-aware nonnegative
interlacing triples exactly in the parameter region stated in issue #2088.
The criterion is Brändén's Theorem 8.5. -/
theorem PreservesInterlacingSeq0.weightedThreeStateMatrix_iff (b alpha d : ℝ) :
    PreservesInterlacingSeq0 3 (weightedThreeStateMatrix b alpha d) ↔
      0 ≤ b ∧ 0 ≤ alpha ∧ 0 ≤ d ∧ d ≤ b ∧ alpha ≤ b := by
  constructor
  · intro hpreserves
    have hnn := hpreserves.hasNonnegCoeffs
      (weightedThreeStateMatrix_rect b alpha d)
    have hb : 0 ≤ b := by
      have hCb : HasNonnegCoeffs (C b) := hnn [1, C b, C d]
        (by simp [weightedThreeStateMatrix]) (C b) (by simp)
      simpa using hCb 0
    have halpha : 0 ≤ alpha := by
      have hCalphaX : HasNonnegCoeffs (C alpha * X) := hnn [X, C alpha * X, 1]
        (by simp [weightedThreeStateMatrix]) (C alpha * X) (by simp)
      simpa using hCalphaX 1
    have hd : 0 ≤ d := by
      have hCd : HasNonnegCoeffs (C d) := hnn [1, C b, C d]
        (by simp [weightedThreeStateMatrix]) (C d) (by simp)
      simpa using hCd 0
    have hdb : d ≤ b := by
      have hcriterion := hpreserves.has2x2InterlacingProperty0
        (weightedThreeStateMatrix_rect b alpha d)
        (i₁ := ⟨0, by simp [weightedThreeStateMatrix]⟩)
        (i₂ := ⟨1, by simp [weightedThreeStateMatrix]⟩)
        (j₁ := ⟨1, by norm_num⟩) (j₂ := ⟨2, by norm_num⟩)
        (by norm_num) (by norm_num)
      have hinterl := hcriterion 1 1 (by norm_num) (by norm_num)
      simp only [weightedThreeStateMatrix, List.get_eq_getElem,
        List.getElem_cons_zero, List.getElem_cons_succ] at hinterl
      have hinterl' : Interl (C d * X + C (d + 1))
          (C b * X + C (b + 1)) := by
        convert hinterl using 1 <;> norm_num <;> ring
      have hcross := affine_cross_nonneg_of_interl hd (by positivity) hb
        (by positivity) hinterl'
      nlinarith
    have halpha_b : alpha ≤ b := by
      have hcriterion := hpreserves.has2x2InterlacingProperty0
        (weightedThreeStateMatrix_rect b alpha d)
        (i₁ := ⟨0, by simp [weightedThreeStateMatrix]⟩)
        (i₂ := ⟨2, by simp [weightedThreeStateMatrix]⟩)
        (j₁ := ⟨0, by norm_num⟩) (j₂ := ⟨1, by norm_num⟩)
        (by norm_num) (by norm_num)
      have hinterl := hcriterion 1 1 (by norm_num) (by norm_num)
      simp only [weightedThreeStateMatrix, List.get_eq_getElem,
        List.getElem_cons_zero, List.getElem_cons_succ] at hinterl
      have hinterl' : Interl (C (b + alpha) * X + C b)
          (C 2 * X + C 1) := by
        convert hinterl using 1
        · norm_num
          ring
        · rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, C_1]
          ring
      have hcross := affine_cross_nonneg_of_interl (add_nonneg hb halpha) hb
        (by norm_num) (by norm_num) hinterl'
      linarith
    exact ⟨hb, halpha, hd, hdb, halpha_b⟩
  · rintro ⟨hb, halpha, hd, hdb, halpha_b⟩
    exact weightedThreeStateMatrix_preserves hb halpha hd hdb halpha_b

private lemma scaled_parameters_admissible
    {a b c eta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hbac : a * c / 2 ≤ b) (heta : eta ≤ min a (b / c)) :
    let A := a / c ^ 2
    let B := b / c ^ 3
    let E := eta / c ^ 2
    let d := min A B
    let alpha := A - d
    0 ≤ B ∧ 0 ≤ alpha ∧ 0 ≤ d ∧ E ≤ d ∧ d ≤ B ∧ alpha ≤ B := by
  dsimp only
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  have hA : 0 ≤ a / c ^ 2 := div_nonneg ha hc2.le
  have hB : 0 ≤ b / c ^ 3 := div_nonneg hb hc3.le
  have hac : a * c ≤ 2 * b := by nlinarith [hbac]
  have hA_twoB : a / c ^ 2 ≤ 2 * (b / c ^ 3) := by
    calc
      a / c ^ 2 = (a * c) / c ^ 3 := by field_simp [hc.ne']
      _ ≤ (2 * b) / c ^ 3 := (div_le_div_iff_of_pos_right hc3).2 hac
      _ = 2 * (b / c ^ 3) := by ring
  have hE_A : eta / c ^ 2 ≤ a / c ^ 2 :=
    (div_le_div_iff_of_pos_right hc2).2 (heta.trans (min_le_left _ _))
  have hetaB : eta ≤ b / c := heta.trans (min_le_right _ _)
  have heta_mul : eta * c ≤ b := (le_div_iff₀ hc).mp hetaB
  have hE_B : eta / c ^ 2 ≤ b / c ^ 3 := by
    calc
      eta / c ^ 2 = (eta * c) / c ^ 3 := by field_simp [hc.ne']
      _ ≤ b / c ^ 3 := (div_le_div_iff_of_pos_right hc3).2 heta_mul
  refine ⟨hB, sub_nonneg.mpr (min_le_left _ _), le_min hA hB,
    le_min hE_A hE_B, min_le_right _ _, ?_⟩
  rcases le_total (a / c ^ 2) (b / c ^ 3) with hAB | hBA
  · simp [min_eq_left hAB, hB]
  · rw [min_eq_right hBA]
    linarith

/-- The row polynomial with geometric parameter `c`, obtained from the
normalized three-state recurrence by the substitution `w = c z`. -/
def weightedThreeStateRow (a b c eta : ℝ) (n : ℕ) : ℝ[X] :=
  let A := a / c ^ 2
  let B := b / c ^ 3
  let E := eta / c ^ 2
  let d := min A B
  C (c ^ n) * (weightedThreeState B (A - d) d E n).P

/-- Under the parameter inequalities from issue #2088, adjacent scaled rows
weakly interlace. -/
theorem weightedThreeStateRow_interl_succ
    {a b c eta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hbac : a * c / 2 ≤ b) (heta : eta ≤ min a (b / c)) (n : ℕ) :
    Interl (weightedThreeStateRow a b c eta n)
      (weightedThreeStateRow a b c eta (n + 1)) := by
  obtain ⟨hB, halpha, hd, hE, hdb, halpha_b⟩ :=
    scaled_parameters_admissible ha hb hc hbac heta
  have h := weightedThreeState_P_interl_succ hB halpha hd hE hdb halpha_b n
  exact (h.C_mul_left_of_nonneg (pow_nonneg hc.le n)).C_mul_right_of_nonneg
    (pow_nonneg hc.le (n + 1))

/-- Every scaled row has nonnegative coefficients in the parameter region of
issue #2088. -/
theorem weightedThreeStateRow_hasNonnegCoeffs
    {a b c eta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hbac : a * c / 2 ≤ b) (heta : eta ≤ min a (b / c)) (n : ℕ) :
    HasNonnegCoeffs (weightedThreeStateRow a b c eta n) := by
  obtain ⟨hB, halpha, hd, hE, hdb, halpha_b⟩ :=
    scaled_parameters_admissible ha hb hc hbac heta
  exact hasNonnegCoeffs_C_mul (pow_nonneg hc.le n)
    ((weightedThreeState_interlacing hB halpha hd hE hdb halpha_b n).nonnegCoeffs _
      (by simp [WeightedThreeState.toList]))

/-- The constant coefficient of the scaled row is `c ^ n`. -/
theorem weightedThreeStateRow_coeff_zero (a b c eta : ℝ) (n : ℕ) :
    (weightedThreeStateRow a b c eta n).coeff 0 = c ^ n := by
  rw [weightedThreeStateRow, coeff_C_mul, weightedThreeState_P_coeff_zero]
  ring

/-- Every scaled row is nonzero and real-rooted in the parameter region of
issue #2088. -/
theorem weightedThreeStateRow_isRealRooted
    {a b c eta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hbac : a * c / 2 ≤ b) (heta : eta ≤ min a (b / c)) (n : ℕ) :
    weightedThreeStateRow a b c eta n ≠ 0 ∧
      (weightedThreeStateRow a b c eta n).Splits := by
  have hne (k : ℕ) : weightedThreeStateRow a b c eta k ≠ 0 := by
    intro hzero
    have hcoeff := weightedThreeStateRow_coeff_zero a b c eta k
    rw [hzero, coeff_zero] at hcoeff
    exact (pow_ne_zero k hc.ne') hcoeff.symm
  exact ((weightedThreeStateRow_interl_succ ha hb hc hbac heta n).toStrictInterl_of_ne
    (hne n) (hne (n + 1))).1

/-- All roots of every scaled row are strictly negative in the parameter
region of issue #2088. -/
theorem weightedThreeStateRow_roots_neg
    {a b c eta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hbac : a * c / 2 ≤ b) (heta : eta ≤ min a (b / c)) (n : ℕ) :
    ∀ r ∈ (weightedThreeStateRow a b c eta n).roots, r < 0 := by
  apply roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
  · exact weightedThreeStateRow_hasNonnegCoeffs ha hb hc hbac heta n
  · rw [weightedThreeStateRow_coeff_zero]
    exact pow_ne_zero n hc.ne'

/-- The first three scaled rows are `1`, `c`, and
`c ^ 2 + (a - eta) X`. -/
theorem weightedThreeStateRow_initial
    (a b c eta : ℝ) (hc : c ≠ 0) :
    weightedThreeStateRow a b c eta 0 = 1 ∧
      weightedThreeStateRow a b c eta 1 = C c ∧
      weightedThreeStateRow a b c eta 2 =
        C (c ^ 2) + C (a - eta) * X := by
  simp only [weightedThreeStateRow]
  rw [(weightedThreeState_P_initial _ _ _ _).1,
    (weightedThreeState_P_initial _ _ _ _).2.1,
    (weightedThreeState_P_initial _ _ _ _).2.2]
  simp only [pow_zero, pow_one, C_1, mul_one, sub_add_cancel]
  refine ⟨trivial, trivial, ?_⟩
  rw [mul_add, mul_one, ← mul_assoc, ← C_mul]
  congr 2
  field_simp [hc]

end RealRooted
