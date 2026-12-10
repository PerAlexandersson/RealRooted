module

public import RealRooted.MultivariateStability.BinaryLorentzian.Basic

import RealRooted.MultivariateStability.BinaryLorentzian.HodgeRiemann
import RealRooted.MultivariateStability.BinaryLorentzian.AlphaExpansion
import RealRooted.MultivariateStability.BinaryLorentzian.ToeplitzFundamentals
import RealRooted.MultivariateStability.BinaryLorentzian.Perturbations
import RealRooted.MultivariateStability.BinaryLorentzian.MixedHessians
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Higher Lorentzian binary forms: MainTheorems

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/MainTheorems.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

/-!
For a homogeneous binary `d`-form and `i ≤ d / 2`, higher Lorentzianity is
equivalent to strong total nonnegativity and to mixed Hodge–Riemann relations
on the positive open cone. The second theorem proves that ordinary total
nonnegativity suffices. We use the corrected positive cone and the corrected
lower-left perturbation entry throughout the proof.
-/

public section

namespace RealRooted.BinaryLorentzian

open MvPolynomial Finset Matrix

theorem isStronglyTotallyNonneg_of_isHigherLorentzian {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hi : i ≤ d / 2) (hLor : IsHigherLorentzian d i F) : IsStronglyTotallyNonneg d i F := by
  obtain ⟨hF, Fn, hFn_strict, hlim⟩ := (isHigherLorentzian_def d i F).mp hLor
  have hFn_hom : ∀ n, (Fn n).IsHomogeneous d :=
    fun n ↦ ((isStrictlyHigherLorentzian_def d i (Fn n)).mp (hFn_strict n)).1
  refine isStronglyTotallyNonneg_of_tendsto hFn_hom hF hlim fun n ↦ ?_
  have hTP := (isStrictlyHigherLorentzian_iff_isTotallyPositive_toeplitzMatrix
    (hFn_hom n) hi).mp (hFn_strict n)
  exact ((isTotallyPositive_toeplitzMatrix_iff_isStronglyTotallyPositive
    (Fn n) hi).mp hTP).isStronglyTotallyNonneg

theorem satisfiesMixedHRR_stdOpenCone_of_isStronglyTotallyNonneg {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hSTN : IsStronglyTotallyNonneg d i F) :
    SatisfiesMixedHRR d i F stdOpenCone := by
  rw [satisfiesMixedHRR_stdOpenCone_iff hF hi]
  intro j hj hjs x y hxy
  have hTN_j := (isStronglyTotallyNonneg_def d i F).mp hSTN j hj
  have hrank : (toeplitzMatrix d j F).rank = j + 1 := by
    rw [rank_toeplitzMatrix_eq_min_spernerNumber hF (hj.trans hi)]
    lia
  exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_rank_eq
    (by lia) hTN_j hrank hxy

private lemma isHigherLorentzian_of_satisfiesMixedHRR_aux (d i k : ℕ) (hi : i ≤ d / 2) :
    ∀ F : MvPolynomial (Fin 2) ℝ,
      F.IsHomogeneous d → SatisfiesMixedHRR d i F stdOpenCone →
      d / 2 + 1 - spernerNumber d F ≤ k → IsHigherLorentzian d i F := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F hF hHR hk
    by_cases hbase : i + 1 ≤ spernerNumber d F
    · let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
      have ht_lt : ∀ n, t n < 1 := fun n ↦ by
        dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have ht_sq_ne : ∀ n, (t n) ^ 2 ≠ 1 := fun n ↦ by
        have h0 := ht_pos n; have h1 := ht_lt n; nlinarith
      have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)).comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [t]; push_cast; ring
      refine (isHigherLorentzian_def d i F).mpr ⟨hF, fun n ↦ coneContract (t n) F, fun n ↦ ?_,
        fun m ↦ tendsto_coeff_coneContract ht_lim F m⟩
      rw [isStrictlyHigherLorentzian_iff_satisfiesMixedHRR_stdClosedCone
        (isHomogeneous_coneContract (t n) hF) hi]
      refine ⟨satisfiesMixedHRR_stdClosedCone_coneContract (ht_pos n) (ht_lt n) hHR, ?_⟩
      rw [spernerNumber_coneContract (ht_sq_ne n) F]
      lia
    · have hs_le : spernerNumber d F ≤ i := by lia
      by_cases hs0 : spernerNumber d F = 0
      · obtain rfl : F = 0 := spernerNumber_eq_zero_iff.mp hs0
        let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
        have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp [u]; positivity
        have hHn_lor : ∀ n, IsHigherLorentzian d i (spernerPerturb d 0 (u n) 0) := fun n ↦ by
          obtain ⟨hH_hom, hH_sp, _, _, hH_det⟩ := spernerPerturb_zero_sperner d (hu_pos n)
          have hH_HR : SatisfiesMixedHRR d i (spernerPerturb d 0 (u n) 0) stdOpenCone := by
            rw [satisfiesMixedHRR_stdOpenCone_iff hH_hom hi]
            intro j _ hj_sp x y hxy
            obtain rfl : j = 0 := by lia
            exact hH_det x y hxy
          have hgap : d / 2 + 1 - spernerNumber d (spernerPerturb d 0 (u n) 0) < k := by
            rw [hH_sp]
            rw [spernerNumber_eq_zero_iff.mpr rfl] at hk
            lia
          exact ih _ hgap _ hH_hom hH_HR le_rfl
        exact isHigherLorentzian_of_tendsto (isHomogeneous_zero _ _ _) hHn_lor fun m ↦
          tendsto_coeff_spernerPerturb d 0 tendsto_one_div_add_atTop_nhds_zero_nat
            (fun _ ↦ tendsto_const_nhds) m
      · have hs1 : 1 ≤ spernerNumber d F := Nat.pos_of_ne_zero hs0
        set s : ℕ := spernerNumber d F
        let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
        have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
        have ht_lt : ∀ n, t n < 1 := fun n ↦ by
          dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have ht_sq_ne : ∀ n, (t n) ^ 2 ≠ 1 := fun n ↦ by
          have h0 := ht_pos n; have h1 := ht_lt n; nlinarith
        have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)).comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [t]; push_cast; ring
        let G : ℕ → MvPolynomial (Fin 2) ℝ := fun n ↦ coneContract (t n) F
        have hG_hom : ∀ n, (G n).IsHomogeneous d :=
          fun n ↦ isHomogeneous_coneContract (t n) hF
        have hG_sp : ∀ n, spernerNumber d (G n) = s :=
          fun n ↦ spernerNumber_coneContract (ht_sq_ne n) F
        have hG_TP : ∀ n, (toeplitzMatrix d (s - 1) (G n)).IsTotallyPositive := fun n ↦ by
          rw [← isStrictlyHigherLorentzian_iff_isTotallyPositive_toeplitzMatrix (hG_hom n) (by lia),
            isStrictlyHigherLorentzian_iff_satisfiesMixedHRR_stdClosedCone (hG_hom n) (by lia)]
          refine ⟨(satisfiesMixedHRR_stdClosedCone_coneContract (ht_pos n) (ht_lt n) hHR).mono_deg
            (by lia), ?_⟩
          rw [hG_sp n]; lia
        have hδ : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ →
            (spernerPerturb d s u (G n)).IsHomogeneous d ∧
            spernerNumber d (spernerPerturb d s u (G n)) = s + 1 ∧
            ∀ j ≤ s, ∀ x y : Fin (d - 2 * j) → ℝ, (∀ r, 0 < x r ∧ 0 < y r) →
              0 < (permutedMixedHessian d j (spernerPerturb d s u (G n)) x y).det :=
          fun n ↦ exists_spernerPerturb_pos (hG_hom n) hs1 (hs_le.trans hi) (hG_sp n) (hG_TP n)
        choose δ hδ_pos hδ_prop using hδ
        let u : ℕ → ℝ := fun n ↦ min (δ n / 2) (1 / ((n : ℝ) + 1))
        have hu_pos : ∀ n, 0 < u n := fun n ↦ lt_min (half_pos (hδ_pos n)) (by positivity)
        have hu_lt : ∀ n, u n < δ n :=
          fun n ↦ (min_le_left _ _).trans_lt (half_lt_self (hδ_pos n))
        have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
          squeeze_zero (fun n ↦ (hu_pos n).le) (fun n ↦ min_le_right _ _)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hHn_lor : ∀ n, IsHigherLorentzian d i (spernerPerturb d s (u n) (G n)) := fun n ↦ by
          obtain ⟨hH_hom, hH_sp, hH_det⟩ := hδ_prop n (u n) (hu_pos n) (hu_lt n)
          have hH_HR : SatisfiesMixedHRR d i (spernerPerturb d s (u n) (G n)) stdOpenCone := by
            rw [satisfiesMixedHRR_stdOpenCone_iff hH_hom hi]
            intro j _ hj_sp x y hxy
            exact hH_det j (by lia) x y hxy
          have hgap : d / 2 + 1 - spernerNumber d (spernerPerturb d s (u n) (G n)) < k := by
            rw [hH_sp]; have := spernerNumber_le_half_add_one hF; lia
          exact ih _ hgap _ hH_hom hH_HR le_rfl
        exact isHigherLorentzian_of_tendsto hF hHn_lor
          (tendsto_coeff_spernerPerturb d s hu_lim (tendsto_coeff_coneContract ht_lim F))

theorem isHigherLorentzian_of_satisfiesMixedHRR_stdOpenCone {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hHR : SatisfiesMixedHRR d i F stdOpenCone) :
    IsHigherLorentzian d i F :=
  isHigherLorentzian_of_satisfiesMixedHRR_aux d i (d / 2 + 1 - spernerNumber d F) hi F hF hHR le_rfl

/-- The corrected Theorem 1.1: higher Lorentzianity, strong total nonnegativity, and
mixed Hodge–Riemann relations on the positive open cone are equivalent. -/
theorem higherLorentzian_iff_stronglyTotallyNonneg_and_mixedHRR
    {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hi : i ≤ d / 2) :
    (IsHigherLorentzian d i F ↔ IsStronglyTotallyNonneg d i F) ∧
    (IsStronglyTotallyNonneg d i F ↔ SatisfiesMixedHRR d i F stdOpenCone) ∧
    (IsHigherLorentzian d i F ↔ SatisfiesMixedHRR d i F stdOpenCone) := by
  have h12 : IsHigherLorentzian d i F → IsStronglyTotallyNonneg d i F :=
    isStronglyTotallyNonneg_of_isHigherLorentzian hi
  have h23 : IsStronglyTotallyNonneg d i F → SatisfiesMixedHRR d i F stdOpenCone :=
    satisfiesMixedHRR_stdOpenCone_of_isStronglyTotallyNonneg hF hi
  have h31 : SatisfiesMixedHRR d i F stdOpenCone → IsHigherLorentzian d i F :=
    isHigherLorentzian_of_satisfiesMixedHRR_stdOpenCone hF hi
  exact ⟨⟨h12, fun h ↦ h31 (h23 h)⟩, ⟨h23, fun h ↦ h12 (h31 h)⟩, ⟨fun h ↦ h23 (h12 h), h31⟩⟩

theorem isHigherLorentzian_iff_isStronglyTotallyNonneg {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsHigherLorentzian d i F ↔ IsStronglyTotallyNonneg d i F :=
  (higherLorentzian_iff_stronglyTotallyNonneg_and_mixedHRR hF hi).1

theorem isStronglyTotallyNonneg_iff_satisfiesMixedHRR_stdOpenCone {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsStronglyTotallyNonneg d i F ↔ SatisfiesMixedHRR d i F stdOpenCone :=
  (higherLorentzian_iff_stronglyTotallyNonneg_and_mixedHRR hF hi).2.1

theorem isHigherLorentzian_iff_satisfiesMixedHRR_stdOpenCone {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsHigherLorentzian d i F ↔ SatisfiesMixedHRR d i F stdOpenCone :=
  (higherLorentzian_iff_stronglyTotallyNonneg_and_mixedHRR hF hi).2.2

private lemma satisfiesMixedSL_of_deriv_HRR {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous (d + 1)) (hj : 2 * j ≤ d)
    (hHR0 : SatisfiesMixedHRR d j (pderiv 0 F) stdOpenCone)
    (hHR1 : SatisfiesMixedHRR d j (pderiv 1 F) stdOpenCone) :
    SatisfiesMixedSL (d + 1) j F stdOpenCone := by
  rw [satisfiesMixedSL_def]
  intro k hk ℓ hℓ α hα hmul
  obtain ⟨g, hg, rfl⟩ := mem_apolarPiece_iff.mp hα
  rw [← map_mul, apolarMk_eq_zero_iff] at hmul
  have hlen : 0 < d + 1 - 2 * k := by lia
  let e : Fin (d + 1 - 2 * k) ≃ Fin ((d - 2 * k) + 1) := finCongr (by lia)
  let ℓ' : Fin ((d - 2 * k) + 1) → MvPolynomial (Fin 2) ℝ := ℓ ∘ e.symm
  have hℓ' : ∀ s, ℓ' s ∈ stdOpenCone := fun s ↦ hℓ (e.symm s)
  have hprod_eq : (∏ s : Fin (d + 1 - 2 * k), ℓ s) = ℓ' 0 * ∏ s : Fin (d - 2 * k), ℓ' s.succ := by
    rw [Fintype.prod_equiv e ℓ ℓ' (fun s ↦ by simp [ℓ']), Fin.prod_univ_succ]
  obtain ⟨a, b, ha, hb, hℓ0_eq⟩ := mem_stdOpenCone_iff.mp (hℓ' 0)
  let P : MvPolynomial (Fin 2) ℝ := ∏ s : Fin (d - 2 * k), ℓ' s.succ
  have hP_hom : P.IsHomogeneous (d - 2 * k) := by
    simpa [P] using IsHomogeneous.prod (Finset.univ : Finset (Fin (d - 2 * k)))
      (fun s ↦ ℓ' s.succ) (fun _ ↦ 1)
      (fun s _ ↦ isHomogeneous_of_mem_stdOpenCone (hℓ' s.succ))
  have hdiff_deriv : ∀ c : Fin 2, diffOp (ℓ' 0 * P * g) (pderiv c F) = 0 := fun c ↦ by
    rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) c, ← mul_apply_eq_comp, ← diffOp_mul,
      mul_comm (ℓ' 0 * P * g) (X c), diffOp_mul, mul_apply_eq_comp, ← hprod_eq, hmul, map_zero]
  have hprim : ∀ c : Fin 2,
      apolarMk (pderiv c F) (ℓ' 0 * ∏ s : Fin (d - 2 * k), ℓ' s.succ) *
        apolarMk (pderiv c F) g = 0 := fun c ↦ by
    rw [← map_mul, apolarMk_eq_zero_iff]; exact hdiff_deriv c
  have hcomm : ∀ c : Fin 2, pderiv c (diffOp (P * g * g) F) = diffOp (P * g * g) (pderiv c F) :=
    fun c ↦ by
      rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) c, ← mul_apply_eq_comp, ← diffOp_mul,
        mul_comm (X c) (P * g * g), diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
  have hsum_zero : a * ((-1 : ℝ) ^ k * apolarTrace (pderiv 0 F)
        (apolarMk (pderiv 0 F) P * apolarMk (pderiv 0 F) g * apolarMk (pderiv 0 F) g)) +
      b * ((-1 : ℝ) ^ k * apolarTrace (pderiv 1 F)
        (apolarMk (pderiv 1 F) P * apolarMk (pderiv 1 F) g * apolarMk (pderiv 1 F) g)) = 0 := by
    have h0 : constantCoeff (diffOp (ℓ' 0 * P * g * g) F) = 0 := by
      rw [show ℓ' 0 * P * g * g = g * (ℓ' 0 * P * g) by ring, diffOp_mul, mul_apply_eq_comp,
        ← hprod_eq, hmul, map_zero, map_zero]
    have hexp : diffOp (ℓ' 0 * P * g * g) F =
        C a * diffOp (P * g * g) (pderiv 0 F) + C b * diffOp (P * g * g) (pderiv 1 F) := by
      rw [show ℓ' 0 * P * g * g = a • (P * g * g * X 0) + b • (P * g * g * X 1) by
        rw [hℓ0_eq, smul_eq_C_mul, smul_eq_C_mul]; ring]
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, diffOp_mul (P * g * g) (X 0), mul_apply_eq_comp,
        diffOp_mul (P * g * g) (X 1), mul_apply_eq_comp, diffOp_X, diffOp_X,
        Derivation.coeFn_coe, Derivation.coeFn_coe, smul_eq_C_mul, smul_eq_C_mul]
    rw [hexp, constantCoeff.map_add, constantCoeff.map_mul, constantCoeff.map_mul,
      constantCoeff_C, constantCoeff_C] at h0
    have htr : ∀ c : Fin 2, apolarTrace (pderiv c F)
        (apolarMk (pderiv c F) P * apolarMk (pderiv c F) g * apolarMk (pderiv c F) g) =
        constantCoeff (diffOp (P * g * g) (pderiv c F)) := fun c ↦ by
      rw [← map_mul, ← map_mul, apolarTrace_apolarMk]
    rw [htr 0, htr 1]
    linear_combination (-1 : ℝ) ^ k * h0
  have hnonneg : ∀ c : Fin 2, SatisfiesMixedHRR d j (pderiv c F) stdOpenCone →
      0 ≤ (-1 : ℝ) ^ k * apolarTrace (pderiv c F)
        (apolarMk (pderiv c F) P * apolarMk (pderiv c F) g * apolarMk (pderiv c F) g) := by
    intro c hcHR
    by_cases hcz : apolarMk (pderiv c F) g = 0
    · simp [hcz]
    · exact ((satisfiesMixedHRR_def d j (pderiv c F) stdOpenCone).mp hcHR k hk (ℓ' 0)
        (fun s ↦ ℓ' s.succ) (hℓ' 0) (fun s ↦ hℓ' s.succ)
        (apolarMk (pderiv c F) g) (mem_apolarPiece_iff.mpr ⟨g, hg, rfl⟩) (hprim c) hcz).le
  have hterm0 : a * ((-1 : ℝ) ^ k * apolarTrace (pderiv 0 F)
        (apolarMk (pderiv 0 F) P * apolarMk (pderiv 0 F) g * apolarMk (pderiv 0 F) g)) = 0 :=
    linarith_add_eq_zero_left (mul_nonneg ha.le (hnonneg 0 hHR0))
      (mul_nonneg hb.le (hnonneg 1 hHR1)) hsum_zero
  have hterm1 : b * ((-1 : ℝ) ^ k * apolarTrace (pderiv 1 F)
        (apolarMk (pderiv 1 F) P * apolarMk (pderiv 1 F) g * apolarMk (pderiv 1 F) g)) = 0 :=
    by linarith [hsum_zero, hterm0]
  have hzero_piece : ∀ (c : Fin 2), SatisfiesMixedHRR d j (pderiv c F) stdOpenCone →
      0 = (-1 : ℝ) ^ k * apolarTrace (pderiv c F)
        (apolarMk (pderiv c F) P * apolarMk (pderiv c F) g * apolarMk (pderiv c F) g) →
      apolarMk (pderiv c F) g = 0 := by
    intro c hcHR heq
    by_contra hne
    have hpos := (satisfiesMixedHRR_def d j (pderiv c F) stdOpenCone).mp hcHR k hk (ℓ' 0)
      (fun s ↦ ℓ' s.succ) (hℓ' 0) (fun s ↦ hℓ' s.succ)
      (apolarMk (pderiv c F) g) (mem_apolarPiece_iff.mpr ⟨g, hg, rfl⟩) (hprim c) hne
    linarith
  have hz0 : apolarMk (pderiv 0 F) g = 0 :=
    hzero_piece 0 hHR0 ((mul_eq_zero.mp hterm0).resolve_left ha.ne').symm
  have hz1 : apolarMk (pderiv 1 F) g = 0 :=
    hzero_piece 1 hHR1 ((mul_eq_zero.mp hterm1).resolve_left hb.ne').symm
  rw [apolarMk_eq_zero_iff] at hz0 hz1 ⊢
  have hp0 : pderiv 0 (diffOp g F) = 0 := by
    rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) 0, ← mul_apply_eq_comp, ← diffOp_mul,
      mul_comm (X 0) g, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
    exact hz0
  have hp1 : pderiv 1 (diffOp g F) = 0 := by
    rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) 1, ← mul_apply_eq_comp, ← diffOp_mul,
      mul_comm (X 1) g, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
    exact hz1
  exact eq_zero_of_pderiv_eq_zero (isHomogeneous_diffOp hg hF (by lia)) (by lia) hp0 hp1
where
  linarith_add_eq_zero_left {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) : x = 0 := by
    linarith

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pos_of_continuous_ne_zero_of_exists_pos {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {x₀ y₀ x y : Fin (d - 2 * j) → ℝ}
    (h₀ : ∀ s, 0 < x₀ s ∧ 0 < y₀ s) (hxy : ∀ s, 0 < x s ∧ 0 < y s)
    (hne : ∀ x' y' : Fin (d - 2 * j) → ℝ, (∀ s, 0 < x' s ∧ 0 < y' s) →
      (permutedMixedHessian d j F x' y').det ≠ 0)
    (hpos₀ : 0 < (permutedMixedHessian d j F x₀ y₀).det) :
    0 < (permutedMixedHessian d j F x y).det := by
  let xt : ℝ → Fin (d - 2 * j) → ℝ := fun t s ↦ (1 - t) * x₀ s + t * x s
  let yt : ℝ → Fin (d - 2 * j) → ℝ := fun t s ↦ (1 - t) * y₀ s + t * y s
  let φ : ℝ → ℝ := fun t ↦ (permutedMixedHessian d j F (xt t) (yt t)).det
  have hxt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, 0 < xt t s ∧ 0 < yt t s := by
    intro t ht s; obtain ⟨ht0, ht1⟩ := ht; obtain ⟨hx0, hy0⟩ := h₀ s; obtain ⟨hx, hy⟩ := hxy s
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa [xt] using hx0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx0.le) (mul_pos ht0' hx)
    · rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa [yt] using hy0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hy0.le) (mul_pos ht0' hy)
  have hcont_elem : ∀ e : ℕ, Continuous fun t : ℝ ↦ elemBivar (xt t) (yt t) e := fun e ↦ by
    simp only [elemBivar_def]
    refine continuous_sum_real _ fun S _ ↦ Continuous.mul ?_ ?_
    · exact continuous_prod_real _ fun s _ ↦
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
    · exact continuous_prod_real _ fun s _ ↦
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
  have hcont_entry : ∀ p q : Fin (j + 1),
      Continuous fun t : ℝ ↦ permutedMixedHessian d j F (xt t) (yt t) p q := by
    intro p q
    simp only [permutedMixedHessian_apply, linearProd_eq_sum_elemBivar, Finset.sum_mul,
      map_sum, LinearMap.sum_apply]
    refine continuous_sum_real _ fun e _ ↦ ?_
    have hconst : ∀ t : ℝ,
        constantCoeff (diffOp (C (elemBivar (xt t) (yt t) e) * X 0 ^ e *
          X 1 ^ (d - 2 * j - e) * monomBasis j p.rev * monomBasis j q) F) =
        elemBivar (xt t) (yt t) e *
          constantCoeff (diffOp (X 0 ^ e * X 1 ^ (d - 2 * j - e) *
            monomBasis j p.rev * monomBasis j q) F) := fun t ↦ by
      rw [show C (elemBivar (xt t) (yt t) e) * X 0 ^ e * X 1 ^ (d - 2 * j - e) *
          monomBasis j p.rev * monomBasis j q =
        elemBivar (xt t) (yt t) e •
          (X 0 ^ e * X 1 ^ (d - 2 * j - e) * monomBasis j p.rev * monomBasis j q) by
        rw [smul_eq_C_mul]; ring,
        map_smul, LinearMap.smul_apply, smul_eq_C_mul, constantCoeff.map_mul, constantCoeff_C]
    simp_rw [hconst]
    exact (hcont_elem e).mul continuous_const
  have hcont : Continuous φ := by
    simp only [φ, Matrix.det_apply]
    refine continuous_sum_real _ fun σ _ ↦ Continuous.zsmul ?_ _
    exact continuous_prod_real _ fun p _ ↦ hcont_entry (σ p) p
  have hφ0 : 0 < φ 0 := by
    simpa [φ, xt, yt] using hpos₀
  have hφ1_eq : φ 1 = (permutedMixedHessian d j F x y).det := by
    simp [φ, xt, yt]
  rw [← hφ1_eq]
  by_contra hle
  have hle' : φ 1 ≤ 0 := not_lt.mp hle
  have h0_le_1 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' h0_le_1 hcont.continuousOn
    (⟨hle', hφ0.le⟩ : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0))
  exact hne (xt t₀) (yt t₀) (hxt_pos t₀ ht₀_mem) ht₀_zero

private lemma exists_spec_permutedMixedHessian_pos {d i j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hji : j < i) (hi : i ≤ d / 2) (hjs : j < spernerNumber d F)
    (hTNi : (toeplitzMatrix d i F).IsTotallyNonnegRect)
    (hSTNj : (toeplitzMatrix (d - 1) j (pderiv 1 F)).IsTotallyNonnegRect) :
    ∃ t : ℝ, 0 < t ∧
      0 < (permutedMixedHessian d j F
        (fun _ ↦ 1) (fun s ↦ if s.1 < i - j then t else 1)).det := by
  have hd : 1 ≤ d := by lia
  have hrk : (toeplitzMatrix d j F).rank = j + 1 := by
    rw [rank_toeplitzMatrix_eq_min_spernerNumber hF (by lia)]; lia
  let S₀ : Finset {s : Finset (Fin (d - j + 1)) // s.card = j + 1} :=
    Finset.univ.filter fun S ↦ maxMinor (toeplitzMatrix d j F) (S.1.orderEmbOfFin S.2) ≠ 0
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨K, hK, hKne⟩ := exists_maxMinor_ne_zero_of_rank_eq (toeplitzMatrix d j F) hrk
    let S : {s : Finset (Fin (d - j + 1)) // s.card = j + 1} :=
      ⟨Finset.univ.image K, by rw [Finset.card_image_of_injective _ hK.injective, Finset.card_fin]⟩
    have hS_emb : (S.1.orderEmbOfFin S.2 : Fin (j + 1) → Fin (d - j + 1)) = K :=
      (StrictMono.range_inj_of_wellFoundedLT (S.1.orderEmbOfFin S.2).strictMono hK).mp
        (by rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ])
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, by simpa [S, hS_emb] using hKne⟩⟩
  let α : {s : Finset (Fin (d - j + 1)) // s.card = j + 1} → ℕ :=
    fun S ↦ alphaStat i j (fun q ↦ (S.1.orderEmbOfFin S.2 q).1)
  obtain ⟨Smin, hSmin_mem, hSmin_le⟩ := Finset.exists_min_image S₀ α hS₀_ne
  let α₀ : ℕ := α Smin
  have hterm_X : ∀ S : {s : Finset (Fin (d - j + 1)) // s.card = j + 1},
      ∃ Q : Polynomial ℝ,
        specWeightedPathMinor d i j (S.1.orderEmbOfFin S.2) = Polynomial.X ^ α S * Q ∧
        1 ≤ Q.eval 0 := fun S ↦
    specWeightedPathMinor_eq_X_pow_mul hji.le hi (S.1.orderEmbOfFin S.2).strictMono
  choose Q hQ_eq hQ_one using hterm_X
  let R : Polynomial ℝ :=
    ∑ S ∈ S₀, Polynomial.C (maxMinor (toeplitzMatrix d j F) (S.1.orderEmbOfFin S.2)) *
      (Polynomial.X ^ (α S - α₀) * Q S)
  have hpoly_eq : ∀ t : ℝ,
      (permutedMixedHessian d j F
        (fun _ ↦ 1) (fun s ↦ if s.1 < i - j then t else 1)).det =
      (d.factorial : ℝ) ^ (j + 1) * (t ^ α₀ * R.eval t) := by
    intro t
    rw [det_permutedMixedHessian_eq_sum_maxMinor F (by lia)]
    congr 1
    rw [← Finset.sum_subset (s₁ := S₀) (fun S _ ↦ Finset.mem_univ S) (fun S _ hSnot ↦ ?_)]
    · rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← eval_specWeightedPathMinor, hQ_eq S,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hle : α₀ ≤ α S := hSmin_le S hS
      have hpow : t ^ α S = t ^ α₀ * t ^ (α S - α₀) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]; ring
    · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hSnot
      rw [hSnot, zero_mul]
  have hminor_pos : ∀ S ∈ S₀, α S = α₀ →
      0 < maxMinor (toeplitzMatrix d j F) (S.1.orderEmbOfFin S.2) := by
    intro S hS hα_eq
    have hSne : maxMinor (toeplitzMatrix d j F) (S.1.orderEmbOfFin S.2) ≠ 0 :=
      (Finset.mem_filter.mp hS).2
    let K := S.1.orderEmbOfFin S.2
    have hK : StrictMono K := K.strictMono
    by_cases hiK : i ≤ (K (Fin.last j)).1
    · have hmin : ∀ K' : Fin (j + 1) → Fin (d - j + 1), StrictMono K' →
          alphaStat i j (fun q ↦ (K' q).1) < alphaStat i j (fun q ↦ (K q).1) →
          maxMinor (toeplitzMatrix d j F) K' = 0 := by
        intro K' hK' hlt
        let S' : {s : Finset (Fin (d - j + 1)) // s.card = j + 1} :=
          ⟨Finset.univ.image K', by rw [Finset.card_image_of_injective _ hK'.injective,
            Finset.card_fin]⟩
        have hS'_emb : (S'.1.orderEmbOfFin S'.2 : Fin (j + 1) → Fin (d - j + 1)) = K' :=
          (StrictMono.range_inj_of_wellFoundedLT (S'.1.orderEmbOfFin S'.2).strictMono hK').mp
            (by rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ])
        by_contra hK'ne
        have hmem : S' ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ S', by simpa [S', hS'_emb]⟩
        have hmin_le : α Smin ≤ α S' := hSmin_le S' hmem
        have h1 : α S = α Smin := hα_eq
        dsimp only [α] at h1 hmin_le
        rw [hS'_emb] at hmin_le
        change alphaStat i j (fun q ↦ (K q).1) = _ at h1
        lia
      obtain ⟨I, J, hI, hJ, hmeq⟩ := minor_eq_maxMinor_of_minimal_alpha F hji.le hi K hK hiK hmin
      have hnn : 0 ≤ maxMinor (toeplitzMatrix d j F) K := by
        rw [← hmeq, minor_def]; exact hTNi hI hJ
      exact lt_of_le_of_ne hnn hSne.symm
    · have hlt_i : (K (Fin.last j)).1 ≤ i - 1 := by lia
      have hK_le : ∀ q, (K q).1 ≤ d - 1 - j := fun q ↦ by
        have := K.monotone (Fin.le_last q); change (K q).1 ≤ (K (Fin.last j)).1 at this; lia
      rw [maxMinor_toeplitzMatrix_eq_div_pderiv_one F (by lia) K hK_le] at hSne ⊢
      have hsub_nn : 0 ≤ maxMinor (toeplitzMatrix (d - 1) j (pderiv 1 F))
          (fun q ↦ ⟨(K q).1, by have := hK_le q; lia⟩) := by
        rw [maxMinor_def]
        exact hSTNj strictMono_id fun a b hab ↦ hK hab
      have hdiv_pos : (0 : ℝ) < 1 / (d : ℝ) ^ (j + 1) := by positivity
      have hnn : 0 ≤ (1 / (d : ℝ) ^ (j + 1)) *
          maxMinor (toeplitzMatrix (d - 1) j (pderiv 1 F))
            (fun q ↦ ⟨(K q).1, by have := hK_le q; lia⟩) := mul_nonneg hdiv_pos.le hsub_nn
      exact lt_of_le_of_ne hnn hSne.symm
  have hR0 : 0 < R.eval 0 := by
    dsimp only [R]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    have hterm_nn : ∀ S ∈ S₀, 0 ≤ Polynomial.evalRingHom (0 : ℝ)
        (Polynomial.C (maxMinor (toeplitzMatrix d j F) (S.1.orderEmbOfFin S.2)) *
          (Polynomial.X ^ (α S - α₀) * Q S)) := by
      intro S hS
      rw [map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hle := hSmin_le S hS
      rcases eq_or_lt_of_le hle with h_eq | h_lt
      · rw [← h_eq, Nat.sub_self, pow_zero, one_mul]
        exact mul_nonneg (hminor_pos S hS h_eq.symm).le (by linarith [hQ_one S])
      · rw [zero_pow (by lia), zero_mul, mul_zero]
    have hmin_pos : 0 < Polynomial.evalRingHom (0 : ℝ)
        (Polynomial.C (maxMinor (toeplitzMatrix d j F) (Smin.1.orderEmbOfFin Smin.2)) *
          (Polynomial.X ^ (α Smin - α₀) * Q Smin)) := by
      rw [map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      change 0 < maxMinor (toeplitzMatrix d j F) (Smin.1.orderEmbOfFin Smin.2) *
        ((0 : ℝ) ^ (α₀ - α₀) * (Q Smin).eval 0)
      rw [Nat.sub_self, pow_zero, one_mul]
      exact mul_pos (hminor_pos Smin hSmin_mem rfl) (by linarith [hQ_one Smin])
    exact lt_of_lt_of_le hmin_pos (Finset.single_le_sum hterm_nn hSmin_mem)
  have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < R.eval t :=
    (R.continuous.tendsto 0).eventually (lt_mem_nhds hR0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hRt_pos : 0 < R.eval t := hδ_ball ht_dist
  refine ⟨t, ht_pos, ?_⟩
  rw [hpoly_eq t]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _)
    (mul_pos (pow_pos ht_pos _) hRt_pos)

private lemma satisfiesMixedHRR_of_isTotallyNonnegRect_induction (d : ℕ) :
    ∀ i ≤ d / 2, ∀ F : MvPolynomial (Fin 2) ℝ,
      F.IsHomogeneous d → (toeplitzMatrix d i F).IsTotallyNonnegRect →
      SatisfiesMixedHRR d i F stdOpenCone ∧ IsStronglyTotallyNonneg d i F := by
  induction d with
  | zero =>
    intro i hi F hF hTN
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    have hHR : SatisfiesMixedHRR 0 0 F stdOpenCone := by
      by_cases hF0 : F = 0
      · subst hF0; exact satisfiesMixedHRR_zero 0 0 stdOpenCone
      · rw [satisfiesMixedHRR_stdOpenCone_iff hF hi]
        intro j hj hjs x y _
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        have hc0_nn : 0 ≤ normCoeffNat 0 F 0 := by
          have := hTN (n := 1) strictMono_id strictMono_id
          simpa [Matrix.det_fin_one, toeplitzMatrix_apply] using this
        have hc0_ne : normCoeffNat 0 F 0 ≠ 0 := fun hc0 ↦ by
          apply hF0
          refine eq_of_normCoeff_eq hF (isHomogeneous_zero _ _ _) (funext fun k ↦ ?_)
          have hk0 : k = 0 := Fin.eq_zero k; subst hk0
          simpa [normCoeff_def] using hc0
        have hdet : (permutedMixedHessian 0 0 F x y).det = normCoeffNat 0 F 0 := by
          rw [Matrix.det_fin_one, permutedMixedHessian_apply]
          simp only [Fin.rev_zero, monomBasis_def, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one,
            linearProd_def]
          have h0 : (X 0 ^ 0 * X 1 ^ (0 - 0) : MvPolynomial (Fin 2) ℝ) = 1 := by simp
          simpa [h0] using constantCoeff_diffOp_monomial_bivar (d := 0) (k := 0) F le_rfl
        rw [hdet]
        exact lt_of_le_of_ne hc0_nn hc0_ne.symm
    exact ⟨hHR, isStronglyTotallyNonneg_of_isHigherLorentzian hi
      (isHigherLorentzian_of_satisfiesMixedHRR_stdOpenCone hF hi hHR)⟩
  | succ d ih =>
    intro i hi F hF hTN
    have hHR : SatisfiesMixedHRR (d + 1) i F stdOpenCone := by
      rw [satisfiesMixedHRR_stdOpenCone_iff hF hi]
      intro j hj hjs x y hxy
      rcases eq_or_lt_of_le hj with rfl | hji
      · have hrank : (toeplitzMatrix (d + 1) j F).rank = j + 1 := by
          rw [rank_toeplitzMatrix_eq_min_spernerNumber hF hi]; lia
        exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_rank_eq
          (by lia) hTN hrank hxy
      · have hd1 : 1 ≤ d := by lia
        let i' : ℕ := min i (d / 2)
        have hi' : i' ≤ d / 2 := min_le_right _ _
        have hji' : j ≤ i' := le_min hji.le (by lia)
        have hTN_deriv : ∀ c : Fin 2, (toeplitzMatrix d i' (pderiv c F)).IsTotallyNonnegRect := by
          intro c
          rcases le_or_gt i (d / 2) with hle | hgt
          · have hi'_eq : i' = i := min_eq_left hle
            rw [hi'_eq]
            fin_cases c
            · exact isTotallyNonnegRect_toeplitzMatrix_pderiv_zero (d := d + 1) (by lia) hTN
            · exact isTotallyNonnegRect_toeplitzMatrix_pderiv_one (d := d + 1) (by lia) hTN
          · have hi'_eq : i' = i - 1 := by simp only [i']; lia
            rw [hi'_eq]
            fin_cases c
            · exact isTotallyNonnegRect_toeplitzMatrix_pred_pderiv_zero (d := d + 1) (by lia)
                (by lia) hTN
            · exact isTotallyNonnegRect_toeplitzMatrix_pred_pderiv_one (d := d + 1) (by lia)
                (by lia) hTN
        have hIH0 := ih i' hi' (pderiv 0 F) (isHomogeneous_pderiv hF 0) (hTN_deriv 0)
        have hIH1 := ih i' hi' (pderiv 1 F) (isHomogeneous_pderiv hF 1) (hTN_deriv 1)
        have hSL : SatisfiesMixedSL (d + 1) j F stdOpenCone :=
          satisfiesMixedSL_of_deriv_HRR hF (by lia)
            (hIH0.1.mono_deg hji') (hIH1.1.mono_deg hji')
        have hne : ∀ x' y' : Fin (d + 1 - 2 * j) → ℝ, (∀ s, 0 < x' s ∧ 0 < y' s) →
            (permutedMixedHessian (d + 1) j F x' y').det ≠ 0 := fun x' y' hx'y' ↦
          det_permutedMixedHessian_ne_zero_of_satisfiesMixedSL hF (hj.trans hi) hSL le_rfl hjs
            fun s ↦ mem_stdOpenCone_iff.mpr ⟨x' s, y' s, (hx'y' s).1, (hx'y' s).2, rfl⟩
        have hSTNj : (toeplitzMatrix (d + 1 - 1) j (pderiv 1 F)).IsTotallyNonnegRect :=
          (isStronglyTotallyNonneg_def d i' (pderiv 1 F)).mp hIH1.2 j hji'
        obtain ⟨t, ht_pos, hpos₀⟩ :=
          exists_spec_permutedMixedHessian_pos hF hji hi hjs hTN hSTNj
        refine pos_of_continuous_ne_zero_of_exists_pos
          (x₀ := fun _ ↦ 1) (y₀ := fun s ↦ if s.1 < i - j then t else 1)
          (fun s ↦ ⟨zero_lt_one, by split_ifs <;> [exact ht_pos; exact zero_lt_one]⟩)
          hxy hne hpos₀
    exact ⟨hHR, isStronglyTotallyNonneg_of_isHigherLorentzian hi
      (isHigherLorentzian_of_satisfiesMixedHRR_stdOpenCone hF hi hHR)⟩

theorem satisfiesMixedHRR_stdOpenCone_of_isTotallyNonnegRect {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hTN : (toeplitzMatrix d i F).IsTotallyNonnegRect) :
    SatisfiesMixedHRR d i F stdOpenCone :=
  (satisfiesMixedHRR_of_isTotallyNonnegRect_induction d i hi F hF hTN).1

theorem isStronglyTotallyNonneg_of_isTotallyNonnegRect {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hTN : (toeplitzMatrix d i F).IsTotallyNonnegRect) :
    IsStronglyTotallyNonneg d i F :=
  (satisfiesMixedHRR_of_isTotallyNonnegRect_induction d i hi F hF hTN).2

theorem isTotallyNonnegRect_toeplitzMatrix_iff_isStronglyTotallyNonneg {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    (toeplitzMatrix d i F).IsTotallyNonnegRect ↔ IsStronglyTotallyNonneg d i F :=
  ⟨isStronglyTotallyNonneg_of_isTotallyNonnegRect hF hi, IsStronglyTotallyNonneg.toeplitzMatrix⟩

/-- Theorem 1.2: total nonnegativity implies mixed Hodge–Riemann relations and is
equivalent to both strong total nonnegativity and higher Lorentzianity. -/
theorem isTotallyNonnegRect_iff_higherLorentzian_and_mixedHRR
    {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hi : i ≤ d / 2) :
    ((toeplitzMatrix d i F).IsTotallyNonnegRect → SatisfiesMixedHRR d i F stdOpenCone) ∧
    ((toeplitzMatrix d i F).IsTotallyNonnegRect ↔ IsStronglyTotallyNonneg d i F) ∧
    ((toeplitzMatrix d i F).IsTotallyNonnegRect ↔ IsHigherLorentzian d i F) := by
  have hiff := isTotallyNonnegRect_toeplitzMatrix_iff_isStronglyTotallyNonneg hF hi
  exact ⟨satisfiesMixedHRR_stdOpenCone_of_isTotallyNonnegRect hF hi, hiff,
    hiff.trans (isHigherLorentzian_iff_isStronglyTotallyNonneg hF hi).symm⟩

/-- A binary form is higher Lorentzian exactly when its finite Toeplitz matrix is totally
nonnegative. This combines the corrected Theorems 1.1 and 1.2. -/
theorem isHigherLorentzian_iff_isTotallyNonnegRect {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsHigherLorentzian d i F ↔ (toeplitzMatrix d i F).IsTotallyNonnegRect :=
  (isTotallyNonnegRect_iff_higherLorentzian_and_mixedHRR hF hi).2.2.symm

end RealRooted.BinaryLorentzian
