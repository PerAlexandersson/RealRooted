module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import RealRooted.MultivariateStability.BinaryLorentzian.Basic

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Higher Lorentzian binary forms: ToeplitzFundamentals

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/ToeplitzFundamentals.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace RealRooted.BinaryLorentzian

open MvPolynomial Finset Matrix

theorem isConsecutiveSubmatrix_toeplitzMatrix_iff_isInitialSubmatrix
    (F : MvPolynomial (Fin 2) ℝ) (d i k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    IsConsecutiveSubmatrix (toeplitzMatrix d i F) M ↔
      IsInitialSubmatrix (toeplitzMatrix d i F) M := by
  rw [isConsecutiveSubmatrix_def, isInitialSubmatrix_def]
  constructor
  · rintro ⟨i₀, j₀, hi, hj, rfl⟩
    let t : ℕ := min i₀ j₀
    have hti : t ≤ i₀ := min_le_left i₀ j₀
    have htj : t ≤ j₀ := min_le_right i₀ j₀
    refine ⟨i₀ - t, j₀ - t, by lia, by lia, by lia, ?_⟩
    ext r s
    simp only [contiguousSubmatrix_apply, toeplitzMatrix_apply]
    congr 1
    have hr : r.1 < k := r.2
    lia
  · rintro ⟨i₀, j₀, hi, hj, _, hM⟩
    exact ⟨i₀, j₀, hi, hj, hM⟩

theorem isConsecutiveSubmatrix_toeplitzMatrix_pred_iff
    (F : MvPolynomial (Fin 2) ℝ) {d i k : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ d / 2) (hk : k ≤ i)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    IsConsecutiveSubmatrix (toeplitzMatrix d (i - 1) F) M ↔
      IsConsecutiveSubmatrix (toeplitzMatrix d i F) M := by
  rw [isConsecutiveSubmatrix_def, isConsecutiveSubmatrix_def]
  constructor
  · rintro ⟨i₀, j₀, hi, hj, rfl⟩
    by_cases hle : j₀ + k ≤ d - i + 1
    · refine ⟨i₀ + 1, j₀, by lia, hle, ?_⟩
      ext r s
      simp only [contiguousSubmatrix_apply, toeplitzMatrix_apply]
      congr 1
      have hr : r.1 < k := r.2
      lia
    · refine ⟨i₀, j₀ - 1, by lia, by lia, ?_⟩
      ext r s
      simp only [contiguousSubmatrix_apply, toeplitzMatrix_apply]
      congr 1
      have hr : r.1 < k := r.2
      lia
  · rintro ⟨i₀, j₀, hi, hj, rfl⟩
    by_cases hle : i₀ + k ≤ i
    · refine ⟨i₀, j₀ + 1, by lia, by lia, ?_⟩
      ext r s
      simp only [contiguousSubmatrix_apply, toeplitzMatrix_apply]
      congr 1
      have hr : r.1 < k := r.2
      lia
    · refine ⟨i₀ - 1, j₀, by lia, by lia, ?_⟩
      ext r s
      simp only [contiguousSubmatrix_apply, toeplitzMatrix_apply]
      congr 1
      have hr : r.1 < k := r.2
      lia

theorem isConsecutiveSubmatrix_toeplitzMatrix_le_iff
    (F : MvPolynomial (Fin 2) ℝ) {d j i k : ℕ} (hji : j ≤ i) (hi : i ≤ d / 2) (hk : k ≤ j + 1)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    IsConsecutiveSubmatrix (toeplitzMatrix d j F) M ↔
      IsConsecutiveSubmatrix (toeplitzMatrix d i F) M := by
  induction i, hji using Nat.le_induction with
  | base => exact Iff.rfl
  | succ m hjm ih =>
    have hstep := isConsecutiveSubmatrix_toeplitzMatrix_pred_iff F (d := d) (i := m + 1) (k := k)
      (by lia) hi (by lia) M
    exact (ih (by lia)).trans (by simpa using hstep)

theorem isTotallyPositive_toeplitzMatrix_iff_isStronglyTotallyPositive
    (F : MvPolynomial (Fin 2) ℝ) {d i : ℕ} (hi : i ≤ d / 2) :
    (toeplitzMatrix d i F).IsTotallyPositive ↔ IsStronglyTotallyPositive d i F := by
  refine ⟨fun hTP ↦ ?_, IsStronglyTotallyPositive.toeplitzMatrix⟩
  rw [isStronglyTotallyPositive_def]
  intro j hji
  rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors] at hTP ⊢
  intro k i₀ j₀ hi₀ hj₀
  let M := (toeplitzMatrix d j F).contiguousSubmatrix k hi₀ hj₀
  have hM : IsConsecutiveSubmatrix (toeplitzMatrix d i F) M :=
    (isConsecutiveSubmatrix_toeplitzMatrix_le_iff F hji hi (by lia) M).mp
      ((isConsecutiveSubmatrix_def _ _).mpr ⟨i₀, j₀, hi₀, hj₀, rfl⟩)
  obtain ⟨i₁, j₁, hi₁, hj₁, hMeq⟩ := (isConsecutiveSubmatrix_def _ _).mp hM
  simpa only [M, hMeq] using hTP hi₁ hj₁

private lemma normCoeffNat_diffOp_X_pow (F : MvPolynomial (Fin 2) ℝ) :
    ∀ {d a b k : ℕ}, a + b ≤ d → k ≤ d - (a + b) →
      normCoeffNat (d - (a + b)) (diffOp (X 0 ^ a * X 1 ^ b) F) k =
        (d.descFactorial (a + b) : ℝ) * normCoeffNat d F (a + k) := by
  intro d a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero =>
      intro k _ _
      simp
    | succ b ih =>
      intro k hab hk
      have hmul : (X 0 ^ 0 * X 1 ^ (b + 1) : MvPolynomial (Fin 2) ℝ) =
          X 1 * (X 0 ^ 0 * X 1 ^ b) := by ring
      rw [hmul, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
      have hsub : d - (0 + (b + 1)) = (d - (0 + b)) - 1 := by lia
      rw [hsub, normCoeffNat_pderiv_one _ (by lia) (by lia), ih (by lia) (by lia)]
      have hdf : d.descFactorial (0 + (b + 1)) = (d - (0 + b)) * d.descFactorial (0 + b) := by
        simp [Nat.descFactorial_succ]
      rw [hdf, Nat.cast_mul]
      ring
  | succ a ih =>
    intro b k hab hk
    have hmul : (X 0 ^ (a + 1) * X 1 ^ b : MvPolynomial (Fin 2) ℝ) =
        X 0 * (X 0 ^ a * X 1 ^ b) := by ring
    rw [hmul, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
    have hsub : d - ((a + 1) + b) = (d - (a + b)) - 1 := by lia
    rw [hsub, normCoeffNat_pderiv_zero _ (by lia) (by lia), ih (by lia) (by lia)]
    have hdf : d.descFactorial ((a + 1) + b) = (d - (a + b)) * d.descFactorial (a + b) := by
      rw [show (a + 1) + b = (a + b) + 1 by lia]
      exact Nat.descFactorial_succ d (a + b)
    rw [hdf, Nat.cast_mul, show a + (k + 1) = (a + 1) + k by lia]
    ring

theorem isHomogeneous_diffOp_monomBasis {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d) (p : Fin (j + 1)) :
    (diffOp (monomBasis j p) F).IsHomogeneous (d - j) :=
  isHomogeneous_diffOp (isHomogeneous_monomBasis j p) hF hj

theorem diffOp_monomBasis_normCoeff {d j : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hj : j ≤ d)
    (p : Fin (j + 1)) (q : Fin (d - j + 1)) :
    normCoeffNat (d - j) (diffOp (monomBasis j p) F) q.1 =
      (d.descFactorial j : ℝ) * normCoeffNat d F (p.1 + q.1) := by
  have hp : p.1 + (j - p.1) = j := by lia
  have h := normCoeffNat_diffOp_X_pow F (d := d) (a := p.1) (b := j - p.1) (k := q.1)
    (by lia) (by lia)
  simpa [monomBasis_def, hp] using h

private lemma monomBasis_eq_monomial (r : ℕ) (p : Fin (r + 1)) :
    monomBasis r p = monomial (bivarDeg r p.1) 1 := by
  rw [monomBasis_def, bivarDeg_def, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    one_mul]

private noncomputable def monomEquiv (r : ℕ) :
    (Fin (r + 1) → ℝ) ≃ₗ[ℝ] homogeneousSubmodule (Fin 2) ℝ r where
  toFun v := ⟨∑ p : Fin (r + 1), v p • monomBasis r p, by
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    exact (mem_homogeneousSubmodule r _).mpr (isHomogeneous_monomBasis r p)⟩
  map_add' u v := by
    apply Subtype.ext
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    apply Subtype.ext
    simp [Finset.smul_sum, smul_smul]
  invFun g p := g.1.coeff (bivarDeg r p.1)
  left_inv v := by
    ext q
    simp only [coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, monomBasis_eq_monomial,
      coeff_monomial]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (bivarDeg_eq_iff.mp h)) hpq, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  right_inv g := by
    apply Subtype.ext
    have hg : g.1.IsHomogeneous r := (mem_homogeneousSubmodule r _).mp g.2
    ext m
    simp only [coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, monomBasis_eq_monomial,
      coeff_monomial]
    by_cases hm : m.sum (fun _ n ↦ n) = r
    · obtain ⟨hm_eq, hle⟩ := eq_bivarDeg_of_sum_eq hm
      let q : Fin (r + 1) := ⟨m 0, Nat.lt_succ_of_le hle⟩
      rw [hm_eq, Finset.sum_eq_single q]
      · simp [q]
      · intro p _ hpq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (bivarDeg_eq_iff.mp h)) hpq, mul_zero]
      · intro h; exact absurd (Finset.mem_univ q) h
    · rw [hg.coeff_eq_zero hm]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : bivarDeg r p.1 ≠ m := fun h ↦
        hm (h ▸ bivarDeg_sum_eq (Nat.lt_succ_iff.mp p.2))
      simp [hne]

private noncomputable def normCoeffEquiv (r : ℕ) :
    homogeneousSubmodule (Fin 2) ℝ r ≃ₗ[ℝ] (Fin (r + 1) → ℝ) where
  toFun g := normCoeff r g.1
  map_add' g₁ g₂ := by ext k; exact normCoeff_add r g₁.1 g₂.1 k
  map_smul' c g := by ext k; exact normCoeff_smul r c g.1 k
  invFun c := ⟨ofNormCoeff r c, (mem_homogeneousSubmodule r _).mpr (isHomogeneous_ofNormCoeff r c)⟩
  left_inv g := Subtype.ext (ofNormCoeff_normCoeff ((mem_homogeneousSubmodule r _).mp g.2))
  right_inv c := by ext k; exact normCoeff_ofNormCoeff r c k

private lemma finite_homogeneousSubmodule (r : ℕ) :
    Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ r) :=
  Module.Finite.equiv (monomEquiv r)

private lemma finrank_homogeneousSubmodule (r : ℕ) :
    Module.finrank ℝ (homogeneousSubmodule (Fin 2) ℝ r) = r + 1 := by
  rw [(monomEquiv r).symm.finrank_eq, Module.finrank_fin_fun]

private noncomputable def diffOpHomogMap {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d) :
    homogeneousSubmodule (Fin 2) ℝ j →ₗ[ℝ] homogeneousSubmodule (Fin 2) ℝ (d - j) where
  toFun g := ⟨diffOp g.1 F,
    (mem_homogeneousSubmodule (d - j) _).mpr
      (isHomogeneous_diffOp ((mem_homogeneousSubmodule j _).mp g.2) hF hj)⟩
  map_add' g₁ g₂ := Subtype.ext (by simp)
  map_smul' c g := Subtype.ext (by simp)

private lemma finrank_apolarPiece_eq_finrank_range_diffOpHomogMap {d j : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hj : j ≤ d) :
    Module.finrank ℝ (apolarPiece F j) =
      Module.finrank ℝ (LinearMap.range (diffOpHomogMap hF hj)) := by
  let Q : homogeneousSubmodule (Fin 2) ℝ j →ₗ[ℝ] ApolarAlg F :=
    (apolarMk F).toLinearMap.comp (homogeneousSubmodule (Fin 2) ℝ j).subtype
  have hrangeQ : LinearMap.range Q = apolarPiece F j := by
    ext α
    simp [Q, apolarPiece_def, LinearMap.mem_range, Submodule.mem_map]
  have hker : LinearMap.ker Q = LinearMap.ker (diffOpHomogMap hF hj) := by
    ext g
    simp [Q, diffOpHomogMap, LinearMap.mem_ker, apolarMk_eq_zero_iff, Subtype.ext_iff]
  have h1 := (Q.quotKerEquivRange).finrank_eq
  have h2 := ((diffOpHomogMap hF hj).quotKerEquivRange).finrank_eq
  rw [hrangeQ] at h1
  rw [← h1, hker, h2]

theorem finrank_apolarPiece_eq_rank_toeplitzMatrix {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d) :
    Module.finrank ℝ (apolarPiece F j) = (toeplitzMatrix d j F).rank := by
  rw [finrank_apolarPiece_eq_finrank_range_diffOpHomogMap hF hj]
  let A : Matrix (Fin (d - j + 1)) (Fin (j + 1)) ℝ :=
    (d.descFactorial j : ℝ) • ((toeplitzMatrix d j F).submatrix Fin.rev id)ᵀ
  have hcomp : A.mulVecLin =
      (normCoeffEquiv (d - j)).toLinearMap.comp
        ((diffOpHomogMap hF hj).comp (monomEquiv j).toLinearMap) := by
    apply LinearMap.ext
    intro v
    ext q
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.smul_apply,
      transpose_apply, submatrix_apply, id_eq, toeplitzMatrix_apply, smul_eq_mul,
      LinearMap.comp_apply, normCoeffEquiv, diffOpHomogMap, monomEquiv, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    change ∑ p : Fin (j + 1),
        (d.descFactorial j : ℝ) * normCoeffNat d F (j + q.1 - p.rev.1) * v p =
      normCoeff (d - j) (∑ p : Fin (j + 1), v p • diffOp (monomBasis j p) F) q
    have hnormSum : ∀ (s : Finset (Fin (j + 1))) (f : Fin (j + 1) → MvPolynomial (Fin 2) ℝ),
        normCoeff (d - j) (∑ p ∈ s, f p) q = ∑ p ∈ s, normCoeff (d - j) (f p) q := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, normCoeff_add, ih]
    rw [hnormSum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [normCoeff_smul, normCoeff_def, diffOp_monomBasis_normCoeff F hj p q]
    have hrev : j + q.1 - p.rev.1 = p.1 + q.1 := by
      rw [Fin.val_rev]
      lia
    rw [hrev]
    ring
  have hrange : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      Module.finrank ℝ (LinearMap.range (diffOpHomogMap hF hj)) := by
    rw [hcomp, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (monomEquiv j).range]
    exact LinearEquiv.finrank_map_eq (normCoeffEquiv (d - j)) _
  have hrankA : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  have hArank : A.rank = (toeplitzMatrix d j F).rank := by
    have hdesc : (d.descFactorial j : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      lia
    dsimp only [A]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdesc),
      Matrix.rank_transpose,
      show ((toeplitzMatrix d j F).submatrix Fin.rev id) =
          (toeplitzMatrix d j F).submatrix Fin.revPerm (Equiv.refl _) from rfl,
      Matrix.rank_submatrix]
  rw [← hrange, ← hrankA, hArank]

theorem finrank_apolarPiece_symm {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d) :
    Module.finrank ℝ (apolarPiece F (d - j)) = Module.finrank ℝ (apolarPiece F j) := by
  rw [finrank_apolarPiece_eq_rank_toeplitzMatrix hF (Nat.sub_le d j),
    finrank_apolarPiece_eq_rank_toeplitzMatrix hF hj]
  let e : Fin (d - (d - j) + 1) ≃ Fin (j + 1) := finCongr (by lia)
  have hmat : toeplitzMatrix d (d - j) F =
      (toeplitzMatrix d j F)ᵀ.submatrix Fin.revPerm (e.trans Fin.revPerm) := by
    ext p q
    simp only [toeplitzMatrix_apply, submatrix_apply, transpose_apply, Equiv.trans_apply,
      Fin.revPerm_apply, e, finCongr_apply]
    congr 1
    simp only [Fin.val_rev, Fin.val_cast]
    lia
  rw [hmat, Matrix.rank_submatrix, Matrix.rank_transpose]

private lemma homogeneousComponent_mul_of_le_bounds {a b : MvPolynomial (Fin 2) ℝ}
    {r_a R_a r_b R_b : ℕ}
    (hla : ∀ i < r_a, homogeneousComponent i a = 0)
    (hua : ∀ i, R_a < i → homogeneousComponent i a = 0)
    (hlb : ∀ j < r_b, homogeneousComponent j b = 0)
    (hub : ∀ j, R_b < j → homogeneousComponent j b = 0) :
    homogeneousComponent (r_a + r_b) (a * b) =
      homogeneousComponent r_a a * homogeneousComponent r_b b ∧
    homogeneousComponent (R_a + R_b) (a * b) =
      homogeneousComponent R_a a * homogeneousComponent R_b b := by
  have ha_sum : a = ∑ i ∈ Finset.range (max R_a a.totalDegree + 1), homogeneousComponent i a := by
    conv_lhs => rw [← sum_homogeneousComponent a]
    refine Finset.sum_subset (Finset.range_mono (by lia)) fun i _ hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact homogeneousComponent_eq_zero i a (by lia)
  have hb_sum : b = ∑ j ∈ Finset.range (max R_b b.totalDegree + 1), homogeneousComponent j b := by
    conv_lhs => rw [← sum_homogeneousComponent b]
    refine Finset.sum_subset (Finset.range_mono (by lia)) fun j _ hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact homogeneousComponent_eq_zero j b (by lia)
  have hexpand : ∀ n : ℕ, homogeneousComponent n (a * b) =
      ∑ i ∈ Finset.range (max R_a a.totalDegree + 1),
        ∑ j ∈ Finset.range (max R_b b.totalDegree + 1),
          if i + j = n then homogeneousComponent i a * homogeneousComponent j b else 0 := by
    intro n
    conv_lhs => rw [ha_sum, hb_sum, Finset.sum_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hhom : (homogeneousComponent i a * homogeneousComponent j b).IsHomogeneous (i + j) :=
      (homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule (i + j) _).mpr hhom)]
    by_cases h : i + j = n
    · subst h; simp
    · simp [h, Ne.symm h]
  constructor
  · rw [hexpand (r_a + r_b)]
    by_cases hra : r_a ∈ Finset.range (max R_a a.totalDegree + 1)
    · rw [Finset.sum_eq_single r_a]
      · by_cases hrb : r_b ∈ Finset.range (max R_b b.totalDegree + 1)
        · rw [Finset.sum_eq_single r_b]
          · simp
          · intro j _ hjb
            split_ifs with h
            · lia
            · rfl
          · intro h; exact absurd hrb h
        · rw [Finset.mem_range] at hrb
          rw [hub r_b (by lia), mul_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with h
          · rw [hub j (by lia), mul_zero]
          · rfl
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · by_cases hlt : i < r_a
          · rw [hla i hlt, zero_mul]
          · rw [hlb j (by lia), mul_zero]
        · rfl
      · intro h; exact absurd hra h
    · rw [Finset.mem_range] at hra
      rw [hua r_a (by lia), zero_mul]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · by_cases hlt : i < r_a
        · rw [hla i hlt, zero_mul]
        · rw [hua i (by lia), zero_mul]
      · rfl
  · rw [hexpand (R_a + R_b)]
    rw [Finset.sum_eq_single R_a]
    · rw [Finset.sum_eq_single R_b]
      · simp
      · intro j _ hjb
        split_ifs with h
        · lia
        · rfl
      · intro h; exact absurd (Finset.mem_range.mpr (by lia)) h
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · by_cases hgt : R_a < i
        · rw [hua i hgt, zero_mul]
        · rw [hub j (by lia), mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (by lia)) h

private lemma isHomogeneous_of_mul_eq {a b c : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hc : c.IsHomogeneous d) (hc0 : c ≠ 0) (hab : a * b = c) :
    a.IsHomogeneous a.totalDegree ∧ b.IsHomogeneous b.totalDegree ∧
      a.totalDegree + b.totalDegree = d := by
  have ha0 : a ≠ 0 := fun h ↦ hc0 (by rw [← hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hc0 (by rw [← hab, h, mul_zero])
  have ha_supp : a.support.Nonempty := support_nonempty.mpr ha0
  have hb_supp : b.support.Nonempty := support_nonempty.mpr hb0
  let r_a : ℕ := (a.support.image Finsupp.degree).min' (ha_supp.image _)
  let r_b : ℕ := (b.support.image Finsupp.degree).min' (hb_supp.image _)
  have hra_mem : r_a ∈ a.support.image Finsupp.degree := Finset.min'_mem _ _
  have hrb_mem : r_b ∈ b.support.image Finsupp.degree := Finset.min'_mem _ _
  obtain ⟨α_min, hα_min, hα_min_deg⟩ := Finset.mem_image.mp hra_mem
  obtain ⟨β_min, hβ_min, hβ_min_deg⟩ := Finset.mem_image.mp hrb_mem
  have hdeg_le_total : ∀ (p : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ),
      m ∈ p.support → m.degree ≤ p.totalDegree := fun p m hm ↦ by
    rw [totalDegree, Finsupp.degree_apply]
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
  have hla : ∀ i < r_a, homogeneousComponent i a = 0 := fun i hi ↦ by
    ext m
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hm
    · by_contra hne
      have hge : r_a ≤ m.degree :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hne))
      lia
    · rfl
  have hlb : ∀ j < r_b, homogeneousComponent j b = 0 := fun j hj ↦ by
    ext m
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hm
    · by_contra hne
      have hge : r_b ≤ m.degree :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hne))
      lia
    · rfl
  have hcomp := homogeneousComponent_mul_of_le_bounds hla
    (fun i hi ↦ homogeneousComponent_eq_zero i a hi) hlb
    (fun j hj ↦ homogeneousComponent_eq_zero j b hj)
  rw [hab] at hcomp
  have hra_ne : homogeneousComponent r_a a ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff α_min) h0
    rw [coeff_homogeneousComponent, ite_eq_left hα_min_deg] at hcoeff
    exact mem_support_iff.mp hα_min hcoeff
  have hrb_ne : homogeneousComponent r_b b ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff β_min) h0
    rw [coeff_homogeneousComponent, ite_eq_left hβ_min_deg] at hcoeff
    exact mem_support_iff.mp hβ_min hcoeff
  obtain ⟨α_max, hα_max, hα_max_deg⟩ :=
    Finset.exists_mem_eq_sup a.support ha_supp (fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
  obtain ⟨β_max, hβ_max, hβ_max_deg⟩ :=
    Finset.exists_mem_eq_sup b.support hb_supp (fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
  have hα_max_eq : α_max.degree = a.totalDegree := by
    rw [Finsupp.degree_apply, totalDegree]
    exact hα_max_deg.symm
  have hβ_max_eq : β_max.degree = b.totalDegree := by
    rw [Finsupp.degree_apply, totalDegree]
    exact hβ_max_deg.symm
  have hRa_ne : homogeneousComponent a.totalDegree a ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff α_max) h0
    rw [coeff_homogeneousComponent, ite_eq_left hα_max_eq] at hcoeff
    exact mem_support_iff.mp hα_max hcoeff
  have hRb_ne : homogeneousComponent b.totalDegree b ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff β_max) h0
    rw [coeff_homogeneousComponent, ite_eq_left hβ_max_eq] at hcoeff
    exact mem_support_iff.mp hβ_max hcoeff
  have hc_comp : ∀ n, homogeneousComponent n c ≠ 0 → n = d := fun n hn ↦ by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d c).mpr hc)] at hn
    by_contra hnd
    exact hn (ite_eq_right hnd)
  have hsum_min : r_a + r_b = d := hc_comp _ (by rw [hcomp.1]; exact mul_ne_zero hra_ne hrb_ne)
  have hsum_max : a.totalDegree + b.totalDegree = d :=
    hc_comp _ (by rw [hcomp.2]; exact mul_ne_zero hRa_ne hRb_ne)
  have hra_le : r_a ≤ a.totalDegree := hα_min_deg ▸ hdeg_le_total a α_min hα_min
  have hrb_le : r_b ≤ b.totalDegree := hβ_min_deg ▸ hdeg_le_total b β_min hβ_min
  have hra_eq : r_a = a.totalDegree := by lia
  have hrb_eq : r_b = b.totalDegree := by lia
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, hsum_max⟩
  · have hmem : m ∈ a.support := mem_support_iff.mpr hm
    have h1 : r_a ≤ m.degree := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    have h2 : m.degree ≤ a.totalDegree := hdeg_le_total a m hmem
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
    lia
  · have hmem : m ∈ b.support := mem_support_iff.mpr hm
    have h1 : r_b ≤ m.degree := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    have h2 : m.degree ≤ b.totalDegree := hdeg_le_total b m hmem
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
    lia

private lemma exists_homog_coprime_factor {g₀ g₂ : MvPolynomial (Fin 2) ℝ} {m k : ℕ}
    (hg₀_ne : g₀ ≠ 0) (hg₂_ne : g₂ ≠ 0) (hg₀ : g₀.IsHomogeneous m) (hg₂ : g₂.IsHomogeneous k) :
    ∃ (h f₁ f₂ : MvPolynomial (Fin 2) ℝ),
      h.IsHomogeneous h.totalDegree ∧ f₁.IsHomogeneous f₁.totalDegree ∧
      f₂.IsHomogeneous f₂.totalDegree ∧
      g₀ = h * f₁ ∧ g₂ = h * f₂ ∧
      h.totalDegree + f₁.totalDegree = m ∧ h.totalDegree + f₂.totalDegree = k ∧
      ∀ u v : MvPolynomial (Fin 2) ℝ, u * f₁ + v * f₂ = 0 → f₂ ∣ u := by
  let G : GCDMonoid (MvPolynomial (Fin 2) ℝ) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) ℝ)
  let h : MvPolynomial (Fin 2) ℝ := G.gcd g₀ g₂
  obtain ⟨f₁, hf₁⟩ := G.gcd_dvd_left g₀ g₂
  obtain ⟨f₂, hf₂⟩ := G.gcd_dvd_right g₀ g₂
  change g₀ = h * f₁ at hf₁
  change g₂ = h * f₂ at hf₂
  have hh_ne : h ≠ 0 := fun h0 ↦ hg₀_ne (by rw [hf₁, h0, zero_mul])
  obtain ⟨hh_hom, hf₁_hom, hdeg₁⟩ := isHomogeneous_of_mul_eq hg₀ hg₀_ne hf₁.symm
  obtain ⟨_, hf₂_hom, hdeg₂⟩ := isHomogeneous_of_mul_eq hg₂ hg₂_ne hf₂.symm
  refine ⟨h, f₁, f₂, hh_hom, hf₁_hom, hf₂_hom, hf₁, hf₂, hdeg₁, hdeg₂, fun u v huv ↦ ?_⟩
  have hrel : IsRelPrime f₁ f₂ := by
    intro w hw₁ hw₂
    have h1 : h * w ∣ g₀ := hf₁ ▸ mul_dvd_mul_left h hw₁
    have h2 : h * w ∣ g₂ := hf₂ ▸ mul_dvd_mul_left h hw₂
    obtain ⟨z, hz⟩ := G.dvd_gcd h1 h2
    change h = h * w * z at hz
    have h1eq : h * 1 = h * (w * z) := by rw [mul_one, ← mul_assoc]; exact hz
    exact isUnit_iff_exists_inv.mpr ⟨z, (mul_left_cancel₀ hh_ne h1eq).symm⟩
  exact hrel.symm.dvd_of_dvd_mul_left ⟨-v, by linear_combination huv⟩

private lemma dvd_of_homog_ann {d m k : ℕ} {F g₀ g₂ : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hg₀_ne : g₀ ≠ 0) (hg₀ : g₀.IsHomogeneous m)
    (hdiff₀ : diffOp g₀ F = 0)
    (hmin : ∀ r < m, ∀ h : MvPolynomial (Fin 2) ℝ, h ≠ 0 → h.IsHomogeneous r → diffOp h F ≠ 0)
    (hmk : m ≤ k) (hmkd : m + k ≤ d)
    (hg₂ : g₂.IsHomogeneous k) (hdiff₂ : diffOp g₂ F = 0) :
    g₀ ∣ g₂ := by
  by_contra hndvd
  have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero g₀)
  obtain ⟨h, f₁, f₂, hh_hom, hf₁_hom, hf₂_hom, hf₁, hf₂, hdeg₁, hdeg₂, hcop⟩ :=
    exists_homog_coprime_factor hg₀_ne hg₂_ne hg₀ hg₂
  have hh_ne : h ≠ 0 := fun h0 ↦ hg₀_ne (by rw [hf₁, h0, zero_mul])
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hg₀_ne (by rw [hf₁, h0, mul_zero])
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hg₂_ne (by rw [hf₂, h0, mul_zero])
  set r := h.totalDegree
  set a := f₁.totalDegree
  set b := f₂.totalDegree
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by lia
    set c : ℝ := constantCoeff f₁
    have hf₁_c : f₁ = C c := totalDegree_eq_zero_iff_eq_C.mp ha_eq
    have hc_ne : c ≠ 0 := fun h0 ↦ hf₁_ne (by rw [hf₁_c, h0, map_zero])
    apply hndvd
    refine ⟨C c⁻¹ * f₂, ?_⟩
    rw [hf₂, hf₁, hf₁_c]
    calc h * f₂ = h * (C (c * c⁻¹) * f₂) := by rw [mul_inv_cancel₀ hc_ne, map_one, one_mul]
      _ = h * C c * (C c⁻¹ * f₂) := by rw [map_mul]; ring
  have hb_pos : 1 ≤ b := by lia
  let Ψ : (homogeneousSubmodule (Fin 2) ℝ (b - 1) × homogeneousSubmodule (Fin 2) ℝ (a - 1)) →ₗ[ℝ]
      homogeneousSubmodule (Fin 2) ℝ (a + b - 1) :=
    { toFun := fun uv ↦ ⟨uv.1.1 * f₁ + uv.2.1 * f₂, by
        rw [mem_homogeneousSubmodule]
        have h1 : (uv.1.1 * f₁).IsHomogeneous (a + b - 1) := by
          have := ((mem_homogeneousSubmodule _ _).mp uv.1.2).mul hf₁_hom
          rwa [show b - 1 + a = a + b - 1 by lia] at this
        have h2 : (uv.2.1 * f₂).IsHomogeneous (a + b - 1) := by
          have := ((mem_homogeneousSubmodule _ _).mp uv.2.2).mul hf₂_hom
          rwa [show a - 1 + b = a + b - 1 by lia] at this
        exact h1.add h2⟩
      map_add' := fun uv₁ uv₂ ↦ Subtype.ext (by
        change (uv₁.1.1 + uv₂.1.1) * f₁ + (uv₁.2.1 + uv₂.2.1) * f₂ =
          (uv₁.1.1 * f₁ + uv₁.2.1 * f₂) + (uv₂.1.1 * f₁ + uv₂.2.1 * f₂)
        ring)
      map_smul' := fun c uv ↦ Subtype.ext (by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
          smul_eq_C_mul]
        ring) }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have huv0 : u.1 * f₁ + v.1 * f₂ = 0 := congrArg Subtype.val huv
    have hdvd : f₂ ∣ u.1 := hcop u.1 v.1 huv0
    have hu0 : u.1 = 0 := by
      by_contra hune
      obtain ⟨w, hw⟩ := hdvd
      obtain ⟨_, _, hsum⟩ :=
        isHomogeneous_of_mul_eq ((mem_homogeneousSubmodule _ _).mp u.2) hune hw.symm
      lia
    have hv0 : v.1 = 0 := by
      rw [hu0, zero_mul, zero_add] at huv0
      exact (mul_eq_zero.mp huv0).resolve_right hf₂_ne
    exact Prod.ext (Subtype.ext hu0) (Subtype.ext hv0)
  have : Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ (b - 1)) :=
    finite_homogeneousSubmodule (b - 1)
  have : Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ (a - 1)) :=
    finite_homogeneousSubmodule (a - 1)
  have : Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ (a + b - 1)) :=
    finite_homogeneousSubmodule (a + b - 1)
  have hfin : Module.finrank ℝ
      (homogeneousSubmodule (Fin 2) ℝ (b - 1) × homogeneousSubmodule (Fin 2) ℝ (a - 1)) =
      Module.finrank ℝ (homogeneousSubmodule (Fin 2) ℝ (a + b - 1)) := by
    rw [Module.finrank_prod, finrank_homogeneousSubmodule, finrank_homogeneousSubmodule,
      finrank_homogeneousSubmodule]
    lia
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΨ_inj
  have hdiff_hF : diffOp h F = 0 := by
    refine eq_zero_of_forall_fischerBilin_eq_zero (isHomogeneous_diffOp hh_hom hF (by lia))
      fun q hq ↦ ?_
    rw [← constantCoeff_diffOp_eq_fischerBilin]
    suffices hq0 : diffOp q (diffOp h F) = 0 by rw [hq0, map_zero]
    have hq_exp : q = ∑ p : Fin (d - r + 1), q.coeff (bivarDeg (d - r) p.1) •
        monomBasis (d - r) p := by
      have := congrArg Subtype.val ((monomEquiv (d - r)).apply_symm_apply
        ⟨q, (mem_homogeneousSubmodule _ _).mpr hq⟩)
      exact this.symm
    rw [hq_exp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    suffices hmon : diffOp (monomBasis (d - r) p) (diffOp h F) = 0 by rw [hmon, smul_zero]
    have hab_le : a + b - 1 ≤ d - r := by lia
    let s₀ : ℕ := min p.1 (a + b - 1)
    let p_lo : MvPolynomial (Fin 2) ℝ := X 0 ^ s₀ * X 1 ^ (a + b - 1 - s₀)
    let w_hi : MvPolynomial (Fin 2) ℝ :=
      X 0 ^ (p.1 - s₀) * X 1 ^ ((d - r - p.1) - (a + b - 1 - s₀))
    have hsplit : monomBasis (d - r) p = w_hi * p_lo := by
      have hp_le : p.1 ≤ d - r := by lia
      have h1 : (p.1 - s₀) + s₀ = p.1 := by lia
      have h2 : ((d - r - p.1) - (a + b - 1 - s₀)) + (a + b - 1 - s₀) = d - r - p.1 := by lia
      rw [monomBasis_def]
      dsimp only [w_hi, p_lo]
      symm
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, h1, h2]
    have hp_lo_hom : p_lo.IsHomogeneous (a + b - 1) := by
      have h1 : (X 0 ^ s₀ : MvPolynomial (Fin 2) ℝ).IsHomogeneous s₀ := by
        simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow s₀
      have h2 : (X 1 ^ (a + b - 1 - s₀) : MvPolynomial (Fin 2) ℝ).IsHomogeneous
          (a + b - 1 - s₀) := by
        simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow (a + b - 1 - s₀)
      simpa [p_lo, show s₀ + (a + b - 1 - s₀) = a + b - 1 by lia] using h1.mul h2
    obtain ⟨⟨u, v⟩, huv⟩ := hΨ_surj ⟨p_lo, (mem_homogeneousSubmodule _ _).mpr hp_lo_hom⟩
    have hp_eq : u.1 * f₁ + v.1 * f₂ = p_lo := congrArg Subtype.val huv
    have hp_ann : diffOp p_lo (diffOp h F) = 0 := by
      rw [← hp_eq, map_add, LinearMap.add_apply]
      have h1 : diffOp (u.1 * f₁) (diffOp h F) = 0 := by
        rw [← mul_apply_eq_comp, ← diffOp_mul, mul_assoc, mul_comm f₁ h, ← hf₁,
          diffOp_mul, mul_apply_eq_comp, hdiff₀, map_zero]
      have h2 : diffOp (v.1 * f₂) (diffOp h F) = 0 := by
        rw [← mul_apply_eq_comp, ← diffOp_mul, mul_assoc, mul_comm f₂ h, ← hf₂,
          diffOp_mul, mul_apply_eq_comp, hdiff₂, map_zero]
      rw [h1, h2, add_zero]
    rw [hsplit, diffOp_mul, mul_apply_eq_comp, hp_ann, map_zero]
  exact hmin r (by lia) h hh_ne hh_hom hdiff_hF

private lemma finrank_apolarPiece_structure {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ d / 2 + 1 ∧
      (∀ k < m, Module.finrank ℝ (apolarPiece F k) = k + 1) ∧
      (∀ k, m ≤ k → k ≤ d - m → Module.finrank ℝ (apolarPiece F k) = m) ∧
      spernerNumber d F = m := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ g : MvPolynomial (Fin 2) ℝ, g ≠ 0 ∧ g.IsHomogeneous k ∧ diffOp g F = 0
  have hP_ex : ∃ k, P k := by
    refine ⟨d + 1, X 0 ^ (d + 1), pow_ne_zero _ (X_ne_zero 0), ?_, ?_⟩
    · simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow (d + 1)
    · exact diffOp_eq_zero_of_lt (by simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow (d + 1))
        hF (by lia)
  set m : ℕ := Nat.find hP_ex
  obtain ⟨g₀, hg₀_ne, hg₀_hom, hg₀_diff⟩ := Nat.find_spec hP_ex
  change g₀.IsHomogeneous m at hg₀_hom
  have hmin : ∀ r < m, ∀ h : MvPolynomial (Fin 2) ℝ, h ≠ 0 → h.IsHomogeneous r → diffOp h F ≠ 0 :=
    fun r hr h hh hhom hdiff ↦ Nat.find_min hP_ex hr ⟨h, hh, hhom, hdiff⟩
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by lia
    rw [hm_eq] at hg₀_hom
    have hdeg0 : g₀.totalDegree = 0 := hg₀_hom.totalDegree hg₀_ne
    have hg₀_C : g₀ = C (constantCoeff g₀) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : constantCoeff g₀ ≠ 0 := fun h0 ↦ hg₀_ne (by rw [hg₀_C, h0, map_zero])
    rw [hg₀_C, diffOp_C, LinearMap.smul_apply, one_apply_eq_self, smul_eq_zero] at hg₀_diff
    exact hF0 (hg₀_diff.resolve_left hc_ne)
  have hm2 : m ≤ d / 2 + 1 := by
    refine Nat.find_min' hP_ex ?_
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨X 0, X_ne_zero 0, isHomogeneous_X ℝ 0,
        diffOp_eq_zero_of_lt (isHomogeneous_X ℝ 0) hF (by lia)⟩
    · have hk_le : d / 2 + 1 ≤ d := by lia
      have : Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ (d - (d / 2 + 1))) :=
        finite_homogeneousSubmodule (d - (d / 2 + 1))
      let D := diffOpHomogMap hF hk_le
      have hlt : Module.finrank ℝ (homogeneousSubmodule (Fin 2) ℝ (d - (d / 2 + 1))) <
          Module.finrank ℝ (homogeneousSubmodule (Fin 2) ℝ (d / 2 + 1)) := by
        rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule]
        lia
      have hker_ne : LinearMap.ker D ≠ ⊥ := by
        intro hbot
        have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        lia
      obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨g.1, fun h0 ↦ hg_ne (Subtype.ext h0),
        (mem_homogeneousSubmodule _ _).mp g.2, congrArg Subtype.val hg_mem⟩
  have hlt_m : ∀ k < m, Module.finrank ℝ (apolarPiece F k) = k + 1 := by
    intro k hk
    let Q : homogeneousSubmodule (Fin 2) ℝ k →ₗ[ℝ] ApolarAlg F :=
      (apolarMk F).toLinearMap.comp (homogeneousSubmodule (Fin 2) ℝ k).subtype
    have hrangeQ : LinearMap.range Q = apolarPiece F k := by
      ext α; simp [Q, apolarPiece_def, LinearMap.mem_range, Submodule.mem_map]
    have hQ_inj : Function.Injective Q := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      by_contra hne
      have hdiff : diffOp g.1 F = 0 := apolarMk_eq_zero_iff.mp hg
      exact hmin k hk g.1 (fun h0 ↦ hne (Subtype.ext h0))
        ((mem_homogeneousSubmodule k _).mp g.2) hdiff
    rw [← hrangeQ, LinearMap.finrank_range_of_inj hQ_inj, finrank_homogeneousSubmodule]
  have hmid : ∀ k, m ≤ k → k ≤ d - m → Module.finrank ℝ (apolarPiece F k) = m := by
    intro k hmk hkdm
    have : Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ k) := finite_homogeneousSubmodule k
    let Q : homogeneousSubmodule (Fin 2) ℝ k →ₗ[ℝ] ApolarAlg F :=
      (apolarMk F).toLinearMap.comp (homogeneousSubmodule (Fin 2) ℝ k).subtype
    have hrangeQ : LinearMap.range Q = apolarPiece F k := by
      ext α; simp [Q, apolarPiece_def, LinearMap.mem_range, Submodule.mem_map]
    let μ : homogeneousSubmodule (Fin 2) ℝ (k - m) →ₗ[ℝ] LinearMap.ker Q :=
      { toFun := fun q ↦ ⟨⟨g₀ * q.1, by
          rw [mem_homogeneousSubmodule]
          have := hg₀_hom.mul ((mem_homogeneousSubmodule _ _).mp q.2)
          rwa [show m + (k - m) = k by lia] at this⟩, by
          simp only [LinearMap.mem_ker, Q, LinearMap.comp_apply, Submodule.coe_subtype,
            AlgHom.toLinearMap_apply, apolarMk_eq_zero_iff]
          rw [mul_comm, diffOp_mul, mul_apply_eq_comp, hg₀_diff, map_zero]⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext (Subtype.ext (by
          change g₀ * (q₁.1 + q₂.1) = g₀ * q₁.1 + g₀ * q₂.1
          ring))
        map_smul' := fun c q ↦ Subtype.ext (Subtype.ext (by
          simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_C_mul]; ring)) }
    have hμ_inj : Function.Injective μ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      have h0 : g₀ * q.1 = 0 := congrArg (fun x ↦ x.1.1) hq
      exact Subtype.ext ((mul_eq_zero.mp h0).resolve_left hg₀_ne)
    have hμ_surj : Function.Surjective μ := by
      rintro ⟨⟨g₂, hg₂_mem⟩, hg₂_ker⟩
      have hg₂_hom : g₂.IsHomogeneous k := (mem_homogeneousSubmodule k _).mp hg₂_mem
      have hg₂_diff : diffOp g₂ F = 0 := apolarMk_eq_zero_iff.mp hg₂_ker
      by_cases hg₂0 : g₂ = 0
      · refine ⟨0, Subtype.ext (Subtype.ext ?_)⟩
        simp [μ, hg₂0]
      · obtain ⟨q, hq⟩ := dvd_of_homog_ann hF hg₀_ne hg₀_hom hg₀_diff hmin hmk (by lia)
          hg₂_hom hg₂_diff
        obtain ⟨_, hq_hom, hdeg_sum⟩ := isHomogeneous_of_mul_eq hg₂_hom hg₂0 hq.symm
        have hg₀_deg : g₀.totalDegree = m := hg₀_hom.totalDegree hg₀_ne
        have hq_hom' : q.IsHomogeneous (k - m) := by
          rwa [show q.totalDegree = k - m by lia] at hq_hom
        exact ⟨⟨q, (mem_homogeneousSubmodule _ _).mpr hq_hom'⟩,
          Subtype.ext (Subtype.ext hq.symm)⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker Q) = k - m + 1 := by
      rw [← (LinearEquiv.ofBijective μ ⟨hμ_inj, hμ_surj⟩).finrank_eq, finrank_homogeneousSubmodule]
    have hrn := LinearMap.finrank_range_add_finrank_ker Q
    rw [hrangeQ, hker_dim, finrank_homogeneousSubmodule] at hrn
    lia
  have hsperner : spernerNumber d F = m := by
    apply le_antisymm
    · rw [spernerNumber_def, Finset.sup_le_iff]
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h1 : k < m
      · rw [hlt_m k h1]; lia
      · by_cases h2 : k ≤ d - m
        · rw [hmid k (by lia) h2]
        · rw [← finrank_apolarPiece_symm hF hkd, hlt_m (d - k) (by lia)]; lia
    · have hle := finrank_apolarPiece_le_spernerNumber (d := d) (k := m - 1) F (by lia)
      rw [hlt_m (m - 1) (by lia)] at hle
      lia
  exact ⟨m, hm1, hm2, hlt_m, hmid, hsperner⟩

theorem spernerNumber_eq_zero_iff {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} :
    spernerNumber d F = 0 ↔ F = 0 := by
  constructor
  · intro hs
    have hle := finrank_apolarPiece_le_spernerNumber (d := d) (k := 0) F (Nat.zero_le d)
    rw [hs] at hle
    have h0 : Module.finrank ℝ (apolarPiece F 0) = 0 := Nat.eq_zero_of_le_zero hle
    have : Module.Finite ℝ (homogeneousSubmodule (Fin 2) ℝ 0) :=
      finite_homogeneousSubmodule 0
    have : Module.Finite ℝ (apolarPiece F 0) := by
      rw [apolarPiece_def]
      exact Module.Finite.map _ _
    have hbot : apolarPiece F 0 = ⊥ := Submodule.finrank_eq_zero.mp h0
    have h1 : apolarMk F 1 ∈ apolarPiece F 0 :=
      mem_apolarPiece_iff.mpr ⟨1, isHomogeneous_one (Fin 2) ℝ, rfl⟩
    rw [hbot, Submodule.mem_bot, apolarMk_eq_zero_iff, map_one, one_apply_eq_self] at h1
    exact h1
  · rintro rfl
    rw [spernerNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ ↦ ?_)
    have hbot : apolarPiece (0 : MvPolynomial (Fin 2) ℝ) k = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro α hα
      obtain ⟨g, _, rfl⟩ := mem_apolarPiece_iff.mp hα
      exact apolarMk_eq_zero_iff.mpr (by simp)
    rw [hbot, finrank_bot]

theorem spernerNumber_le_half_add_one {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) :
    spernerNumber d F ≤ d / 2 + 1 := by
  by_cases hF0 : F = 0
  · subst hF0
    rw [spernerNumber_eq_zero_iff.mpr rfl]
    exact Nat.zero_le _
  · obtain ⟨m, _, hm2, _, _, hs⟩ := finrank_apolarPiece_structure hF hF0
    lia

theorem finrank_apolarPiece_eq_min_spernerNumber {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d / 2) :
    Module.finrank ℝ (apolarPiece F j) = min (j + 1) (spernerNumber d F) := by
  by_cases hF0 : F = 0
  · subst hF0
    rw [spernerNumber_eq_zero_iff.mpr rfl, Nat.min_zero]
    have hbot : apolarPiece (0 : MvPolynomial (Fin 2) ℝ) j = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro α hα
      obtain ⟨g, _, rfl⟩ := mem_apolarPiece_iff.mp hα
      exact apolarMk_eq_zero_iff.mpr (by simp)
    rw [hbot, finrank_bot]
  · obtain ⟨m, _, _, hlt_m, hmid, hs⟩ := finrank_apolarPiece_structure hF hF0
    rw [hs]
    by_cases hjm : j < m
    · rw [hlt_m j hjm, min_eq_left (by lia)]
    · rw [hmid j (by lia) (by lia), min_eq_right (by lia)]

theorem rank_toeplitzMatrix_eq_min_spernerNumber {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d / 2) :
    (toeplitzMatrix d j F).rank = min (j + 1) (spernerNumber d F) := by
  rw [← finrank_apolarPiece_eq_rank_toeplitzMatrix hF (by lia),
    finrank_apolarPiece_eq_min_spernerNumber hF hj]

theorem finrank_apolarPiece_eq_spernerNumber_of_ge {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hlo : spernerNumber d F ≤ j)
    (hhi : j ≤ d - spernerNumber d F) :
    Module.finrank ℝ (apolarPiece F j) = spernerNumber d F := by
  by_cases hF0 : F = 0
  · subst hF0
    rw [spernerNumber_eq_zero_iff.mpr rfl]
    have hbot : apolarPiece (0 : MvPolynomial (Fin 2) ℝ) j = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro α hα
      obtain ⟨g, _, rfl⟩ := mem_apolarPiece_iff.mp hα
      exact apolarMk_eq_zero_iff.mpr (by simp)
    rw [hbot, finrank_bot]
  · obtain ⟨m, _, _, _, hmid, hs⟩ := finrank_apolarPiece_structure hF hF0
    rw [hs] at hlo hhi ⊢
    exact hmid j hlo hhi

private lemma exists_strictMono_perm_of_embedding {k m : ℕ} (e : Fin k ↪ Fin m) :
    ∃ (I : Fin k → Fin m) (σ : Equiv.Perm (Fin k)), StrictMono I ∧ ∀ a, e a = I (σ a) := by
  let S : Finset (Fin m) := Finset.univ.image e
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  let I : Fin k ↪o Fin m := S.orderEmbOfFin hcard
  have hrange : ∀ a : Fin k, e a ∈ Set.range I := fun a ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  choose σ hσ using hrange
  have hσ_inj : Function.Injective σ := fun a b hab ↦
    e.injective (by rw [← hσ a, ← hσ b, hab])
  exact ⟨I, Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), I.strictMono,
    fun a ↦ (hσ a).symm⟩

theorem minor_eq_zero_of_rank_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : A.rank < k) (I : Fin k → Fin m) (J : Fin k → Fin n) :
    minor A I J = 0 := by
  rw [minor_def]
  by_contra hne
  have hfull : (A.submatrix I J).rank = k := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hne
  have hle : (A.submatrix I J).rank ≤ A.rank := Matrix.rank_submatrix_le A I J
  lia

theorem exists_maxMinor_ne_zero_of_rank_eq {r n : ℕ} (A : Matrix (Fin (r + 1)) (Fin n) ℝ)
    (hrank : A.rank = r + 1) :
    ∃ K : Fin (r + 1) → Fin n, StrictMono K ∧ maxMinor A K ≠ 0 := by
  obtain ⟨rEmb, cEmb, hdet⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq hrank.symm)
  obtain ⟨K, τ, hK_mono, hK_eq⟩ := exists_strictMono_perm_of_embedding cEmb
  let σ : Equiv.Perm (Fin (r + 1)) :=
    Equiv.ofBijective rEmb (Finite.injective_iff_bijective.mp rEmb.injective)
  have hsub : A.submatrix rEmb cEmb = ((A.submatrix id K).submatrix σ id).submatrix id τ := by
    ext a b
    simp [σ, hK_eq]
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Matrix.det_permute] at hdet
  refine ⟨K, hK_mono, fun hzero ↦ hdet ?_⟩
  rw [maxMinor_def] at hzero
  simp [hzero]

theorem rank_le_of_forall_minor_eq_zero {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ (I : Fin (r + 1) → Fin m) (J : Fin (r + 1) → Fin n),
      StrictMono I → StrictMono J → minor A I J = 0) :
    A.rank ≤ r := by
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro rEmb cEmb
  obtain ⟨I, σ, hI_mono, hI_eq⟩ := exists_strictMono_perm_of_embedding rEmb
  obtain ⟨J, τ, hJ_mono, hJ_eq⟩ := exists_strictMono_perm_of_embedding cEmb
  have hsub : A.submatrix rEmb cEmb = ((A.submatrix I J).submatrix σ id).submatrix id τ := by
    ext a b
    simp [hI_eq, hJ_eq]
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Matrix.det_permute]
  have hzero := h I J hI_mono hJ_mono
  rw [minor_def] at hzero
  simp [hzero]

theorem isTotallyPositive_toeplitzMatrix_sperner_iff {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hs1 : 1 ≤ spernerNumber d F) (hs2 : spernerNumber d F ≤ d / 2) :
    (toeplitzMatrix d (spernerNumber d F - 1) F).IsTotallyPositive ↔
      ∀ j, spernerNumber d F ≤ j → j ≤ d / 2 →
        (toeplitzMatrix d j F).IsTotallyPositiveOfOrder (spernerNumber d F) ∧
        (toeplitzMatrix d j F).IsTotallyNonnegRect := by
  set s := spernerNumber d F
  constructor
  · intro hTP j hjs hj2
    have hTPs : (toeplitzMatrix d j F).IsTotallyPositiveOfOrder s := by
      rw [Matrix.isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
      rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors] at hTP
      intro k hk i₀ j₀ hi₀ hj₀
      let M := (toeplitzMatrix d j F).contiguousSubmatrix k hi₀ hj₀
      have hM : IsConsecutiveSubmatrix (toeplitzMatrix d (s - 1) F) M :=
        (isConsecutiveSubmatrix_toeplitzMatrix_le_iff F (by lia) hj2 (by lia) M).mpr
          ((isConsecutiveSubmatrix_def _ _).mpr ⟨i₀, j₀, hi₀, hj₀, rfl⟩)
      obtain ⟨i₁, j₁, hi₁, hj₁, hMeq⟩ := (isConsecutiveSubmatrix_def _ _).mp hM
      simpa only [M, hMeq] using hTP hi₁ hj₁
    refine ⟨hTPs, fun k rows cols hrows hcols ↦ ?_⟩
    by_cases hks : k ≤ s
    · exact (hTPs hks hrows hcols).le
    · have hrank : (toeplitzMatrix d j F).rank < k := by
        rw [rank_toeplitzMatrix_eq_min_spernerNumber hF hj2]
        lia
      have hzero := minor_eq_zero_of_rank_lt (toeplitzMatrix d j F) hrank rows cols
      rw [minor_def] at hzero
      rw [hzero]
  · intro hall
    have hTPs : (toeplitzMatrix d s F).IsTotallyPositiveOfOrder s := (hall s le_rfl hs2).1
    rw [Matrix.isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder] at hTPs
    rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors]
    intro k i₀ j₀ hi₀ hj₀
    have hk_le : k ≤ (s - 1) + 1 := by lia
    have hks : k ≤ s := by lia
    let M := (toeplitzMatrix d (s - 1) F).contiguousSubmatrix k hi₀ hj₀
    have hM : IsConsecutiveSubmatrix (toeplitzMatrix d s F) M :=
      (isConsecutiveSubmatrix_toeplitzMatrix_le_iff F (by lia) hs2 hk_le M).mp
        ((isConsecutiveSubmatrix_def _ _).mpr ⟨i₀, j₀, hi₀, hj₀, rfl⟩)
    obtain ⟨i₁, j₁, hi₁, hj₁, hMeq⟩ := (isConsecutiveSubmatrix_def _ _).mp hM
    simpa only [M, hMeq] using hTPs hks hi₁ hj₁

theorem isHomogeneous_pderiv {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (a : Fin 2) :
    (pderiv a F).IsHomogeneous (d - 1) :=
  hF.pderiv

theorem eq_zero_of_pderiv_eq_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hd : 1 ≤ d) (h0 : pderiv 0 F = 0) (h1 : pderiv 1 F = 0) :
    F = 0 := by
  have heuler := hF.sum_X_mul_pderiv
  rw [Fin.sum_univ_two, h0, h1, mul_zero, mul_zero, add_zero,
    ← Nat.cast_smul_eq_nsmul ℝ] at heuler
  exact (smul_eq_zero.mp heuler.symm).resolve_left (Nat.cast_ne_zero.mpr (by lia))

theorem toeplitzMatrix_pderiv_zero_eq_smul_submatrix {d i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hi : i < d) :
    toeplitzMatrix (d - 1) i (pderiv 0 F) =
      (d : ℝ) • (toeplitzMatrix d i F).submatrix id (fun q ↦ ⟨q.1 + 1, by lia⟩) := by
  ext p q
  simp only [toeplitzMatrix_apply, Matrix.smul_apply, submatrix_apply, id_eq, smul_eq_mul]
  rw [normCoeffNat_pderiv_zero F (by lia) (by lia)]
  congr 2
  lia

theorem toeplitzMatrix_pderiv_one_eq_smul_submatrix {d i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hi : i < d) :
    toeplitzMatrix (d - 1) i (pderiv 1 F) =
      (d : ℝ) • (toeplitzMatrix d i F).submatrix id (fun q ↦ ⟨q.1, by lia⟩) := by
  ext p q
  simp only [toeplitzMatrix_apply, Matrix.smul_apply, submatrix_apply, id_eq, smul_eq_mul]
  exact normCoeffNat_pderiv_one F (by lia) (by lia)

theorem toeplitzMatrix_pred_pderiv_zero_eq_smul_submatrix {d i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ d) :
    toeplitzMatrix (d - 1) (i - 1) (pderiv 0 F) =
      (d : ℝ) • (toeplitzMatrix d i F).submatrix
        (fun p ↦ ⟨p.1, by lia⟩) (fun q ↦ ⟨q.1, by lia⟩) := by
  ext p q
  simp only [toeplitzMatrix_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
  rw [normCoeffNat_pderiv_zero F (by lia) (by lia)]
  congr 2
  lia

theorem toeplitzMatrix_pred_pderiv_one_eq_smul_submatrix {d i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ d) :
    toeplitzMatrix (d - 1) (i - 1) (pderiv 1 F) =
      (d : ℝ) • (toeplitzMatrix d i F).submatrix
        (fun p ↦ ⟨p.1 + 1, by lia⟩) (fun q ↦ ⟨q.1, by lia⟩) := by
  ext p q
  simp only [toeplitzMatrix_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
  rw [normCoeffNat_pderiv_one F (by lia) (by lia)]
  congr 2
  lia

private lemma isTotallyNonnegRect_smul {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegRect) :
    (c • A).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  have hsub : (c • A).submatrix rows cols = c • A.submatrix rows cols := rfl
  rw [hsub, Matrix.det_smul, Fintype.card_fin]
  exact mul_nonneg (pow_nonneg hc k) (hA hrows hcols)

theorem isTotallyNonnegRect_toeplitzMatrix_pderiv_zero {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hi : i < d) (hTN : (toeplitzMatrix d i F).IsTotallyNonnegRect) :
    (toeplitzMatrix (d - 1) i (pderiv 0 F)).IsTotallyNonnegRect := by
  rw [toeplitzMatrix_pderiv_zero_eq_smul_submatrix F hi]
  exact isTotallyNonnegRect_smul (Nat.cast_nonneg d)
    (hTN.submatrix strictMono_id fun a b hab ↦ by change a.1 + 1 < b.1 + 1; lia)

theorem isTotallyNonnegRect_toeplitzMatrix_pderiv_one {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hi : i < d) (hTN : (toeplitzMatrix d i F).IsTotallyNonnegRect) :
    (toeplitzMatrix (d - 1) i (pderiv 1 F)).IsTotallyNonnegRect := by
  rw [toeplitzMatrix_pderiv_one_eq_smul_submatrix F hi]
  exact isTotallyNonnegRect_smul (Nat.cast_nonneg d)
    (hTN.submatrix strictMono_id fun a b hab ↦ by change a.1 < b.1; exact hab)

theorem isTotallyNonnegRect_toeplitzMatrix_pred_pderiv_zero {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ d) (hTN : (toeplitzMatrix d i F).IsTotallyNonnegRect) :
    (toeplitzMatrix (d - 1) (i - 1) (pderiv 0 F)).IsTotallyNonnegRect := by
  rw [toeplitzMatrix_pred_pderiv_zero_eq_smul_submatrix F hi1 hi2]
  exact isTotallyNonnegRect_smul (Nat.cast_nonneg d)
    (hTN.submatrix (fun a b hab ↦ by change a.1 < b.1; exact hab)
      (fun a b hab ↦ by change a.1 < b.1; exact hab))

theorem isTotallyNonnegRect_toeplitzMatrix_pred_pderiv_one {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ d) (hTN : (toeplitzMatrix d i F).IsTotallyNonnegRect) :
    (toeplitzMatrix (d - 1) (i - 1) (pderiv 1 F)).IsTotallyNonnegRect := by
  rw [toeplitzMatrix_pred_pderiv_one_eq_smul_submatrix F hi1 hi2]
  exact isTotallyNonnegRect_smul (Nat.cast_nonneg d)
    (hTN.submatrix (fun a b hab ↦ by change a.1 + 1 < b.1 + 1; lia)
      (fun a b hab ↦ by change a.1 < b.1; exact hab))

theorem maxMinor_toeplitzMatrix_eq_div_pderiv_one {d j : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hj : j < d) (K : Fin (j + 1) → Fin (d - j + 1)) (hK : ∀ q, (K q).1 ≤ d - 1 - j) :
    maxMinor (toeplitzMatrix d j F) K =
      (1 / (d : ℝ) ^ (j + 1)) *
        maxMinor (toeplitzMatrix (d - 1) j (pderiv 1 F))
          (fun q ↦ ⟨(K q).1, by have := hK q; lia⟩) := by
  rw [maxMinor_def, maxMinor_def, toeplitzMatrix_pderiv_one_eq_smul_submatrix F hj]
  have hsub : ((d : ℝ) • (toeplitzMatrix d j F).submatrix id
      (fun q : Fin (d - 1 - j + 1) ↦ (⟨q.1, by lia⟩ : Fin (d - j + 1)))).submatrix
      id (fun q ↦ ⟨(K q).1, by have := hK q; lia⟩) =
      (d : ℝ) • (toeplitzMatrix d j F).submatrix id K := by
    ext p q
    simp
  rw [hsub, Matrix.det_smul, Fintype.card_fin]
  have hd : (d : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by lia))
  field_simp [hd]

end RealRooted.BinaryLorentzian
