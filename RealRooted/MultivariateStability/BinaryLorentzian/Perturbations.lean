module

public import RealRooted.MultivariateStability.BinaryLorentzian.Basic

import RealRooted.MultivariateStability.BinaryLorentzian.ToeplitzFundamentals
import RealRooted.MultivariateStability.BinaryLorentzian.MixedHessians
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Higher Lorentzian binary forms: Perturbations

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/Perturbations.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace RealRooted.BinaryLorentzian

open MvPolynomial Finset Matrix

private lemma tendsto_normCoeffNat {d : ℕ} {Fn : ℕ → MvPolynomial (Fin 2) ℝ}
    {F : MvPolynomial (Fin 2) ℝ} (hFn : ∀ n, (Fn n).IsHomogeneous d) (hF : F.IsHomogeneous d)
    (hlim : ∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m))) (k : ℕ) :
    Filter.Tendsto (fun n ↦ normCoeffNat d (Fn n) k) Filter.atTop (nhds (normCoeffNat d F k)) := by
  have hnorm := (tendsto_coeff_iff_tendsto_normCoeff hFn hF).mp hlim
  by_cases hk : k ≤ d
  · simpa only [normCoeff_def] using hnorm ⟨k, Nat.lt_succ_of_le hk⟩
  · simp only [normCoeffNat_of_gt _ (Nat.lt_of_not_ge hk)]; exact tendsto_const_nhds

private lemma tendsto_finset_sum_atTop {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma tendsto_finset_prod_atTop {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (mem_insert_self i s)).mul (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

theorem isTotallyNonnegRect_toeplitzMatrix_of_tendsto {d j : ℕ}
    {Fn : ℕ → MvPolynomial (Fin 2) ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hFn : ∀ n, (Fn n).IsHomogeneous d) (hF : F.IsHomogeneous d)
    (hlim : ∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m)))
    (hTN : ∀ n, (toeplitzMatrix d j (Fn n)).IsTotallyNonnegRect) :
    (toeplitzMatrix d j F).IsTotallyNonnegRect := by
  have hnorm := tendsto_normCoeffNat hFn hF hlim
  rw [Matrix.isTotallyNonnegRect_def]; intro k rows cols hrows hcols
  have hdet : Filter.Tendsto (fun n ↦ ((toeplitzMatrix d j (Fn n)).submatrix rows cols).det)
      Filter.atTop (nhds (((toeplitzMatrix d j F).submatrix rows cols).det)) := by
    simp only [Matrix.det_apply]
    refine tendsto_finset_sum_atTop _ fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    exact Filter.Tendsto.const_mul _ (tendsto_finset_prod_atTop _ fun a _ ↦ by
      simp only [Matrix.submatrix_apply, toeplitzMatrix_apply]; exact hnorm _)
  exact ge_of_tendsto' hdet fun n ↦ hTN n hrows hcols

theorem isStronglyTotallyNonneg_of_tendsto {d i : ℕ}
    {Fn : ℕ → MvPolynomial (Fin 2) ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hFn : ∀ n, (Fn n).IsHomogeneous d) (hF : F.IsHomogeneous d)
    (hlim : ∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m)))
    (hSTN : ∀ n, IsStronglyTotallyNonneg d i (Fn n)) :
    IsStronglyTotallyNonneg d i F := by
  rw [isStronglyTotallyNonneg_def]
  exact fun j hji ↦ isTotallyNonnegRect_toeplitzMatrix_of_tendsto hFn hF hlim
    fun n ↦ (isStronglyTotallyNonneg_def d i (Fn n)).mp (hSTN n) j hji

theorem isHigherLorentzian_of_tendsto {d i : ℕ}
    {Gn : ℕ → MvPolynomial (Fin 2) ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hGn : ∀ n, IsHigherLorentzian d i (Gn n))
    (hlim : ∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Gn n).coeff m) Filter.atTop (nhds (F.coeff m))) :
    IsHigherLorentzian d i F := by
  have hGn_hom : ∀ n, (Gn n).IsHomogeneous d :=
    fun n ↦ ((isHigherLorentzian_def d i _).mp (hGn n)).1
  have hnormG := (tendsto_coeff_iff_tendsto_normCoeff hGn_hom hF).mp hlim
  have hex : ∀ k : ℕ, ∃ H : MvPolynomial (Fin 2) ℝ, IsStrictlyHigherLorentzian d i H ∧
      ∀ r : Fin (d + 1), dist (normCoeff d H r) (normCoeff d F r) < 1 / ((k : ℝ) + 1) := by
    intro k; let ε : ℝ := 1 / (2 * ((k : ℝ) + 1)); have hε : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := (Filter.eventually_all.mpr fun r ↦
      Metric.tendsto_nhds.mp (hnormG r) ε hε).exists
    obtain ⟨_, Hn, hHn_strict, hHn_lim⟩ := (isHigherLorentzian_def d i (Gn N)).mp (hGn N)
    have hnormH := (tendsto_coeff_iff_tendsto_normCoeff
      (fun m ↦ ((isStrictlyHigherLorentzian_def d i (Hn m)).mp (hHn_strict m)).1) (hGn_hom N)).mp
      hHn_lim
    obtain ⟨M, hM⟩ := (Filter.eventually_all.mpr fun r ↦
      Metric.tendsto_nhds.mp (hnormH r) ε hε).exists
    refine ⟨Hn M, hHn_strict M, fun r ↦ ?_⟩
    have htri := dist_triangle (normCoeff d (Hn M) r) (normCoeff d (Gn N) r) (normCoeff d F r)
    have hsum : ε + ε = 1 / ((k : ℝ) + 1) := by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp [ε]; field_simp; ring
    linarith [hM r, hN r]
  choose Fn hFn_strict hFn_dist using hex
  rw [isHigherLorentzian_def]
  refine ⟨hF, Fn, hFn_strict, (tendsto_coeff_iff_tendsto_normCoeff
    (fun k ↦ ((isStrictlyHigherLorentzian_def d i (Fn k)).mp (hFn_strict k)).1) hF).mpr fun r ↦ ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hFn_dist k r).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_exists_maxMinor_pos
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hr : 2 * r ≤ d)
    (hTN : (toeplitzMatrix d r F).IsTotallyNonnegRect)
    (hex : ∃ K : Fin (r + 1) → Fin (d - r + 1),
      StrictMono K ∧ 0 < maxMinor (toeplitzMatrix d r F) K)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 < x s ∧ 0 < y s) :
    0 < (permutedMixedHessian d r F x y).det := by
  obtain ⟨K, hK, hKpos⟩ := hex
  rw [det_permutedMixedHessian_eq_sum_maxMinor F hr x y]
  refine mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _) ?_
  let s₀ : Finset (Fin (d - r + 1)) := Finset.univ.image K
  have hs₀ : s₀.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hK.injective, Finset.card_fin]
  have hK_eq : ⇑(s₀.orderEmbOfFin hs₀) = K :=
    (Finset.orderEmbOfFin_unique hs₀ (fun q ↦ mem_image_of_mem K (mem_univ q)) hK).symm
  let S₀ : {s : Finset (Fin (d - r + 1)) // s.card = r + 1} := ⟨s₀, hs₀⟩
  have hterm_pos : 0 < maxMinor (toeplitzMatrix d r F) (S₀.1.orderEmbOfFin S₀.2) *
      minor (weightedPathMat x y)
        (fun q ↦ (S₀.1.orderEmbOfFin S₀.2 q).1 + r) (fun q ↦ r + q.1) := by
    dsimp only [S₀]; rw [hK_eq]; exact mul_pos hKpos (minor_weightedPathMat_pos_of_pos hr hxy hK)
  refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun
      (S : {s : Finset (Fin (d - r + 1)) // s.card = r + 1}) ↦
    maxMinor (toeplitzMatrix d r F) (S.1.orderEmbOfFin S.2) *
      minor (weightedPathMat x y)
        (fun q ↦ (S.1.orderEmbOfFin S.2 q).1 + r) (fun q ↦ r + q.1))
    (fun S _ ↦ ?_) (mem_univ S₀))
  have hSm := (S.1.orderEmbOfFin S.2).strictMono
  have hmax_nn : 0 ≤ maxMinor (toeplitzMatrix d r F) (S.1.orderEmbOfFin S.2) := by
    rw [maxMinor_def]; exact hTN strictMono_id hSm
  exact mul_nonneg hmax_nn (minor_weightedPathMat_pos_of_pos hr hxy hSm).le

/-- coneContract; adapted from `Papers.arxiv_2602_09976.Perturbations`. -/
noncomputable def coneContract (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![X 0 + C t * X 1, C t * X 0 + X 1] F

theorem coneContract_def (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    coneContract t F = MvPolynomial.aeval ![X 0 + C t * X 1, C t * X 0 + X 1] F := by rfl

@[simp] theorem coneContract_C (t r : ℝ) : coneContract t (C r) = C r := MvPolynomial.aeval_C _ r
@[simp] theorem coneContract_X_zero (t : ℝ) : coneContract t (X 0) = X 0 + C t * X 1 := by
  simp [coneContract_def]
@[simp] theorem coneContract_X_one (t : ℝ) : coneContract t (X 1) = C t * X 0 + X 1 := by
  simp [coneContract_def]
@[simp] theorem coneContract_zero (t : ℝ) : coneContract t 0 = 0 := map_zero _
@[simp] theorem coneContract_one (t : ℝ) : coneContract t 1 = 1 := map_one _
@[simp] theorem coneContract_add (t : ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    coneContract t (P + Q) = coneContract t P + coneContract t Q := map_add _ P Q
@[simp] theorem coneContract_sub (t : ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    coneContract t (P - Q) = coneContract t P - coneContract t Q := map_sub _ P Q
@[simp] theorem coneContract_mul (t : ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    coneContract t (P * Q) = coneContract t P * coneContract t Q := map_mul _ P Q
@[simp] theorem coneContract_pow (t : ℝ) (P : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    coneContract t (P ^ n) = (coneContract t P) ^ n := map_pow _ P n
@[simp] theorem coneContract_smul (t c : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    coneContract t (c • P) = c • coneContract t P := AlgHom.map_smul_of_tower _ c P

@[simp] theorem coneContract_zero_param (F : MvPolynomial (Fin 2) ℝ) : coneContract 0 F = F :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩) :
    MvPolynomial.aeval ![X 0 + C (0 : ℝ) * X 1, C (0 : ℝ) * X 0 + X 1] =
      AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ)) F

private lemma isHomogeneous_aeval_of_linear {d : ℕ} (v : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (hv : ∀ i, (v i).IsHomogeneous 1) {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) :
    (MvPolynomial.aeval v F).IsHomogeneous d := by
  conv_lhs => rw [F.as_sum]; rw [map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : (Finsupp.weight 1) m = d := hF (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two]
  have h0 : ((v 0) ^ m 0).IsHomogeneous (m 0) := by simpa using (hv 0).pow (m 0)
  have h1 : ((v 1) ^ m 1).IsHomogeneous (m 1) := by simpa using (hv 1).pow (m 1)
  simpa [hdeg] using (isHomogeneous_C (Fin 2) (F.coeff m)).mul (h0.mul h1)

theorem isHomogeneous_coneContract {d : ℕ} (t : ℝ) {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) : (coneContract t F).IsHomogeneous d :=
  isHomogeneous_aeval_of_linear _ (Fin.forall_fin_two.mpr
    ⟨(isHomogeneous_X ℝ 0).add ((isHomogeneous_C (Fin 2) t).mul (isHomogeneous_X ℝ 1)),
     ((isHomogeneous_C (Fin 2) t).mul (isHomogeneous_X ℝ 0)).add (isHomogeneous_X ℝ 1)⟩) hF

@[simp] theorem constantCoeff_coneContract (t : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    constantCoeff (coneContract t P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | mul_X P i ihP => revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> simp [ihP]

private lemma pderiv_coneContract (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 (coneContract t F) = coneContract t (pderiv 0 F + t • pderiv 1 F) ∧
    pderiv 1 (coneContract t F) = coneContract t (t • pderiv 0 F + pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ =>
    exact ⟨by simp only [coneContract_add, map_add, smul_add, ihP.1, ihQ.1]; ring,
      by simp only [coneContract_add, map_add, smul_add, ihP.2, ihQ.2]; ring⟩
  | mul_X P i ihP =>
    have hX : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 1 ∧
        pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 0 ∧
        pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 ∧
        pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 1 :=
      ⟨pderiv_X_self 0, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), pderiv_X_self 1⟩
    revert i; rw [Fin.forall_fin_two]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [Derivation.leibniz, ihP.1, hX.1, hX.2.1, hX.2.2.1, smul_eq_C_mul]; ring
    · simp [Derivation.leibniz, ihP.2, hX.2.2.1, hX.2.2.2, hX.1, smul_eq_C_mul]; ring
    · simp [Derivation.leibniz, ihP.1, hX.1, hX.2.1, hX.2.2.2, smul_eq_C_mul]; ring
    · simp [Derivation.leibniz, ihP.2, hX.2.2.1, hX.2.2.2, hX.2.1, smul_eq_C_mul]; ring

theorem diffOp_coneContract (t : ℝ) (g F : MvPolynomial (Fin 2) ℝ) :
    diffOp g (coneContract t F) = coneContract t (diffOp (coneContract t g) F) := by
  induction g using MvPolynomial.induction_on generalizing F with
  | C r => simp
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | mul_X P i ihP =>
    revert i; rw [Fin.forall_fin_two]; constructor
    · simp [diffOp_mul, mul_apply_eq_comp, ← ihP, (pderiv_coneContract t F).1, smul_eq_C_mul]
    · simp [diffOp_mul, mul_apply_eq_comp, ← ihP, (pderiv_coneContract t F).2, smul_eq_C_mul]

/-- coneContractInv; adapted from `Papers.arxiv_2602_09976.Perturbations`. -/
noncomputable def coneContractInv (t : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval
    ![C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1), C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1)] P

theorem coneContractInv_def (t : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    coneContractInv t P = MvPolynomial.aeval
      ![C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1), C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1)] P := by
  rfl

private lemma C_inv_mul_one_sub_sq {t : ℝ} (ht : t ^ 2 ≠ 1) :
    C (1 / (1 - t ^ 2)) * ((1 : MvPolynomial (Fin 2) ℝ) - C t * C t) = 1 := by
  have hden : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [← map_one (C (σ := Fin 2)), ← map_mul C, ← map_sub C, ← map_mul C, ← sq,
    one_div_mul_cancel hden, map_one]

theorem coneContract_coneContractInv {t : ℝ} (ht : t ^ 2 ≠ 1) (P : MvPolynomial (Fin 2) ℝ) :
    coneContract t (coneContractInv t P) = P := by
  have hC := C_inv_mul_one_sub_sq ht
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) :
    (MvPolynomial.aeval ![X 0 + C t * X 1, C t * X 0 + X 1]).comp
      (MvPolynomial.aeval ![C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1),
        C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1)]) =
      AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ)) P
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val_zero, map_mul,
      aeval_C, algebraMap_eq, map_sub, Matrix.cons_val_one]
    rw [show C (1 / (1 - t ^ 2)) * (X 0 + C t * X 1 - C t * (C t * X 0 + X 1)) =
      (C (1 / (1 - t ^ 2)) * ((1 : MvPolynomial (Fin 2) ℝ) - C t * C t)) * X 0 by ring, hC, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val_one, map_mul,
      aeval_C, algebraMap_eq, map_add, map_neg, Matrix.cons_val_zero]
    rw [show C (1 / (1 - t ^ 2)) * (-C t * (X 0 + C t * X 1) + (C t * X 0 + X 1)) =
      (C (1 / (1 - t ^ 2)) * ((1 : MvPolynomial (Fin 2) ℝ) - C t * C t)) * X 1 by ring, hC, one_mul]

theorem coneContractInv_coneContract {t : ℝ} (ht : t ^ 2 ≠ 1) (P : MvPolynomial (Fin 2) ℝ) :
    coneContractInv t (coneContract t P) = P := by
  have hC := C_inv_mul_one_sub_sq ht
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) :
    (MvPolynomial.aeval ![C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1),
        C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1)]).comp
      (MvPolynomial.aeval ![X 0 + C t * X 1, C t * X 0 + X 1]) =
      AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ)) P
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add, map_mul, aeval_X, aeval_C,
      algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1) +
        C t * (C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1)) =
      (C (1 / (1 - t ^ 2)) * ((1 : MvPolynomial (Fin 2) ℝ) - C t * C t)) * X 0 by ring, hC, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add, map_mul, aeval_X, aeval_C,
      algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show C t * (C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1)) +
        C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1) =
      (C (1 / (1 - t ^ 2)) * ((1 : MvPolynomial (Fin 2) ℝ) - C t * C t)) * X 1 by ring, hC, one_mul]

theorem isHomogeneous_coneContractInv {d : ℕ} (t : ℝ) {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous d) : (coneContractInv t P).IsHomogeneous d := by
  refine isHomogeneous_aeval_of_linear _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) hP
  · have hm := (isHomogeneous_C (Fin 2) (1 / (1 - t ^ 2))).mul
      ((isHomogeneous_X ℝ 0).sub ((isHomogeneous_C (Fin 2) t).mul (isHomogeneous_X ℝ 1)))
    rwa [zero_add] at hm
  · have hneg : (-C t * X 0 : MvPolynomial (Fin 2) ℝ) = C (-t) * X 0 := by simp
    have hm := (isHomogeneous_C (Fin 2) (1 / (1 - t ^ 2))).mul
      (hneg ▸ ((isHomogeneous_C (Fin 2) (-t)).mul (isHomogeneous_X ℝ 0)).add (isHomogeneous_X ℝ 1))
    rwa [zero_add] at hm

theorem diffOp_coneContract_eq_zero_iff {t : ℝ} (ht : t ^ 2 ≠ 1)
    (g F : MvPolynomial (Fin 2) ℝ) :
    diffOp g (coneContract t F) = 0 ↔ diffOp (coneContract t g) F = 0 := by
  rw [diffOp_coneContract]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, coneContract_zero]⟩
  simpa [coneContractInv_coneContract ht, coneContractInv_def] using congrArg (coneContractInv t) h

private noncomputable def apolarConeToHom {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) : ApolarAlg (coneContract t F) →ₐ[ℝ] ApolarAlg F :=
  Ideal.Quotient.liftₐ (apolarAnnihilator (coneContract t F))
    ((apolarMk F).comp (MvPolynomial.aeval ![X 0 + C t * X 1, C t * X 0 + X 1]))
    (fun g hg ↦ apolarMk_eq_zero_iff.mpr
      ((diffOp_coneContract_eq_zero_iff ht g F).mp (mem_apolarAnnihilator_iff.mp hg)))

private noncomputable def apolarConeInvHom {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) : ApolarAlg F →ₐ[ℝ] ApolarAlg (coneContract t F) :=
  Ideal.Quotient.liftₐ (apolarAnnihilator F)
    ((apolarMk (coneContract t F)).comp
      (MvPolynomial.aeval ![C (1 / (1 - t ^ 2)) * (X 0 - C t * X 1),
        C (1 / (1 - t ^ 2)) * (-C t * X 0 + X 1)]))
    (fun g hg ↦ by
      rw [mem_apolarAnnihilator_iff] at hg
      rw [AlgHom.comp_apply, apolarMk_eq_zero_iff, diffOp_coneContract_eq_zero_iff ht]
      change diffOp (coneContract t (coneContractInv t g)) F = 0
      rwa [coneContract_coneContractInv ht])

/-- apolarEquivConeContract; adapted from `Papers.arxiv_2602_09976.Perturbations`. -/
noncomputable def apolarEquivConeContract {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) : ApolarAlg (coneContract t F) ≃ₐ[ℝ] ApolarAlg F :=
  AlgEquiv.ofAlgHom (apolarConeToHom ht F) (apolarConeInvHom ht F)
    (by
      ext α; obtain ⟨g, rfl⟩ := apolarMk_surjective F α
      rw [AlgHom.comp_apply, AlgHom.id_apply, apolarMk_def]
      change apolarConeToHom ht F (apolarMk (coneContract t F) (coneContractInv t g)) =
        Ideal.Quotient.mkₐ ℝ (apolarAnnihilator F) g
      rw [apolarMk_def]; change apolarMk F (coneContract t (coneContractInv t g)) = _
      rw [coneContract_coneContractInv ht, apolarMk_def])
    (by
      ext α; obtain ⟨g, rfl⟩ := apolarMk_surjective (coneContract t F) α
      rw [AlgHom.comp_apply, AlgHom.id_apply, apolarMk_def]
      change apolarConeInvHom ht F (apolarMk F (coneContract t g)) =
        Ideal.Quotient.mkₐ ℝ (apolarAnnihilator (coneContract t F)) g
      rw [apolarMk_def]
      change apolarMk (coneContract t F) (coneContractInv t (coneContract t g)) = _
      rw [coneContractInv_coneContract ht, apolarMk_def])

@[simp] theorem apolarEquivConeContract_apolarMk {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F g : MvPolynomial (Fin 2) ℝ) :
    apolarEquivConeContract ht F (apolarMk (coneContract t F) g) =
      apolarMk F (coneContract t g) := by rw [apolarMk_def]; rfl

@[simp] theorem apolarEquivConeContract_symm_apolarMk {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F g : MvPolynomial (Fin 2) ℝ) :
    (apolarEquivConeContract ht F).symm (apolarMk F g) =
      apolarMk (coneContract t F) (coneContractInv t g) := by rw [apolarMk_def]; rfl

@[simp] theorem apolarTrace_apolarEquivConeContract {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) (α : ApolarAlg (coneContract t F)) :
    apolarTrace F (apolarEquivConeContract ht F α) = apolarTrace (coneContract t F) α := by
  obtain ⟨g, rfl⟩ := apolarMk_surjective (coneContract t F) α
  rw [apolarEquivConeContract_apolarMk, apolarTrace_apolarMk, apolarTrace_apolarMk,
    diffOp_coneContract, constantCoeff_coneContract]

theorem mem_apolarPiece_apolarEquivConeContract_iff {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) {k : ℕ} {α : ApolarAlg (coneContract t F)} :
    apolarEquivConeContract ht F α ∈ apolarPiece F k ↔
      α ∈ apolarPiece (coneContract t F) k := by
  constructor
  · intro hα; obtain ⟨g, hg, hgeq⟩ := mem_apolarPiece_iff.mp hα
    refine mem_apolarPiece_iff.mpr ⟨coneContractInv t g, isHomogeneous_coneContractInv t hg, ?_⟩
    apply (apolarEquivConeContract ht F).injective
    rw [apolarEquivConeContract_apolarMk, coneContract_coneContractInv ht, hgeq]
  · intro hα; obtain ⟨g, hg, rfl⟩ := mem_apolarPiece_iff.mp hα
    exact mem_apolarPiece_iff.mpr ⟨coneContract t g, isHomogeneous_coneContract t hg,
      (apolarEquivConeContract_apolarMk ht F g).symm⟩

/-- apolarPieceEquivConeContract; adapted from `Papers.arxiv_2602_09976.Perturbations`. -/
noncomputable def apolarPieceEquivConeContract {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    apolarPiece (coneContract t F) k ≃ₗ[ℝ] apolarPiece F k where
  toFun x := ⟨apolarEquivConeContract ht F x.1,
    (mem_apolarPiece_apolarEquivConeContract_iff ht F).mpr x.2⟩
  map_add' x y := Subtype.ext (map_add (apolarEquivConeContract ht F) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (apolarEquivConeContract ht F) c x.1)
  invFun y := ⟨(apolarEquivConeContract ht F).symm y.1, by
    rw [← mem_apolarPiece_apolarEquivConeContract_iff ht F, AlgEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext ((apolarEquivConeContract ht F).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((apolarEquivConeContract ht F).apply_symm_apply y.1)

theorem spernerNumber_coneContract {d : ℕ} {t : ℝ} (ht : t ^ 2 ≠ 1)
    (F : MvPolynomial (Fin 2) ℝ) :
    spernerNumber d (coneContract t F) = spernerNumber d F := by
  rw [spernerNumber_def, spernerNumber_def]; congr 1; ext k
  exact (apolarPieceEquivConeContract ht F k).finrank_eq

theorem coneContract_mem_stdOpenCone {t : ℝ} (ht : 0 < t) {ℓ : MvPolynomial (Fin 2) ℝ}
    (hℓ : ℓ ∈ stdClosedCone) : coneContract t ℓ ∈ stdOpenCone := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_stdClosedCone_iff.mp hℓ
  rw [mem_stdOpenCone_iff]
  refine ⟨a + b * t, a * t + b, ?_, ?_, ?_⟩
  · rcases hab with h0 | h0 <;> [have := lt_of_le_of_ne ha h0.symm;
      have := lt_of_le_of_ne hb h0.symm] <;> nlinarith
  · rcases hab with h0 | h0 <;> [have := lt_of_le_of_ne ha h0.symm;
      have := lt_of_le_of_ne hb h0.symm] <;> nlinarith
  · simp; ring

private lemma coneContract_prod {ι : Type*} (t : ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) :
    coneContract t (∏ i ∈ s, f i) = ∏ i ∈ s, coneContract t (f i) := map_prod _ f s

theorem satisfiesMixedHRR_stdClosedCone_coneContract {d i : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) {F : MvPolynomial (Fin 2) ℝ}
    (hHR : SatisfiesMixedHRR d i F stdOpenCone) :
    SatisfiesMixedHRR d i (coneContract t F) stdClosedCone := by
  have ht : t ^ 2 ≠ 1 := by nlinarith
  rw [satisfiesMixedHRR_def] at hHR ⊢
  intro j hj ℓ₀ ℓ hℓ₀ hℓ α hα hprim hα_ne
  let e := apolarEquivConeContract ht F
  have heα_ne : e α ≠ 0 := fun h0 ↦ hα_ne (e.injective (h0.trans (map_zero e).symm))
  have hprim' : apolarMk F (coneContract t ℓ₀ * ∏ s, coneContract t (ℓ s)) * e α = 0 := by
    have hmap := congrArg e hprim
    rwa [map_mul, map_zero, apolarEquivConeContract_apolarMk, coneContract_mul,
      coneContract_prod] at hmap
  have hpos := hHR j hj (coneContract t ℓ₀) (fun s ↦ coneContract t (ℓ s))
    (coneContract_mem_stdOpenCone ht0 hℓ₀) (fun s ↦ coneContract_mem_stdOpenCone ht0 (hℓ s))
    (e α) ((mem_apolarPiece_apolarEquivConeContract_iff ht F).mpr hα) hprim' heα_ne
  have harg : apolarMk F (∏ s, coneContract t (ℓ s)) * e α * e α =
      e (apolarMk (coneContract t F) (∏ s, ℓ s) * α * α) := by
    simp only [e, map_mul, apolarEquivConeContract_apolarMk, coneContract_prod]
  rwa [harg, apolarTrace_apolarEquivConeContract] at hpos

private lemma continuous_coeff_coneContract (F : MvPolynomial (Fin 2) ℝ) :
    ∀ m : Fin 2 →₀ ℕ, Continuous fun x : ℝ ↦ (coneContract x F).coeff m := by
  induction F using MvPolynomial.induction_on with
  | C r => intro m; simp only [coneContract_C]; exact continuous_const
  | add P Q ihP ihQ =>
    intro m; simp only [coneContract_add, ← MvPolynomial.lcoeff_apply, map_add]
    exact (ihP m).add (ihQ m)
  | mul_X P i ihP =>
    have hmulX : ∀ m (j : Fin 2), Continuous fun x : ℝ ↦ (coneContract x P * X j).coeff m :=
      fun m j ↦ by
        simp only [coeff_mul_X']
        split_ifs <;> [exact ihP (m - Finsupp.single j 1); exact continuous_const]
    revert i; rw [Fin.forall_fin_two]; constructor <;> intro m
    · have hexp : ∀ x : ℝ, (coneContract x (P * X 0)).coeff m =
          (coneContract x P * X 0).coeff m + x * (coneContract x P * X 1).coeff m := fun x ↦ by
        rw [coneContract_mul, coneContract_X_zero, mul_add,
          show coneContract x P * (C x * X 1) = C x * (coneContract x P * X 1) by ring,
          ← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
          MvPolynomial.lcoeff_apply, coeff_C_mul]
      simp_rw [hexp]; exact (hmulX m 0).add (continuous_id.mul (hmulX m 1))
    · have hexp : ∀ x : ℝ, (coneContract x (P * X 1)).coeff m =
          x * (coneContract x P * X 0).coeff m + (coneContract x P * X 1).coeff m := fun x ↦ by
        rw [coneContract_mul, coneContract_X_one, mul_add,
          show coneContract x P * (C x * X 0) = C x * (coneContract x P * X 0) by ring,
          ← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
          MvPolynomial.lcoeff_apply, coeff_C_mul]
      simp_rw [hexp]; exact (continuous_id.mul (hmulX m 0)).add (hmulX m 1)

theorem tendsto_coeff_coneContract {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (F : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    Filter.Tendsto (fun n ↦ (coneContract (t n) F).coeff m) Filter.atTop (nhds (F.coeff m)) := by
  simpa only [Function.comp_def, coneContract_zero_param] using
    ((continuous_coeff_coneContract F m).tendsto 0).comp ht

/-- spernerPerturb; adapted from `Papers.arxiv_2602_09976.Perturbations`. -/
noncomputable def spernerPerturb (d s : ℕ) (u : ℝ) (G : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ := G + C ((-1 : ℝ) ^ s * u) * X 1 ^ d

theorem spernerPerturb_def (d s : ℕ) (u : ℝ) (G : MvPolynomial (Fin 2) ℝ) :
    spernerPerturb d s u G = G + C ((-1 : ℝ) ^ s * u) * X 1 ^ d := by rfl

@[simp] theorem spernerPerturb_zero (d s : ℕ) (G : MvPolynomial (Fin 2) ℝ) :
    spernerPerturb d s 0 G = G := by simp [spernerPerturb_def]

theorem isHomogeneous_spernerPerturb {d : ℕ} (s : ℕ) (u : ℝ) {G : MvPolynomial (Fin 2) ℝ}
    (hG : G.IsHomogeneous d) : (spernerPerturb d s u G).IsHomogeneous d := by
  rw [spernerPerturb_def]
  have hY : (X 1 ^ d : MvPolynomial (Fin 2) ℝ).IsHomogeneous d := by
    simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow d
  exact hG.add (by simpa using (isHomogeneous_C (Fin 2) ((-1 : ℝ) ^ s * u)).mul hY)

theorem tendsto_coeff_spernerPerturb (d s : ℕ) {u : ℕ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds 0))
    {Gn : ℕ → MvPolynomial (Fin 2) ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hG : ∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Gn n).coeff m) Filter.atTop (nhds (F.coeff m)))
    (m : Fin 2 →₀ ℕ) :
    Filter.Tendsto (fun n ↦ (spernerPerturb d s (u n) (Gn n)).coeff m)
      Filter.atTop (nhds (F.coeff m)) := by
  have hexp : ∀ n, (spernerPerturb d s (u n) (Gn n)).coeff m =
      (Gn n).coeff m + (-1 : ℝ) ^ s * u n * (X 1 ^ d : MvPolynomial (Fin 2) ℝ).coeff m :=
    fun n ↦ by
      rw [spernerPerturb_def, ← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, coeff_C_mul]
  simp_rw [hexp]
  have hp : Filter.Tendsto
      (fun n ↦ (-1 : ℝ) ^ s * u n * (X 1 ^ d : MvPolynomial (Fin 2) ℝ).coeff m)
      Filter.atTop (nhds 0) := by
    simpa using (hu.const_mul ((-1 : ℝ) ^ s)).mul_const ((X 1 ^ d : MvPolynomial (Fin 2) ℝ).coeff m)
  simpa using (hG m).add hp

theorem toeplitzMatrix_spernerPerturb_apply (d j s : ℕ) (u : ℝ) (G : MvPolynomial (Fin 2) ℝ)
    (p : Fin (j + 1)) (q : Fin (d - j + 1)) :
    toeplitzMatrix d j (spernerPerturb d s u G) p q =
      toeplitzMatrix d j G p q + if p = Fin.last j ∧ q = 0 then (-1 : ℝ) ^ s * u else 0 := by
  rw [spernerPerturb_def, toeplitzMatrix_apply, toeplitzMatrix_apply, normCoeffNat_add,
    normCoeffNat_C_mul, normCoeffNat_X_one_pow]
  have hp : p.1 ≤ j := Nat.lt_succ_iff.mp p.2
  have hcond : (j + q.1 - p.1 = 0) ↔ (p = Fin.last j ∧ q = 0) := by
    simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero]; lia
  by_cases h : p = Fin.last j ∧ q = 0
  · rw [hcond.mpr h]; simp [h]
  · simp [h, mt hcond.mp h]

theorem minor_toeplitzMatrix_spernerPerturb_of_ne {d j s k : ℕ} (hk : 1 ≤ k) (u : ℝ)
    (G : MvPolynomial (Fin 2) ℝ) {A : Fin k → Fin (j + 1)} {B : Fin k → Fin (d - j + 1)}
    (hA : StrictMono A) (hB : StrictMono B)
    (hne : A ⟨k - 1, by lia⟩ ≠ Fin.last j ∨ B ⟨0, by lia⟩ ≠ 0) :
    minor (toeplitzMatrix d j (spernerPerturb d s u G)) A B = minor (toeplitzMatrix d j G) A B := by
  rw [minor_def, minor_def]; congr 1; ext r c
  simp only [Matrix.submatrix_apply, toeplitzMatrix_spernerPerturb_apply]
  have hnot : ¬ (A r = Fin.last j ∧ B c = 0) := by
    rintro ⟨hr, hc⟩; rcases hne with hAl | hB0
    · exact hAl (le_antisymm (Fin.le_last _) (hr ▸ hA.monotone (show r.1 ≤ k - 1 by lia)))
    · exact hB0 (le_antisymm (hc ▸ hB.monotone (Nat.zero_le c.1)) (Fin.zero_le _))
  simp [hnot]

theorem minor_toeplitzMatrix_spernerPerturb_of_eq {d j s m : ℕ} (u : ℝ)
    (G : MvPolynomial (Fin 2) ℝ)
    {A : Fin (m + 1) → Fin (j + 1)} {B : Fin (m + 1) → Fin (d - j + 1)}
    (hA : StrictMono A) (hB : StrictMono B)
    (hAlast : A (Fin.last m) = Fin.last j) (hBzero : B 0 = 0) :
    minor (toeplitzMatrix d j (spernerPerturb d s u G)) A B =
      minor (toeplitzMatrix d j G) A B +
        (-1 : ℝ) ^ (s + m) * u *
          minor (toeplitzMatrix d j G) (A ∘ Fin.castSucc) (B ∘ Fin.succ) := by
  rw [minor_def, minor_def, minor_def]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (toeplitzMatrix d j G).submatrix A B
  let c : ℝ := (-1 : ℝ) ^ s * u
  have hsub : (toeplitzMatrix d j (spernerPerturb d s u G)).submatrix A B =
      Matrix.updateRow M (Fin.last m) (M (Fin.last m) + Pi.single 0 c) := by
    ext r q; simp only [Matrix.submatrix_apply, toeplitzMatrix_spernerPerturb_apply]
    have hr_iff : A r = Fin.last j ↔ r = Fin.last m :=
      ⟨fun h ↦ hA.injective (h.trans hAlast.symm), fun h ↦ h ▸ hAlast⟩
    have hq_iff : B q = 0 ↔ q = 0 :=
      ⟨fun h ↦ hB.injective (h.trans hBzero.symm), fun h ↦ h ▸ hBzero⟩
    by_cases hr : r = Fin.last m
    · subst hr; simp only [hr_iff, true_and, hq_iff, Matrix.updateRow_self, Pi.add_apply, M,
        Matrix.submatrix_apply, Pi.single_apply, c]
    · simp only [hr_iff, hr, false_and, ↓reduceIte, add_zero, Matrix.updateRow_ne hr, M,
        Matrix.submatrix_apply]
  rw [hsub, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]; congr 1
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.updateRow M (Fin.last m) (Pi.single 0 c)
  change N.det = _; rw [Matrix.det_succ_row N (Fin.last m), Finset.sum_eq_single 0]
  · have hN0 : N (Fin.last m) 0 = c := by simp [N, Matrix.updateRow_self]
    have hNsub : N.submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
        (toeplitzMatrix d j G).submatrix (A ∘ Fin.castSucc) (B ∘ Fin.succ) := by
      ext a b; simp [N, M]
    rw [hN0, hNsub]; simp only [Fin.val_last, Fin.val_zero, add_zero, c, pow_add]; ring
  · intro q _ hq0; simp [N, Matrix.updateRow_self, Pi.single_eq_of_ne hq0]
  · intro h; exact absurd (mem_univ 0) h

theorem spernerPerturb_zero_sperner (d : ℕ) {u : ℝ} (hu : 0 < u) :
    let H := spernerPerturb d 0 u 0
    H.IsHomogeneous d ∧ spernerNumber d H = 1 ∧ (toeplitzMatrix d 0 H).IsTotallyNonnegRect ∧
      maxMinor (toeplitzMatrix d 0 H) ![0] = u ∧
      ∀ x y : Fin (d - 2 * 0) → ℝ, (∀ r, 0 < x r ∧ 0 < y r) →
        0 < (permutedMixedHessian d 0 H x y).det := by
  intro H
  have hH_hom : H.IsHomogeneous d := isHomogeneous_spernerPerturb 0 u (isHomogeneous_zero _ _ _)
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have hc : normCoeffNat d H 0 = u := by simp [H, spernerPerturb_def, normCoeffNat_X_one_pow]
    rw [h0, normCoeffNat_zero] at hc; linarith
  have hs_pos : 1 ≤ spernerNumber d H := by
    have hne0 : spernerNumber d H ≠ 0 := mt spernerNumber_eq_zero_iff.mp hH_ne; lia
  have hs_le : spernerNumber d H ≤ 1 := by
    by_cases hd : d ≤ 1
    · have hle := spernerNumber_le_half_add_one hH_hom; lia
    · have hrk : (toeplitzMatrix d 1 H).rank ≤ 1 := by
        refine rank_le_of_forall_minor_eq_zero _ fun I J hI _ ↦ ?_; rw [minor_def]
        have hI0 : I 0 = 0 := Fin.ext (by
          have hlt := hI (by decide : (0 : Fin 2) < 1); have h1 := (I 1).2; simp; lia)
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun c ↦ ?_
        simp only [Matrix.submatrix_apply, hI0, H, toeplitzMatrix_spernerPerturb_apply,
          toeplitzMatrix_zero, Matrix.zero_apply, zero_add]; simp
      have hmin := rank_toeplitzMatrix_eq_min_spernerNumber hH_hom (j := 1) (by lia); lia
  have hTN0 : (toeplitzMatrix d 0 H).IsTotallyNonnegRect := by
    rw [Matrix.isTotallyNonnegRect_def]; intro k rows cols hrows _
    match k with
    | 0 => simp
    | 1 =>
      rw [Matrix.det_fin_one]; simp only [Matrix.submatrix_apply, H,
        toeplitzMatrix_spernerPerturb_apply, toeplitzMatrix_zero, Matrix.zero_apply, zero_add,
        pow_zero, one_mul]
      split_ifs <;> [exact hu.le; exact le_rfl]
    | k + 2 =>
      have hlt := hrows (show (⟨0, by lia⟩ : Fin (k + 2)) < ⟨1, by lia⟩ by simp)
      have h1 := (rows ⟨1, by lia⟩).2; lia
  have hmax : maxMinor (toeplitzMatrix d 0 H) ![0] = u := by
    rw [maxMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero,
      toeplitzMatrix_spernerPerturb_apply]; simp
  refine ⟨hH_hom, le_antisymm hs_le hs_pos, hTN0, hmax, fun x y hxy ↦ ?_⟩
  exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_exists_maxMinor_pos
    (r := 0) (by lia) hTN0
    ⟨![0], fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab, by rw [hmax]; exact hu⟩ hxy

theorem exists_spernerPerturb_pos {d s : ℕ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : G.IsHomogeneous d) (hs1 : 1 ≤ s) (hs2 : s ≤ d / 2)
    (hsG : spernerNumber d G = s) (hTP : (toeplitzMatrix d (s - 1) G).IsTotallyPositive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ →
      (spernerPerturb d s u G).IsHomogeneous d ∧
      spernerNumber d (spernerPerturb d s u G) = s + 1 ∧
      ∀ j ≤ s, ∀ x y : Fin (d - 2 * j) → ℝ, (∀ r, 0 < x r ∧ 0 < y r) →
        0 < (permutedMixedHessian d j (spernerPerturb d s u G) x y).det := by
  have hSTP : ∀ j ≤ s - 1, (toeplitzMatrix d j G).IsTotallyPositive :=
    (isStronglyTotallyPositive_def d (s - 1) G).mp
      ((isTotallyPositive_toeplitzMatrix_iff_isStronglyTotallyPositive G (by lia)).mp hTP)
  have hTPs : (toeplitzMatrix d s G).IsTotallyPositiveOfOrder s :=
    hsG ▸ ((isTotallyPositive_toeplitzMatrix_sperner_iff hG (by lia) (by lia)).mp
      (hsG.symm ▸ hTP) s (by lia) hs2).1
  have hG_order : ∀ j ≤ s, (toeplitzMatrix d j G).IsTotallyPositiveOfOrder (min (j + 1) s) := by
    intro j hj; obtain hjeq | hlt := Nat.eq_or_lt_of_le hj
    · rw [hjeq, min_eq_right (Nat.le_succ s)]; exact hTPs
    · exact (hSTP j (by lia)).ofOrder _
  have hev : ∀ᶠ u : ℝ in nhds 0, ∀ (j : Fin (s + 1)) (m : Fin s)
      (A : Fin (m.1 + 1) → Fin (j.1 + 1)) (B : Fin (m.1 + 1) → Fin (d - j.1 + 1)),
      StrictMono A → StrictMono B → m.1 + 1 ≤ min (j.1 + 1) s →
      0 < minor (toeplitzMatrix d j.1 (spernerPerturb d s u G)) A B := by
    simp only [Filter.eventually_all]; intro j m A B hA hB hm
    have hposG : 0 < minor (toeplitzMatrix d j.1 G) A B := by
      rw [minor_def]; exact hG_order j.1 (Nat.lt_succ_iff.mp j.2) hm hA hB
    have htend : Filter.Tendsto
        (fun u : ℝ ↦ minor (toeplitzMatrix d j.1 (spernerPerturb d s u G)) A B)
        (nhds 0) (nhds (minor (toeplitzMatrix d j.1 G) A B)) := by
      by_cases hcorner : A (Fin.last m.1) = Fin.last j.1 ∧ B 0 = 0
      · simp_rw [minor_toeplitzMatrix_spernerPerturb_of_eq _ G hA hB hcorner.1 hcorner.2]
        have hc : Continuous fun u : ℝ ↦ minor (toeplitzMatrix d j.1 G) A B +
            (-1 : ℝ) ^ (s + m.1) * u *
              minor (toeplitzMatrix d j.1 G) (A ∘ Fin.castSucc) (B ∘ Fin.succ) :=
          continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
        simpa using hc.tendsto 0
      · have hne : A ⟨m.1 + 1 - 1, by lia⟩ ≠ Fin.last j.1 ∨ B ⟨0, by lia⟩ ≠ 0 := by
          rwa [not_and_or] at hcorner
        simp_rw [minor_toeplitzMatrix_spernerPerturb_of_ne (by lia) _ G hA hB hne]
        exact tendsto_const_nhds
    exact (tendsto_order.mp htend).1 0 hposG
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun u hu0 huδ ↦ ?_⟩
  let H := spernerPerturb d s u G
  have hH_hom : H.IsHomogeneous d := isHomogeneous_spernerPerturb s u hG
  have hdist : dist u 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hu0]
  have hpos_small : ∀ {j k : ℕ}, j ≤ s → 1 ≤ k → k ≤ min (j + 1) s →
      ∀ {A : Fin k → Fin (j + 1)} {B : Fin k → Fin (d - j + 1)},
      StrictMono A → StrictMono B → 0 < minor (toeplitzMatrix d j H) A B := by
    intro j k hjs hk1 hkm A B hA hB
    let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by lia)
    have hpos' := hball hdist ⟨j, Nat.lt_succ_of_le hjs⟩ ⟨k - 1, by lia⟩
      (A ∘ e) (B ∘ e) (hA.comp fun a b h ↦ h) (hB.comp fun a b h ↦ h)
      (show (k - 1) + 1 ≤ min (j + 1) s by lia)
    rw [minor_def] at hpos' ⊢
    rw [show (toeplitzMatrix d j H).submatrix A B =
      ((toeplitzMatrix d j H).submatrix (A ∘ e) (B ∘ e)).submatrix e.symm e.symm from by ext; simp,
      Matrix.det_submatrix_equiv_self e.symm]
    exact hpos'
  have hG_rank_s : (toeplitzMatrix d s G).rank = s := by
    rw [rank_toeplitzMatrix_eq_min_spernerNumber hG hs2, hsG]; lia
  have hTN_s : (toeplitzMatrix d s H).IsTotallyNonnegRect := by
    rw [Matrix.isTotallyNonnegRect_def]; intro k rows cols hrows hcols
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk_le : k ≤ s + 1 := by simpa using Fintype.card_le_of_injective rows hrows.injective
      rw [← minor_def]; obtain hkeq | hlt := Nat.eq_or_lt_of_le hk_le
      · subst hkeq
        have hG0 : minor (toeplitzMatrix d s G) rows cols = 0 :=
          minor_eq_zero_of_rank_lt _ (by lia) rows cols
        by_cases hcorner : rows (Fin.last s) = Fin.last s ∧ cols 0 = 0
        · rw [minor_toeplitzMatrix_spernerPerturb_of_eq u G hrows hcols hcorner.1 hcorner.2, hG0,
            zero_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
          refine (mul_pos hu0 ?_).le; rw [minor_def]
          exact hTPs le_rfl (hrows.comp Fin.strictMono_castSucc) (hcols.comp Fin.strictMono_succ)
        · have hne : rows ⟨s + 1 - 1, by lia⟩ ≠ Fin.last s ∨ cols ⟨0, by lia⟩ ≠ 0 := by
            rwa [not_and_or] at hcorner
          rw [minor_toeplitzMatrix_spernerPerturb_of_ne (by lia) u G hrows hcols hne, hG0]
      · exact (hpos_small le_rfl (by lia) (by lia) hrows hcols).le
  let B₀ : Fin (s + 1) → Fin (d - s + 1) := fun q ↦ ⟨q.1, by lia⟩
  have hB₀_mono : StrictMono B₀ := fun a b hab ↦ hab
  have hmax_s_pos : 0 < maxMinor (toeplitzMatrix d s H) B₀ := by
    rw [maxMinor_def, ← minor_def]
    have hG0 : minor (toeplitzMatrix d s G) id B₀ = 0 :=
      minor_eq_zero_of_rank_lt _ (by lia) id B₀
    rw [minor_toeplitzMatrix_spernerPerturb_of_eq u G strictMono_id hB₀_mono rfl rfl, hG0,
      zero_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    refine mul_pos hu0 ?_; rw [minor_def]
    exact hTPs le_rfl Fin.strictMono_castSucc (hB₀_mono.comp Fin.strictMono_succ)
  have hrank_s_H : (toeplitzMatrix d s H).rank = s + 1 := by
    refine le_antisymm (by simpa using Matrix.rank_le_card_height (toeplitzMatrix d s H)) ?_
    have hdet_ne : ((toeplitzMatrix d s H).submatrix id B₀).det ≠ 0 := by
      rw [← maxMinor_def]; exact hmax_s_pos.ne'
    have hsub_rk : ((toeplitzMatrix d s H).submatrix id B₀).rank = s + 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet_ne
    have hle := Matrix.rank_submatrix_le (toeplitzMatrix d s H) id B₀; lia
  have hs_lo : s + 1 ≤ spernerNumber d H := by
    have hmin := rank_toeplitzMatrix_eq_min_spernerNumber hH_hom hs2; rw [hrank_s_H] at hmin; lia
  have hs_hi : spernerNumber d H ≤ s + 1 := by
    rcases eq_or_lt_of_le hs2 with hsd | hslt
    · have hle := spernerNumber_le_half_add_one hH_hom; lia
    · have hG_rank_s1 : (toeplitzMatrix d (s + 1) G).rank = s := by
        rw [rank_toeplitzMatrix_eq_min_spernerNumber hG (j := s + 1) (by lia), hsG]; lia
      have hrk_le : (toeplitzMatrix d (s + 1) H).rank ≤ s + 1 := by
        refine rank_le_of_forall_minor_eq_zero _ fun A B hA hB ↦ ?_
        have hG1 : minor (toeplitzMatrix d (s + 1) G) A B = 0 :=
          minor_eq_zero_of_rank_lt _ (by lia) A B
        by_cases hcorner : A (Fin.last (s + 1)) = Fin.last (s + 1) ∧ B 0 = 0
        · rw [minor_toeplitzMatrix_spernerPerturb_of_eq u G hA hB hcorner.1 hcorner.2, hG1,
            minor_eq_zero_of_rank_lt _ (by lia) (A ∘ Fin.castSucc) (B ∘ Fin.succ)]; ring
        · have hne :
              A ⟨s + 2 - 1, by lia⟩ ≠ Fin.last (s + 1) ∨ B ⟨0, by lia⟩ ≠ 0 := by
            rwa [not_and_or] at hcorner
          rw [minor_toeplitzMatrix_spernerPerturb_of_ne (by lia) u G hA hB hne, hG1]
      have hmin := rank_toeplitzMatrix_eq_min_spernerNumber hH_hom (j := s + 1) (by lia); lia
  refine ⟨hH_hom, le_antisymm hs_hi hs_lo, fun j hj x y hxy ↦ ?_⟩
  obtain rfl | hlt := Nat.eq_or_lt_of_le hj
  · exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_exists_maxMinor_pos
      (by lia) hTN_s ⟨B₀, hB₀_mono, hmax_s_pos⟩ hxy
  · have hTP_j : (toeplitzMatrix d j H).IsTotallyPositive := by
      rw [Matrix.isTotallyPositive_def]; intro k rows cols hrows hcols
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk_le : k ≤ j + 1 := by simpa using Fintype.card_le_of_injective rows hrows.injective
        rw [← minor_def]; exact hpos_small hj (by lia) (by lia) hrows hcols
    let K₀ : Fin (j + 1) → Fin (d - j + 1) := fun q ↦ ⟨q.1, by lia⟩
    have hK₀_mono : StrictMono K₀ := fun a b hab ↦ hab
    have hK₀_pos : 0 < maxMinor (toeplitzMatrix d j H) K₀ := by
      rw [maxMinor_def]; exact hTP_j strictMono_id hK₀_mono
    exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_exists_maxMinor_pos
      (by lia) hTP_j.isTotallyNonnegRect ⟨K₀, hK₀_mono, hK₀_pos⟩ hxy

end RealRooted.BinaryLorentzian
