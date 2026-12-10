module

public import RealRooted.MultivariateStability.Lorentzian
public import RealRooted.MultivariateStability.BinaryLorentzian.Basic
import RealRooted.MultivariateStability.BinaryLorentzian.MainTheorems
import RealRooted.MultivariateStability.BinaryLorentzian.MixedHessians
import Mathlib.Tactic

/-!
Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
The interface follows `Papers/arxiv_2602_09976/Basic.lean` and `MainTheorems.lean`;
the integration proofs in this file are new. Reference: Pedro Macias Marques,
Chris McDaniel, Alexandra Seceleanu, *Corrigendum to Higher Lorentzian polynomials,
higher Hessians, and the Hodge-Riemann relations for graded oriented Artinian
Gorenstein algebras in codimension two*, arXiv:2602.09976v1.

# Order-one binary Lorentzian forms

We identify the order-one condition with the existing Lorentzian predicate.
The normalized coefficient sequence has interval support, and its adjacent
log-concavity inequalities are precisely the binary Hessian inequalities.
-/

public section

open MvPolynomial Matrix

namespace RealRooted.BinaryLorentzian

private lemma binary_form_identity (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsSymm)
    (x y : Fin 2 → ℝ) :
    (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) - (x ⬝ᵥ H *ᵥ y) ^ 2 =
      H.det * (x 0 * y 1 - x 1 * y 0) ^ 2 := by
  have h10 : H 1 0 = H 0 1 := hH.apply 0 1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.det_fin_two, h10]
  ring

/-- For a symmetric binary form with a nonnegative diagonal entry, at most one
positive eigenvalue is equivalent to a nonpositive determinant. -/
private lemma hasAtMostOnePositiveEigenvalue_iff_det_nonpos
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsSymm)
    (h00 : 0 ≤ H 0 0) :
    Lorentzian.HasAtMostOnePositiveEigenvalue H ↔ H.det ≤ 0 := by
  constructor
  · intro h
    by_cases hpos : 0 < H 0 0
    · have hxy := h ![1, 0] ![0, 1]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at hxy
      have h := hxy hpos
      rw [Matrix.det_fin_two, hH.apply 0 1]
      nlinarith
    · have hz : H 0 0 = 0 := le_antisymm (le_of_not_gt hpos) h00
      rw [Matrix.det_fin_two, hz, zero_mul, hH.apply 0 1]
      nlinarith [sq_nonneg (H 0 1)]
  · intro h x y _
    have heq := binary_form_identity H hH x y
    have hmul := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x 0 * y 1 - x 1 * y 0))
    linarith

private lemma diffOp_X_pow_apply (i : Fin 2) (k : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    diffOp (X i ^ k) F = (pderiv i)^[k] F := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, diffOp_X]
    rw [ih, Function.iterate_succ_apply]
    rfl

private lemma partialDeriv_eq_diffOp (α : Fin 2 →₀ ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    Lorentzian.partialDeriv α F = diffOp (X 0 ^ α 0 * X 1 ^ α 1) F := by
  simp only [Lorentzian.partialDeriv, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [map_mul, mul_apply_eq_comp, diffOp_X_pow_apply, diffOp_X_pow_apply]
  rfl

private lemma pderiv_diffOp (i : Fin 2) (g F : MvPolynomial (Fin 2) ℝ) :
    pderiv i (diffOp g F) = diffOp (X i * g) F := by
  rw [map_mul, mul_apply_eq_comp, diffOp_X]
  rfl

private lemma binary_hessian_entry {d : ℕ} (α : Fin 2 →₀ ℕ)
    (hα : ∑ i, α i + 2 = d) (F : MvPolynomial (Fin 2) ℝ) (i j : Fin 2) :
    Lorentzian.hessian (Lorentzian.partialDeriv α F) i j =
      (d.factorial : ℝ) * normCoeffNat d F
        (α 0 + (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0)) := by
  have hsum : α 0 + α 1 + 2 = d := by simpa only [Fin.sum_univ_two] using hα
  let k := α 0 + (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0)
  have hk : k ≤ d := by dsimp [k]; split_ifs <;> lia
  have hb : d - k = α 1 + (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) := by
    fin_cases i <;> fin_cases j <;> simp [k] <;> lia
  have heq : X i * (X j * (X 0 ^ α 0 * X 1 ^ α 1)) =
      (X 0 ^ k * X 1 ^ (d - k) : MvPolynomial (Fin 2) ℝ) := by
    rw [hb]
    dsimp [k]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  simp only [Lorentzian.hessian, partialDeriv_eq_diffOp, pderiv_diffOp]
  rw [heq, constantCoeff_diffOp_monomial_bivar F hk]

private lemma binary_hessian_det {d : ℕ} (α : Fin 2 →₀ ℕ)
    (hα : ∑ i, α i + 2 = d) (F : MvPolynomial (Fin 2) ℝ) :
    (Lorentzian.hessian (Lorentzian.partialDeriv α F)).det =
      (d.factorial : ℝ) ^ 2 *
        (normCoeffNat d F (α 0) * normCoeffNat d F (α 0 + 2) -
          normCoeffNat d F (α 0 + 1) ^ 2) := by
  rw [Matrix.det_fin_two]
  norm_num [binary_hessian_entry α hα]
  ring

private lemma binary_hessian_symmetric (F : MvPolynomial (Fin 2) ℝ) :
    (Lorentzian.hessian F).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change constantCoeff (pderiv j (pderiv i F)) = constantCoeff (pderiv i (pderiv j F))
  rw [commute_pderiv j i F]

private lemma normCoeffNat_ne_zero_iff {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : k ≤ d) :
    normCoeffNat d F k ≠ 0 ↔ F.coeff (bivarDeg d k) ≠ 0 := by
  rw [normCoeffNat_of_le F hk, div_ne_zero_iff]
  simp [Nat.choose_pos hk |>.ne']

private lemma normCoeffNat_nonneg_iff {d : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hF : F.IsHomogeneous d) :
    (∀ k ≤ d, 0 ≤ normCoeffNat d F k) ↔ ∀ m, 0 ≤ F.coeff m := by
  constructor
  · intro hn m
    by_cases hm : m.sum (fun _ n ↦ n) = d
    · obtain ⟨heq, hk⟩ := eq_bivarDeg_of_sum_eq hm
      rw [heq, ← choose_mul_normCoeffNat F hk]
      exact mul_nonneg (Nat.cast_nonneg _) (hn _ hk)
    · rw [hF.coeff_eq_zero hm]
  · intro hn k hk
    rw [normCoeffNat_of_le F hk]
    exact div_nonneg (hn _) (Nat.cast_nonneg _)

private lemma support_step {d a b : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hM : Lorentzian.IsMConvex (F.support : Set (Fin 2 →₀ ℕ)))
    (ha : a ≤ d) (hb : b ≤ d) (hab : a < b)
    (hca : normCoeffNat d F a ≠ 0) (hcb : normCoeffNat d F b ≠ 0) :
    normCoeffNat d F (a + 1) ≠ 0 := by
  have hsa : bivarDeg d a ∈ (F.support : Set (Fin 2 →₀ ℕ)) :=
    mem_support_iff.mpr ((normCoeffNat_ne_zero_iff F ha).mp hca)
  have hsb : bivarDeg d b ∈ (F.support : Set (Fin 2 →₀ ℕ)) :=
    mem_support_iff.mpr ((normCoeffNat_ne_zero_iff F hb).mp hcb)
  obtain ⟨j, hj, hs⟩ := hM _ hsa _ hsb 1 (by simp only [bivarDeg_apply_one]; lia)
  have hj0 : j = 0 := by
    fin_cases j
    · rfl
    · norm_num [bivarDeg_def] at hj
      lia
  subst j
  have heq : bivarDeg d a - Finsupp.single 1 1 + Finsupp.single 0 1 =
      bivarDeg d (a + 1) := by
    ext t
    fin_cases t <;> simp [bivarDeg_def]; lia
  rw [heq] at hs
  exact (normCoeffNat_ne_zero_iff F (by lia)).mpr (mem_support_iff.mp hs)

private lemma support_interval {d a b k : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hM : Lorentzian.IsMConvex (F.support : Set (Fin 2 →₀ ℕ)))
    (ha : a ≤ k) (hk : k ≤ b) (hb : b ≤ d)
    (hca : normCoeffNat d F a ≠ 0) (hcb : normCoeffNat d F b ≠ 0) :
    normCoeffNat d F k ≠ 0 := by
  induction k, ha using Nat.le_induction with
  | base => exact hca
  | succ k hak ih =>
    exact support_step hM (by lia) hb (by lia) (ih (by lia)) hcb

private lemma cross_inequality {d : ℕ} {c : ℕ → ℝ}
    (hn : ∀ k ≤ d, 0 ≤ c k)
    (hiz : ∀ a b k, a ≤ k → k ≤ b → b ≤ d → c a ≠ 0 → c b ≠ 0 → c k ≠ 0)
    (hlc : ∀ k, k + 2 ≤ d → c k * c (k + 2) ≤ c (k + 1) ^ 2)
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ d) :
    c a * c (b + 1) ≤ c (a + 1) * c b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b hab ih =>
    by_cases hprod : 0 < c a * c (b + 2)
    · have hca : c a ≠ 0 := left_ne_zero_of_mul (ne_of_gt hprod)
      have hcb : c (b + 2) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hprod)
      have hmid : 0 < c (b + 1) :=
        lt_of_le_of_ne (hn _ (by lia)) (Ne.symm (hiz a (b + 2) (b + 1)
          (by lia) (by lia) (by lia) hca hcb))
      have h1 := mul_le_mul_of_nonneg_right (ih (by lia)) (hn (b + 2) (by lia))
      have h2 := mul_le_mul_of_nonneg_left (hlc b (by lia)) (hn (a + 1) (by lia))
      apply (mul_le_mul_iff_right₀ hmid).mp
      nlinarith
    · exact le_trans (le_of_not_gt hprod) (mul_nonneg (hn _ (by lia)) (hn _ (by lia)))

private lemma toeplitz_one_iff {d : ℕ} (hd : 2 ≤ d) (F : MvPolynomial (Fin 2) ℝ) :
    (toeplitzMatrix d 1 F).IsTotallyNonnegRect ↔
      (∀ k ≤ d, 0 ≤ normCoeffNat d F k) ∧
      ∀ a b, a ≤ b → b + 1 ≤ d →
        normCoeffNat d F a * normCoeffNat d F (b + 1) ≤
          normCoeffNat d F (a + 1) * normCoeffNat d F b := by
  constructor
  · intro h
    constructor
    · intro k hk
      by_cases hk0 : k = 0
      · subst k
        simpa [toeplitzMatrix_apply] using h.nonneg 1 0
      · have hk1 : k - 1 < d - 1 + 1 := by lia
        have he := h.nonneg 0 ⟨k - 1, hk1⟩
        simpa [toeplitzMatrix_apply, Nat.add_sub_cancel' (by lia : 1 ≤ k)] using he
    · intro a b hab hb
      rcases eq_or_lt_of_le hab with rfl | hab
      · exact le_of_eq (mul_comm _ _)
      · let cols : Fin 2 → Fin (d - 1 + 1) := ![⟨a, by lia⟩, ⟨b, by lia⟩]
        have hc : StrictMono cols := Fin.strictMono_iff_lt_succ.mpr fun x ↦ by
          fin_cases x
          exact hab
        have hdet := h (rows := id) (cols := cols) strictMono_id hc
        simpa [Matrix.det_fin_two, Matrix.submatrix_apply, toeplitzMatrix_apply,
          cols, Nat.add_comm, sub_nonneg, mul_comm] using hdet
  · rintro ⟨hn, hc⟩ n rows cols hr hcols
    have hn2 : n ≤ 2 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rows hr.injective
    interval_cases n
    · simp
    · simpa only [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.cons_val_zero,
        toeplitzMatrix_apply] using
        hn (1 + (cols 0).1 - (rows 0).1) (by have := (cols 0).isLt; lia)
    · have hr01 : rows 0 = 0 ∧ rows 1 = 1 := by
        have h := hr (show (0 : Fin 2) < 1 by decide)
        have h0 := (rows 0).isLt
        have h1 := (rows 1).isLt
        constructor <;> apply Fin.ext <;> dsimp at * <;> lia
      have hab : (cols 0).1 ≤ (cols 1).1 := (hcols (by decide : (0 : Fin 2) < 1)).le
      have hb : (cols 1).1 + 1 ≤ d := by have := (cols 1).isLt; lia
      have h := hc _ _ hab hb
      simpa [Matrix.det_fin_two, Matrix.submatrix_apply, toeplitzMatrix_apply,
        hr01.1, hr01.2, Nat.add_comm, sub_nonneg, mul_comm] using h

private lemma isMConvex_of_cross {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hn : ∀ k ≤ d, 0 ≤ normCoeffNat d F k)
    (hc : ∀ a b, a ≤ b → b + 1 ≤ d →
      normCoeffNat d F a * normCoeffNat d F (b + 1) ≤
        normCoeffNat d F (a + 1) * normCoeffNat d F b) :
    Lorentzian.IsMConvex (F.support : Set (Fin 2 →₀ ℕ)) := by
  intro α hα β hβ i hi
  have hαsum : α.sum (fun _ n ↦ n) = d := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hF (mem_support_iff.mp hα)
  have hβsum : β.sum (fun _ n ↦ n) = d := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hF (mem_support_iff.mp hβ)
  obtain ⟨hαeq, ha⟩ := eq_bivarDeg_of_sum_eq hαsum
  obtain ⟨hβeq, hb⟩ := eq_bivarDeg_of_sum_eq hβsum
  let a := α 0
  let b := β 0
  have hca : normCoeffNat d F a ≠ 0 :=
    (normCoeffNat_ne_zero_iff F ha).mpr (hαeq ▸ mem_support_iff.mp hα)
  have hcb : normCoeffNat d F b ≠ 0 :=
    (normCoeffNat_ne_zero_iff F hb).mpr (hβeq ▸ mem_support_iff.mp hβ)
  have hpa : 0 < normCoeffNat d F a := lt_of_le_of_ne (hn a ha) (Ne.symm hca)
  have hpb : 0 < normCoeffNat d F b := lt_of_le_of_ne (hn b hb) (Ne.symm hcb)
  fin_cases i
  · have hba : b < a := hi
    refine ⟨1, ?_, ?_⟩
    · have := congrArg (fun m ↦ m 1) hαeq
      have := congrArg (fun m ↦ m 1) hβeq
      simp only [bivarDeg_apply_one] at *
      dsimp [a, b] at *
      lia
    · have h := hc b (a - 1) (by lia) (by lia)
      rw [Nat.sub_add_cancel (by lia : 1 ≤ a)] at h
      have hne : normCoeffNat d F (a - 1) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at h
        exact (not_le_of_gt (mul_pos hpb hpa)) h
      have heq : α - Finsupp.single 0 1 + Finsupp.single 1 1 = bivarDeg d (a - 1) := by
        rw [hαeq]
        ext t
        fin_cases t <;> simp [bivarDeg_def, a]; lia
      change α - Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∈
        (F.support : Set (Fin 2 →₀ ℕ))
      rw [heq]
      exact mem_support_iff.mpr ((normCoeffNat_ne_zero_iff F (by lia)).mp hne)
  · have hab : a < b := by
      have hα1 := congrArg (fun m ↦ m 1) hαeq
      have hβ1 := congrArg (fun m ↦ m 1) hβeq
      simp only [bivarDeg_apply_one] at hα1 hβ1
      dsimp [a, b] at *
      lia
    refine ⟨0, hab, ?_⟩
    have h := hc a (b - 1) (by lia) (by lia)
    rw [Nat.sub_add_cancel (by lia : 1 ≤ b)] at h
    have hne : normCoeffNat d F (a + 1) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at h
      exact (not_le_of_gt (mul_pos hpa hpb)) h
    have heq : α - Finsupp.single 1 1 + Finsupp.single 0 1 = bivarDeg d (a + 1) := by
      rw [hαeq]
      ext t
      fin_cases t <;> simp [bivarDeg_def, a]; lia
    change α - Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 ∈
      (F.support : Set (Fin 2 →₀ ℕ))
    rw [heq]
    exact mem_support_iff.mpr ((normCoeffNat_ne_zero_iff F (by lia)).mp hne)

/-- The order-one Toeplitz criterion is exactly the existing binary Lorentzian condition. -/
theorem isTotallyNonnegRect_one_iff_isLorentzian {d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) :
    (toeplitzMatrix d 1 F).IsTotallyNonnegRect ↔ Lorentzian.IsLorentzian d F := by
  rw [toeplitz_one_iff hd F]
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨hF, (normCoeffNat_nonneg_iff F hF).mp hn, isMConvex_of_cross hF hn hc, ?_⟩
    intro α hα
    have hs : α 0 + α 1 + 2 = d := by simpa only [Fin.sum_univ_two] using hα
    apply (hasAtMostOnePositiveEigenvalue_iff_det_nonpos _
      (binary_hessian_symmetric _) ?_).mpr
    · rw [binary_hessian_det α hα F]
      have h := hc (α 0) (α 0 + 1) (by lia) (by lia)
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      nlinarith
    · rw [binary_hessian_entry α hα]
      exact mul_nonneg (Nat.cast_nonneg _) (hn _ (by split_ifs <;> lia))
  · rintro ⟨_, hnn, hM, hH⟩
    have hn := (normCoeffNat_nonneg_iff F hF).mpr hnn
    refine ⟨hn, ?_⟩
    apply cross_inequality hn
    · intro a b k hak hkb hb hca hcb
      exact support_interval hM hak hkb hb hca hcb
    · intro k hk
      let α := bivarDeg (d - 2) k
      have hα : ∑ i, α i + 2 = d := by
        simp only [Fin.sum_univ_two]
        dsimp [α]
        rw [bivarDeg_apply_zero, bivarDeg_apply_one]
        lia
      have hdet := (hasAtMostOnePositiveEigenvalue_iff_det_nonpos _
        (binary_hessian_symmetric _) (by
          rw [binary_hessian_entry α hα]
          exact mul_nonneg (Nat.cast_nonneg _) (hn _ (by
            dsimp [α]; simp only [bivarDeg_apply_zero]; lia)))).mp (hH α hα)
      rw [binary_hessian_det α hα F] at hdet
      have hfac : 0 < (d.factorial : ℝ) ^ 2 := by positivity
      have h := nonpos_of_mul_nonpos_right hdet hfac
      dsimp [α] at h
      rw [bivarDeg_apply_zero] at h
      nlinarith

/-- Higher Lorentzianity at order one agrees with the existing Lorentzian predicate. -/
theorem isHigherLorentzian_one_iff_isLorentzian {d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) :
    IsHigherLorentzian d 1 F ↔ Lorentzian.IsLorentzian d F :=
  ((isTotallyNonnegRect_iff_higherLorentzian_and_mixedHRR hF (by lia)).2.2.symm).trans
    (isTotallyNonnegRect_one_iff_isLorentzian hd hF)

end RealRooted.BinaryLorentzian

namespace RealRooted

/-- The stability-to-Lorentzian theorem also yields order-one higher Lorentzianity. -/
theorem MvRealStable.isHigherLorentzian_one {d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin 2) ℝ} (h : MvRealStable F) (hF : F.IsHomogeneous d)
    (hnn : ∀ m, 0 ≤ F.coeff m) : BinaryLorentzian.IsHigherLorentzian d 1 F :=
  (BinaryLorentzian.isHigherLorentzian_one_iff_isLorentzian hd hF).mpr (h.isLorentzian hF hnn)

end RealRooted
