module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Matrix.Symmetric

public import RealRooted.Mathlib.Analysis.MvPolynomial.FischerInner.Basic
public import RealRooted.Mathlib.LinearAlgebra.Matrix.ExchangeMatrix
public import RealRooted.Mathlib.Analysis.TotalPositivity.Basic
public import RealRooted.Mathlib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Higher Lorentzian binary forms: Basic

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/Basic.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace RealRooted.BinaryLorentzian

open MvPolynomial Finset Matrix

/-- The exponent vector `(k, d - k)` of a homogeneous binary monomial. -/
noncomputable def bivarDeg (d k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (d - k)

theorem bivarDeg_def (d k : ℕ) :
    bivarDeg d k = Finsupp.single 0 k + Finsupp.single 1 (d - k) := by rfl

@[simp]
theorem bivarDeg_apply_zero (d k : ℕ) : bivarDeg d k 0 = k := by
  simp [bivarDeg]

@[simp]
theorem bivarDeg_apply_one (d k : ℕ) : bivarDeg d k 1 = d - k := by
  simp [bivarDeg]

theorem bivarDeg_sum_eq {d k : ℕ} (hk : k ≤ d) :
    (bivarDeg d k).sum (fun _ n ↦ n) = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  simp only [bivarDeg_apply_zero, bivarDeg_apply_one]
  lia

theorem bivarDeg_eq_iff {d k₁ k₂ : ℕ} :
    bivarDeg d k₁ = bivarDeg d k₂ ↔ k₁ = k₂ := by
  constructor
  · intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simpa using this
  · rintro rfl; rfl

theorem eq_bivarDeg_of_sum_eq {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m.sum (fun _ n ↦ n) = d) :
    m = bivarDeg d (m 0) ∧ m 0 ≤ d := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hm
  refine ⟨?_, by lia⟩
  ext i
  fin_cases i
  · simp [bivarDeg]
  · simp [bivarDeg]; lia

/-- The coefficient of `X₀ᵏX₁^(d-k)` divided by `d.choose k`, extended by zero above `d`. -/
noncomputable def normCoeffNat (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) : ℝ :=
  if k ≤ d then F.coeff (bivarDeg d k) / (d.choose k : ℝ) else 0

theorem normCoeffNat_def (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    normCoeffNat d F k =
      if k ≤ d then F.coeff (bivarDeg d k) / (d.choose k : ℝ) else 0 := by rfl

@[simp]
theorem normCoeffNat_of_gt {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : d < k) :
    normCoeffNat d F k = 0 := by
  simp [normCoeffNat, Nat.not_le.mpr hk]

theorem normCoeffNat_of_le {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : k ≤ d) :
    normCoeffNat d F k = F.coeff (bivarDeg d k) / (d.choose k : ℝ) := by
  simp [normCoeffNat, hk]

@[simp]
theorem normCoeffNat_zero (d k : ℕ) : normCoeffNat d 0 k = 0 := by
  simp [normCoeffNat]

@[simp]
theorem normCoeffNat_add (d : ℕ) (F G : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    normCoeffNat d (F + G) k = normCoeffNat d F k + normCoeffNat d G k := by
  unfold normCoeffNat
  split_ifs
  · rw [show (F + G).coeff (bivarDeg d k) = F.coeff (bivarDeg d k) + G.coeff (bivarDeg d k) from
      map_add (MvPolynomial.lcoeff ℝ (bivarDeg d k)) F G, add_div]
  · simp

@[simp]
theorem normCoeffNat_sub (d : ℕ) (F G : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    normCoeffNat d (F - G) k = normCoeffNat d F k - normCoeffNat d G k := by
  unfold normCoeffNat
  split_ifs
  · rw [MvPolynomial.coeff_sub, sub_div]
  · simp

@[simp]
theorem normCoeffNat_smul (d : ℕ) (a : ℝ) (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    normCoeffNat d (a • F) k = a * normCoeffNat d F k := by
  unfold normCoeffNat
  split_ifs
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_div_assoc]
  · simp

@[simp]
theorem normCoeffNat_C_mul (d : ℕ) (a : ℝ) (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    normCoeffNat d (C a * F) k = a * normCoeffNat d F k := by
  rw [← smul_eq_C_mul, normCoeffNat_smul]

theorem choose_mul_normCoeffNat {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : k ≤ d) :
    (d.choose k : ℝ) * normCoeffNat d F k = F.coeff (bivarDeg d k) := by
  rw [normCoeffNat_of_le F hk]
  have hpos : (d.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  exact mul_div_cancel₀ _ hpos

/-- The finite binomial-normalized coefficient sequence of a binary form. -/
noncomputable def normCoeff (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (k : Fin (d + 1)) : ℝ :=
  normCoeffNat d F k.1

theorem normCoeff_def (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (k : Fin (d + 1)) :
    normCoeff d F k = normCoeffNat d F k.1 := by rfl

theorem normCoeff_eq_div (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (k : Fin (d + 1)) :
    normCoeff d F k = F.coeff (bivarDeg d k.1) / (d.choose k.1 : ℝ) :=
  normCoeffNat_of_le F (Nat.lt_succ_iff.mp k.2)

@[simp]
theorem normCoeff_zero (d : ℕ) (k : Fin (d + 1)) : normCoeff d 0 k = 0 :=
  normCoeffNat_zero d k.1

@[simp]
theorem normCoeff_add (d : ℕ) (F G : MvPolynomial (Fin 2) ℝ) (k : Fin (d + 1)) :
    normCoeff d (F + G) k = normCoeff d F k + normCoeff d G k :=
  normCoeffNat_add d F G k.1

@[simp]
theorem normCoeff_sub (d : ℕ) (F G : MvPolynomial (Fin 2) ℝ) (k : Fin (d + 1)) :
    normCoeff d (F - G) k = normCoeff d F k - normCoeff d G k :=
  normCoeffNat_sub d F G k.1

@[simp]
theorem normCoeff_smul (d : ℕ) (a : ℝ) (F : MvPolynomial (Fin 2) ℝ) (k : Fin (d + 1)) :
    normCoeff d (a • F) k = a * normCoeff d F k :=
  normCoeffNat_smul d a F k.1

/-- The homogeneous binary form with the prescribed normalized coefficient sequence. -/
noncomputable def ofNormCoeff (d : ℕ) (c : Fin (d + 1) → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k : Fin (d + 1), C ((d.choose k.1 : ℝ) * c k) * X 0 ^ k.1 * X 1 ^ (d - k.1)

theorem ofNormCoeff_def (d : ℕ) (c : Fin (d + 1) → ℝ) :
    ofNormCoeff d c =
      ∑ k : Fin (d + 1), C ((d.choose k.1 : ℝ) * c k) * X 0 ^ k.1 * X 1 ^ (d - k.1) := by rfl

theorem ofNormCoeff_eq_sum_monomial (d : ℕ) (c : Fin (d + 1) → ℝ) :
    ofNormCoeff d c = ∑ k : Fin (d + 1), monomial (bivarDeg d k.1) ((d.choose k.1 : ℝ) * c k) := by
  rw [ofNormCoeff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bivarDeg_def, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial,
    mul_one, mul_one]

theorem isHomogeneous_ofNormCoeff (d : ℕ) (c : Fin (d + 1) → ℝ) :
    (ofNormCoeff d c).IsHomogeneous d := by
  rw [ofNormCoeff_eq_sum_monomial]
  refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  exact isHomogeneous_monomial (R := ℝ) ((d.choose k.1 : ℝ) * c k)
    (bivarDeg_sum_eq (Nat.lt_succ_iff.mp k.2))

theorem coeff_ofNormCoeff_bivarDeg (d : ℕ) (c : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    (ofNormCoeff d c).coeff (bivarDeg d j.1) = (d.choose j.1 : ℝ) * c j := by
  rw [ofNormCoeff_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext (bivarDeg_eq_iff.mp h)) hkj
  · intro h; exact absurd (Finset.mem_univ j) h

@[simp]
theorem normCoeff_ofNormCoeff (d : ℕ) (c : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    normCoeff d (ofNormCoeff d c) j = c j := by
  rw [normCoeff_eq_div, coeff_ofNormCoeff_bivarDeg]
  have hpos : (d.choose j.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)).ne'
  exact mul_div_cancel_left₀ _ hpos

theorem normCoeffNat_ofNormCoeff (d : ℕ) (c : Fin (d + 1) → ℝ) {k : ℕ} (hk : k ≤ d) :
    normCoeffNat d (ofNormCoeff d c) k = c ⟨k, Nat.lt_succ_of_le hk⟩ :=
  normCoeff_ofNormCoeff d c ⟨k, Nat.lt_succ_of_le hk⟩

theorem ofNormCoeff_normCoeff {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) :
    ofNormCoeff d (normCoeff d F) = F := by
  ext m
  by_cases hm : m.sum (fun _ n ↦ n) = d
  · obtain ⟨hm_eq, hle⟩ := eq_bivarDeg_of_sum_eq hm
    let j : Fin (d + 1) := ⟨m 0, Nat.lt_succ_of_le hle⟩
    rw [hm_eq]
    change (ofNormCoeff d (normCoeff d F)).coeff (bivarDeg d j.1) = F.coeff (bivarDeg d j.1)
    rw [coeff_ofNormCoeff_bivarDeg, normCoeff_def, choose_mul_normCoeffNat F hle]
  · rw [(isHomogeneous_ofNormCoeff d (normCoeff d F)).coeff_eq_zero hm, hF.coeff_eq_zero hm]

theorem eq_of_normCoeff_eq {d : ℕ} {F G : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (h : normCoeff d F = normCoeff d G) : F = G := by
  rw [← ofNormCoeff_normCoeff hF, ← ofNormCoeff_normCoeff hG, h]

theorem normCoeffNat_X_zero_pow (d k : ℕ) :
    normCoeffNat d (X 0 ^ d) k = if k = d then 1 else 0 := by
  unfold normCoeffNat
  have hX : (X 0 : MvPolynomial (Fin 2) ℝ) ^ d = monomial (bivarDeg d d) 1 := by
    rw [bivarDeg_def, Nat.sub_self, Finsupp.single_zero, add_zero, X_pow_eq_monomial]
  rw [hX, coeff_monomial]
  by_cases hkd : k = d
  · subst hkd; simp
  · have hne : bivarDeg d d ≠ bivarDeg d k := fun h ↦ hkd (bivarDeg_eq_iff.mp h).symm
    simp [hkd, hne]

theorem normCoeffNat_X_one_pow (d k : ℕ) :
    normCoeffNat d (X 1 ^ d) k = if k = 0 then 1 else 0 := by
  unfold normCoeffNat
  have hY : (X 1 : MvPolynomial (Fin 2) ℝ) ^ d = monomial (bivarDeg d 0) 1 := by
    rw [bivarDeg_def, Nat.sub_zero, Finsupp.single_zero, zero_add, X_pow_eq_monomial]
  rw [hY, coeff_monomial]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hne : bivarDeg d 0 ≠ bivarDeg d k := fun h ↦ hk0 (bivarDeg_eq_iff.mp h).symm
    simp [hk0, hne]

theorem normCoeffNat_pderiv_zero {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hd : 1 ≤ d)
    (hk : k ≤ d - 1) :
    normCoeffNat (d - 1) (pderiv 0 F) k = (d : ℝ) * normCoeffNat d F (k + 1) := by
  rw [normCoeffNat_of_le _ hk, normCoeffNat_of_le _ (by lia : k + 1 ≤ d)]
  have hdeg : bivarDeg (d - 1) k + Finsupp.single 0 1 = bivarDeg d (k + 1) := by
    ext i
    fin_cases i
    · simp [bivarDeg]
    · simp [bivarDeg]; lia
  rw [coeff_pderiv, hdeg, bivarDeg_apply_zero]
  have hnat : d * (d - 1).choose k = (k + 1) * d.choose (k + 1) := by
    have := Nat.add_one_mul_choose_eq (d - 1) k
    rw [Nat.sub_add_cancel hd] at this
    linarith
  have hch : (d : ℝ) * ((d - 1).choose k : ℝ) = ((k : ℝ) + 1) * (d.choose (k + 1) : ℝ) := by
    exact_mod_cast hnat
  have hpos1 : ((d - 1).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hpos2 : (d.choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia : k + 1 ≤ d)).ne'
  field_simp [hpos1, hpos2]
  linear_combination - F.coeff (bivarDeg d (k + 1)) * hch

theorem normCoeffNat_pderiv_one {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hd : 1 ≤ d)
    (hk : k ≤ d - 1) :
    normCoeffNat (d - 1) (pderiv 1 F) k = (d : ℝ) * normCoeffNat d F k := by
  rw [normCoeffNat_of_le _ hk, normCoeffNat_of_le _ (by lia : k ≤ d)]
  have hdeg : bivarDeg (d - 1) k + Finsupp.single 1 1 = bivarDeg d k := by
    ext i
    fin_cases i
    · simp [bivarDeg]
    · simp [bivarDeg]; lia
  rw [coeff_pderiv, hdeg, bivarDeg_apply_one]
  have hnat : d * (d - 1).choose k = ((d - 1 - k) + 1) * d.choose k := by
    have h1 : d - 1 - k + 1 = d - k := by lia
    have h2 := Nat.add_one_mul_choose_eq (d - 1) (d - 1 - k)
    have h4 : (d - 1) + 1 = d := by lia
    have h5 : (d - 1).choose (d - 1 - k) = (d - 1).choose k := Nat.choose_symm (by lia)
    have h6 : d.choose (d - k) = d.choose k := Nat.choose_symm (by lia)
    rw [h4, h5, h1, h6] at h2
    rw [h1, Nat.mul_comm (d - k)]
    exact h2
  have hch : (d : ℝ) * ((d - 1).choose k : ℝ) = (((d - 1 - k : ℕ) : ℝ) + 1) * (d.choose k : ℝ) := by
    exact_mod_cast hnat
  have hpos1 : ((d - 1).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hpos2 : (d.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia : k ≤ d)).ne'
  field_simp [hpos1, hpos2]
  linear_combination - F.coeff (bivarDeg d k) * hch

theorem tendsto_coeff_iff_tendsto_normCoeff {d : ℕ}
    {Fn : ℕ → MvPolynomial (Fin 2) ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hFn : ∀ n, (Fn n).IsHomogeneous d) (hF : F.IsHomogeneous d) :
    (∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m))) ↔
    ∀ k : Fin (d + 1),
      Filter.Tendsto (fun n ↦ normCoeff d (Fn n) k) Filter.atTop (nhds (normCoeff d F k)) := by
  constructor
  · intro h k
    simp only [normCoeff_eq_div]
    exact (h (bivarDeg d k.1)).div_const _
  · intro h m
    by_cases hm : m.sum (fun _ r ↦ r) = d
    · obtain ⟨hm_eq, hle⟩ := eq_bivarDeg_of_sum_eq hm
      let k : Fin (d + 1) := ⟨m 0, Nat.lt_succ_of_le hle⟩
      have heq : ∀ G : MvPolynomial (Fin 2) ℝ,
          G.coeff m = (d.choose (m 0) : ℝ) * normCoeff d G k := fun G ↦ by
        conv_lhs => rw [hm_eq]
        rw [normCoeff_def]
        exact (choose_mul_normCoeffNat G hle).symm
      simp_rw [heq]
      exact (h k).const_mul _
    · have hzero : ∀ n, (Fn n).coeff m = 0 := fun n ↦ (hFn n).coeff_eq_zero hm
      simp_rw [hzero, hF.coeff_eq_zero hm]
      exact tendsto_const_nhds

/-- The `(i + 1)` by `(d - i + 1)` Toeplitz matrix with entries `c_(i+q-p)`. -/
noncomputable def toeplitzMatrix (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    Matrix (Fin (i + 1)) (Fin (d - i + 1)) ℝ :=
  Matrix.of fun p q ↦ normCoeffNat d F (i + q.1 - p.1)

theorem toeplitzMatrix_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    toeplitzMatrix d i F = Matrix.of fun p q ↦ normCoeffNat d F (i + q.1 - p.1) := by rfl

@[simp]
theorem toeplitzMatrix_apply (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (p : Fin (i + 1)) (q : Fin (d - i + 1)) :
    toeplitzMatrix d i F p q = normCoeffNat d F (i + q.1 - p.1) := by rfl

@[simp]
theorem toeplitzMatrix_zero (d i : ℕ) : toeplitzMatrix d i 0 = 0 := by
  ext p q; simp

@[simp]
theorem toeplitzMatrix_add (d i : ℕ) (F G : MvPolynomial (Fin 2) ℝ) :
    toeplitzMatrix d i (F + G) = toeplitzMatrix d i F + toeplitzMatrix d i G := by
  ext p q; simp

@[simp]
theorem toeplitzMatrix_smul (d i : ℕ) (a : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    toeplitzMatrix d i (a • F) = a • toeplitzMatrix d i F := by
  ext p q; simp

/-- The upper infinite Toeplitz matrix of the normalized coefficient sequence. -/
noncomputable def biInfToeplitz (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun p q ↦ if p ≤ q then normCoeffNat d F (q - p) else 0

theorem biInfToeplitz_def (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    biInfToeplitz d F =
      Matrix.of fun p q ↦ if p ≤ q then normCoeffNat d F (q - p) else 0 := by rfl

@[simp]
theorem biInfToeplitz_apply (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (p q : ℕ) :
    biInfToeplitz d F p q = if p ≤ q then normCoeffNat d F (q - p) else 0 := by rfl

theorem toeplitzMatrix_eq_biInfToeplitz (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (p : Fin (i + 1)) (q : Fin (d - i + 1)) :
    toeplitzMatrix d i F p q = biInfToeplitz d F p.1 (q.1 + i) := by
  have hle : p.1 ≤ q.1 + i := by lia
  simp only [toeplitzMatrix_apply, biInfToeplitz_apply, hle, ↓reduceIte]
  congr 1; lia

/-- minor; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def minor {ι κ R : Type*} [CommRing R] {k : ℕ} (A : Matrix ι κ R)
    (I : Fin k → ι) (J : Fin k → κ) : R :=
  (A.submatrix I J).det

theorem minor_def {ι κ R : Type*} [CommRing R] {k : ℕ} (A : Matrix ι κ R)
    (I : Fin k → ι) (J : Fin k → κ) :
    minor A I J = (A.submatrix I J).det := by rfl

/-- maxMinor; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def maxMinor {κ R : Type*} [CommRing R] {r : ℕ} (A : Matrix (Fin (r + 1)) κ R)
    (K : Fin (r + 1) → κ) : R :=
  (A.submatrix id K).det

theorem maxMinor_def {κ R : Type*} [CommRing R] {r : ℕ} (A : Matrix (Fin (r + 1)) κ R)
    (K : Fin (r + 1) → κ) :
    maxMinor A K = (A.submatrix id K).det := by rfl

/-- IsConsecutiveSubmatrix; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def IsConsecutiveSubmatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∃ (i₀ j₀ : ℕ) (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n), M = A.contiguousSubmatrix k hi hj

theorem isConsecutiveSubmatrix_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    IsConsecutiveSubmatrix A M ↔
      ∃ (i₀ j₀ : ℕ) (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        M = A.contiguousSubmatrix k hi hj := Iff.rfl

/-- IsInitialSubmatrix; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def IsInitialSubmatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∃ (i₀ j₀ : ℕ) (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    (i₀ = 0 ∨ j₀ = 0) ∧ M = A.contiguousSubmatrix k hi hj

theorem isInitialSubmatrix_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    IsInitialSubmatrix A M ↔
      ∃ (i₀ j₀ : ℕ) (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        (i₀ = 0 ∨ j₀ = 0) ∧ M = A.contiguousSubmatrix k hi hj := Iff.rfl

/-- Every Toeplitz matrix of order at most `i` is totally positive. -/
def IsStronglyTotallyPositive (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ j ≤ i, (toeplitzMatrix d j F).IsTotallyPositive

theorem isStronglyTotallyPositive_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    IsStronglyTotallyPositive d i F ↔ ∀ j ≤ i, (toeplitzMatrix d j F).IsTotallyPositive := Iff.rfl

/-- Every Toeplitz matrix of order at most `i` is totally nonnegative. -/
def IsStronglyTotallyNonneg (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ j ≤ i, (toeplitzMatrix d j F).IsTotallyNonnegRect

theorem isStronglyTotallyNonneg_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    IsStronglyTotallyNonneg d i F ↔ ∀ j ≤ i, (toeplitzMatrix d j F).IsTotallyNonnegRect := Iff.rfl

theorem IsStronglyTotallyNonneg.toeplitzMatrix {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (h : IsStronglyTotallyNonneg d i F) : (toeplitzMatrix d i F).IsTotallyNonnegRect :=
  h i le_rfl

theorem IsStronglyTotallyPositive.toeplitzMatrix {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (h : IsStronglyTotallyPositive d i F) : (toeplitzMatrix d i F).IsTotallyPositive :=
  h i le_rfl

theorem IsStronglyTotallyPositive.isStronglyTotallyNonneg {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (h : IsStronglyTotallyPositive d i F) : IsStronglyTotallyNonneg d i F :=
  fun j hj ↦ (h j hj).isTotallyNonnegRect

/-- The apolar quotient algebra of a binary form. -/
abbrev ApolarAlg (F : MvPolynomial (Fin 2) ℝ) : Type :=
  MvPolynomial (Fin 2) ℝ ⧸ MvPolynomial.apolarAnnihilator F

/-- The canonical algebra homomorphism to the apolar quotient. -/
noncomputable def apolarMk (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ApolarAlg F :=
  Ideal.Quotient.mkₐ ℝ (MvPolynomial.apolarAnnihilator F)

theorem apolarMk_def (F : MvPolynomial (Fin 2) ℝ) :
    apolarMk F = Ideal.Quotient.mkₐ ℝ (MvPolynomial.apolarAnnihilator F) := by rfl

theorem apolarMk_eq_zero_iff {F g : MvPolynomial (Fin 2) ℝ} :
    apolarMk F g = 0 ↔ diffOp g F = 0 := by
  change Ideal.Quotient.mk (apolarAnnihilator F) g = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_apolarAnnihilator_iff]

theorem apolarMk_surjective (F : MvPolynomial (Fin 2) ℝ) :
    Function.Surjective (apolarMk F) :=
  Ideal.Quotient.mk_surjective

/-- The homogeneous degree-`k` component of the apolar quotient. -/
noncomputable def apolarPiece (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    Submodule ℝ (ApolarAlg F) :=
  Submodule.map (apolarMk F).toLinearMap (homogeneousSubmodule (Fin 2) ℝ k)

theorem apolarPiece_def (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    apolarPiece F k =
      Submodule.map (apolarMk F).toLinearMap (homogeneousSubmodule (Fin 2) ℝ k) := by rfl

theorem mem_apolarPiece_iff {F : MvPolynomial (Fin 2) ℝ} {k : ℕ} {α : ApolarAlg F} :
    α ∈ apolarPiece F k ↔ ∃ g : MvPolynomial (Fin 2) ℝ, g.IsHomogeneous k ∧ apolarMk F g = α := by
  simp [apolarPiece, mem_homogeneousSubmodule]

private noncomputable def diffOpConstLin (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun g := constantCoeff (diffOp g F)
  map_add' g₁ g₂ := by simp
  map_smul' c g := by simp

/-- The orientation functional induced by the constant coefficient of differentiation. -/
noncomputable def apolarTrace (F : MvPolynomial (Fin 2) ℝ) : ApolarAlg F →ₗ[ℝ] ℝ :=
  Submodule.liftQ ((apolarAnnihilator F).restrictScalars ℝ) (diffOpConstLin F)
    (by
      intro g hg
      simp only [Submodule.restrictScalars_mem, mem_apolarAnnihilator_iff] at hg
      simp [diffOpConstLin, hg])

@[simp]
theorem apolarTrace_apolarMk (F g : MvPolynomial (Fin 2) ℝ) :
    apolarTrace F (apolarMk F g) = constantCoeff (diffOp g F) := by rfl

/-- The largest dimension of a homogeneous component of the apolar algebra. -/
noncomputable def spernerNumber (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) : ℕ :=
  (Finset.range (d + 1)).sup fun k ↦ Module.finrank ℝ (apolarPiece F k)

theorem spernerNumber_def (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    spernerNumber d F =
      (Finset.range (d + 1)).sup fun k ↦ Module.finrank ℝ (apolarPiece F k) := by rfl

theorem finrank_apolarPiece_le_spernerNumber {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : k ≤ d) :
    Module.finrank ℝ (apolarPiece F k) ≤ spernerNumber d F :=
  Finset.le_sup (f := fun k ↦ Module.finrank ℝ (apolarPiece F k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The positive open cone of linear forms `a X₀ + b X₁` with `a, b > 0`. -/
def stdOpenCone : Set (MvPolynomial (Fin 2) ℝ) :=
  {ℓ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ℓ = C a * X 0 + C b * X 1}

theorem mem_stdOpenCone_iff {ℓ : MvPolynomial (Fin 2) ℝ} :
    ℓ ∈ stdOpenCone ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ℓ = C a * X 0 + C b * X 1 := Iff.rfl

/-- The nonnegative closed cone of linear forms, with the zero form excluded. -/
def stdClosedCone : Set (MvPolynomial (Fin 2) ℝ) :=
  {ℓ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = C a * X 0 + C b * X 1}

theorem mem_stdClosedCone_iff {ℓ : MvPolynomial (Fin 2) ℝ} :
    ℓ ∈ stdClosedCone ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = C a * X 0 + C b * X 1 := Iff.rfl

theorem stdOpenCone_subset_stdClosedCone : stdOpenCone ⊆ stdClosedCone := by
  rintro ℓ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, ha.le, hb.le, Or.inl ha.ne', rfl⟩

theorem isHomogeneous_of_mem_stdClosedCone {ℓ : MvPolynomial (Fin 2) ℝ} (h : ℓ ∈ stdClosedCone) :
    ℓ.IsHomogeneous 1 := by
  obtain ⟨a, b, _, _, _, rfl⟩ := h
  exact ((isHomogeneous_C (Fin 2) a).mul (isHomogeneous_X ℝ 0)).add
    ((isHomogeneous_C (Fin 2) b).mul (isHomogeneous_X ℝ 1))

theorem isHomogeneous_of_mem_stdOpenCone {ℓ : MvPolynomial (Fin 2) ℝ} (h : ℓ ∈ stdOpenCone) :
    ℓ.IsHomogeneous 1 :=
  isHomogeneous_of_mem_stdClosedCone (stdOpenCone_subset_stdClosedCone h)

/-- monomBasis; adapted from `Papers.arxiv_2602_09976.Basic`. -/
noncomputable def monomBasis (r : ℕ) (p : Fin (r + 1)) : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ p.1 * X 1 ^ (r - p.1)

theorem monomBasis_def (r : ℕ) (p : Fin (r + 1)) :
    monomBasis r p = X 0 ^ p.1 * X 1 ^ (r - p.1) := by rfl

theorem isHomogeneous_monomBasis (r : ℕ) (p : Fin (r + 1)) :
    (monomBasis r p).IsHomogeneous r := by
  have h1 : (X 0 ^ p.1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous p.1 := by
    simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow p.1
  have h2 : (X 1 ^ (r - p.1) : MvPolynomial (Fin 2) ℝ).IsHomogeneous (r - p.1) := by
    simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow (r - p.1)
  have hsum : p.1 + (r - p.1) = r := by lia
  simpa [monomBasis, hsum] using h1.mul h2

/-- linearProd; adapted from `Papers.arxiv_2602_09976.Basic`. -/
noncomputable def linearProd {m : ℕ} (x y : Fin m → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∏ s : Fin m, (C (x s) * X 0 + C (y s) * X 1)

theorem linearProd_def {m : ℕ} (x y : Fin m → ℝ) :
    linearProd x y = ∏ s : Fin m, (C (x s) * X 0 + C (y s) * X 1) := by rfl

theorem isHomogeneous_linearProd {m : ℕ} (x y : Fin m → ℝ) :
    (linearProd x y).IsHomogeneous m := by
  rw [linearProd_def]
  have h := IsHomogeneous.prod (Finset.univ : Finset (Fin m))
    (fun s ↦ C (x s) * X 0 + C (y s) * X 1) (fun _ ↦ 1) (fun s _ ↦
      ((isHomogeneous_C (Fin 2) (x s)).mul (isHomogeneous_X ℝ 0)).add
        ((isHomogeneous_C (Fin 2) (y s)).mul (isHomogeneous_X ℝ 1)))
  simpa using h

/-- The mixed Hessian in the monomial basis of the degree-`r` component. -/
noncomputable def mixedHessian (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (x y : Fin (d - 2 * r) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun p q ↦
    constantCoeff (diffOp (linearProd x y * monomBasis r p * monomBasis r q) F)

theorem mixedHessian_def (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ) (x y : Fin (d - 2 * r) → ℝ) :
    mixedHessian d r F x y = Matrix.of fun p q ↦
      constantCoeff (diffOp (linearProd x y * monomBasis r p * monomBasis r q) F) := by rfl

@[simp]
theorem mixedHessian_apply (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (x y : Fin (d - 2 * r) → ℝ) (p q : Fin (r + 1)) :
    mixedHessian d r F x y p q =
      constantCoeff (diffOp (linearProd x y * monomBasis r p * monomBasis r q) F) := by rfl

theorem mixedHessian_isSymm (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (x y : Fin (d - 2 * r) → ℝ) : (mixedHessian d r F x y).IsSymm := by
  ext p q
  simp only [transpose_apply, mixedHessian_apply]
  have hmul : linearProd x y * monomBasis r q * monomBasis r p =
      linearProd x y * monomBasis r p * monomBasis r q := by ring
  rw [hmul]

/-- permutedMixedHessian; adapted from `Papers.arxiv_2602_09976.Basic`. -/
noncomputable def permutedMixedHessian (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (x y : Fin (d - 2 * r) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.exchangeMatrix (r + 1) ℝ * mixedHessian d r F x y

theorem permutedMixedHessian_def (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (x y : Fin (d - 2 * r) → ℝ) :
    permutedMixedHessian d r F x y =
      Matrix.exchangeMatrix (r + 1) ℝ * mixedHessian d r F x y := by rfl

@[simp]
theorem permutedMixedHessian_apply (d r : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (x y : Fin (d - 2 * r) → ℝ) (p q : Fin (r + 1)) :
    permutedMixedHessian d r F x y p q =
      constantCoeff (diffOp (linearProd x y * monomBasis r p.rev * monomBasis r q) F) := by
  rw [permutedMixedHessian_def, Matrix.exchangeMatrix_mul, submatrix_apply, id_eq,
    mixedHessian_apply]

/-- derivHessian; adapted from `Papers.arxiv_2602_09976.Basic`. -/
noncomputable def derivHessian (d j a : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
  Matrix.of fun p q ↦
    constantCoeff (diffOp (X 0 ^ a * X 1 ^ (d - 2 * j - a) * monomBasis j p * monomBasis j q) F)

theorem derivHessian_def (d j a : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    derivHessian d j a F = Matrix.of fun p q ↦
      constantCoeff
        (diffOp (X 0 ^ a * X 1 ^ (d - 2 * j - a) * monomBasis j p * monomBasis j q) F) := by rfl

@[simp]
theorem derivHessian_apply (d j a : ℕ) (F : MvPolynomial (Fin 2) ℝ) (p q : Fin (j + 1)) :
    derivHessian d j a F p q =
      constantCoeff
        (diffOp (X 0 ^ a * X 1 ^ (d - 2 * j - a) * monomBasis j p * monomBasis j q) F) := by rfl

theorem derivHessian_eq_mixedHessian {d j a : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ d - 2 * j) :
    derivHessian d j a F =
      mixedHessian d j F (fun s ↦ if s.1 < a then 1 else 0)
        (fun s ↦ if s.1 < a then 0 else 1) := by
  ext p q
  simp only [derivHessian_apply, mixedHessian_apply]
  have hprod_eq : linearProd (fun s : Fin (d - 2 * j) ↦ if s.1 < a then (1 : ℝ) else 0)
      (fun s ↦ if s.1 < a then (0 : ℝ) else 1) = X 0 ^ a * X 1 ^ (d - 2 * j - a) := by
    rw [linearProd_def]
    trans (∏ s : Fin (d - 2 * j), if s.1 < a then (X 0 : MvPolynomial (Fin 2) ℝ) else X 1)
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard1 : (Finset.univ.filter fun s : Fin (d - 2 * j) ↦ s.1 < a).card = a := by
      have : (Finset.univ.filter fun s : Fin (d - 2 * j) ↦ s.1 < a) =
          (Finset.range a).attach.map
            ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ha⟩,
              fun x y h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun h ↦ ⟨s.1, Finset.mem_range.mpr h, rfl⟩,
          fun ⟨n, hn, hns⟩ ↦ by rw [← hns]; exact Finset.mem_range.mp hn⟩
      rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hcard2 :
        (Finset.univ.filter fun s : Fin (d - 2 * j) ↦ ¬ s.1 < a).card = d - 2 * j - a := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (d - 2 * j)))) (p := fun s ↦ s.1 < a)
      rw [hcard1, Finset.card_fin] at hadd
      lia
    rw [hcard1, hcard2]
  rw [hprod_eq]

/-- SatisfiesMixedSL; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def SatisfiesMixedSL (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (K : Set (MvPolynomial (Fin 2) ℝ)) : Prop :=
  ∀ j ≤ i, ∀ ℓ : Fin (d - 2 * j) → MvPolynomial (Fin 2) ℝ,
    (∀ s, ℓ s ∈ K) →
    ∀ α ∈ apolarPiece F j, apolarMk F (∏ s, ℓ s) * α = 0 → α = 0

theorem satisfiesMixedSL_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (K : Set (MvPolynomial (Fin 2) ℝ)) :
    SatisfiesMixedSL d i F K ↔
      ∀ j ≤ i, ∀ ℓ : Fin (d - 2 * j) → MvPolynomial (Fin 2) ℝ,
        (∀ s, ℓ s ∈ K) →
        ∀ α ∈ apolarPiece F j, apolarMk F (∏ s, ℓ s) * α = 0 → α = 0 := Iff.rfl

/-- Mixed Hodge–Riemann relations through order `i` for the apolar algebra on the cone `K`. -/
def SatisfiesMixedHRR (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (K : Set (MvPolynomial (Fin 2) ℝ)) : Prop :=
  ∀ j ≤ i, ∀ (ℓ₀ : MvPolynomial (Fin 2) ℝ) (ℓ : Fin (d - 2 * j) → MvPolynomial (Fin 2) ℝ),
    ℓ₀ ∈ K → (∀ s, ℓ s ∈ K) →
    ∀ α ∈ apolarPiece F j,
      apolarMk F (ℓ₀ * ∏ s, ℓ s) * α = 0 → α ≠ 0 →
      0 < (-1 : ℝ) ^ j * apolarTrace F (apolarMk F (∏ s, ℓ s) * α * α)

theorem satisfiesMixedHRR_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (K : Set (MvPolynomial (Fin 2) ℝ)) :
    SatisfiesMixedHRR d i F K ↔
      ∀ j ≤ i, ∀ (ℓ₀ : MvPolynomial (Fin 2) ℝ) (ℓ : Fin (d - 2 * j) → MvPolynomial (Fin 2) ℝ),
        ℓ₀ ∈ K → (∀ s, ℓ s ∈ K) →
        ∀ α ∈ apolarPiece F j,
          apolarMk F (ℓ₀ * ∏ s, ℓ s) * α = 0 → α ≠ 0 →
          0 < (-1 : ℝ) ^ j * apolarTrace F (apolarMk F (∏ s, ℓ s) * α * α) := Iff.rfl

theorem SatisfiesMixedHRR.mono_deg {d i₁ i₂ : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (h : SatisfiesMixedHRR d i₂ F K) (hi : i₁ ≤ i₂) :
    SatisfiesMixedHRR d i₁ F K :=
  fun j hj ↦ h j (hj.trans hi)

theorem SatisfiesMixedHRR.anti_cone {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K₁ K₂ : Set (MvPolynomial (Fin 2) ℝ)} (h : SatisfiesMixedHRR d i F K₂) (hK : K₁ ⊆ K₂) :
    SatisfiesMixedHRR d i F K₁ :=
  fun j hj ℓ₀ ℓ h0 hℓ ↦ h j hj ℓ₀ ℓ (hK h0) (fun s ↦ hK (hℓ s))

theorem SatisfiesMixedHRR.satisfiesMixedSL {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (h : SatisfiesMixedHRR d i F K) (hK : K.Nonempty) :
    SatisfiesMixedSL d i F K := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hK
  intro j hj ℓ hℓ α hα hmul
  by_contra hne
  have hprim : apolarMk F (ℓ₀ * ∏ s, ℓ s) * α = 0 := by
    rw [map_mul, mul_assoc, hmul, mul_zero]
  have hpos := h j hj ℓ₀ ℓ hℓ₀ hℓ α hα hprim hne
  rw [hmul, zero_mul, map_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

theorem satisfiesMixedHRR_zero (d i : ℕ) (K : Set (MvPolynomial (Fin 2) ℝ)) :
    SatisfiesMixedHRR d i 0 K := by
  intro j _ ℓ₀ ℓ _ _ α hα _ hne
  obtain ⟨g, _, rfl⟩ := mem_apolarPiece_iff.mp hα
  exact absurd (apolarMk_eq_zero_iff.mpr (by simp)) hne

/-- A homogeneous binary form whose permuted higher Hessian determinants are positive
through order `i`, as in arXiv:2602.09976v1. -/
def IsStrictlyHigherLorentzian (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Prop :=
  F.IsHomogeneous d ∧
    ∀ j ≤ i, ∀ a ≤ d - 2 * j,
      0 < (Matrix.exchangeMatrix (j + 1) ℝ * derivHessian d j a F).det

theorem isStrictlyHigherLorentzian_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    IsStrictlyHigherLorentzian d i F ↔
      F.IsHomogeneous d ∧
        ∀ j ≤ i, ∀ a ≤ d - 2 * j,
          0 < (Matrix.exchangeMatrix (j + 1) ℝ * derivHessian d j a F).det := Iff.rfl

/-- A homogeneous binary form that is a coefficientwise limit of strictly higher
Lorentzian forms of order `i`. The zero polynomial is allowed. -/
def IsHigherLorentzian (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Prop :=
  F.IsHomogeneous d ∧
    ∃ Fn : ℕ → MvPolynomial (Fin 2) ℝ,
      (∀ n, IsStrictlyHigherLorentzian d i (Fn n)) ∧
      ∀ m : Fin 2 →₀ ℕ,
        Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m))

theorem isHigherLorentzian_def (d i : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    IsHigherLorentzian d i F ↔
      F.IsHomogeneous d ∧
        ∃ Fn : ℕ → MvPolynomial (Fin 2) ℝ,
          (∀ n, IsStrictlyHigherLorentzian d i (Fn n)) ∧
          ∀ m : Fin 2 →₀ ℕ,
            Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m)) := Iff.rfl

theorem IsStrictlyHigherLorentzian.isHigherLorentzian {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (h : IsStrictlyHigherLorentzian d i F) : IsHigherLorentzian d i F :=
  ⟨h.1, fun _ ↦ F, fun _ ↦ h, fun _ ↦ tendsto_const_nhds⟩

/-- alphaStat; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def alphaStat (i r : ℕ) (K : Fin (r + 1) → ℕ) : ℕ :=
  ∑ q : Fin (r + 1), ((i + q.1) - (r + K q))

theorem alphaStat_def (i r : ℕ) (K : Fin (r + 1) → ℕ) :
    alphaStat i r K = ∑ q : Fin (r + 1), ((i + q.1) - (r + K q)) := by rfl

/-- alphaStatPart; adapted from `Papers.arxiv_2602_09976.Basic`. -/
def alphaStatPart (i a r : ℕ) (ν : Fin (r + 1) → ℕ) : ℕ :=
  ∑ q : Fin (r + 1), (i - (a + ν q))

theorem alphaStatPart_def (i a r : ℕ) (ν : Fin (r + 1) → ℕ) :
    alphaStatPart i a r ν = ∑ q : Fin (r + 1), (i - (a + ν q)) := by rfl

theorem alphaStatPart_eq_alphaStat {i a r : ℕ} {K ν : Fin (r + 1) → ℕ}
    (h : ∀ q : Fin (r + 1), a + ν q.rev + q.1 = r + K q) :
    alphaStatPart i a r ν = alphaStat i r K := by
  rw [alphaStatPart_def, alphaStat_def, ← Equiv.sum_comp (Fin.revPerm (n := r + 1))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq := h q
  change i - (a + ν q.rev) = (i + q.1) - (r + K q)
  lia

end RealRooted.BinaryLorentzian
