module

public import RealRooted.BorceaBranden.Applications.RealCoordinatePFMultiplier
public import RealRooted.Mathlib.Algebra.MvPolynomial.Homogenize
import RealRooted.Hyperbolicity
public import RealRooted.Mathlib.Algebra.MvPolynomial.Diagonal
public import Mathlib.RingTheory.Polynomial.Pochhammer
import RealRooted.MultiplierSequence.FiniteHypergeometric
import RealRooted.MultivariateStability.Specialization

/-!
# Multipliers on homogeneous components

We transfer the finite coordinate multiplier theorem to total homogeneous degree by ordinary
homogenization. This is the sufficiency direction of Lemma `stab:finite-multiplier` in
U. Shankar, *Multivariate stability of powered triangular recurrences and parametrised Eulerian
polynomials*, arXiv:2609.15651. No new stability predicate is used.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

/-- Multiply each monomial by the multiplier indexed by its total degree. -/
def homogeneousDiagonal {σ R : Type*} [CommSemiring R] (γ : ℕ → R)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  P.coeff.sum fun m a => monomial m (γ m.degree * a)

@[simp] theorem coeff_homogeneousDiagonal {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (homogeneousDiagonal γ P).coeff m = γ m.degree * P.coeff m := by
  classical
  rw [homogeneousDiagonal, MvPolynomial.sum_def, coeff_sum]
  by_cases hm : m ∈ P.support
  · simp [hm, coeff_monomial]
  · have hz : P.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    simp [hm, hz, coeff_monomial]

@[simp] theorem homogeneousDiagonal_zero {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) : homogeneousDiagonal γ (0 : MvPolynomial σ R) = 0 := by
  ext m
  simp

/-- A homogeneous diagonal action does not increase total degree. -/
theorem totalDegree_homogeneousDiagonal_le {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (P : MvPolynomial σ R) :
    (homogeneousDiagonal γ P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree
  rw [mem_support_iff, coeff_homogeneousDiagonal] at hm
  exact mem_support_iff.mpr (fun hz => hm (by rw [hz, mul_zero]))

/-- The diagonal action is a scalar on each homogeneous component. -/
theorem homogeneousComponent_homogeneousDiagonal {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (P : MvPolynomial σ R) (j : ℕ) :
    homogeneousComponent j (homogeneousDiagonal γ P) =
      C (γ j) * homogeneousComponent j P := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_homogeneousDiagonal, coeff_C_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- A positive degree multiplier preserves coefficientwise nonnegativity. -/
theorem HasNonnegCoeffs.homogeneousDiagonal {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : P.HasNonnegCoeffs) {γ : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    (MvPolynomial.homogeneousDiagonal γ P).HasNonnegCoeffs := by
  intro m
  rw [coeff_homogeneousDiagonal]
  exact mul_nonneg (hγ _) (hP _)

/-- Nonnegativity is only needed on degrees that occur in the input. -/
theorem HasNonnegCoeffs.homogeneousDiagonal_of_nonneg {σ : Type*}
    {P : MvPolynomial σ ℝ} (hP : P.HasNonnegCoeffs) {γ : ℕ → ℝ}
    (hγ : ∀ j ≤ P.totalDegree, 0 ≤ γ j) :
    (MvPolynomial.homogeneousDiagonal γ P).HasNonnegCoeffs := by
  intro m
  rw [coeff_homogeneousDiagonal]
  by_cases hm : P.coeff m = 0
  · rw [hm, mul_zero]
  · exact mul_nonneg (hγ _ (le_totalDegree (mem_support_iff.mpr hm))) (hP _)

/-- A homogeneous multiplier is nonzero when its entries on accessible degrees are nonzero. -/
theorem homogeneousDiagonal_ne_zero {σ : Type*} {P : MvPolynomial σ ℝ}
    {γ : ℕ → ℝ} (hP : P ≠ 0) (hγ : ∀ j ≤ P.totalDegree, γ j ≠ 0) :
    homogeneousDiagonal γ P ≠ 0 := by
  intro hz
  apply hP
  ext m
  by_cases hm : P.coeff m = 0
  · exact hm
  · have hd : m.degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr hm)
    have he := congrArg (fun Q : MvPolynomial σ ℝ => Q.coeff m) hz
    simp only [coeff_homogeneousDiagonal, AddMonoidAlgebra.coeff_zero] at he
    exact ((mul_ne_zero (hγ _ hd) hm) he).elim

/-- The diagonal action is additive. -/
theorem homogeneousDiagonal_add {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (P Q : MvPolynomial σ R) :
    homogeneousDiagonal γ (P + Q) = homogeneousDiagonal γ P + homogeneousDiagonal γ Q := by
  ext m
  simp only [coeff_homogeneousDiagonal, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    mul_add]

@[simp] theorem homogeneousDiagonal_C {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (a : R) :
    homogeneousDiagonal γ (C a : MvPolynomial σ R) = C (γ 0 * a) := by
  classical
  ext m
  simp only [coeff_homogeneousDiagonal, coeff_C]
  split_ifs with h
  · subst m
    simp
  · rw [mul_zero]

/-- Multiplication by a variable shifts the homogeneous multiplier by one. -/
theorem homogeneousDiagonal_X_mul {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (i : σ) (P : MvPolynomial σ R) :
    homogeneousDiagonal γ (X i * P) =
      X i * homogeneousDiagonal (fun j => γ (j + 1)) P := by
  classical
  ext m
  by_cases hi : i ∈ m.support
  · have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    obtain ⟨k, rfl⟩ := exists_add_of_le hle
    simp only [coeff_homogeneousDiagonal, coeff_X_mul, map_add, Finsupp.degree_single]
    rw [add_comm 1]
  · simp only [coeff_homogeneousDiagonal, coeff_X_mul', hi, ite_false, mul_zero]

/-- Homogeneous multipliers commute with variable renaming. -/
theorem homogeneousDiagonal_rename {σ τ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (f : σ → τ) (P : MvPolynomial σ R) :
    homogeneousDiagonal γ (rename f P) = rename f (homogeneousDiagonal γ P) := by
  induction P using MvPolynomial.induction_on generalizing γ with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, homogeneousDiagonal_add, hP, hQ]
  | mul_X P i hP =>
      rw [mul_comm P, map_mul, rename_X, homogeneousDiagonal_X_mul,
        homogeneousDiagonal_X_mul, map_mul, rename_X, hP]

/-- Composition multiplies homogeneous multipliers pointwise. -/
theorem homogeneousDiagonal_comp {σ R : Type*} [CommSemiring R]
    (γ δ : ℕ → R) (P : MvPolynomial σ R) :
    homogeneousDiagonal γ (homogeneousDiagonal δ P) =
      homogeneousDiagonal (fun j => γ j * δ j) P := by
  ext m
  simp only [coeff_homogeneousDiagonal, mul_assoc]

/-- The diagonal action agrees with its scalar on each homogeneous component. -/
theorem homogeneousDiagonal_eq_sum {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (P : MvPolynomial σ R) {d : ℕ} (hd : P.totalDegree ≤ d) :
    homogeneousDiagonal γ P =
      ∑ j ∈ Finset.range (d + 1), C (γ j) * homogeneousComponent j P := by
  rw [← sum_homogeneousComponent_range_of_totalDegree_le (homogeneousDiagonal γ P)
    ((totalDegree_homogeneousDiagonal_le γ P).trans hd)]
  simp_rw [homogeneousComponent_homogeneousDiagonal]

/-- Unit multipliers act as the identity. -/
@[simp] theorem homogeneousDiagonal_one {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) : homogeneousDiagonal (fun _ => 1) P = P := by
  ext m
  simp

/-- Constant scalar multiples pass through the diagonal action. -/
theorem homogeneousDiagonal_C_mul {σ R : Type*} [CommSemiring R]
    (γ : ℕ → R) (a : R) (P : MvPolynomial σ R) :
    homogeneousDiagonal γ (C a * P) = C a * homogeneousDiagonal γ P := by
  ext m
  simp only [coeff_homogeneousDiagonal, coeff_C_mul]
  ring

/-- Equal multipliers on the supported degrees have the same action. -/
theorem homogeneousDiagonal_congr {σ R : Type*} [CommSemiring R]
    {γ δ : ℕ → R} (P : MvPolynomial σ R)
    (h : ∀ j ≤ P.totalDegree, γ j = δ j) :
    homogeneousDiagonal γ P = homogeneousDiagonal δ P := by
  ext m
  rw [coeff_homogeneousDiagonal, coeff_homogeneousDiagonal]
  by_cases hm : P.coeff m = 0
  · rw [hm, mul_zero, mul_zero]
  · rw [h m.degree (le_totalDegree (mem_support_iff.mpr hm))]

/-- On finitely many variables, the Euler operator multiplies by total degree. -/
theorem eulerOperator_eq_homogeneousDiagonal {σ R : Type*} [Fintype σ] [CommSemiring R]
    (P : MvPolynomial σ R) :
    eulerOperator P = homogeneousDiagonal (fun j => (j : R)) P := by
  rw [homogeneousDiagonal_eq_sum _ P le_rfl]
  conv_lhs => rw [← sum_homogeneousComponent_range_of_totalDegree_le P le_rfl]
  simp only [eulerOperator, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact (homogeneousComponent_isHomogeneous j P).eulerOperator_eq_C_mul

end MvPolynomial

namespace RealRooted.BorceaBranden

open _root_.MvPolynomial

/-- The real finite coordinate theorem, with a degree bound only on the selected variable. -/
theorem _root_.RealRooted.MvRealStable.realCoordinateDiagonalOperator
    {σ : Type*} [Finite σ] {P : MvPolynomial σ ℝ} (hP : MvRealStable P)
    (d : ℕ) (γ : ℕ → ℝ) (q : σ)
    (hJ : IsPFPolynomial (jensenPolynomial d γ)) (hd : P.degreeOf q ≤ d) :
    MvRealStableOrZero (realCoordinateDiagonalOperator γ q P) := by
  rw [mvRealStableOrZero_iff_complexifyMv, complexifyMv_realCoordinateDiagonalOperator]
  apply MvUpperHalfPlaneStable.coordinateDiagonalOperator d γ q hJ ?_ hP
  exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
    MvPolynomial.degreeOf_le_iff.mp hd m (MvPolynomial.support_map_subset _ _ hm)

/-- In the distinguished-variable representation, coordinate multipliers multiply coefficients. -/
theorem optionEquivLeft_realCoordinateDiagonalOperator {σ : Type*}
    (γ : ℕ → ℝ) (P : MvPolynomial (Option σ) ℝ) (j : ℕ) :
    (optionEquivLeft ℝ σ (realCoordinateDiagonalOperator γ none P)).coeff j =
      C (γ j) * (optionEquivLeft ℝ σ P).coeff j := by
  ext m
  simp only [optionEquivLeft_coeff_coeff, coeff_realCoordinateDiagonalOperator,
    Finsupp.optionElim_apply_none, coeff_C_mul]

/-- Complementing the degree multiplier acts on the homogenizing coordinate. -/
theorem realCoordinateDiagonalOperator_ordinaryHomogenization {σ : Type*}
    (γ : ℕ → ℝ) (P : MvPolynomial σ ℝ) (d : ℕ) :
    realCoordinateDiagonalOperator (fun j => γ (d - j)) none
        (ordinaryHomogenization P d) =
      ordinaryHomogenization (homogeneousDiagonal γ P) d := by
  apply (optionEquivLeft ℝ σ).injective
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [optionEquivLeft_realCoordinateDiagonalOperator,
    optionEquivLeft_ordinaryHomogenization_coeff,
    optionEquivLeft_ordinaryHomogenization_coeff]
  split_ifs with hj
  · exact (homogeneousComponent_homogeneousDiagonal γ P (d - j)).symm
  · rw [mul_zero]

end RealRooted.BorceaBranden

namespace RealRooted

open _root_.MvPolynomial BorceaBranden

/-- Multiplication by `X` shifts a univariate diagonal multiplier by one. -/
theorem diagonalOperator_X_mul (γ : ℕ → ℝ) (p : Polynomial ℝ) :
    diagonalOperator γ (Polynomial.X * p) =
      Polynomial.X * diagonalOperator (fun j => γ (j + 1)) p := by
  ext j
  cases j <;> simp only [coeff_diagonalOperator, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_X_mul, mul_zero]

/-- Diagonal restriction commutes with the total-degree multiplier. -/
theorem diagonal_homogeneousDiagonal {σ : Type*}
    (γ : ℕ → ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.diagonal (homogeneousDiagonal γ P) =
      diagonalOperator γ (MvPolynomial.diagonal P) := by
  induction P using MvPolynomial.induction_on generalizing γ with
  | C a => simp
  | add P Q hP hQ =>
      simp only [homogeneousDiagonal_add, diagonal_add, diagonalOperator_add, hP, hQ]
  | mul_X P i hP =>
      rw [mul_comm P, homogeneousDiagonal_X_mul, diagonal_mul, diagonal_X, hP,
        diagonal_mul, diagonal_X, diagonalOperator_X_mul]

/-- Complementing the indices of a finite Jensen polynomial takes its padded reciprocal. -/
theorem jensenPolynomial_complement (d : ℕ) (γ : ℕ → ℝ) :
    jensenPolynomial d (fun j => γ (d - j)) = reciprocalShift d (jensenPolynomial d γ) := by
  ext j
  rw [coeff_jensenPolynomial, coeff_reciprocalShift]
  by_cases hj : j ≤ d
  · rw [Polynomial.revAt_le hj, coeff_jensenPolynomial,
      Nat.choose_symm hj]
    simp only [hj, Nat.sub_le, ite_true]
  · rw [Polynomial.revAt_eq_self_of_lt (by lia), coeff_jensenPolynomial,
      Nat.choose_eq_zero_of_lt (by lia)]
    simp

/-- A PF Jensen polynomial makes the corresponding multiplier on homogeneous components
preserve real stability, allowing a zero result. This is Shankar's finite multiplier lemma. -/
theorem MvRealStable.homogeneousDiagonal_zero_or {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {d : ℕ} (hd : P.totalDegree ≤ d) {γ : ℕ → ℝ}
    (hJ : IsPFPolynomial (jensenPolynomial d γ)) :
    MvRealStableOrZero (homogeneousDiagonal γ P) := by
  have hH := hP.ordinaryHomogenization_of_totalDegree_le hnn hP.ne_zero hd
  have hrev : IsPFPolynomial (jensenPolynomial d (fun j => γ (d - j))) := by
    rw [jensenPolynomial_complement]
    exact hJ.reciprocalShift (natDegree_jensenPolynomial_le d γ)
  have hdeg : (MvPolynomial.ordinaryHomogenization P d).degreeOf none ≤ d :=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      (MvPolynomial.ordinaryHomogenization_isHomogeneous P d).totalDegree_le
  have hstable := hH.realCoordinateDiagonalOperator d (fun j => γ (d - j)) none hrev hdeg
  rw [realCoordinateDiagonalOperator_ordinaryHomogenization] at hstable
  have hdiagdeg := (totalDegree_homogeneousDiagonal_le γ P).trans hd
  rcases hstable with hz | hs
  · left
    have he := congrArg MvPolynomial.dehomogenize hz
    simpa only [dehomogenize_ordinaryHomogenization_of_totalDegree_le _ hdiagdeg,
      map_zero] using he
  · right
    simpa only [dehomogenize_ordinaryHomogenization_of_totalDegree_le _ hdiagdeg] using
      hs.dehomogenize (ordinaryHomogenization_isHomogeneous _ d)

/-- Nonvanishing degree multipliers upgrade weak preservation to real stability. -/
theorem MvRealStable.homogeneousDiagonal {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {d : ℕ} (hd : P.totalDegree ≤ d) {γ : ℕ → ℝ}
    (hJ : IsPFPolynomial (jensenPolynomial d γ)) (hγ : ∀ j ≤ d, γ j ≠ 0) :
    MvRealStable (homogeneousDiagonal γ P) := by
  rcases hP.homogeneousDiagonal_zero_or hnn hd hJ with hz | hs
  · exact (homogeneousDiagonal_ne_zero hP.ne_zero (fun j hj => hγ j (hj.trans hd)) hz).elim
  · exact hs

/-- The binomial multiplier of Shankar's Lemma `stab:binomial-operator` preserves
nonnegative real stability in every number of variables. -/
theorem MvRealStable.homogeneousDiagonal_choose {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {m : ℕ} (hm : P.totalDegree ≤ m) :
    MvRealStable (_root_.MvPolynomial.homogeneousDiagonal (fun j => (m.choose j : ℝ)) P) ∧
      (_root_.MvPolynomial.homogeneousDiagonal (fun j => (m.choose j : ℝ)) P).HasNonnegCoeffs := by
  exact ⟨hP.homogeneousDiagonal hnn hm
    (isPFPolynomial_jensenPolynomial_of_PFMultiplierSequence
      (isPFMultiplierSequence_choose m) m)
    (fun j hj => (by exact_mod_cast Nat.choose_pos hj : (0 : ℝ) < m.choose j).ne'),
    hnn.homogeneousDiagonal (fun j => Nat.cast_nonneg _)⟩

/-- The rising/falling hypergeometric restoration multiplier preserves real stability. -/
theorem MvRealStable.homogeneousDiagonal_desc_div_ascPochhammer
    {σ : Type*} [Finite σ] {P : MvPolynomial σ ℝ}
    (hP : MvRealStable P) (hnn : P.HasNonnegCoeffs)
    {d : ℕ} (hd : P.totalDegree ≤ d) {A C q : ℝ}
    (hA : 0 < A) (hC : (d : ℝ) - 1 < C) (hq : 0 < q) :
    MvRealStable (_root_.MvPolynomial.homogeneousDiagonal
      (fun j => q ^ j * ((_root_.descPochhammer ℝ j).eval C /
        (_root_.ascPochhammer ℝ j).eval A)) P) := by
  apply hP.homogeneousDiagonal hnn hd
    (isPFPolynomial_jensenPolynomial_hypergeometric hA hC hq).1
  intro j hj
  have hCj : (j : ℝ) - 1 < C := by
    have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj
    linarith
  exact (mul_pos (pow_pos hq j) (div_pos (_root_.descPochhammer_pos hCj)
    (_root_.ascPochhammer_pos j A hA))).ne'

end RealRooted
