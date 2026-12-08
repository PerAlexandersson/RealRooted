module

public import RealRooted.Mathlib.Algebra.Polynomial.Veronese
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Veronese coordinates for linear operators

These are the residue coordinates of issue #2116. We reuse the generic section,
recomposition and multiplication matrix API. Conjugation transports scalar linear
operators to section vectors, including multiplication by `X` and differentiation.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix

namespace RealRooted.Veronese

variable {K : Type*} [Field K] {r : ℕ}

/-- The linear equivalence between a polynomial and its vector of Veronese sections. -/
def residueEquiv (hr : 0 < r) : K[X] ≃ₗ[K] (Fin r → K[X]) where
  toFun p i := p.veroneseSection r i
  invFun := veroneseRecompose r
  left_inv := veroneseRecompose_veroneseSection hr
  right_inv v := funext (veroneseSection_veroneseRecompose hr v)
  map_add' p q := funext (fun i => veroneseSection_add r i p q)
  map_smul' c p := by
    funext i
    simp only [Pi.smul_apply, smul_eq_C_mul, RingHom.id_apply,
      veroneseSection_C_mul]

/-- The forward coordinate map is the existing Veronese section. -/
@[simp] theorem residueEquiv_apply (hr : 0 < r) (p : K[X]) (i : Fin r) :
    residueEquiv hr p i = p.veroneseSection r i := rfl

/-- The inverse coordinate map is the existing residue recomposition. -/
@[simp] theorem residueEquiv_symm_apply (hr : 0 < r) (v : Fin r → K[X]) :
    (residueEquiv hr).symm v = veroneseRecompose r v := rfl

/-- Conjugation of linear operators into residue coordinates. -/
def residueConj (hr : 0 < r) :
    Module.End K K[X] ≃+* Module.End K (Fin r → K[X]) :=
  (residueEquiv hr).conjRingEquiv

/-- Conjugation acts by recomposition, the scalar operator, and then sections. -/
@[simp] theorem residueConj_apply (hr : 0 < r) (T : Module.End K K[X])
    (v : Fin r → K[X]) (i : Fin r) :
    residueConj hr T v i = (T (veroneseRecompose r v)).veroneseSection r i := rfl

/-- The action of a polynomial matrix, viewed as a linear operator over the coefficient field. -/
def matrixOperator (M : Matrix (Fin r) (Fin r) K[X]) :
    Module.End K (Fin r → K[X]) := (Matrix.toLin' M).restrictScalars K

/-- Matrix operators act by ordinary matrix-vector multiplication. -/
@[simp] theorem matrixOperator_apply (M : Matrix (Fin r) (Fin r) K[X])
    (v : Fin r → K[X]) : matrixOperator M v = M *ᵥ v := rfl

/-- A polynomial matrix is determined by its linear action over the coefficient field. -/
theorem matrixOperator_injective :
    Function.Injective (matrixOperator (K := K) (r := r)) := by
  intro M N h
  exact Matrix.toLin'.injective (LinearMap.restrictScalars_injective K h)

/-- The coefficient-field action of polynomial matrices preserves products. -/
theorem matrixOperator_mul (M N : Matrix (Fin r) (Fin r) K[X]) :
    matrixOperator (M * N) = matrixOperator M * matrixOperator N := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [matrixOperator_apply, mul_apply_eq_comp, Matrix.mulVec_mulVec]

/-- The coefficient-field action of the identity matrix is the identity operator. -/
theorem matrixOperator_one : matrixOperator (1 : Matrix (Fin r) (Fin r) K[X]) = 1 := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [matrixOperator_apply, Matrix.one_mulVec, one_apply_eq_self]

/-- The coefficient-field matrix action preserves powers. -/
theorem matrixOperator_pow (M : Matrix (Fin r) (Fin r) K[X]) (n : ℕ) :
    matrixOperator (M ^ n) = matrixOperator M ^ n := by
  induction n with
  | zero => simp only [pow_zero, matrixOperator_one]
  | succ n ih => rw [pow_succ, matrixOperator_mul, ih, pow_succ]

/-- Differentiation in the section variable, applied independently to each component. -/
def sectionDerivative : Module.End K (Fin r → K[X]) where
  toFun v i := (v i).derivative
  map_add' v w := funext (fun i => map_add Polynomial.derivative (v i) (w i))
  map_smul' c v := by
    funext i
    exact Polynomial.derivative.map_smul c (v i)

/-- The component derivative acts by differentiation in the section variable. -/
@[simp] theorem sectionDerivative_apply (v : Fin r → K[X]) (i : Fin r) :
    sectionDerivative v i = (v i).derivative := rfl

/-- A finite polynomial matrix differential operator in the section variable.
Its displayed matrix differential order can differ from its recognized scalar order. -/
def matrixDifferentialSum (q : ℕ) (A : ℕ → Matrix (Fin r) (Fin r) K[X]) :
    Module.End K (Fin r → K[X]) :=
  ∑ i ∈ Finset.range (q + 1), matrixOperator (A i) * sectionDerivative ^ i

/-- Scalar multiplication in residue coordinates uses the existing section multiplication matrix. -/
theorem residueConj_mulLeft (hr : 0 < r) (p : K[X]) :
    residueConj hr (LinearMap.mulLeft K p) = matrixOperator (veroneseMulMatrix r p) := by
  apply LinearMap.ext
  intro v
  funext i
  exact veroneseSection_mul_veroneseRecompose hr p v i

/-- The cyclic residue shift `C`, representing multiplication by the original variable. -/
def residueShift (hr : 0 < r) : Module.End K (Fin r → K[X]) :=
  residueConj hr (LinearMap.mulLeft K X)

/-- The residue differential operator `D`, representing differentiation in the original variable. -/
def residueDerivative (hr : 0 < r) : Module.End K (Fin r → K[X]) :=
  residueConj hr Polynomial.derivative

/-- The cyclic residue shift is the multiplication matrix of `X`. -/
theorem residueShift_eq_matrixOperator (hr : 0 < r) :
    residueShift (K := K) hr = matrixOperator (veroneseMulMatrix r X) :=
  residueConj_mulLeft hr X

/-- Multiplication by `X ^ r` is multiplication by the section variable on every coordinate. -/
theorem residueShift_pow_apply (hr : 0 < r) (v : Fin r → K[X]) (i : Fin r) :
    (residueShift hr ^ r) v i = X * v i := by
  rw [residueShift, ← map_pow]
  have hpow : ∀ n : ℕ, (LinearMap.mulLeft K (X : K[X])) ^ n =
      LinearMap.mulLeft K (X ^ n) := by
    intro n
    induction n with
    | zero =>
        apply LinearMap.ext
        intro p
        simp
    | succ n ih =>
        rw [pow_succ, ih]
        apply LinearMap.ext
        intro p
        simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, pow_succ, mul_assoc]
  rw [hpow r, residueConj_apply, LinearMap.mulLeft_apply,
    veroneseSection_X_pow_mul hr i.isLt, veroneseSection_veroneseRecompose hr]

/-- The cyclic multiplication matrix satisfies `C ^ r = X I` in the section variable. -/
theorem shiftMatrix_pow (hr : 0 < r) :
    (veroneseMulMatrix r (X : K[X])) ^ r =
      (X : K[X]) • (1 : Matrix (Fin r) (Fin r) K[X]) := by
  apply matrixOperator_injective
  rw [matrixOperator_pow, ← residueShift_eq_matrixOperator hr]
  apply LinearMap.ext
  intro v
  funext i
  rw [residueShift_pow_apply hr]
  simp only [matrixOperator_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]

/-- The zeroth residue shift wraps the last component and multiplies it by `X`. -/
theorem residueShift_apply_zero (hr : 0 < r) (v : Fin r → K[X]) :
    residueShift hr v ⟨0, hr⟩ = X * v ⟨r - 1, by lia⟩ := by
  ext n
  change ((X * veroneseRecompose r v).veroneseSection r 0).coeff n = _
  rw [coeff_veroneseSection hr]
  cases n with
  | zero => simp only [Nat.mul_zero, zero_add, coeff_X_mul_zero]
  | succ n =>
      have hn : 0 + r * (n + 1) = (r - 1 + r * n) + 1 := by lia
      rw [hn, coeff_X_mul, coeff_X_mul]
      simpa only [coeff_veroneseSection hr] using congrArg
        (fun p : K[X] => p.coeff n)
        (veroneseSection_veroneseRecompose hr v ⟨r - 1, by lia⟩)

/-- Positive residue components shift without a factor of the section variable. -/
theorem residueShift_apply_succ (hr : 0 < r) (v : Fin r → K[X])
    (j : ℕ) (hj : j + 1 < r) :
    residueShift hr v ⟨j + 1, hj⟩ = v ⟨j, by lia⟩ := by
  ext n
  change ((X * veroneseRecompose r v).veroneseSection r (j + 1)).coeff n = _
  rw [coeff_veroneseSection hr, show j + 1 + r * n = (j + r * n) + 1 by lia,
    coeff_X_mul]
  simpa only [coeff_veroneseSection hr] using congrArg
    (fun p : K[X] => p.coeff n)
    (veroneseSection_veroneseRecompose hr v ⟨j, by lia⟩)

/-- Differentiation advances the residue, with the Euler operator on a nonfinal component. -/
theorem residueDerivative_apply (hr : 0 < r) (v : Fin r → K[X])
    (j : ℕ) (hj : j + 1 < r) :
    residueDerivative hr v ⟨j, by lia⟩ =
      C (r : K) * (X * (v ⟨j + 1, hj⟩).derivative) +
        C (j + 1 : K) * v ⟨j + 1, hj⟩ := by
  let p := veroneseRecompose r v
  have hv (n : ℕ) : p.coeff (j + 1 + r * n) = (v ⟨j + 1, hj⟩).coeff n := by
    simpa only [coeff_veroneseSection hr] using congrArg
      (fun q : K[X] => q.coeff n) (veroneseSection_veroneseRecompose hr v ⟨j + 1, hj⟩)
  ext n
  change (p.derivative.veroneseSection r j).coeff n = _
  rw [coeff_veroneseSection hr, coeff_derivative,
    show j + r * n + 1 = j + 1 + r * n by lia, hv]
  cases n with
  | zero =>
      simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_add,
        Nat.add_zero]
      ring
  | succ n =>
      simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      ring

/-- Differentiation of the final residue wraps to the derivative of the zeroth component. -/
theorem residueDerivative_apply_last (hr : 0 < r) (v : Fin r → K[X]) :
    residueDerivative hr v ⟨r - 1, by lia⟩ = C (r : K) * (v ⟨0, hr⟩).derivative := by
  ext n
  change (((veroneseRecompose r v).derivative).veroneseSection r (r - 1)).coeff n = _
  rw [coeff_veroneseSection hr, coeff_derivative, coeff_C_mul, coeff_derivative]
  have hn : r - 1 + r * n + 1 = 0 + r * (n + 1) := by lia
  simp only [hn]
  have hv := congrArg (fun p : K[X] => p.coeff (n + 1))
    (veroneseSection_veroneseRecompose hr v ⟨0, hr⟩)
  rw [coeff_veroneseSection hr] at hv
  rw [hv]
  push_cast
  rw [Nat.cast_sub (by lia : 1 ≤ r), Nat.cast_one]
  ring

end RealRooted.Veronese
