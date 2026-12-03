/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Log
public import RealRooted.Mathlib.RingTheory.PowerSeries.CatalanQuadratic
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import RealRooted.TuranHurwitz.CoefficientDerivation
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic

/-!
# Laurent coefficients of a normalized quadratic logarithm

We extract the coefficient of Laurent degree `-1` from `-log(C - au - b/u)`
over an arbitrary commutative rational algebra. The Catalan expression includes
zero values of `a` and `b`. Source: the unpublished short proof of A114580,
Lemma 1, and its referee report; see RealRooted issue #2231.
-/

@[expose] public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Extract a fixed Laurent coefficient from every coefficient of a power series. -/
noncomputable def laurentCoeff (m : ℤ) :
    PowerSeries (LaurentPolynomial R) →ₗ[R] PowerSeries R where
  toFun f := mk fun n ↦ (coeff n f).coeff m
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

/-- The coefficients of coefficientwise Laurent extraction. -/
theorem coeff_laurentCoeff (m : ℤ) (f : PowerSeries (LaurentPolynomial R)) (n : ℕ) :
    coeff n (laurentCoeff m f) = (coeff n f).coeff m := by
  change coeff n (mk (fun j ↦ (coeff j f).coeff m)) = _
  exact coeff_mk n _

/-- A power series multiplied by a fixed Laurent monomial. -/
noncomputable def laurentMonomial (p : PowerSeries R) (m : ℤ) :
    PowerSeries (LaurentPolynomial R) :=
  C (LaurentPolynomial.T m) * map LaurentPolynomial.C p

/-- The constant coefficient in the power-series variable of a Laurent monomial. -/
theorem constantCoeff_laurentMonomial (p : PowerSeries R) (m : ℤ) :
    constantCoeff (laurentMonomial p m) =
      LaurentPolynomial.T m * LaurentPolynomial.C (constantCoeff p) := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [laurentMonomial, coeff_C_mul, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- Multiplication of Laurent monomials adds their Laurent degrees. -/
theorem laurentMonomial_mul (p q : PowerSeries R) (m k : ℤ) :
    laurentMonomial p m * laurentMonomial q k = laurentMonomial (p * q) (m + k) := by
  simp only [laurentMonomial, map_mul, LaurentPolynomial.T_add]
  ring

/-- Natural powers of a Laurent monomial. -/
theorem laurentMonomial_pow (p : PowerSeries R) (m : ℤ) (j : ℕ) :
    laurentMonomial p m ^ j = laurentMonomial (p ^ j) (j * m) := by
  simp only [laurentMonomial, mul_pow, ← map_pow, LaurentPolynomial.T_pow]

/-- Coefficients of a Laurent monomial vanish off its Laurent degree. -/
theorem coeff_laurentMonomial (p : PowerSeries R) (m k : ℤ) (n : ℕ) :
    (coeff n (laurentMonomial p m)).coeff k = if m = k then coeff n p else 0 := by
  simp only [laurentMonomial, coeff_C_mul, coeff_map]
  rw [mul_comm, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

/-- Substitution in a series supported in positive Laurent degree has no coefficient at `-1`. -/
theorem laurentCoeff_subst_pos (f p : PowerSeries R) (hp : constantCoeff p = 0) :
    laurentCoeff (-1) (f.subst (laurentMonomial p 1)) = 0 := by
  have hs : HasSubst (laurentMonomial p 1) :=
    HasSubst.of_constantCoeff_zero' (by rw [constantCoeff_laurentMonomial, hp, map_zero, mul_zero])
  ext n
  let φ : LaurentPolynomial R →+ R :=
    (Finsupp.applyAddHom (-1)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  rw [coeff_laurentCoeff, coeff_subst' hs]
  change φ (∑ᶠ j, coeff j f • coeff n (laurentMonomial p _ ^ j)) = _
  rw [φ.map_finsum (coeff_subst_finite' hs f n)]
  rw [map_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  change (coeff j f • coeff n (laurentMonomial p 1 ^ j)).coeff (-1) = 0
  rw [laurentMonomial_pow, AddMonoidAlgebra.coeff_smul]
  simp only [Finsupp.smul_apply, coeff_laurentMonomial, mul_one]
  rw [ite_eq_right (by lia : (j : ℤ) ≠ -1), smul_zero]

/-- In negative Laurent degree, only the linear term contributes to coefficient `-1`. -/
theorem laurentCoeff_subst_neg (f p : PowerSeries R) (hp : constantCoeff p = 0) :
    laurentCoeff (-1) (f.subst (laurentMonomial p (-1))) = C (coeff 1 f) * p := by
  have hs : HasSubst (laurentMonomial p (-1)) :=
    HasSubst.of_constantCoeff_zero' (by rw [constantCoeff_laurentMonomial, hp, map_zero, mul_zero])
  ext n
  let φ : LaurentPolynomial R →+ R :=
    (Finsupp.applyAddHom (-1)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  rw [coeff_laurentCoeff, coeff_subst' hs]
  change φ (∑ᶠ j, coeff j f • coeff n (laurentMonomial p _ ^ j)) = _
  rw [φ.map_finsum (coeff_subst_finite' hs f n)]
  rw [finsum_eq_single _ 1]
  · change (coeff 1 f • coeff n (laurentMonomial p (-1) ^ 1)).coeff (-1) = _
    simp only [pow_one, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      coeff_laurentMonomial, ite_true, smul_eq_mul, coeff_C_mul]
  · intro j hj
    change (coeff j f • coeff n (laurentMonomial p (-1) ^ j)).coeff (-1) = 0
    rw [laurentMonomial_pow, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.smul_apply, coeff_laurentMonomial]
    rw [ite_eq_right (by lia : (j : ℤ) * -1 ≠ -1), smul_zero]

/-- A quadratic with positive-order leading term and normalized linear term
has at most one formal power-series solution. -/
theorem eq_of_quadratic_eq_zero (c a b f g : PowerSeries R)
    (hc : constantCoeff c = 1) (ha : constantCoeff a = 0)
    (hf : a * f ^ 2 - c * f + b = 0) (hg : a * g ^ 2 - c * g + b = 0) : f = g := by
  have hu : IsUnit (a * (f + g) - c) := by
    apply isUnit_iff_constantCoeff.mpr
    have he : constantCoeff (a * (f + g) - c) = -1 := by simp [hc, ha]
    rw [he]
    exact isUnit_one.neg
  have he : (a * (f + g) - c) * (f - g) = 0 := by linear_combination hf - hg
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [mul_zero]
  exact he

variable [Algebra ℚ R]

private theorem logOf_one_sub_laurentMonomial (p : PowerSeries R) (m : ℤ)
    (hp : constantCoeff p = 0) :
    logOf (1 - laurentMonomial p m) = (log R).subst (laurentMonomial (-p) m) := by
  have hneg : -laurentMonomial p m = laurentMonomial (-p) m := by
    simp only [laurentMonomial, map_neg, mul_neg]
  rw [logOf_eq, sub_sub_cancel_left, hneg, ← map_log LaurentPolynomial.C]
  exact RealRooted.TuranHurwitz.subst_map_algebraMap _ _ (HasSubst.of_constantCoeff_zero' (by
    rw [constantCoeff_laurentMonomial, map_neg, hp, neg_zero, map_zero, mul_zero]))

/-- The positive Laurent factor in a normalized logarithm contributes nothing at `-1`. -/
theorem laurentCoeff_neg_logOf_pos (p : PowerSeries R) (hp : constantCoeff p = 0) :
    laurentCoeff (-1) (-logOf (1 - laurentMonomial p 1)) = 0 := by
  rw [map_neg, logOf_one_sub_laurentMonomial p 1 hp,
    laurentCoeff_subst_pos _ _ (by simp [hp]), neg_zero]

/-- The negative Laurent factor in a normalized logarithm contributes its parameter at `-1`. -/
theorem laurentCoeff_neg_logOf_neg (p : PowerSeries R) (hp : constantCoeff p = 0) :
    laurentCoeff (-1) (-logOf (1 - laurentMonomial p (-1))) = p := by
  rw [map_neg, logOf_one_sub_laurentMonomial p (-1) hp,
    laurentCoeff_subst_neg _ _ (by simp [hp]), coeff_one_log, map_one, one_mul, neg_neg]

omit [Algebra ℚ R] in
/-- A series constant in the Laurent variable contributes nothing at Laurent degree `-1`. -/
theorem laurentCoeff_map_C (p : PowerSeries R) :
    laurentCoeff (-1) (map LaurentPolynomial.C p) = 0 := by
  ext n
  simp [coeff_laurentCoeff]

/-- The Catalan solution of a normalized quadratic, without division by its outer coefficients. -/
noncomputable def quadraticCatalan (c a b : PowerSeries R) : PowerSeries R :=
  b * c.invOfUnit 1 *
    (catalanMap R).subst (a * b * c.invOfUnit 1 ^ 2)

omit [Algebra ℚ R] in
/-- The Catalan expression solves `a H² - c H + b = 0` over every commutative rational algebra. -/
theorem quadraticCatalan_eq (c a b : PowerSeries R) (hc : constantCoeff c = 1)
    (ha : constantCoeff a = 0) :
    a * quadraticCatalan c a b ^ 2 - c * quadraticCatalan c a b + b = 0 := by
  let g := (catalanMap R).subst (a * b * c.invOfUnit 1 ^ 2)
  have hg := catalanMap_subst_eq R (a * b * c.invOfUnit 1 ^ 2)
    (HasSubst.of_constantCoeff_zero' (by simp [ha]))
  have hg' : a * b * c.invOfUnit 1 ^ 2 * g ^ 2 = g - 1 := by
    change g = 1 + a * b * c.invOfUnit 1 ^ 2 * g ^ 2 at hg
    linear_combination -hg
  calc
    _ = b * (a * b * c.invOfUnit 1 ^ 2 * g ^ 2) -
        (c * c.invOfUnit 1) * (b * g) + b := by unfold quadraticCatalan; dsimp [g]; ring
    _ = 0 := by rw [hg', mul_invOfUnit c 1 hc]; ring

omit [Algebra ℚ R] in
/-- The selected Catalan branch has zero constant coefficient when `b` does. -/
theorem constantCoeff_quadraticCatalan (c a b : PowerSeries R)
    (hb : constantCoeff b = 0) : constantCoeff (quadraticCatalan c a b) = 0 := by
  simp only [quadraticCatalan, map_mul, hb, zero_mul]

/-- A normalized quadratic branch is the coefficient of Laurent degree `-1`
in the negative logarithm. This factorization form is useful without a Catalan expansion. -/
theorem laurentCoeff_neg_logOf_eq_of_quadratic (c a b h : PowerSeries R)
    (hc : constantCoeff c = 1) (ha : constantCoeff a = 0)
    (hh : constantCoeff h = 0) (hq : a * h ^ 2 - c * h + b = 0) :
    laurentCoeff (-1)
      (-logOf (map LaurentPolynomial.C c - laurentMonomial a 1 -
        laurentMonomial b (-1))) = h := by
  let : HasUniqueDiv (LaurentPolynomial R) := HasUniqueDiv.of_module_rat _
  let e := c - a * h
  have he : constantCoeff e = 1 := by simp [e, hc, ha]
  let p := a * e.invOfUnit 1
  have hp : constantCoeff p = 0 := by simp [p, ha]
  have heh : e * h = b := by dsimp [e]; linear_combination -hq
  have hep : e * p = a := by
    change e * (a * e.invOfUnit 1) = a
    rw [show e * (a * e.invOfUnit 1) = (e * e.invOfUnit 1) * a by ring,
      mul_invOfUnit e 1 he, one_mul]
  have hpos : map LaurentPolynomial.C e * laurentMonomial p 1 =
      laurentMonomial a 1 := by
    calc
      _ = laurentMonomial (e * p) 1 := by
        simp only [laurentMonomial, map_mul]; ring
      _ = _ := by rw [hep]
  have hneg : map LaurentPolynomial.C e * laurentMonomial h (-1) =
      laurentMonomial b (-1) := by
    calc
      _ = laurentMonomial (e * h) (-1) := by
        simp only [laurentMonomial, map_mul]; ring
      _ = _ := by rw [heh]
  have hcross : map LaurentPolynomial.C e * laurentMonomial p 1 *
      laurentMonomial h (-1) = map LaurentPolynomial.C (a * h) := by
    rw [hpos, laurentMonomial_mul]
    simp only [Int.reduceAdd, laurentMonomial, LaurentPolynomial.T_zero, map_one, one_mul]
  have hfac : map LaurentPolynomial.C c - laurentMonomial a 1 -
      laurentMonomial b (-1) = map LaurentPolynomial.C e *
        ((1 - laurentMonomial p 1) * (1 - laurentMonomial h (-1))) := by
    have hsum : map LaurentPolynomial.C c =
        map LaurentPolynomial.C e + map LaurentPolynomial.C (a * h) := by
      rw [← map_add]
      congr 1
      dsimp [e]
      ring
    linear_combination hsum + hpos + hneg - hcross
  have hpos0 : constantCoeff (1 - laurentMonomial p 1) = 1 := by
    rw [map_sub, map_one, constantCoeff_laurentMonomial, hp, map_zero, mul_zero, sub_zero]
  have hneg0 : constantCoeff (1 - laurentMonomial h (-1)) = 1 := by
    rw [map_sub, map_one, constantCoeff_laurentMonomial, hh, map_zero, mul_zero, sub_zero]
  have he0 : constantCoeff (map LaurentPolynomial.C e) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      he, map_one]
  rw [hfac, logOf_mul _ _ he0 (by rw [map_mul, hpos0, hneg0, mul_one]),
    logOf_mul _ _ hpos0 hneg0, neg_add, neg_add, map_add, map_add,
    ← map_logOf LaurentPolynomial.C e he, ← map_neg,
    laurentCoeff_map_C, laurentCoeff_neg_logOf_pos p hp,
    laurentCoeff_neg_logOf_neg h hh, zero_add, zero_add]

/-- The Laurent coefficient formula for arbitrary normalized `c` and positive-order `a,b`.
The right side is `b/c * Cat(a*b/c²)`, with the normalized inverse of `c`. -/
theorem laurentCoeff_neg_logOf_eq_quadraticCatalan (c a b : PowerSeries R)
    (hc : constantCoeff c = 1) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    laurentCoeff (-1)
      (-logOf (map LaurentPolynomial.C c - laurentMonomial a 1 -
        laurentMonomial b (-1))) = quadraticCatalan c a b :=
  laurentCoeff_neg_logOf_eq_of_quadratic c a b _ hc ha
    (constantCoeff_quadraticCatalan c a b hb) (quadraticCatalan_eq c a b hc ha)

/-- The Laurent coefficient of a normalized quadratic logarithm solves its quadratic equation. -/
theorem laurentCoeff_neg_logOf_quadratic (c a b : PowerSeries R)
    (hc : constantCoeff c = 1) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    let h := laurentCoeff (-1)
      (-logOf (map LaurentPolynomial.C c - laurentMonomial a 1 - laurentMonomial b (-1)))
    a * h ^ 2 - c * h + b = 0 := by
  dsimp only
  rw [laurentCoeff_neg_logOf_eq_quadraticCatalan c a b hc ha hb]
  exact quadraticCatalan_eq c a b hc ha

end PowerSeries
