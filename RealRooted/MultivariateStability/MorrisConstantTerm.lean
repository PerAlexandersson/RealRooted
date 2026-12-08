module

public import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries.Polynomial
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The fixed-order Morris constant term

We define the actual ordered constant term in `K((z₁))⋯((zₘ))` and prove that it
is represented by a polynomial over `ℚ` in its alphabet. The order is fixed:
`zₘ` is outermost and its coefficient of zero is extracted first.

The definitions are Liu--Zhang, arXiv:2609.15201v3, (5.2). Polynomiality over `ℚ`
is part of Lemma 5.1; the stronger integral and nonnegative coefficient claims
are not established here. Theorem 5.6 still requires the dominance support,
leading coefficient and eigenvalue equation of Lemma 5.2 and Proposition 5.5.
The two-variable identity is Proposition 5.7, followed by Theorem 5.8.
-/

@[expose] public section

noncomputable section

namespace RealRooted.LiuZhang

open Finset MvPolynomial
open IteratedLaurentSeries

/-- The Vandermonde in the fixed iterated Laurent field, with `zₘ` outermost. -/
def morrisVandermonde (K : Type*) [Field K] (m : ℕ) : IteratedLaurentSeries K m :=
  ∏ i : Fin m, ∏ j : Fin m with i < j,
    (IteratedLaurentSeries.X m i - IteratedLaurentSeries.X m j)

/-- The polynomial in the alphabet whose coefficients are iterated Laurent series,
namely `K(b,z) / Δₘ(z)²` from Liu--Zhang (5.2). -/
def morrisLaurentPolynomial (m q : ℕ) :
    MvPolynomial (Fin q) (IteratedLaurentSeries ℚ m) :=
  MvPolynomial.C ((morrisVandermonde ℚ m) ^ 2)⁻¹ *
    ∏ r : Fin q, ∏ i : Fin m,
      (1 + MvPolynomial.X r * MvPolynomial.C (IteratedLaurentSeries.X m i))

/-- The polynomial obtained by taking the fixed ordered constant term coefficientwise
in Liu--Zhang (5.2), before identifying it with the normalized eigenfunction. -/
def morrisConstantTermPolynomial (m q : ℕ) : MvPolynomial (Fin q) ℚ :=
  constantTermPolynomial m (morrisLaurentPolynomial m q)

/-- Liu--Zhang (5.2) at an alphabet in a field, computed in its fixed Laurent tower. -/
def morrisConstantTermAt {K : Type*} [Field K] (m q : ℕ) (b : Fin q → K) : K :=
  constantTerm m (((morrisVandermonde K m) ^ 2)⁻¹ *
    ∏ r : Fin q, ∏ i : Fin m,
      (1 + IteratedLaurentSeries.C m (b r) * IteratedLaurentSeries.X m i))

/-- The actual constant term in `ℚ(b₁,…,b_q)((z₁))⋯((zₘ))`. -/
def morrisConstantTerm (m q : ℕ) : FractionRing (MvPolynomial (Fin q) ℚ) :=
  morrisConstantTermAt m q
    (fun r => algebraMap (MvPolynomial (Fin q) ℚ) _ (MvPolynomial.X r))

/-- Coefficient-field embeddings preserve the fixed Laurent Vandermonde. -/
@[simp] theorem map_morrisVandermonde {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (m : ℕ) :
    IteratedLaurentSeries.map f m (morrisVandermonde K m) = morrisVandermonde L m := by
  simp only [morrisVandermonde, map_prod, map_sub, IteratedLaurentSeries.map_X]

/-- A constant alphabet evaluates the Laurent-valued polynomial to the rational
integrand in the same fixed tower. -/
theorem eval₂_morrisLaurentPolynomial {K : Type*} [Field K]
    (f : ℚ →+* K) (m q : ℕ) (b : Fin q → K) :
    (morrisLaurentPolynomial m q).eval₂ (IteratedLaurentSeries.map f m)
        (fun r => IteratedLaurentSeries.C m (b r)) =
      ((morrisVandermonde K m) ^ 2)⁻¹ *
        ∏ r : Fin q, ∏ i : Fin m,
          (1 + IteratedLaurentSeries.C m (b r) * IteratedLaurentSeries.X m i) := by
  simp only [morrisLaurentPolynomial, eval₂_mul, eval₂_C, map_inv₀, map_pow,
    map_morrisVandermonde, eval₂_prod, eval₂_add, eval₂_one, eval₂_X, IteratedLaurentSeries.map_X]

/-- Polynomial alphabet evaluation agrees with the actual fixed-order constant term.
This proves rational polynomiality for every `m` and `q`, without a constant-term
identification hypothesis. -/
theorem eval₂_morrisConstantTermPolynomial {K : Type*} [Field K]
    (f : ℚ →+* K) (m q : ℕ) (b : Fin q → K) :
    (morrisConstantTermPolynomial m q).eval₂ f b = morrisConstantTermAt m q b := by
  rw [morrisConstantTermPolynomial, ← constantTerm_eval₂,
    eval₂_morrisLaurentPolynomial, morrisConstantTermAt]

/-- The fixed constant term in the rational-function coefficient field is the image
of the explicitly constructed rational-coefficient polynomial. -/
theorem algebraMap_morrisConstantTermPolynomial (m q : ℕ) :
    algebraMap (MvPolynomial (Fin q) ℚ) (FractionRing (MvPolynomial (Fin q) ℚ))
        (morrisConstantTermPolynomial m q) = morrisConstantTerm m q := by
  let A := MvPolynomial (Fin q) ℚ
  let K := FractionRing A
  have h := eval₂_morrisConstantTermPolynomial
    ((algebraMap A K).comp MvPolynomial.C) m q
    (fun r => algebraMap A K (MvPolynomial.X r))
  have heval := MvPolynomial.eval₂_comp_left (algebraMap A K)
    (MvPolynomial.C : ℚ →+* A) (MvPolynomial.X : Fin q → A)
    (morrisConstantTermPolynomial m q)
  rw [MvPolynomial.eval₂_eta] at heval
  exact heval.trans h

/-- The rational integrand uses an invertible, nonzero Vandermonde. -/
theorem morrisVandermonde_ne_zero (K : Type*) [Field K] (m : ℕ) :
    morrisVandermonde K m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact IteratedLaurentSeries.X_sub_X_ne_zero (ne_of_lt (Finset.mem_filter.mp hj).2)

/-- The Laurent-valued alphabet polynomial is invariant under every alphabet permutation. -/
theorem isSymmetric_morrisLaurentPolynomial (m q : ℕ) :
    (morrisLaurentPolynomial m q).IsSymmetric := by
  intro e
  simp only [morrisLaurentPolynomial, map_mul, rename_C, map_prod, map_add,
    map_one, rename_X]
  congr 1
  exact Equiv.prod_comp e (fun r => ∏ i : Fin m,
    (1 + MvPolynomial.X r * MvPolynomial.C (IteratedLaurentSeries.X m i)))

/-- The actual ordered Morris constant term is represented by a symmetric polynomial. -/
theorem isSymmetric_morrisConstantTermPolynomial (m q : ℕ) :
    (morrisConstantTermPolynomial m q).IsSymmetric := by
  intro e
  rw [morrisConstantTermPolynomial, ← constantTermPolynomial_rename,
    isSymmetric_morrisLaurentPolynomial m q e]

/-- There are no Vandermonde factors with one Laurent variable. -/
@[simp] theorem morrisVandermonde_one (K : Type*) [Field K] :
    morrisVandermonde K 1 = 1 := by
  rw [morrisVandermonde, Fin.prod_univ_one]
  apply Finset.prod_eq_one
  intro j hj
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst j
  simp only [Finset.mem_filter, lt_self_iff_false, and_false] at hj

/-- The fixed constant term has the exact normalization `F₁,q = 1`. -/
@[simp] theorem morrisConstantTermAt_one {K : Type*} [Field K]
    (q : ℕ) (b : Fin q → K) : morrisConstantTermAt 1 q b = 1 := by
  rw [morrisConstantTermAt, morrisVandermonde_one]
  simp only [one_pow, inv_one, one_mul, Fin.prod_univ_one]
  change (∏ r : Fin q, (1 + HahnSeries.C (b r) * HahnSeries.single 1 1) :
    LaurentSeries K).coeff 0 = 1
  let P : PowerSeries K := ∏ r : Fin q, (1 + PowerSeries.C (b r) * PowerSeries.X)
  have hnum : (∏ r : Fin q, (1 + HahnSeries.C (b r) * HahnSeries.single 1 1) :
      LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K P := by
    simp only [P, map_prod, map_add, map_one, map_mul,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
  rw [hnum]
  calc
    _ = PowerSeries.coeff 0 P := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) P 0
    _ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [P, map_prod, map_add, map_one, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, add_zero, Finset.prod_const_one]

/-- The rational polynomial representative has the same exact one-variable normalization. -/
@[simp] theorem morrisConstantTermPolynomial_one (q : ℕ) :
    morrisConstantTermPolynomial 1 q = 1 := by
  apply IsFractionRing.injective (MvPolynomial (Fin q) ℚ)
    (FractionRing (MvPolynomial (Fin q) ℚ))
  rw [algebraMap_morrisConstantTermPolynomial, morrisConstantTerm,
    morrisConstantTermAt_one, map_one]

/-- The fixed constant term has a unique rational polynomial representative,
and that representative is symmetric. This is a polynomiality milestone, not
its identification with the normalized Morris eigenfunction in Theorem 5.6. -/
theorem existsUnique_morrisConstantTermPolynomial (m q : ℕ) :
    ∃! P : MvPolynomial (Fin q) ℚ, P.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin q) ℚ) (FractionRing (MvPolynomial (Fin q) ℚ)) P =
        morrisConstantTerm m q := by
  refine ⟨morrisConstantTermPolynomial m q,
    ⟨isSymmetric_morrisConstantTermPolynomial m q,
      algebraMap_morrisConstantTermPolynomial m q⟩, ?_⟩
  intro Q hQ
  apply IsFractionRing.injective (MvPolynomial (Fin q) ℚ)
    (FractionRing (MvPolynomial (Fin q) ℚ))
  rw [hQ.2, algebraMap_morrisConstantTermPolynomial]

end RealRooted.LiuZhang
