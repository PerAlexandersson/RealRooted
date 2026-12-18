module

public import RealRooted.LiebSokalOperator
public import RealRooted.Mathlib.Algebra.MvPolynomial.Stability.Symbol
import RealRooted.Mathlib.Algebra.MvPolynomial.EvalOnVars

/-!
# Algebraic symbols of coordinate derivatives

For a linear map `T` on the degree box `degreeOfLE σ R κ`, the algebraic symbol of
`p ↦ ∂_q (T p)` is `∂_{x_q}` of the symbol of `T` (`algebraicSymbol_pderivAfter`).  Iterating,
the symbol of `p ↦ ∂_q^j p` is `∂_{x_q}^j` applied to the symbol of the inclusion of the box
(`algebraicSymbol_iteratedPDerivAtDegreeBox`).  The symbol of the inclusion is the product
`∏ i, (x_i + y_i) ^ κ i` (`algebraicSymbol_degreeBoxInclusion`), so the derivative only hits
the `q`-th factor (`algebraicSymbol_iteratedPDerivAtDegreeBox_eq`).

These lemmas hold over any commutative semiring.  The complex finite-order Weyl preservers and
the real finite free additive convolution both use them.
-/

@[expose] public section

open scoped BigOperators

namespace RealRooted

noncomputable section

variable {R : Type*} [CommSemiring R]

/-- The inclusion of a degree box into the polynomial ring, as a linear map. -/
def degreeBoxInclusion {σ : Type*} (κ : σ → ℕ) :
    MvPolynomial.degreeOfLE σ R κ →ₗ[R] MvPolynomial σ R where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `j`-th partial derivative in the coordinate `q` on a degree box. -/
def iteratedPDerivAtDegreeBox {σ : Type*} (q : σ) (j : ℕ) (κ : σ → ℕ) :
    MvPolynomial.degreeOfLE σ R κ →ₗ[R] MvPolynomial σ R where
  toFun p := iteratedPDerivAt q j p.1
  map_add' p r := iteratedPDerivAt_add q j p.1 r.1
  map_smul' c p := iteratedPDerivAt_smul q j c p.1

/-- Post-compose a linear map on a degree box with the partial derivative in `q`. -/
def pderivAfter {σ τ : Type*} (q : τ) (κ : σ → ℕ)
    (T : MvPolynomial.degreeOfLE σ R κ →ₗ[R] MvPolynomial τ R) :
    MvPolynomial.degreeOfLE σ R κ →ₗ[R] MvPolynomial τ R where
  toFun p := MvPolynomial.pderiv q (T p)
  map_add' p r := by rw [T.map_add, map_add]
  map_smul' c p := by
    rw [T.map_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]
    simp only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul]

/-- The complementary right-block monomial does not involve the left variables. -/
theorem pderiv_inl_rightComplementMonomial {σ τ : Type*} [Fintype σ] (q : τ) (κ : σ → ℕ)
    (d : σ →₀ ℕ) :
    MvPolynomial.pderiv (Sum.inl q)
        (MvPolynomial.rightComplementMonomial (R := R) (τ := τ) κ d) = 0 := by
  rw [MvPolynomial.rightComplementMonomial_eq_prod]
  have hrename :
      (∏ i : σ, (MvPolynomial.X (Sum.inr i) : MvPolynomial (τ ⊕ σ) R) ^ (κ i - d i)) =
        MvPolynomial.rename (Sum.inr : σ → τ ⊕ σ)
          (∏ i : σ, MvPolynomial.X i ^ (κ i - d i)) := by
    simp only [map_prod, map_pow, MvPolynomial.rename_X]
  rw [hrename]
  exact MvPolynomial.pderiv_eq_zero_of_notMem_vars
    (MvPolynomial.inl_notMem_vars_rename_inr q _)

/-- The symbol of `∂_q ∘ T` is `∂_{x_q}` of the symbol of `T`. -/
theorem algebraicSymbol_pderivAfter {σ τ : Type*} [Fintype σ] (q : τ) (κ : σ → ℕ)
    (T : MvPolynomial.degreeOfLE σ R κ →ₗ[R] MvPolynomial τ R) :
    MvPolynomial.algebraicSymbol κ (pderivAfter q κ T) =
      MvPolynomial.pderiv (Sum.inl q) (MvPolynomial.algebraicSymbol κ T) := by
  classical
  rw [MvPolynomial.algebraicSymbol_eq_sum, MvPolynomial.algebraicSymbol_eq_sum]
  simp only [pderivAfter, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_rename Sum.inl_injective,
    pderiv_inl_rightComplementMonomial, zero_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The symbol of `∂_q^j` on a degree box is `∂_{x_q}^j` of the symbol of the inclusion. -/
theorem algebraicSymbol_iteratedPDerivAtDegreeBox {σ : Type*} [Fintype σ] (q : σ) (j : ℕ)
    (κ : σ → ℕ) :
    MvPolynomial.algebraicSymbol κ (iteratedPDerivAtDegreeBox (R := R) q j κ) =
      iteratedPDerivAt (Sum.inl q) j
        (MvPolynomial.algebraicSymbol κ (degreeBoxInclusion κ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hmap : iteratedPDerivAtDegreeBox (R := R) q (j + 1) κ =
        pderivAfter q κ (iteratedPDerivAtDegreeBox q j κ) := by
      ext p
      rfl
    rw [hmap, algebraicSymbol_pderivAfter, ih]
    rfl

/-- Iterated derivatives of a power of the linear form `X q + X r`, `q ≠ r`. -/
theorem iteratedPDerivAt_X_add_X_pow {σ : Type*} (q r : σ) (hqr : q ≠ r) (j n : ℕ) :
    iteratedPDerivAt q j ((MvPolynomial.X q + MvPolynomial.X r : MvPolynomial σ R) ^ n) =
      MvPolynomial.C (n.descFactorial j : R) *
        (MvPolynomial.X q + MvPolynomial.X r) ^ (n - j) := by
  classical
  induction j generalizing n with
  | zero => simp [iteratedPDerivAt]
  | succ j ih =>
    rw [iteratedPDerivAt, ih, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, map_add,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (Ne.symm hqr)]
    simp only [add_zero, mul_one, Nat.descFactorial_succ]
    rw [← Nat.sub_sub, Nat.cast_mul]
    simp only [map_mul]
    norm_num
    ring_nf

/-- The factors `(x_i + y_i) ^ κ i` with `i ≠ q` do not involve `x_q`. -/
theorem pderiv_inl_prod_erase_X_add_X_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (q : σ)
    (κ : σ → ℕ) :
    MvPolynomial.pderiv (Sum.inl q)
        (∏ i ∈ Finset.univ.erase q,
          ((MvPolynomial.X (Sum.inl i) : MvPolynomial (σ ⊕ σ) R) +
            MvPolynomial.X (Sum.inr i)) ^ κ i) = 0 := by
  have hprod : ∀ (s : Finset σ), (∀ i ∈ s, i ≠ q) →
      MvPolynomial.pderiv (Sum.inl q)
        (∏ i ∈ s, ((MvPolynomial.X (Sum.inl i) : MvPolynomial (σ ⊕ σ) R) +
          MvPolynomial.X (Sum.inr i)) ^ κ i) = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hiq : i ≠ q := hs i (by simp)
      rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, ih (by simp_all),
        MvPolynomial.pderiv_pow, map_add, MvPolynomial.pderiv_X_of_ne (by simpa using hiq),
        MvPolynomial.pderiv_X_of_ne Sum.inr_ne_inl]
      simp
  exact hprod _ fun i hi => (Finset.mem_erase.mp hi).1

/-- The symbol of the inclusion of a degree box is `∏ i, (x_i + y_i) ^ κ i`. -/
theorem algebraicSymbol_degreeBoxInclusion {σ : Type*} [Fintype σ] (κ : σ → ℕ) :
    MvPolynomial.algebraicSymbol κ (degreeBoxInclusion (R := R) κ) =
      ∏ i, (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i) :
        MvPolynomial (σ ⊕ σ) R) ^ κ i := by
  classical
  have hterm : ∀ m : {m : σ →₀ ℕ // ∀ i, m i ≤ κ i},
      MvPolynomial.C (MvPolynomial.boxChoose κ m.1 : R) *
          MvPolynomial.rename Sum.inl
            (degreeBoxInclusion (R := R) κ (MvPolynomial.basisDegreeOfLE κ m)) *
        MvPolynomial.rightComplementMonomial κ m.1 =
      ∏ i, (MvPolynomial.X (Sum.inl i) ^ (m.1 i) * MvPolynomial.X (Sum.inr i) ^ (κ i - m.1 i) *
        ((κ i).choose (m.1 i) : MvPolynomial (σ ⊕ σ) R)) := by
    intro m
    simp only [degreeBoxInclusion, LinearMap.coe_mk, AddHom.coe_mk,
      MvPolynomial.coe_basisDegreeOfLE, MvPolynomial.boxChoose,
      MvPolynomial.rightComplementMonomial, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod, map_pow, MvPolynomial.rename_X,
      Nat.cast_prod, Finset.prod_mul_distrib, map_natCast]
    ring
  rw [MvPolynomial.algebraicSymbol, Finset.sum_congr rfl fun m _ => hterm m]
  simp_rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (MvPolynomial.degreeOfLEIndexEquiv κ) _ _ fun m => rfl

/-- The symbol of `∂_q^j` on a degree box with `κ q = n`: the derivative only hits the
`q`-th factor of `∏ i, (x_i + y_i) ^ κ i`. -/
theorem algebraicSymbol_iteratedPDerivAtDegreeBox_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : σ) (j n : ℕ) (κ : σ → ℕ) (hκ : κ q = n) :
    MvPolynomial.algebraicSymbol κ (iteratedPDerivAtDegreeBox (R := R) q j κ) =
      MvPolynomial.C (n.descFactorial j : R) *
          (MvPolynomial.X (Sum.inl q) + MvPolynomial.X (Sum.inr q)) ^ (n - j) *
        ∏ i ∈ Finset.univ.erase q,
          (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i)) ^ κ i := by
  rw [algebraicSymbol_iteratedPDerivAtDegreeBox, algebraicSymbol_degreeBoxInclusion,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hκ,
    iteratedPDerivAt_mul_of_pderiv_zero _ _ _ _ (pderiv_inl_prod_erase_X_add_X_pow q κ),
    iteratedPDerivAt_X_add_X_pow _ _ Sum.inl_ne_inr]

end

end RealRooted
