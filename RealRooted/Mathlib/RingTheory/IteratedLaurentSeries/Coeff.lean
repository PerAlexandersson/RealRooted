/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries

/-!
# Multi-indexed coefficients of iterated Laurent series

For `f` in `K((z₁))⋯((zₙ))` and an exponent vector `γ ∈ ℤⁿ`, the coefficient
`coeffAt n γ f` of `z^γ` is the ordered constant term of `z^(-γ) f`. We prove the
recursion through the outermost variable, the shift rule for Laurent monomials, and
that the support of a product lies in the sum of the supports. This is the support
calculus behind the dominance support in Liu--Zhang, arXiv:2609.15201v3, Lemma 5.2
(RealRooted issue #2017).
-/

@[expose] public section

noncomputable section

namespace IteratedLaurentSeries

open Finset

variable {K : Type*} [Field K]

/-- No coordinate of the fixed tower is zero. -/
theorem X_ne_zero (n : ℕ) (i : Fin n) : X (R := K) n i ≠ 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [X_last]
      exact HahnSeries.single_ne_zero one_ne_zero
    · rw [X_castSucc]
      exact (map_ne_zero (HahnSeries.C (Γ := ℤ))).mpr (ih j)

/-- The Laurent monomial `z^γ = ∏ zᵢ^γᵢ` of the fixed tower. -/
def monomial (n : ℕ) (γ : Fin n → ℤ) : IteratedLaurentSeries K n :=
  ∏ i, X n i ^ γ i

/-- Laurent monomials multiply by adding exponents. -/
theorem monomial_add (n : ℕ) (γ δ : Fin n → ℤ) :
    monomial (K := K) n (γ + δ) = monomial n γ * monomial n δ := by
  rw [monomial, monomial, monomial, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => zpow_add₀ (X_ne_zero n i) _ _

/-- The monomial with exponent zero is one. -/
@[simp] theorem monomial_zero (n : ℕ) : monomial (K := K) n 0 = 1 := by
  simp only [monomial, Pi.zero_apply, zpow_zero, prod_const_one]

/-- A Laurent monomial in a successor tower splits off its outermost variable. -/
theorem monomial_succ (n : ℕ) (γ : Fin (n + 1) → ℤ) :
    monomial (K := K) (n + 1) γ =
      (HahnSeries.C (monomial n (fun i => γ i.castSucc)) *
        HahnSeries.single (γ (Fin.last n)) 1 : LaurentSeries (IteratedLaurentSeries K n)) := by
  rw [monomial, Fin.prod_univ_castSucc, RatFunc.single_zpow]
  simp only [X_castSucc, X_last, monomial, map_prod, map_zpow₀]

/-- The coefficient of `z^γ`, as an additive map. -/
def coeffAt (n : ℕ) (γ : Fin n → ℤ) : IteratedLaurentSeries K n →+ K :=
  (constantTerm n).comp (AddMonoidHom.mulLeft (monomial n (-γ)))

/-- Unfolding `coeffAt` as an ordered constant term. -/
theorem coeffAt_apply (n : ℕ) (γ : Fin n → ℤ) (f : IteratedLaurentSeries K n) :
    coeffAt n γ f = constantTerm n (monomial n (-γ) * f) := rfl

/-- The ordered constant term is the coefficient of the zero exponent. -/
theorem constantTerm_eq_coeffAt_zero (n : ℕ) (f : IteratedLaurentSeries K n) :
    constantTerm n f = coeffAt n 0 f := by
  rw [coeffAt_apply, neg_zero, monomial_zero, one_mul]

/-- Multiplying by a Laurent monomial shifts coefficients. -/
theorem coeffAt_monomial_mul (n : ℕ) (γ δ : Fin n → ℤ) (f : IteratedLaurentSeries K n) :
    coeffAt n γ (monomial n δ * f) = coeffAt n (γ - δ) f := by
  rw [coeffAt_apply, coeffAt_apply, ← mul_assoc, ← monomial_add]
  congr 3
  abel

/-- Constants pull out of every coefficient. -/
theorem coeffAt_C_mul (n : ℕ) (γ : Fin n → ℤ) (c : K) (f : IteratedLaurentSeries K n) :
    coeffAt n γ (C n c * f) = c * coeffAt n γ f := by
  rw [coeffAt_apply, coeffAt_apply, mul_left_comm, constantTerm_C_mul]

/-- Coefficients in a successor tower are read off from the outermost coefficient. -/
theorem coeffAt_succ (n : ℕ) (γ : Fin (n + 1) → ℤ)
    (f : LaurentSeries (IteratedLaurentSeries K n)) :
    coeffAt (n + 1) γ f = coeffAt n (fun i => γ i.castSucc) (f.coeff (γ (Fin.last n))) := by
  rw [coeffAt_apply, monomial_succ, constantTerm_succ, coeffAt_apply]
  change constantTerm n ((HahnSeries.C _ * HahnSeries.single _ 1 * f).coeff 0) = _
  rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_single_mul, one_mul]
  simp only [Pi.neg_apply, zero_sub, neg_neg]
  rfl

/-- The constant one has only the zero coefficient. -/
theorem coeffAt_one (n : ℕ) (γ : Fin n → ℤ) :
    coeffAt n γ (1 : IteratedLaurentSeries K n) = if γ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    rw [coeffAt_apply, monomial, Fin.prod_univ_zero, one_mul]
    simp only [Subsingleton.elim γ 0, ↓reduceIte]
    exact constantTerm_C 0 1
  | succ n ih =>
    rw [coeffAt_succ n γ 1, HahnSeries.coeff_one]
    by_cases hl : γ (Fin.last n) = 0
    · simp only [hl, ↓reduceIte]
      rw [ih]
      congr 1
      refine propext ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩
      · refine Fin.lastCases hl (fun j => ?_) i
        exact congrFun h j
      · exact congrFun h i.castSucc
    · have hne : γ ≠ 0 := fun h => hl (congrFun h _)
      simp only [hl, hne, ↓reduceIte, map_zero]

/-- A coefficient of a product comes from a pair of nonzero coefficients. -/
theorem exists_coeffAt_ne_zero_of_mul (n : ℕ) (γ : Fin n → ℤ)
    (f g : IteratedLaurentSeries K n) (h : coeffAt n γ (f * g) ≠ 0) :
    ∃ α, coeffAt n α f ≠ 0 ∧ coeffAt n (γ - α) g ≠ 0 := by
  induction n with
  | zero =>
    have h0 (δ : Fin 0 → ℤ) (x : IteratedLaurentSeries K 0) : coeffAt 0 δ x = x := by
      rw [coeffAt_apply, monomial, Fin.prod_univ_zero, one_mul]
      rfl
    refine ⟨γ, ?_⟩
    rw [h0] at h
    rw [h0, h0]
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  | succ n ih =>
    rw [coeffAt_succ n γ (f * g)] at h
    change coeffAt n _ ((f * g : LaurentSeries (IteratedLaurentSeries K n)).coeff _) ≠ 0 at h
    rw [HahnSeries.coeff_mul, map_sum] at h
    obtain ⟨ij, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨α, h1, h2⟩ := ih _ _ _ hne
    have hsum := (Finset.mem_antidiagonal.mp hij).2.2
    refine ⟨Fin.snoc α ij.1, ?_, ?_⟩
    · rw [coeffAt_succ]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h1
    · rw [coeffAt_succ]
      simp only [Pi.sub_apply, Fin.snoc_castSucc, Fin.snoc_last]
      rwa [show γ (Fin.last n) - ij.1 = ij.2 by rw [← hsum]; abel]

/-- If every factor has its support in an additive submonoid of exponents, so does
the product. -/
theorem coeffAt_prod_mem {ι : Type*} (n : ℕ) (S : AddSubmonoid (Fin n → ℤ)) (s : Finset ι)
    (f : ι → IteratedLaurentSeries K n)
    (hf : ∀ i ∈ s, ∀ γ, coeffAt n γ (f i) ≠ 0 → γ ∈ S) :
    ∀ γ, coeffAt n γ (∏ i ∈ s, f i) ≠ 0 → γ ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro γ hγ
    rw [prod_empty, coeffAt_one] at hγ
    by_cases h : γ = 0
    · exact h ▸ S.zero_mem
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hγ
  | insert i s hi ih =>
    intro γ hγ
    rw [prod_insert hi] at hγ
    obtain ⟨α, h1, h2⟩ := exists_coeffAt_ne_zero_of_mul n γ _ _ hγ
    have := S.add_mem (hf i (mem_insert_self i s) α h1)
      (ih (fun j hj => hf j (mem_insert_of_mem hj)) _ h2)
    rwa [add_sub_cancel] at this

end IteratedLaurentSeries
