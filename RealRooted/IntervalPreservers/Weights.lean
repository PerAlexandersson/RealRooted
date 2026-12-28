module

public import RealRooted.IntervalPreservers.Endpoint
public import RealRooted.PFPolynomial.CoefficientShape
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

/-!
# Weights of the endpoint expansion

We prove `e:bern` by finite products, including the empty product, and import
the PF coefficient-shape results needed for `l:kernel` in the interval-preserver manuscript.
-/

open Polynomial

namespace RealRooted.IntervalPreservers

noncomputable section

public section

variable {K : Type*} [Field K]

/-- The weight generating polynomial in equation `e:bern`. -/
@[expose] def weights (u : List K) : K[X] :=
  (u.map fun a => C (1 - a) + C a * X).prod

/-- The monic input with the listed roots in equation `e:bern`. -/
@[expose] def input (u : List K) : K[X] := (u.map fun a => X - C a).prod

@[simp] theorem weights_nil : weights ([] : List K) = 1 := rfl

@[simp] theorem input_nil : input ([] : List K) = 1 := rfl

@[simp] theorem weights_cons (a : K) (u : List K) :
    weights (a :: u) = (C (1 - a) + C a * X) * weights u := rfl

@[simp] theorem input_cons (a : K) (u : List K) :
    input (a :: u) = (X - C a) * input u := rfl

/-- The degree bound includes roots equal to zero (`e:bern`). -/
theorem weights_natDegree_le (u : List K) : (weights u).natDegree ≤ u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [weights_cons, List.length_cons]
    have h : (C (1 - a) + C a * X : K[X]).natDegree ≤ 1 := by
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_mul_le.trans (by lia)

/-- Weight generating polynomials have value one at one (`e:bern`). -/
@[simp] theorem weights_eval_one (u : List K) : (weights u).eval 1 = 1 := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

/-- The generating polynomial transforms into the input product (`e:bern`). -/
theorem weights_transform (u : List K) :
    ((weights u).comp (1 - X)).reflect u.length = input u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [weights_cons, mul_comp, List.length_cons, Nat.add_comm]
    have he : (C (1 - a) + C a * X : K[X]).comp (1 - X) = 1 - C a * X := by
      simp only [add_comp, C_comp, mul_comp, X_comp]
      rw [C_sub, C_1]
      ring
    rw [he, reflect_mul _ _ (F := 1) (G := u.length) ?_ ?_, ih]
    · have h : (1 - C a * X : K[X]).reflect 1 = X - C a := by
        simp [reflect_sub, reflect_C_mul]
      rw [h, input_cons]
    · exact (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    · have h : (1 - X : K[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ h).trans (by
        simpa using weights_natDegree_le u))

/-- The endpoint expansion for a product of linear factors (`e:bern`). -/
theorem input_eq_sum (u : List K) :
    input u = ∑ j : Fin (u.length + 1), (weights u).coeff j • endpoint u.length j := by
  rw [← weights_transform]
  exact endpoint_expansion u.length (weights u) (weights_natDegree_le u)

/-- The weights sum to one, including degree zero (`e:bern`). -/
theorem sum_weights (u : List K) :
    ∑ j : Fin (u.length + 1), (weights u).coeff j = 1 := by
  have h := eval_eq_sum_degreeLTEquiv
    (p := weights u) ((by
      rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
      exact degree_le_of_natDegree_le (weights_natDegree_le u)) :
        weights u ∈ degreeLT K (u.length + 1)) (1 : K)
  simpa [degreeLTEquiv] using h.symm

/-- The interval weight generating polynomial is PF (`e:bern`, `l:kernel`). -/
theorem weights_isPF (u : List ℝ) (hu : ∀ a ∈ u, a ∈ Set.Icc (0 : ℝ) 1) :
    RealRooted.IsPFPolynomial (weights u) := by
  induction u with
  | nil => simpa using RealRooted.IsPFPolynomial.one
  | cons a u ih =>
    rw [weights_cons]
    have ha := hu a (by simp)
    refine RealRooted.IsPFPolynomial.mul ?_ (ih fun b hb => hu b (by simp [hb]))
    by_cases h0 : a = 0
    · simp [h0, RealRooted.IsPFPolynomial.one]
    · have h := RealRooted.IsPFPolynomial.C_mul_X_add_C_sub_C
        (a := a) (d := 1 - a) (u := 0) (lt_of_le_of_ne ha.1 (Ne.symm h0))
        (sub_nonneg.mpr ha.2) le_rfl
      simpa [add_comm] using h

/-- The endpoint weights are nonnegative (`e:bern`). -/
theorem weights_nonneg (u : List ℝ) (hu : ∀ a ∈ u, a ∈ Set.Icc (0 : ℝ) 1)
    (j : ℕ) : 0 ≤ (weights u).coeff j :=
  (weights_isPF u hu).hasNonnegCoeffs j

/-- No internal zeros occur among the weights (`l:kernel`). -/
theorem weights_no_internal_zeros (u : List ℝ)
    (hu : ∀ a ∈ u, a ∈ Set.Icc (0 : ℝ) 1) :
    RealRooted.HasNoInternalCoeffZeros (weights u) :=
  (weights_isPF u hu).hasNoInternalCoeffZeros

/-- The weights are log-concave (`l:kernel`). -/
theorem weights_log_concave (u : List ℝ)
    (hu : ∀ a ∈ u, a ∈ Set.Icc (0 : ℝ) 1) :
    RealRooted.HasLogConcaveCoeffs (weights u) :=
  (weights_isPF u hu).hasLogConcaveCoeffs

end

end

end RealRooted.IntervalPreservers
