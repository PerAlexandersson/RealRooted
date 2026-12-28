module

public import RealRooted.IntervalPreservers.RealCorollary
import Mathlib.Algebra.Polynomial.Basis

/-!
# Complexifying an operator on all polynomials

We extend the real separating operator by its monomial columns for
`t:sharp`, §4 of the interval-preserver manuscript. Degree bounds, the filtration,
and real-input values are preserved.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Complex-linear extension of a real operator on all input degrees (`t:sharp`). -/
def complexExtension (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (basisMonomials ℂ).constr ℂ (fun j => complexify (T (X ^ j)))

/-- The extension has the prescribed complexified columns (`t:sharp`). -/
theorem complexExtension_monomial (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (j : ℕ) :
    complexExtension T (X ^ j) = complexify (T (X ^ j)) := by
  have hb : (basisMonomials ℂ) j = X ^ j := by
    change monomial j (1 : ℂ) = X ^ j
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
  rw [← hb]
  exact Module.Basis.constr_basis _ _ _ _

/-- The extension commutes with complexification on every real input (`t:sharp`). -/
theorem complexExtension_complexify (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (p : ℝ[X]) :
    complexExtension T (complexify p) = complexify (T p) := by
  have hmap : complexify p = ∑ j ∈ Finset.range (p.natDegree + 1),
      (p.coeff j : ℂ) • (X : ℂ[X]) ^ j := by
    change p.map Complex.ofRealHom = _
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    simp [Polynomial.map_sum, smul_eq_C_mul]
  have heq : T p = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • T (X ^ j) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    simp only [← smul_eq_C_mul, map_sum, map_smul]
  rw [hmap, heq]
  simp only [map_sum, map_smul, complexExtension_monomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [← IsScalarTower.algebraMap_smul ℂ]
  rfl

/-- A uniform real output degree bound survives complexification (`t:sharp`). -/
theorem complexExtension_degree_le (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (d : ℕ)
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ d) (p : ℂ[X]) :
    (complexExtension T p).natDegree ≤ d := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
  simp only [← smul_eq_C_mul, map_sum, map_smul, complexExtension_monomial]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_smul_le _ _).trans
  change ((T (X ^ j)).map Complex.ofRealHom).natDegree ≤ d
  simpa only [natDegree_map] using hT (X ^ j)

/-- The degree filtration also survives complexification (`t:sharp`). -/
theorem complexExtension_filtration (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ p.natDegree) (p : ℂ[X]) :
    (complexExtension T p).natDegree ≤ p.natDegree := by
  have heq : complexExtension T p = ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j • complexify (T (X ^ j)) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    simp only [← smul_eq_C_mul, map_sum, map_smul, complexExtension_monomial]
  rw [heq]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_smul_le _ _).trans
  have h : (T (X ^ j)).natDegree ≤ j := by simpa using hT (X ^ j)
  change ((T (X ^ j)).map Complex.ofRealHom).natDegree ≤ _
  rw [natDegree_map]
  exact h.trans (by have := Finset.mem_range.mp hj; lia)

/-- Quadratic-valued complex extensions still have rank at most three (`t:sharp`). -/
theorem complexExtension_rank_le_three (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ 2) :
    Module.rank ℂ (complexExtension T).range ≤ 3 := by
  have hsub : (complexExtension T).range ≤ degreeLT ℂ 3 := by
    rintro q ⟨p, rfl⟩
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by
      exact_mod_cast Nat.lt_succ_of_le (complexExtension_degree_le T 2 hT p))
  calc
    Module.rank ℂ (complexExtension T).range ≤ Module.rank ℂ (degreeLT ℂ 3) :=
      Submodule.rank_mono hsub
    _ = 3 := by
      rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis (degreeLT.basis ℂ 3)]
      simp

/-- A nonsplitting real output fails admissibility for every real target (`t:sharp`). -/
theorem not_admissible_complexify_of_not_splits (J : Set ℝ) (p : ℝ[X]) (hp : ¬ p.Splits) :
    ¬ Admissible J (complexify p) := by
  intro h
  rcases (admissible_complexify_iff J p).mp h with hzero | hr
  · exact hp (by rw [hzero]; simp)
  · exact hp hr.splits

end

end

end RealRooted.IntervalPreservers
