module

import RealRooted.ClassicalHurwitzMatrix.Routh.Determinant
public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg
public import RealRooted.ClassicalHurwitzMatrix.Routh

/-!
# Total nonnegativity under a Routh expansion

This file proves the finite-minor statement behind the row-finite `J(c)`
action used in one algebraic Routh step.
-/

public section

namespace Matrix

/-- The row-finite Routh expansion preserves total nonnegativity when its
elimination coefficient is nonnegative: every row is a nonnegative combination of two
consecutive rows. -/
protected theorem IsTotallyNonneg.routhExpand (hM : M.IsTotallyNonneg)
    (c : ℝ) (hc : 0 ≤ c) : (routhExpand c M).IsTotallyNonneg :=
  hM.of_apply_eq_mul_add_mul (u := fun i => if i % 2 = 0 then c else 0) (v := fun _ => 1)
    (f := fun i => i) (g := fun i => i + 1) (fun _ => by split_ifs <;> simp [hc])
    (fun _ => zero_le_one) (fun _ _ h => by simp only [max_le_iff, le_min_iff]; lia)
    fun i j => by
      simp only [routhExpand]
      split_ifs <;> simp

/-- Total nonnegativity after Routh expansion controls every nonempty minor
whose odd rows have their even predecessors. -/
theorem IsTotallyNonneg.hurwitz_minor_nonneg_of_routhExpand_of_predecessor_closed
    {R : Type*} [CommRing R] [PartialOrder R]
    {c : R} {a : ℕ → R} (h : (routhExpand c (hurwitz a)).IsTotallyNonneg)
    {n : ℕ} (rows cols : Fin (n + 1) → ℕ)
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hfirst : Even (rows 0))
    (hpred : ∀ i : Fin n, Odd (rows i.succ) →
      rows i.succ = rows i.castSucc + 1) :
    0 ≤ ((hurwitz a).submatrix rows cols).det := by
  rw [hurwitz_submatrix_det_eq_routhExpand_of_predecessor_closed c a rows cols hfirst hpred]
  exact h (hrows.add_const 1) (hcols.add_const 1)

/-- A strictly increasing row selector is predecessor-closed when every
selected odd row has its even predecessor among the selected rows. -/
theorem IsTotallyNonneg.hurwitz_minor_nonneg_of_routhExpand_of_odd_predecessors
    {R : Type*} [CommRing R] [PartialOrder R]
    {c : R} {a : ℕ → R} (h : (routhExpand c (hurwitz a)).IsTotallyNonneg)
    {n : ℕ} (rows cols : Fin n → ℕ)
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hclosed : ∀ i, Odd (rows i) → ∃ k, rows k + 1 = rows i) :
    0 ≤ ((hurwitz a).submatrix rows cols).det := by
  cases n with
  | zero => simpa using h hrows hcols
  | succ n =>
      refine h.hurwitz_minor_nonneg_of_routhExpand_of_predecessor_closed rows cols hrows hcols
        ((Nat.even_or_odd _).resolve_right fun hodd => ?_) fun i hodd => ?_
      · obtain ⟨k, hk⟩ := hclosed 0 hodd
        have := hrows.monotone (Fin.zero_le k)
        lia
      · obtain ⟨k, hk⟩ := hclosed _ hodd
        have h1 := hrows.monotone
          (Fin.le_castSucc_iff.2 (hrows.lt_iff_lt.1 (by lia : rows k < rows i.succ)))
        have h2 := hrows i.castSucc_lt_succ
        lia

open RealRooted
open Polynomial

/-- Total nonnegativity of an original Hurwitz matrix controls every
predecessor-closed minor of its Routh reduction. -/
theorem IsTotallyNonneg.hurwitz_routhReducedPolynomial_minor_nonneg_of_odd_predecessors
    {c : ℝ} {odd even : ℝ[X]}
    (hM : (hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg)
    (h0 : even.coeff 0 = c * odd.coeff 0)
    {n : ℕ} (rows cols : Fin n → ℕ)
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hclosed : ∀ i, Odd (rows i) → ∃ k, rows k + 1 = rows i) :
    0 ≤ ((hurwitz (routhReducedPolynomial c odd even).coeff).submatrix
      rows cols).det := by
  rw [hurwitz_oddEvenPolynomial_eq_routhExpand c odd even h0] at hM
  exact hM.hurwitz_minor_nonneg_of_routhExpand_of_odd_predecessors
    rows cols hrows hcols hclosed

/-- Ratio-specialized predecessor-closed minor consequence for one Routh
reduction. -/
theorem IsTotallyNonneg.hurwitz_routhReducedPolynomial_minor_nonneg_ratio_of_odd_predecessors
    {odd even : ℝ[X]}
    (hM : (hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg)
    (hodd : odd.coeff 0 ≠ 0)
    {n : ℕ} (rows cols : Fin n → ℕ)
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hclosed : ∀ i, Odd (rows i) → ∃ k, rows k + 1 = rows i) :
    0 ≤ ((hurwitz (routhReducedPolynomial
      (routhCoefficient odd even) odd even).coeff).submatrix rows cols).det :=
  hM.hurwitz_routhReducedPolynomial_minor_nonneg_of_odd_predecessors
    (routhCoefficient_mul_coeff_zero odd even hodd)
    rows cols hrows hcols hclosed

/-- A nonnegative Routh coefficient and total nonnegativity of the reduced
Hurwitz matrix imply total nonnegativity of the original Hurwitz matrix. -/
theorem IsTotallyNonneg.hurwitz_oddEvenPolynomial_of_routhReduced
    {c : ℝ} {odd even : ℝ[X]} (hM :
      (hurwitz (routhReducedPolynomial c odd even).coeff).IsTotallyNonneg)
    (hc : 0 ≤ c) (h0 : even.coeff 0 = c * odd.coeff 0) :
    (hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg := by
  rw [hurwitz_oddEvenPolynomial_eq_routhExpand c odd even h0]
  exact hM.routhExpand c hc

/-- Ratio-specialized total-nonnegativity implication for a Routh step. -/
theorem IsTotallyNonneg.hurwitz_oddEvenPolynomial_of_routhReduced_ratio
    {odd even : ℝ[X]} (hM : IsTotallyNonneg
      (hurwitz (routhReducedPolynomial (routhCoefficient odd even) odd even).coeff))
    (hc : 0 ≤ routhCoefficient odd even) (hodd : odd.coeff 0 ≠ 0) :
    (hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg := by
  rw [hurwitz_oddEvenPolynomial_eq_routhExpand_ratio odd even hodd]
  exact hM.routhExpand _ hc

/-- Positive constant coefficients supply the nonnegative multiplier required
by the ratio-specialized Routh step. -/
theorem IsTotallyNonneg.hurwitz_oddEvenPolynomial_of_routhReduced_of_pos
    {odd even : ℝ[X]} (hM : IsTotallyNonneg
      (hurwitz (routhReducedPolynomial (routhCoefficient odd even) odd even).coeff))
    (hodd : 0 < odd.coeff 0) (heven : 0 < even.coeff 0) :
    (hurwitz (oddEvenPolynomial odd even).coeff).IsTotallyNonneg :=
  hM.hurwitz_oddEvenPolynomial_of_routhReduced_ratio
    (routhCoefficient_pos hodd heven).le hodd.ne'

end Matrix
