module

public import RealRooted.Basic.ProperPosition
public import RealRooted.NarayanaTransformation.Coefficients
import RealRooted.Linear
import RealRooted.MaWang.Weak.Endpoint
import RealRooted.NarayanaTransformation.Recurrences.Identities
import RealRooted.NarayanaTransformation.Recurrences.Interlacing
import RealRooted.NarayanaTransformation.Rectangular.Preservation

/-!
# Generalized Narayana polynomials with a modified last recurrence step

The generalized Narayana polynomials `N m n` satisfy a three-term recurrence with multipliers
proportional to `1 + X` and `-(1 - X) ^ 2`.  Replacing the two constants in the last step by any
`0 ≤ b < a` keeps the interlacing with the previous row: the rows
`a (1 + X) N m (n + 1) - b (1 - X) ^ 2 N m n` are the quasi-orthogonal polynomials of order two of
the family, transported by the Cayley map.

For `m = 0` this contains the `h`-polynomials of the type D associahedra.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A step of the generalized Narayana recurrence with arbitrary constants `0 ≤ b < a` is in
proper position with the previous row.  In particular it has only real roots. -/
theorem strictInterl_modified_narayanaPolynomial_step (m n : ℕ) {a b : ℝ} (hb : 0 ≤ b)
    (hab : b < a) :
    StrictInterl (narayanaPolynomial m (n + 1))
      (C a * ((1 + X) * narayanaPolynomial m (n + 1)) -
        C b * ((1 - X) ^ 2 * narayanaPolynomial m n)) := by
  set F : ℝ[X] := C a * ((1 + X) * narayanaPolynomial m (n + 1)) -
    C b * ((1 - X) ^ 2 * narayanaPolynomial m n) with hF
  have hself (j : ℕ) : (narayanaPolynomial m j).coeff j = 1 := by
    rw [coeff_narayanaPolynomial_of_le le_rfl, narayanaTransformCoeff_self]
  have hexp : F = C a * narayanaPolynomial m (n + 1) + C a * (X * narayanaPolynomial m (n + 1)) -
      (C b * narayanaPolynomial m n - C (2 * b) * (X * narayanaPolynomial m n) +
        C b * (X * (X * narayanaPolynomial m n))) := by
    rw [hF, C_mul, C_ofNat]
    ring
  have hhigh (j k : ℕ) (h : j < k) : (narayanaPolynomial m j).coeff k = 0 :=
    coeff_narayanaPolynomial_of_lt h
  have htop : F.coeff (n + 2) = a - b := by
    rw [hexp]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, hself]
    rw [hhigh _ _ (by lia), hhigh _ _ (by lia), hhigh _ _ (by lia)]
    ring
  have hle : F.natDegree ≤ n + 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by lia⟩
    rw [hexp]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul]
    rw [hhigh _ _ (by lia), hhigh _ _ (by lia), hhigh _ _ (by lia), hhigh _ _ (by lia),
      hhigh _ _ (by lia)]
    ring
  have hdeg : F.natDegree = n + 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; linarith)
  have hpos : HasPosLeadingCoeff F := by
    rw [HasPosLeadingCoeff, leadingCoeff, hdeg, htop]
    linarith
  have heq : F = (C a * (1 + X)) * narayanaPolynomial m (n + 1) +
      (-(C b * (1 - X) ^ 2)) * narayanaPolynomial m n := by
    rw [hF]
    ring
  have hint : Interlaces (narayanaPolynomial m n) (narayanaPolynomial m (n + 1)) := by
    rcases n with _ | n
    · rw [narayanaPolynomial_zero_right]
      exact interlaces_one_linear (natDegree_narayanaPolynomial m 1)
    · exact (strictInterl_narayanaPolynomial_succ m n).toInterlaces
        (by simp only [natDegree_narayanaPolynomial])
  rw [heq]
  refine MaWang.strictInterl_of_interlaces_evalCoeff_nonpos hint
    (hasPosLeadingCoeff_narayanaPolynomial m n) (heq ▸ hpos) ?_ ?_ ?_
  · rw [← heq, hdeg, natDegree_narayanaPolynomial]
    lia
  · rw [← heq, hdeg, natDegree_narayanaPolynomial]
  · intro r _
    simp only [eval_neg, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    have := mul_nonneg hb (sq_nonneg (1 - r))
    linarith

end RealRooted
