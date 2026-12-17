module

public import RealRooted.MaWang.EndpointMultiplicity
import Mathlib.Tactic.LinearCombination

/-!
# Reflected endpoint sequences

The substitution `X ↦ -c - X` exchanges the endpoints `-c` and `0` of the Ma--Wang step
`(a X + b) p + X (X + c) p'` and replaces `b` by `c a - b`.  So `affineEndpointSequence` also covers
the steps with `b = c (r - n) / L`, whose rows gain roots at `0` instead of `-c`
(`splits_endpointRows_of_reflected`).  A family that satisfies the step from a later index on is
compared with the rows that start at index zero (`eq_endpointRows_add`).

Ported from `RowConstantLagEndpoint` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.MaWang

/-- The rows of the steps `rho n * endpointStep c a (b n)`, starting with `seed`. -/
def endpointRows (c a : ℝ) (b rho : ℕ → ℝ) (seed : ℝ[X]) : ℕ → ℝ[X]
  | 0 => seed
  | n + 1 => C (rho n) * endpointStep c a (b n) (endpointRows c a b rho seed n)

/-- A family that starts with row `s` of `endpointRows` and satisfies the step from there on, with
the denominators cleared, consists of the later rows. -/
theorem eq_endpointRows_add {P : ℕ → ℝ[X]} {c a d σ : ℝ} {b : ℕ → ℝ} {seed : ℝ[X]} (s : ℕ)
    (hσ : 0 < σ) (hzero : P 0 = endpointRows c a b (fun n ↦ d / (n + σ)) seed s)
    (hrec : ∀ n, C (((n + s : ℕ) : ℝ) + σ) * P (n + 1) =
      C d * endpointStep c a (b (n + s)) (P n)) (n : ℕ) :
    P n = endpointRows c a b (fun n ↦ d / (n + σ)) seed (n + s) := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hne : ((n + s : ℕ) : ℝ) + σ ≠ 0 := by positivity
    rw [Nat.add_right_comm, endpointRows, ← ih]
    apply mul_left_cancel₀ (C_ne_zero.mpr hne)
    rw [hrec, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hne]

/-- The rows with an increasing affine schedule split. -/
theorem splits_endpointRows_of_affine {c a : ℝ} {rho : ℕ → ℝ} {seed : ℝ[X]} (L r : ℕ)
    (hc : 0 < c) (hL : 0 < L) (ha : (r : ℝ) / L < a) (hrho : ∀ n, 0 < rho n)
    (hpos : HasPosLeadingCoeff seed) (hsplits : seed.Splits)
    (hroots : ∀ z ∈ seed.roots, -c < z ∧ z < 0) (n : ℕ) :
    (endpointRows c a (fun n ↦ c * (a + (n : ℝ) / L - (r : ℝ) / L)) rho seed n).Splits :=
  (affineEndpointSequence (P := endpointRows c a _ rho seed) L r hc hL ha (fun _ ↦ rfl) hrho hpos
    hsplits hroots n).2.1

/-- Reflection of the endpoint step. -/
private theorem endpointStep_reflected (c a b e : ℝ) (p : ℝ[X]) :
    C (-e) * (endpointStep c a b p).comp (C (-c) - X) =
      endpointStep c a (c * a - b) (C e * p.comp (C (-c) - X)) := by
  apply Polynomial.funext
  intro x
  simp only [endpointStep, derivative_mul, derivative_C, derivative_comp, derivative_sub,
    derivative_X, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_comp, eval_zero, eval_one,
    zero_mul, zero_add]
  ring

/-- The rows with a decreasing affine schedule split: they are the reflections of rows with an
increasing one. -/
theorem splits_endpointRows_of_reflected {c a : ℝ} {rho : ℕ → ℝ} {seed : ℝ[X]} (L r : ℕ)
    (hc : 0 < c) (hL : 0 < L) (ha : (r : ℝ) / L < a) (hrho : ∀ n, 0 < rho n)
    (hpos : HasPosLeadingCoeff seed) (hsplits : seed.Splits)
    (hroots : ∀ z ∈ seed.roots, -c < z ∧ z < 0) (n : ℕ) :
    (endpointRows c a (fun n ↦ c * ((r : ℝ) / L - (n : ℝ) / L)) rho seed n).Splits := by
  set P := endpointRows c a (fun n ↦ c * ((r : ℝ) / L - (n : ℝ) / L)) rho seed with hP
  have hdegree : (C (-c) - X : ℝ[X]).natDegree = 1 := by compute_degree!
  have hlead : (C (-c) - X : ℝ[X]).leadingCoeff = -1 := by
    rw [leadingCoeff, hdegree]
    simp
  let Q : ℕ → ℝ[X] := fun n ↦ C ((-1) ^ (n + seed.natDegree)) * (P n).comp (C (-c) - X)
  have hQ : (Q n).Splits := by
    refine (affineEndpointSequence (P := Q) L r hc hL ha (rho := rho) ?_ hrho ?_ ?_ ?_ n).2.1
    · intro n
      have hstep : P (n + 1) = C (rho n) *
          endpointStep c a (c * ((r : ℝ) / L - (n : ℝ) / L)) (P n) := rfl
      have h := endpointStep_reflected c a (c * ((r : ℝ) / L - (n : ℝ) / L))
        ((-1) ^ (n + seed.natDegree)) (P n)
      rw [show c * a - c * ((r : ℝ) / L - (n : ℝ) / L) = c * (a + (n : ℝ) / L - (r : ℝ) / L) by
        ring] at h
      simp only [Q]
      rw [← h, hstep, mul_comp, C_comp, Nat.add_right_comm, pow_succ, mul_neg_one]
      ring
    · change 0 < (C ((-1) ^ (0 + seed.natDegree)) * seed.comp (C (-c) - X)).leadingCoeff
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hdegree]; exact one_ne_zero),
        hlead, zero_add, mul_left_comm, ← mul_pow]
      have hlc : 0 < seed.leadingCoeff := hpos
      simpa using hlc
    · exact (Splits.C _).mul (hsplits.comp_of_natDegree_le_one hdegree.le)
    · intro z hz
      have hne : seed ≠ 0 := by
        rintro rfl
        exact not_hasPosLeadingCoeff_zero hpos
      have hroot := isRoot_of_mem_roots hz
      simp only [Q, IsRoot.def, eval_mul, eval_C, eval_comp, eval_sub, eval_X, mul_eq_zero,
        pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or] at hroot
      have h := hroots (-c - z) ((mem_roots hne).mpr hroot)
      constructor <;> linarith [h.1, h.2]
  have hback : P n = C ((-1) ^ (n + seed.natDegree)) * (Q n).comp (C (-c) - X) := by
    simp only [Q]
    rw [mul_comp, C_comp, comp_assoc, show (C (-c) - X : ℝ[X]).comp (C (-c) - X) = X by simp,
      comp_X, ← mul_assoc, ← C_mul, ← mul_pow]
    simp
  rw [hback]
  exact (Splits.C _).mul (hQ.comp_of_natDegree_le_one hdegree.le)

end RealRooted.MaWang
