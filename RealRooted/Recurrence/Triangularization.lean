module

public import RealRooted.EulerOperator

/-!
# Triangularization of lag-two operator recurrences

This file records the triangularization recognizer from issue #2515.  Suppose that
`Q n = (L n + h n) Q (n - 1) - h n L (n - 1) Q (n - 2)`, where each `L n` is an arbitrary
map and each `h n` acts by scalar multiplication.  Then the residues
`R n = Q n - L n Q (n - 1)` satisfy `R n = h n R (n - 1)`.  Hence
`R (n + 1) = h (n + 1) ⋯ h 2 R 1`, and the lag-two recurrence becomes the lag-one
recurrence `Q (n + 1) = L (n + 1) Q n + R (n + 1)` with an explicit inhomogeneous term.

For Euler-operator recurrences
`Q n = (a n + b n θ) Q (n - 1) + (c n + d n θ) Q (n - 2)` with `θ = X d/dX`, the recognizer
applies when `c n = -h n (a (n - 1) - h (n - 1))` and `d n = -h n b (n - 1)`.  Then
`L n = (a n - h n) + b n θ`.  The algebra is elementary: only distributivity of the scalar
action is used, and the maps `L n` need not be linear.
-/

public section

open Polynomial

namespace RealRooted

section General

variable {A M : Type*}

/-- The triangularization step of issue #2515: the residues `Q n - L n Q (n - 1)` of a
recurrence `Q n = (L n + h n) Q (n - 1) - h n L (n - 1) Q (n - 2)` satisfy
`R n = h n R (n - 1)`. -/
theorem triangularization_step [Ring A] [AddCommGroup M] [Module A M]
    (L : ℕ → M → M) (h : ℕ → A) (Q : ℕ → M)
    (hrec : ∀ n, Q (n + 2) =
      L (n + 2) (Q (n + 1)) + h (n + 2) • Q (n + 1) - h (n + 2) • L (n + 1) (Q n))
    (n : ℕ) :
    Q (n + 2) - L (n + 2) (Q (n + 1)) = h (n + 2) • (Q (n + 1) - L (n + 1) (Q n)) := by
  rw [hrec, smul_sub]
  abel

/-- Closed form of the triangularized residues: for commuting scalars,
`R (n + 1) = h (n + 1) ⋯ h 2 R 1`. -/
theorem triangularization_residue [CommRing A] [AddCommGroup M] [Module A M]
    (L : ℕ → M → M) (h : ℕ → A) (Q : ℕ → M)
    (hrec : ∀ n, Q (n + 2) =
      L (n + 2) (Q (n + 1)) + h (n + 2) • Q (n + 1) - h (n + 2) • L (n + 1) (Q n))
    (n : ℕ) :
    Q (n + 1) - L (n + 1) (Q n) =
      (∏ i ∈ Finset.range n, h (i + 2)) • (Q 1 - L 1 (Q 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [triangularization_step L h Q hrec, ih, Finset.prod_range_succ, mul_comm, mul_smul]

/-- The triangularized recurrence as a lag-one recurrence with an explicit
inhomogeneous term. -/
theorem triangularization_eq_add [CommRing A] [AddCommGroup M] [Module A M]
    (L : ℕ → M → M) (h : ℕ → A) (Q : ℕ → M)
    (hrec : ∀ n, Q (n + 2) =
      L (n + 2) (Q (n + 1)) + h (n + 2) • Q (n + 1) - h (n + 2) • L (n + 1) (Q n))
    (n : ℕ) :
    Q (n + 1) = L (n + 1) (Q n) +
      (∏ i ∈ Finset.range n, h (i + 2)) • (Q 1 - L 1 (Q 0)) := by
  rw [← triangularization_residue L h Q hrec, add_sub_cancel]

end General

section Theta

noncomputable section

/-- The lag-one Euler-operator symbol `(a n - h n) + b n θ` of a triangularizable
θ-recurrence (issue #2515). -/
def thetaTriangularSymbol (a b h : ℕ → ℝ[X]) (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (a n - h n) * p + b n * theta p

/-- The θ-symbol recognizer of issue #2515.  If
`Q n = (a n + b n θ) Q (n - 1) + (c n + d n θ) Q (n - 2)` with
`c n = -h n (a (n - 1) - h (n - 1))` and `d n = -h n b (n - 1)`, then the residues
`R n = Q n - ((a n - h n) + b n θ) Q (n - 1)` satisfy `R n = h n R (n - 1)`. -/
theorem theta_triangularization_step (a b c d h Q : ℕ → ℝ[X])
    (hc : ∀ n, c (n + 2) = -(h (n + 2) * (a (n + 1) - h (n + 1))))
    (hd : ∀ n, d (n + 2) = -(h (n + 2) * b (n + 1)))
    (hrec : ∀ n, Q (n + 2) = a (n + 2) * Q (n + 1) + b (n + 2) * theta (Q (n + 1)) +
      (c (n + 2) * Q n + d (n + 2) * theta (Q n)))
    (n : ℕ) :
    Q (n + 2) - thetaTriangularSymbol a b h (n + 2) (Q (n + 1)) =
      h (n + 2) * (Q (n + 1) - thetaTriangularSymbol a b h (n + 1) (Q n)) := by
  rw [hrec, hc, hd, thetaTriangularSymbol, thetaTriangularSymbol]
  ring

/-- Closed form of the residues of a triangularizable θ-recurrence:
`R (n + 1) = h (n + 1) ⋯ h 2 R 1`. -/
theorem theta_triangularization_residue (a b c d h Q : ℕ → ℝ[X])
    (hc : ∀ n, c (n + 2) = -(h (n + 2) * (a (n + 1) - h (n + 1))))
    (hd : ∀ n, d (n + 2) = -(h (n + 2) * b (n + 1)))
    (hrec : ∀ n, Q (n + 2) = a (n + 2) * Q (n + 1) + b (n + 2) * theta (Q (n + 1)) +
      (c (n + 2) * Q n + d (n + 2) * theta (Q n)))
    (n : ℕ) :
    Q (n + 1) - thetaTriangularSymbol a b h (n + 1) (Q n) =
      (∏ i ∈ Finset.range n, h (i + 2)) * (Q 1 - thetaTriangularSymbol a b h 1 (Q 0)) := by
  refine triangularization_residue (thetaTriangularSymbol a b h) h Q (fun n ↦ ?_) n
  rw [add_sub_assoc, smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← theta_triangularization_step a b c d h Q hc hd hrec]
  abel

end

end Theta

end RealRooted
