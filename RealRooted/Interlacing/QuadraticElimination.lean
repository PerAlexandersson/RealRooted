module

public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.InsertedRoot
import RealRooted.Interlacing.OuterDifference
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Interlacing through a quadratic elimination identity

We isolate the common sign argument in Section 3 of Shi-Mei Ma, *Interlacing
of genus polynomials for iterated 3-wheels and 3-prisms*, arXiv:2612.06072.
The application polynomials are defined by recurrence; their identification
with embedding counts is in the paper and is not formalized. The applications
concern the GMTW conjecture and Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted

/-- Multiplication by the displacement from the negative root of a quadratic
with positive leading coefficient and negative constant term is negative at
every other negative point. -/
theorem sub_mul_quadratic_neg {a s A B K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (ha : a < 0) (hs : s < 0) (hne : s ≠ a) (hq : A * a ^ 2 + B * a - K = 0) :
    (s - a) * (A * s ^ 2 + B * s - K) < 0 := by
  have ha0 : a ≠ 0 := ne_of_lt ha
  have hfactor : A * s ^ 2 + B * s - K = (s - a) * (A * s + K / a) := by
    apply (mul_left_inj' ha0).mp
    field_simp
    linear_combination s * hq
  rw [hfactor]
  have hsquare : 0 < (s - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hlast : A * s + K / a < 0 := add_neg (mul_neg_of_pos_of_neg hA hs)
    (div_neg_of_pos_of_neg hK ha)
  nlinarith only [mul_neg_of_pos_of_neg hsquare hlast]

/-- Transporting a sign through two products with the same nonzero factor. -/
private theorem mul_neg_of_common_sign {u v w : ℝ} (hp : 0 < u * v)
    (hn : u * w < 0) : v * w < 0 := by
  have hm := mul_neg_of_pos_of_neg hp hn
  have he : (u * v) * (u * w) = u ^ 2 * (v * w) := by ring
  rw [he] at hm
  rcases mul_neg_iff.mp hm with h | h
  · exact h.2
  · exact (not_lt_of_ge (sq_nonneg u) h.1).elim

/-- A quadratic elimination identity transfers strict interlacing from an
inserted-root predecessor to the target polynomial. The two outer sequence
values must have opposite signs at the current roots. -/
theorem strictInterl_of_quadratic_elimination {p f h g U V T : ℝ[X]} {a A B K : ℝ}
    (hp : HasPosLeadingCoeff p) (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hprev : StrictInterl ((X - C a) * p) f)
    (hno : ∀ r, ((X - C a) * p).IsRoot r → ¬f.IsRoot r)
    (hfdeg : f.natDegree ≠ 0) (hlo : f.natDegree ≤ g.natDegree)
    (hhi : g.natDegree ≤ f.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hA : 0 < A) (hK : 0 < K) (ha : a < 0) (hqa : A * a ^ 2 + B * a - K = 0)
    (hid : (C A * X ^ 2 + C B * X - C K) * g = U * h + V * f + T * p)
    (houter : ∀ r, f.IsRoot r → p.eval r * h.eval r < 0)
    (hU : ∀ r, f.IsRoot r → U.eval r < 0)
    (hT : ∀ r, f.IsRoot r → 0 < T.eval r) :
    StrictInterl f g ∧ ∀ r, f.IsRoot r → ¬g.IsRoot r := by
  have hlin : HasPosLeadingCoeff (X - C a) :=
    hasPosLeadingCoeff_of_monic (monic_X_sub_C a)
  apply strictInterl_and_no_common_of_eval_mul_derivative_neg hprev.2.1.2 hf hg hfdeg hlo hhi
  intro r hr
  have hroota : ((X - C a) * p).IsRoot a := by simp [Polynomial.IsRoot.def]
  have hra : r ≠ a := by
    intro he
    subst r
    exact hno a hroota hr
  have hq := sub_mul_quadratic_neg hA hK ha (hfneg r hr) hra hqa
  have hv := hprev.eval_mul_derivative_pos_of_right_root_of_no_common
    (hlin.mul hp) hf hno hr
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hv
  have hpv : 0 < p.eval r * ((r - a) * f.derivative.eval r) := by nlinarith only [hv]
  have hhv : h.eval r * ((r - a) * f.derivative.eval r) < 0 := by
    simpa only [mul_comm] using mul_neg_of_common_sign hpv (houter r hr)
  have hu := mul_pos_of_neg_of_neg (hU r hr) hhv
  have ht := mul_pos (hT r hr) hpv
  have he := congrArg (Polynomial.eval r) hid
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, hr.eq_zero,
    mul_zero, add_zero] at he
  have hh := congrArg (fun x => x * ((r - a) * f.derivative.eval r)) he
  have hprod : 0 < ((r - a) * (A * r ^ 2 + B * r - K)) *
      (g.eval r * f.derivative.eval r) := by nlinarith only [hh, hu, ht]
  rcases mul_pos_iff.mp hprod with h | h
  · exact (not_lt_of_ge hq.le h.1).elim
  · exact h.2

end RealRooted
