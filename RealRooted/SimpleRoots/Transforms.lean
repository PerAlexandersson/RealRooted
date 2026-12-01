module

public import RealRooted.SimpleRoots
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Simple roots under elementary polynomial transformations

Negation, variable reflection, and reversal preserve simple real roots. Reversal
inverts the nonzero roots of a split polynomial and removes its zero roots.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Negating the variable preserves simple real roots. -/
theorem HasSimpleRoots.comp_neg_X {p : ℝ[X]} (hp : HasSimpleRoots p) :
    HasSimpleRoots (p.comp (-X)) := by
  simpa using hp.comp_C_mul_X_add_C (a := -1) (b := 0) (by norm_num)

/-- Negating a polynomial preserves simple real roots. -/
theorem HasSimpleRoots.neg {p : ℝ[X]} (hp : HasSimpleRoots p) : HasSimpleRoots (-p) := by
  simpa using hp.C_mul (c := -1) (by norm_num)

/-- Reversal preserves simple real roots of a split polynomial, removing a
possible root at zero. -/
theorem HasSimpleRoots.reverse {p : ℝ[X]} (hp : HasSimpleRoots p) (hs : p.Splits) :
    HasSimpleRoots p.reverse := by
  classical
  apply HasSimpleRoots.of_roots_nodup (Polynomial.reverse_eq_zero.not.mpr hp.ne_zero)
  rw [Polynomial.roots_reverse_eq_filter_map_inv hp.ne_zero hs]
  exact (hp.roots_nodup.filter _).map inv_injective

end RealRooted
