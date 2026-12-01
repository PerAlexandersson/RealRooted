module

public import RealRooted.SimpleRoots
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Simple roots under reversal

Reversal inverts the nonzero roots of a split polynomial and removes its zero
roots, so it preserves simplicity.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Reversal preserves simple real roots of a split polynomial, removing a
possible root at zero. -/
theorem HasSimpleRoots.reverse {p : ℝ[X]} (hp : HasSimpleRoots p) (hs : p.Splits) :
    HasSimpleRoots p.reverse := by
  classical
  apply HasSimpleRoots.of_roots_nodup (Polynomial.reverse_eq_zero.not.mpr hp.ne_zero)
  rw [Polynomial.roots_reverse_eq_filter_map_inv hp.ne_zero hs]
  exact (hp.roots_nodup.filter _).map inv_injective

end RealRooted
