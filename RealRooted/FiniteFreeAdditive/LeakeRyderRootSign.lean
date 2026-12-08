module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.LiuOppositeSigns.JensenRootCount
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic

/-!
# Upper root bounds from interlacing and signs

An interlacing polynomial has at most one root above an upper bound for
its predecessor. Positive evaluation rules out that last root. This is the
sign argument in Leake--Ryder, *On the Further Structure of the Finite Free
Convolutions*, arXiv:1811.06382v1, Proposition 4.4. Both degree types and
repeated roots are included.
-/

public section

open Polynomial

namespace RealRooted

/-- A positive-leading interlacing successor is rooted strictly below a point
where it is positive, if its predecessor's roots are at most that point.
Both equal degrees and a degree gap of one are allowed. -/
theorem StrictInterl.roots_lt_of_eval_pos {p q : ℝ[X]} (hpq : StrictInterl p q)
    (hq : HasPosLeadingCoeff q) {x : ℝ} (hp : ∀ t ∈ p.roots, t ≤ x)
    (hx : 0 < q.eval x) : ∀ t ∈ q.roots, t < x := by
  have hfilter : p.roots.filter (x < ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    exact fun t ht => not_lt_of_ge (hp t ht)
  have hcount := (rootCountAboveOriented_of_strictInterl hpq x).2
  rw [hfilter, Multiset.card_zero] at hcount
  have hnotroot : ¬ q.IsRoot x := fun h => (ne_of_gt hx) h.eq_zero
  have heven := (hpq.2.1.2.eval_pos_iff_even_card_roots_gt hq hnotroot).mp hx
  have hzero : (q.roots.filter (x < ·)).card = 0 := by
    obtain ⟨k, hk⟩ := heven
    lia
  intro t ht
  have hle : t ≤ x := by
    by_contra h
    have hmem : t ∈ q.roots.filter (x < ·) :=
      Multiset.mem_filter.mpr ⟨ht, lt_of_not_ge h⟩
    rw [Multiset.card_eq_zero.mp hzero] at hmem
    exact Multiset.notMem_zero t hmem
  exact lt_of_le_of_ne hle fun h => hnotroot (h ▸ isRoot_of_mem_roots ht)

end RealRooted
