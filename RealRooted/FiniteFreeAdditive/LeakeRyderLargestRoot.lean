module

public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.WagnerRightSum.Sign
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Largest real roots

The largest root is defined with a harmless default for an empty root multiset.
All statements used for Leake--Ryder, *On the Further Structure of the Finite
Free Convolutions*, arXiv:1811.06382v1, retain the hypotheses ensuring a root
exists. Bounds phrased with `IsGreatest` also apply without a splitting assumption.
-/

@[expose] public section

open Polynomial

namespace RealRooted

/-- The largest real root, or zero when there is no real root. -/
noncomputable def largestRoot (p : ℝ[X]) : ℝ :=
  if h : p.roots.toFinset.Nonempty then p.roots.toFinset.max' h else 0

/-- The selected largest root is greatest in the nonempty root multiset. -/
theorem isGreatest_largestRoot {p : ℝ[X]} (hp : p.roots ≠ 0) :
    IsGreatest {r | r ∈ p.roots} (largestRoot p) := by
  classical
  have h : p.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hp
  rw [largestRoot, dite_eq_left h]
  exact ⟨Multiset.mem_toFinset.mp (Finset.max'_mem _ _),
    fun _ hr => Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hr)⟩

/-- A split nonconstant polynomial has a nonempty root multiset. -/
theorem roots_ne_zero_of_splits_of_natDegree_pos {p : ℝ[X]} (hp : p.Splits)
    (hdeg : 0 < p.natDegree) : p.roots ≠ 0 := by
  intro h
  have := splits_iff_card_roots.mp hp
  rw [h, Multiset.card_zero] at this
  lia

/-- The largest root of a split nonconstant polynomial is a root. -/
theorem largestRoot_mem_roots {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree) :
    largestRoot p ∈ p.roots :=
  (isGreatest_largestRoot (roots_ne_zero_of_splits_of_natDegree_pos hp hdeg)).1

/-- Every root is bounded by the selected largest root when roots exist. -/
theorem le_largestRoot {p : ℝ[X]} {r : ℝ} (hr : r ∈ p.roots) : r ≤ largestRoot p :=
  (isGreatest_largestRoot (by intro h; simp only [h, Multiset.notMem_zero] at hr)).2 hr

/-- A root bound bounds the largest root of a split nonconstant polynomial. -/
theorem largestRoot_le {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree)
    {b : ℝ} (hb : ∀ r ∈ p.roots, r ≤ b) : largestRoot p ≤ b :=
  hb _ (largestRoot_mem_roots hp hdeg)

/-- Multiplication by a nonzero constant leaves the largest root unchanged. -/
theorem largestRoot_C_mul (p : ℝ[X]) {c : ℝ} (hc : c ≠ 0) :
    largestRoot (C c * p) = largestRoot p := by
  simp only [largestRoot, roots_C_mul _ hc]

/-- A positive-leading split polynomial is positive strictly above its largest root. -/
theorem eval_pos_of_largestRoot_lt {p : ℝ[X]} (hp : p.Splits)
    (hpos : HasPosLeadingCoeff p) {x : ℝ} (hx : largestRoot p < x) :
    0 < p.eval x :=
  eval_pos_of_all_roots_lt hpos.ne_zero hp hpos fun _ hr => (le_largestRoot hr).trans_lt hx

/-- Directed interlacing bounds the largest root, including repeated roots. -/
theorem StrictInterl.largestRoot_le {p q : ℝ[X]} (h : StrictInterl p q)
    (hp : 0 < p.natDegree) : largestRoot p ≤ largestRoot q :=
  RealRooted.largestRoot_le h.1.2 hp (h.roots_le_of_right fun _ hr => le_largestRoot hr)

end RealRooted
