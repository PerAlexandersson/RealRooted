/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Möbius transfer of roots

Transfer simple roots from `(-1, 1)` to negative roots through the map
`z ↦ (z - 1)/(z + 1)`. The polynomial identity supplying the root implication
is kept separate, so this module only uses its consequence at roots.
-/

@[expose] public section

namespace RealRooted.IntervalDifferential

noncomputable section

/-- The Möbius map from `(-1, 1)` to the negative real axis. -/
def mobiusIntervalRoot (z : ℝ) : ℝ := (z - 1) / (z + 1)

open Polynomial

/-- Transfer simple roots in `(-1, 1)` through `z ↦ (z - 1)/(z + 1)`.

The polynomial identity producing `hroot` is deliberately separate: this theorem
only needs its consequence at roots. The degree bound rules out additional roots
of `H` beyond the image of the simple roots of `G`.
-/
theorem splits_roots_nodup_neg_of_mobius_eval
    {H G : ℝ[X]}
    (hHne : H ≠ 0)
    (hHdeg : H.natDegree ≤ G.natDegree)
    (hGne : G ≠ 0)
    (hGsplit : G.Splits)
    (hGsimple : G.roots.Nodup)
    (hGbounds : ∀ z ∈ G.roots, -1 < z ∧ z < 1)
    (hroot : ∀ z, -1 < z → z < 1 → G.eval z = 0 →
      H.eval (mobiusIntervalRoot z) = 0) :
    H.natDegree = G.natDegree ∧ H.Splits ∧ H.roots.Nodup ∧
      ∀ r ∈ H.roots, r < 0 := by
  classical
  have hnd : (G.roots.map mobiusIntervalRoot).Nodup := by
    refine hGsimple.map_on fun x hx y hy hxy => ?_
    have hxI := hGbounds x hx
    have hyI := hGbounds y hy
    unfold mobiusIntervalRoot at hxy
    rw [div_eq_div_iff (by linarith) (by linarith)] at hxy
    linarith
  have hle : G.roots.map mobiusIntervalRoot ≤ H.roots :=
    (Multiset.le_iff_subset hnd).2 fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact (mem_roots hHne).2 (hroot z (hGbounds z hz).1 (hGbounds z hz).2
        ((mem_roots hGne).1 hz))
  have hcard : (G.roots.map mobiusIntervalRoot).card = G.natDegree := by
    rw [Multiset.card_map]; exact hGsplit.natDegree_eq_card_roots.symm
  have hroots : H.roots = G.roots.map mobiusIntervalRoot :=
    (Multiset.eq_of_le_of_card_le hle
      ((card_roots' H).trans (hHdeg.trans_eq hcard.symm))).symm
  have hdeg : H.natDegree = G.natDegree := by
    have := card_roots' H
    rw [hroots, hcard] at this
    lia
  refine ⟨hdeg, splits_iff_card_roots.2 (by rw [hroots, hcard, hdeg]), hroots ▸ hnd, ?_⟩
  intro r hr
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (hroots ▸ hr)
  have := hGbounds x hx
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end

end RealRooted.IntervalDifferential
