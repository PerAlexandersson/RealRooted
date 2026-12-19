module

public import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.EffectiveBKW.ZeroCount
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Unique roots in decreasing alternating gaps

The existing increasing-grid theorem supplies the root enumeration and exhausts
the degree. Reversing the grid gives a convenient unique-root interface for the
Chebyshev measure criterion and its fractional transports.
-/

public section

open Set

namespace Polynomial

/-- A decreasing alternating grid exhausts a degree bound, with exactly one
simple root in every open gap. -/
theorem splits_nodup_unique_roots_of_strictAnti_alternating {p : ℝ[X]} {n : ℕ}
    (hdegree : p.natDegree ≤ n) (s : Fin (n + 1) → ℝ) (hs : StrictAnti s)
    (hsign : ∀ i, 0 < (-1 : ℝ) ^ i.val * p.eval (s i)) :
    p.natDegree = n ∧ p.Splits ∧ p.roots.Nodup ∧
      (∀ z ∈ p.roots, z ∈ Ioo (s (Fin.last n)) (s 0)) ∧
      ∀ j : Fin n, ∃! z, z ∈ Ioo (s j.succ) (s j.castSucc) ∧ p.IsRoot z := by
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using hsign 0
  have hsign' (i : Fin (n + 1)) : 0 < (-1 : ℝ) ^ (0 + (i.val : ℤ)) * p.eval (s i) := by
    simpa only [zero_add, zpow_natCast] using hsign i
  let x : Fin (n + 1) → ℝ := fun i => s i.rev
  have hx : StrictMono x := fun _ _ hij => hs (Fin.rev_strictAnti hij)
  obtain ⟨hresult, r, _, hr, hcover⟩ :=
    splits_nodup_ordered_roots_of_strict_sign_changes hp hdegree x hx
      (RealRooted.EffectiveBKW.eval_mul_eval_rev_neg s hsign')
  refine ⟨hresult.1, hresult.2.1, hresult.2.2.1, fun z hz => ?_, fun j => ?_⟩
  · simpa [x] using hresult.2.2.2 z hz
  · have hleft : x j.rev.castSucc = s j.succ := by simp [x, Fin.rev_castSucc]
    have hright : x j.rev.succ = s j.castSucc := by simp [x, Fin.rev_succ]
    refine ⟨r j.rev, ⟨?_, (hr j.rev).2.2⟩, ?_⟩
    · rw [← hleft, ← hright]
      exact ⟨(hr j.rev).1, (hr j.rev).2.1⟩
    · rintro z ⟨hz, hzroot⟩
      obtain ⟨i, rfl⟩ := hcover z ((mem_roots hp).mpr hzroot)
      rcases lt_trichotomy i j.rev with hi | hi | hi
      · have hbnd := (hr i).2.1.trans_le (hx.monotone (Fin.succ_le_castSucc_iff.2 hi))
        rw [hleft] at hbnd
        linarith [hz.1]
      · rw [hi]
      · have hbnd := (hx.monotone (Fin.succ_le_castSucc_iff.2 hi)).trans_lt (hr i).1
        rw [hright] at hbnd
        linarith [hz.2]

end Polynomial
