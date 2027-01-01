module

public import RealRooted.EffectiveBKW.Tiling4.Basic
public import RealRooted.EffectiveBKW.Tiling4.Endpoint
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.EffectiveBKW.ZeroCount
import RealRooted.RootCounting.SignChanges
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!+# Closing the tiling root count

The odd rows are closed by the interior alternating samples. The even rows
use one additional sign at the unbounded left end. The phase construction is
kept separate in `EdgePhase`; `Theorem` applies these implications to its samples.
-/

public section

open Polynomial Set

namespace RealRooted.EffectiveBKW.Tiling4

/-- The odd row has exactly the number of roots furnished by its interior sample gaps. -/
theorem splits_nodup_odd_of_alternating (k : ℕ)
    (s : Fin (2 * k + 1) → ℝ) (hs : StrictAnti s) (hmem : ∀ j, s j < rightEdge)
    (hsign : ∀ j, 0 < (-1 : ℝ) ^ j.val * (polynomial (2 * k + 1)).eval (s j)) :
    (polynomial (2 * k + 1)).Splits ∧ (polynomial (2 * k + 1)).roots.Nodup ∧
      ∀ z ∈ (polynomial (2 * k + 1)).roots, z < rightEdge := by
  have hsign' : ∀ j, 0 < (-1 : ℝ) ^ ((0 : ℤ) + (j.val : ℤ)) *
      (polynomial (2 * k + 1)).eval (s j) := by
    simpa using hsign
  exact (splits_nodup_of_strictAnti_alternating (J := Iio rightEdge) inferInstance
    (natDegree_polynomial_odd k).le s hs hmem hsign').2

/-- For the even row, its monic degree supplies the one missing root at the left end. -/
theorem splits_nodup_even_of_alternating (k : ℕ)
    (s : Fin (2 * k + 2) → ℝ) (hs : StrictAnti s) (hmem : ∀ j, s j < rightEdge)
    (hsign : ∀ j, 0 < (-1 : ℝ) ^ j.val * (polynomial (2 * (k + 1))).eval (s j)) :
    (polynomial (2 * (k + 1))).Splits ∧ (polynomial (2 * (k + 1))).roots.Nodup ∧
      ∀ z ∈ (polynomial (2 * (k + 1))).roots, z < rightEdge := by
  let p := polynomial (2 * (k + 1))
  let x : Fin (2 * k + 1 + 1) → ℝ := fun j ↦ s j.rev
  have hd : p.natDegree = 2 * k + 1 + 1 := (natDegree_polynomial_even _).trans (by lia)
  have hl : 0 < p.leadingCoeff := (monic_polynomial_even (k + 1)).leadingCoeff ▸ one_pos
  have hn : p.eval (x 0) < 0 := by
    simpa [x, p, pow_succ, pow_mul] using hsign (Fin.last (2 * k + 1))
  have he : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
  obtain ⟨h1, h2, h3⟩ := RealRooted.splits_nodup_roots_of_sign_changes_of_left_escape hd hl x
    (fun _ _ hij ↦ hs (Fin.rev_strictAnti hij)) (by rwa [he, one_mul])
    (eval_mul_eval_rev_neg (L := 0) s (by simpa [p] using hsign))
  exact ⟨h1, h2, fun z hz ↦ (h3 z hz).trans (hmem _)⟩

end RealRooted.EffectiveBKW.Tiling4
