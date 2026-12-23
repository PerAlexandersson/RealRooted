module

public import RealRooted.BalancedArrays.Claims
import RealRooted.BalancedArrays.RowStep
import RealRooted.BalancedArrays.ShiftStep

/-!
# Weighted balanced arrays: the main theorem

For a board `B` with positive cell weights and positive log-concave row weights, and offsets
`a`, the balanced-array polynomial `F_a = B.poly a` is real-rooted whenever it is nonzero, it is
interlaced by every nonzero column shift `F_{a + e_i}`, and it is interlaced by the polynomial
obtained by replacing the weights of one row by positive log-concave weights with nondecreasing
ratio (#2966). The three claims are proved together by induction on the number of allowed
cells: deleting a row gives real-rootedness and the row-weight comparison
(`Board.splits_and_row_of_smaller`), and deleting a cell of the shifted column gives the column
shift (`Board.shift_of_smaller`).
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted.BalancedArrays

namespace Board

variable {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

/-- **Weighted balanced arrays (#2966).** For positive cell weights and positive log-concave row
weights, every nonzero `F_a` is real-rooted, `F_a ⪯ F_{a + e_i}` whenever both are nonzero, and
`F_a[v] ⪯ F_a[w]` when the weights of one row change from `v` to a positive log-concave `w` with
`w / v` nondecreasing. -/
theorem claims [Nonempty κ] (B : Board ρ κ) (hB : B.Good) : B.Claims := by
  induction hn : #B.cells using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    have ih' : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims :=
      fun B' hB' hlt => ih _ (hn ▸ hlt) B' hB' rfl
    obtain ⟨hs, hr⟩ := B.splits_and_row_of_smaller hB ih'
    exact ⟨hs, B.shift_of_smaller hB ih' hs, hr⟩

end Board

end RealRooted.BalancedArrays
