module

public import RealRooted.BalancedArrays.Defs
public import RealRooted.BalancedArrays.CountInterl

/-!
# The induction statement for weighted balanced arrays

`Board.Good` collects the positivity and log-concavity hypotheses of the weighted theorem
of #2966, and `Board.Claims` the three conclusions proved together by induction on the number
of allowed cells: real-rootedness, the column shift comparison and the row-weight comparison.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.BalancedArrays

variable {ρ κ : Type*}

/-- The ratio `w / v` of two weight sequences is nondecreasing (likelihood-ratio order),
in multiplied-out form. -/
def RatioMono (v w : ℕ → ℝ) : Prop := ∀ i j, i ≤ j → w i * v j ≤ w j * v i

/-- A positive weight sequence. -/
def WeightPos (v : ℕ → ℝ) : Prop := ∀ s, 0 < v s

/-- A log-concave weight sequence, in the two-index form used by `Board.RowLogConcave`. -/
def WeightLogConcave (v : ℕ → ℝ) : Prop := ∀ i j, i ≤ j → v i * v (j + 1) ≤ v j * v (i + 1)

namespace Board

/-- The hypotheses of the weighted theorem: positive cell weights, positive and log-concave
row weights. -/
def Good (B : Board ρ κ) : Prop := B.CellPos ∧ B.RowPos ∧ B.RowLogConcave

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

/-- The conclusions of the weighted theorem for one board:
* every nonzero `F_a` is real-rooted;
* **column shift**: `F_a ⪯ F_{a + e_i}` whenever both are nonzero;
* **row weights**: replacing the weights `v` of one row by positive log-concave `w` with
  `w / v` nondecreasing gives `F_a[v] ⪯ F_a[w]` whenever `F_a` is nonzero (with positive weights
  this does not depend on the row weights). -/
structure Claims (B : Board ρ κ) : Prop where
  splits : ∀ a, B.poly a ≠ 0 → (B.poly a).Splits
  shift : ∀ a i, B.poly a ≠ 0 → B.poly (a + Pi.single i 1) ≠ 0 →
    StrictInterl (B.poly a) (B.poly (a + Pi.single i 1))
  row : ∀ a h (w : ℕ → ℝ), WeightPos w → WeightLogConcave w → RatioMono (B.rowWeight h) w →
    B.poly a ≠ 0 → StrictInterl (B.poly a) ((B.withRowWeight h w).poly a)

end Board

end RealRooted.BalancedArrays
