module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Balanced-array polynomials: definitions and identities

A *board* is a finite set of allowed cells `(row, column)` together with cell weights and row
weights indexed by the number of chosen cells in the row. For offsets `a : κ → ℕ`, a subset `A`
of the cells has level `k` when every column `i` satisfies `colSize A i + a i = k`. The
polynomial `F_a = B.poly a` has coefficient of `X ^ k` equal to the total weight of the subsets
of level `k`.

We prove the coefficient formula, nonnegativity, the support `[L, U]` for positive weights,
`F_{a + 1} = X F_a`, cell deletion, row deletion and the theta identity. These identities are
the combinatorial layer of RealRooted issue #2966.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.BalancedArrays

/-- A board: allowed cells (row, column), cell weights and row weights indexed by row size. -/
@[ext]
structure Board (ρ κ : Type*) where
  /-- The allowed cells. -/
  cells : Finset (ρ × κ)
  /-- The weight of a single chosen cell. -/
  cellWeight : ρ × κ → ℝ
  /-- `rowWeight h s` is the weight of row `h` when exactly `s` of its cells are chosen. -/
  rowWeight : ρ → ℕ → ℝ

variable {ρ κ : Type*}

namespace Board

/-- All cell weights of allowed cells are positive. -/
def CellPos (B : Board ρ κ) : Prop := ∀ e ∈ B.cells, 0 < B.cellWeight e

/-- All row weights are positive. -/
def RowPos (B : Board ρ κ) : Prop := ∀ h s, 0 < B.rowWeight h s

/-- Every row-weight sequence is log-concave in the two-index form. -/
def RowLogConcave (B : Board ρ κ) : Prop :=
  ∀ h i j, i ≤ j → B.rowWeight h i * B.rowWeight h (j + 1) ≤ B.rowWeight h j * B.rowWeight h (i + 1)

/-- Replace the weight sequence of row `h` by `v`. -/
def withRowWeight [DecidableEq ρ] (B : Board ρ κ) (h : ρ) (v : ℕ → ℝ) : Board ρ κ where
  cells := B.cells
  cellWeight := B.cellWeight
  rowWeight := Function.update B.rowWeight h v

/-- Shift the weight sequence of row `h`: `s ↦ rowWeight h (s + 1)`. -/
def shiftRow [DecidableEq ρ] (B : Board ρ κ) (h : ρ) : Board ρ κ :=
  B.withRowWeight h fun s => B.rowWeight h (s + 1)

/-- Remove the cell `e` from the board. -/
def eraseCell [DecidableEq ρ] [DecidableEq κ] (B : Board ρ κ) (e : ρ × κ) : Board ρ κ where
  cells := B.cells.erase e
  cellWeight := B.cellWeight
  rowWeight := B.rowWeight

/-- Remove all cells of row `h` and give row `h` the constant weight `1`. -/
def eraseRow [DecidableEq ρ] (B : Board ρ κ) (h : ρ) : Board ρ κ where
  cells := B.cells.filter (·.1 ≠ h)
  cellWeight := B.cellWeight
  rowWeight := Function.update B.rowWeight h fun _ => 1

/-- The allowed cells of row `h`. -/
def rowCells [DecidableEq ρ] (B : Board ρ κ) (h : ρ) : Finset (ρ × κ) := B.cells.filter (·.1 = h)

/-- The allowed cells of column `i`. -/
def colCells [DecidableEq κ] (B : Board ρ κ) (i : κ) : Finset (ρ × κ) := B.cells.filter (·.2 = i)

/-- The number of allowed cells of column `i`. -/
def colCount [DecidableEq κ] (B : Board ρ κ) (i : κ) : ℕ := #(B.colCells i)

end Board

/-- The number of cells of `A` in row `h`. -/
def rowSize [DecidableEq ρ] (A : Finset (ρ × κ)) (h : ρ) : ℕ := #(A.filter (·.1 = h))

/-- The number of cells of `A` in column `i`. -/
def colSize [DecidableEq κ] (A : Finset (ρ × κ)) (i : κ) : ℕ := #(A.filter (·.2 = i))

/-- `A` has level `k` for offsets `a`: every column satisfies `colSize A i + a i = k`. -/
def IsLevel [DecidableEq κ] (a : κ → ℕ) (k : ℕ) (A : Finset (ρ × κ)) : Prop :=
  ∀ i, colSize A i + a i = k

instance [DecidableEq κ] [Fintype κ] (a : κ → ℕ) (k : ℕ) :
    DecidablePred (IsLevel (ρ := ρ) a k) :=
  fun A => inferInstanceAs (Decidable (∀ i, colSize A i + a i = k))

/-- The lowest level `L a = max_i a i`. -/
def lowLevel [Fintype κ] (a : κ → ℕ) : ℕ := univ.sup a

namespace Board

/-- The weight of a subset `A` of cells: product of cell weights times row weights. -/
def weight [Fintype ρ] [DecidableEq ρ] (B : Board ρ κ) (A : Finset (ρ × κ)) : ℝ :=
  (∏ e ∈ A, B.cellWeight e) * ∏ h, B.rowWeight h (rowSize A h)

/-- Coefficient of `q ^ k`: total weight of the subsets of level `k`. -/
def coeffAt [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (B : Board ρ κ)
    (a : κ → ℕ) (k : ℕ) : ℝ :=
  ∑ A ∈ B.cells.powerset with IsLevel a k A, B.weight A

/-- An explicit upper bound for the levels (valid when `κ` is nonempty). -/
def levelBound [Fintype κ] (B : Board ρ κ) (a : κ → ℕ) : ℕ := #B.cells + ∑ i, a i

/-- The polynomial `F_a = ∑_k coeffAt a k * X ^ k`. -/
def poly [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (B : Board ρ κ)
    (a : κ → ℕ) : ℝ[X] :=
  ∑ k ∈ range (B.levelBound a + 1), C (B.coeffAt a k) * X ^ k

/-- The highest level `U = min_i (a i + colCount i)`. -/
def highLevel [Fintype κ] [Nonempty κ] [DecidableEq κ] (B : Board ρ κ) (a : κ → ℕ) : ℕ :=
  univ.inf' univ_nonempty fun i => a i + B.colCount i

/-- The part of the row-deletion expansion where exactly `j` cells of row `h` are chosen. -/
def rowPart [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (B : Board ρ κ) (h : ρ)
    (a : κ → ℕ) (j : ℕ) : ℝ[X] :=
  ∑ T ∈ (B.rowCells h).powerset with #T = j,
    C (∏ e ∈ T, B.cellWeight e) * (B.eraseRow h).poly (a + colSize T)

/-! ### Simple API for board operations -/

section API

variable [DecidableEq ρ] (B : Board ρ κ)

/-- Changing a row weight keeps the cells. -/
@[simp] lemma withRowWeight_cells (h : ρ) (v : ℕ → ℝ) : (B.withRowWeight h v).cells = B.cells :=
  rfl

/-- Changing a row weight keeps the cell weights. -/
@[simp] lemma withRowWeight_cellWeight (h : ρ) (v : ℕ → ℝ) :
    (B.withRowWeight h v).cellWeight = B.cellWeight :=
  rfl

/-- The new weight sequence of the changed row. -/
@[simp] lemma withRowWeight_rowWeight_self (h : ρ) (v : ℕ → ℝ) :
    (B.withRowWeight h v).rowWeight h = v := by
  simp [withRowWeight]

/-- The other rows keep their weight sequences. -/
@[simp] lemma withRowWeight_rowWeight_of_ne {g h : ρ} (hg : g ≠ h) (v : ℕ → ℝ) :
    (B.withRowWeight h v).rowWeight g = B.rowWeight g := by
  simp [withRowWeight, hg]

/-- Shifting a row keeps the cells. -/
@[simp] lemma shiftRow_cells (h : ρ) : (B.shiftRow h).cells = B.cells := rfl

/-- Shifting a row keeps the cell weights. -/
@[simp] lemma shiftRow_cellWeight (h : ρ) : (B.shiftRow h).cellWeight = B.cellWeight := rfl

/-- The shifted row has weights `s ↦ rowWeight h (s + 1)`. -/
@[simp] lemma shiftRow_rowWeight_self (h : ρ) (s : ℕ) :
    (B.shiftRow h).rowWeight h s = B.rowWeight h (s + 1) := by
  simp [shiftRow]

/-- Shifting row `h` keeps the weight sequences of the other rows. -/
@[simp] lemma shiftRow_rowWeight_of_ne {g h : ρ} (hg : g ≠ h) :
    (B.shiftRow h).rowWeight g = B.rowWeight g := by
  simp [shiftRow, hg]

/-- The cells after erasing row `h`. -/
@[simp] lemma eraseRow_cells (h : ρ) : (B.eraseRow h).cells = B.cells.filter (·.1 ≠ h) := rfl

/-- Erasing a row keeps the cell weights. -/
@[simp] lemma eraseRow_cellWeight (h : ρ) : (B.eraseRow h).cellWeight = B.cellWeight := rfl

/-- The erased row has constant weight `1`. -/
@[simp] lemma eraseRow_rowWeight_self (h : ρ) (s : ℕ) : (B.eraseRow h).rowWeight h s = 1 := by
  simp [eraseRow]

/-- Erasing row `h` keeps the weight sequences of the other rows. -/
@[simp] lemma eraseRow_rowWeight_of_ne {g h : ρ} (hg : g ≠ h) :
    (B.eraseRow h).rowWeight g = B.rowWeight g := by
  simp [eraseRow, hg]

/-- Erasing a row does not increase the number of cells. -/
lemma card_eraseRow_le (h : ρ) : #(B.eraseRow h).cells ≤ #B.cells := card_filter_le _ _

/-- Erasing a nonempty row strictly decreases the number of cells. -/
lemma card_eraseRow_lt {h : ρ} (hne : (B.rowCells h).Nonempty) :
    #(B.eraseRow h).cells < #B.cells := by
  obtain ⟨e, he⟩ := hne
  have he' := mem_filter.1 he
  exact card_lt_card (filter_ssubset.2 ⟨e, he'.1, not_not.2 he'.2⟩)

/-- Erasing row `h` forgets the weight sequence of row `h`. -/
@[simp] lemma eraseRow_withRowWeight (h : ρ) (v : ℕ → ℝ) :
    (B.withRowWeight h v).eraseRow h = B.eraseRow h := by
  ext <;> simp [eraseRow, withRowWeight]

/-- Changing the weight sequence of row `h` does not change the cells of row `h`. -/
@[simp] lemma rowCells_withRowWeight (g h : ρ) (v : ℕ → ℝ) :
    (B.withRowWeight h v).rowCells g = B.rowCells g :=
  rfl

variable [DecidableEq κ]

/-- The cells after erasing a cell. -/
@[simp] lemma eraseCell_cells (e : ρ × κ) : (B.eraseCell e).cells = B.cells.erase e := rfl

/-- Erasing a cell keeps the cell weights. -/
@[simp] lemma eraseCell_cellWeight (e : ρ × κ) : (B.eraseCell e).cellWeight = B.cellWeight := rfl

/-- Erasing a cell keeps the row weights. -/
@[simp] lemma eraseCell_rowWeight (e : ρ × κ) : (B.eraseCell e).rowWeight = B.rowWeight := rfl

/-- Erasing an allowed cell decreases the number of cells by one. -/
lemma card_eraseCell {e : ρ × κ} (he : e ∈ B.cells) : #(B.eraseCell e).cells + 1 = #B.cells :=
  card_erase_add_one he

/-- Erasing an allowed cell strictly decreases the number of cells. -/
lemma card_eraseCell_lt {e : ρ × κ} (he : e ∈ B.cells) : #(B.eraseCell e).cells < #B.cells := by
  have := B.card_eraseCell he
  lia

/-- Erasing an allowed cell decreases the count of its column by one. -/
lemma colCount_eraseCell_self {e : ρ × κ} (he : e ∈ B.cells) :
    (B.eraseCell e).colCount e.2 + 1 = B.colCount e.2 := by
  simp only [colCount, colCells, eraseCell_cells, filter_erase]
  exact card_erase_add_one (mem_filter.2 ⟨he, rfl⟩)

/-- Erasing a cell does not change the counts of the other columns. -/
lemma colCount_eraseCell_of_ne {e : ρ × κ} {i : κ} (hi : i ≠ e.2) :
    (B.eraseCell e).colCount i = B.colCount i := by
  simp only [colCount, colCells, eraseCell_cells, filter_erase]
  rw [erase_eq_of_notMem]
  simp [Ne.symm hi]

/-- Changing a row weight keeps the column counts. -/
@[simp] lemma colCount_withRowWeight (h : ρ) (v : ℕ → ℝ) (i : κ) :
    (B.withRowWeight h v).colCount i = B.colCount i :=
  rfl

/-- Shifting a row keeps the column counts. -/
@[simp] lemma colCount_shiftRow (h : ρ) (i : κ) : (B.shiftRow h).colCount i = B.colCount i := rfl

end API

/-! ### Positivity hypotheses under board operations -/

section Positivity

variable [DecidableEq ρ] {B : Board ρ κ}

/-- Changing a row weight preserves positive cell weights. -/
lemma CellPos.withRowWeight (hB : B.CellPos) (h : ρ) (v : ℕ → ℝ) :
    (B.withRowWeight h v).CellPos :=
  hB

/-- Shifting a row preserves positive cell weights. -/
lemma CellPos.shiftRow (hB : B.CellPos) (h : ρ) : (B.shiftRow h).CellPos := hB

/-- Erasing a row preserves positive cell weights. -/
lemma CellPos.eraseRow (hB : B.CellPos) (h : ρ) : (B.eraseRow h).CellPos :=
  fun e he => hB e (mem_filter.1 he).1

/-- Erasing a cell preserves positive cell weights. -/
lemma CellPos.eraseCell [DecidableEq κ] (hB : B.CellPos) (e : ρ × κ) : (B.eraseCell e).CellPos :=
  fun f hf => hB f (mem_of_mem_erase hf)

/-- A positive replacement sequence preserves positive row weights. -/
lemma RowPos.withRowWeight (hB : B.RowPos) (h : ρ) {v : ℕ → ℝ} (hv : ∀ s, 0 < v s) :
    (B.withRowWeight h v).RowPos := by
  intro g s
  by_cases hg : g = h
  · subst hg
    simp [hv]
  · simp [hg, hB g s]

/-- Shifting a row preserves positive row weights. -/
lemma RowPos.shiftRow (hB : B.RowPos) (h : ρ) : (B.shiftRow h).RowPos :=
  hB.withRowWeight h fun s => hB h (s + 1)

/-- Erasing a row preserves positive row weights. -/
lemma RowPos.eraseRow (hB : B.RowPos) (h : ρ) : (B.eraseRow h).RowPos := by
  intro g s
  by_cases hg : g = h
  · subst hg
    simp
  · simp [hg, hB g s]

/-- Erasing a cell preserves positive row weights. -/
lemma RowPos.eraseCell [DecidableEq κ] (hB : B.RowPos) (e : ρ × κ) : (B.eraseCell e).RowPos := hB

/-- A log-concave replacement sequence preserves log-concavity. -/
lemma RowLogConcave.withRowWeight (hB : B.RowLogConcave) (h : ρ) {v : ℕ → ℝ}
    (hv : ∀ i j, i ≤ j → v i * v (j + 1) ≤ v j * v (i + 1)) :
    (B.withRowWeight h v).RowLogConcave := by
  intro g i j hij
  by_cases hg : g = h
  · subst hg
    simpa using hv i j hij
  · simpa [hg] using hB g i j hij

/-- Shifting a row preserves log-concavity. -/
lemma RowLogConcave.shiftRow (hB : B.RowLogConcave) (h : ρ) : (B.shiftRow h).RowLogConcave :=
  hB.withRowWeight h fun i j hij => hB h (i + 1) (j + 1) (by lia)

/-- Erasing a row preserves log-concavity. -/
lemma RowLogConcave.eraseRow (hB : B.RowLogConcave) (h : ρ) : (B.eraseRow h).RowLogConcave := by
  intro g i j hij
  by_cases hg : g = h
  · subst hg
    simp
  · simpa [hg] using hB g i j hij

/-- Erasing a cell preserves log-concavity. -/
lemma RowLogConcave.eraseCell [DecidableEq κ] (hB : B.RowLogConcave) (e : ρ × κ) :
    (B.eraseCell e).RowLogConcave :=
  hB

end Positivity

end Board

/-! ### Row and column sizes -/

section Sizes

variable [DecidableEq ρ] [DecidableEq κ]

/-- Row sizes after inserting a new cell. -/
lemma rowSize_insert {e : ρ × κ} {T : Finset (ρ × κ)} (he : e ∉ T) (h : ρ) :
    rowSize (insert e T) h = rowSize T h + if h = e.1 then 1 else 0 := by
  unfold rowSize
  rw [filter_insert]
  split_ifs with h1 h2 h2
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.1 h').1)]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Column sizes after inserting a new cell. -/
lemma colSize_insert {e : ρ × κ} {T : Finset (ρ × κ)} (he : e ∉ T) (i : κ) :
    colSize (insert e T) i = colSize T i + if i = e.2 then 1 else 0 := by
  unfold colSize
  rw [filter_insert]
  split_ifs with h1 h2 h2
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.1 h').1)]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Row sizes are additive on disjoint unions. -/
lemma rowSize_union {T S : Finset (ρ × κ)} (hd : Disjoint T S) (h : ρ) :
    rowSize (T ∪ S) h = rowSize T h + rowSize S h := by
  unfold rowSize
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

/-- Column sizes are additive on disjoint unions. -/
lemma colSize_union {T S : Finset (ρ × κ)} (hd : Disjoint T S) (i : κ) :
    colSize (T ∪ S) i = colSize T i + colSize S i := by
  unfold colSize
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

omit [DecidableEq ρ] in
/-- A column size is at most the number of cells. -/
lemma colSize_le_card (A : Finset (ρ × κ)) (i : κ) : colSize A i ≤ #A := card_filter_le _ _

variable [Fintype κ]

omit [Fintype κ] in
/-- Inserting a new cell `e` shifts the offset of column `e.2` by one. -/
lemma isLevel_insert {a : κ → ℕ} {k : ℕ} {e : ρ × κ} {T : Finset (ρ × κ)} (he : e ∉ T) :
    IsLevel a k (insert e T) ↔ IsLevel (a + Pi.single e.2 1) k T := by
  simp only [IsLevel, colSize_insert he, Pi.add_apply, Pi.single_apply]
  refine forall_congr' fun i => ?_
  split_ifs <;> lia

omit [Fintype κ] in
/-- Adding a disjoint set `T` shifts the offsets by the column sizes of `T`. -/
lemma isLevel_union {a : κ → ℕ} {k : ℕ} {T S : Finset (ρ × κ)} (hd : Disjoint T S) :
    IsLevel a k (T ∪ S) ↔ IsLevel (a + colSize T) k S := by
  simp only [IsLevel, colSize_union hd, Pi.add_apply]
  exact forall_congr' fun i => by lia

end Sizes

/-- Split a sum over subsets of `s` along a predicate `p` on elements. -/
lemma sum_powerset_filter {α M : Type*} [DecidableEq α] [AddCommMonoid M] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (f : Finset α → M) :
    ∑ A ∈ s.powerset, f A =
      ∑ T ∈ (s.filter p).powerset, ∑ S ∈ (s.filter fun x => ¬ p x).powerset, f (T ∪ S) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun x => x.1 ∪ x.2) (fun A => (A.filter p, A.filter fun x => ¬ p x))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, S⟩ hx
    simp only [mem_product, mem_powerset] at hx ⊢
    exact union_subset (hx.1.trans (filter_subset _ _)) (hx.2.trans (filter_subset _ _))
  · intro A hA
    simp only [mem_powerset, mem_product] at hA ⊢
    exact ⟨filter_subset_filter _ hA, filter_subset_filter _ hA⟩
  · rintro ⟨T, S⟩ hx
    simp only [mem_product, mem_powerset, subset_iff, mem_filter] at hx
    refine Prod.ext ?_ ?_ <;> ext x <;> simp only [mem_filter, mem_union] <;> grind
  · intro A _
    exact filter_union_filter_not_eq _ _
  · intro _ _
    rfl

/-! ### Coefficients -/

namespace Board

section Weight

variable [Fintype ρ] [DecidableEq ρ] (B : Board ρ κ)

/-- Nonnegative weights give nonnegative subset weights. -/
lemma weight_nonneg {A : Finset (ρ × κ)} (hA : A ⊆ B.cells)
    (hc : ∀ e ∈ B.cells, 0 ≤ B.cellWeight e) (hr : ∀ h s, 0 ≤ B.rowWeight h s) :
    0 ≤ B.weight A :=
  mul_nonneg (prod_nonneg fun e he => hc e (hA he)) (prod_nonneg fun h _ => hr h _)

/-- Positive weights give positive weights of subsets of the cells. -/
lemma weight_pos {A : Finset (ρ × κ)} (hA : A ⊆ B.cells) (hc : B.CellPos) (hr : B.RowPos) :
    0 < B.weight A :=
  mul_pos (prod_pos fun e he => hc e (hA he)) (prod_pos fun h _ => hr h _)

variable [DecidableEq κ]

/-- Inserting a new cell `e` multiplies by its weight and shifts its row. -/
lemma weight_insert {e : ρ × κ} {T : Finset (ρ × κ)} (he : e ∉ T) :
    B.weight (insert e T) = B.cellWeight e * (B.shiftRow e.1).weight T := by
  simp only [weight, prod_insert he, shiftRow_cellWeight, mul_assoc]
  congr 2
  refine prod_congr rfl fun h _ => ?_
  rw [rowSize_insert he]
  by_cases hh : h = e.1
  · subst hh
    simp
  · simp [hh]

/-- Erasing a cell does not change subset weights. -/
@[simp] lemma weight_eraseCell (e : ρ × κ) : (B.eraseCell e).weight = B.weight := rfl

/-- Erasing a cell does not change subset weights of a shifted board. -/
@[simp] lemma weight_eraseCell_shiftRow (e : ρ × κ) (h : ρ) :
    ((B.eraseCell e).shiftRow h).weight = (B.shiftRow h).weight :=
  rfl

end Weight

/-- A subset of the cells of level `k` has `k ≤ levelBound`. -/
lemma le_levelBound_of_isLevel [Fintype κ] [DecidableEq κ] [Nonempty κ] (B : Board ρ κ)
    {a : κ → ℕ} {k : ℕ} {A : Finset (ρ × κ)} (hA : A ⊆ B.cells) (hl : IsLevel a k A) :
    k ≤ B.levelBound a := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have h1 := hl i
  have h2 : colSize A i ≤ #B.cells := (colSize_le_card A i).trans (card_le_card hA)
  have h3 : a i ≤ ∑ j, a j := single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
  unfold levelBound
  lia

section Coefficients

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (B : Board ρ κ)

/-- `coeffAt` as a sum over all subsets of the cells. -/
lemma coeffAt_eq_sum_ite (a : κ → ℕ) (k : ℕ) :
    B.coeffAt a k = ∑ A ∈ B.cells.powerset, if IsLevel a k A then B.weight A else 0 :=
  sum_filter _ _

/-- The coefficients vanish above `levelBound`. -/
lemma coeffAt_eq_zero_of_lt [Nonempty κ] {a : κ → ℕ} {k : ℕ} (hk : B.levelBound a < k) :
    B.coeffAt a k = 0 := by
  refine sum_eq_zero fun A hA => ?_
  simp only [mem_filter, mem_powerset] at hA
  exact absurd (B.le_levelBound_of_isLevel hA.1 hA.2) (by lia)

/-- The coefficient formula: the coefficient of `X ^ k` in `F_a` is `coeffAt a k`. -/
theorem coeff_poly [Nonempty κ] (a : κ → ℕ) (k : ℕ) : (B.poly a).coeff k = B.coeffAt a k := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · exact (B.coeffAt_eq_zero_of_lt (by lia)).symm

/-- Nonnegative weights give nonnegative coefficients. -/
lemma coeffAt_nonneg (hc : ∀ e ∈ B.cells, 0 ≤ B.cellWeight e)
    (hr : ∀ h s, 0 ≤ B.rowWeight h s) (a : κ → ℕ) (k : ℕ) : 0 ≤ B.coeffAt a k :=
  sum_nonneg fun _ hA => B.weight_nonneg (mem_powerset.1 (mem_filter.1 hA).1) hc hr

/-- Nonnegative weights give nonnegative coefficients. -/
theorem coeff_poly_nonneg [Nonempty κ] (hc : ∀ e ∈ B.cells, 0 ≤ B.cellWeight e)
    (hr : ∀ h s, 0 ≤ B.rowWeight h s) (a : κ → ℕ) (k : ℕ) : 0 ≤ (B.poly a).coeff k := by
  rw [coeff_poly]
  exact B.coeffAt_nonneg hc hr a k

/-! ### Shifting all offsets -/

/-- With all offsets positive there is no subset of level `0`. -/
lemma coeffAt_add_one_zero [Nonempty κ] (a : κ → ℕ) : B.coeffAt (a + 1) 0 = 0 := by
  refine sum_eq_zero fun A hA => ?_
  obtain ⟨i⟩ := ‹Nonempty κ›
  have := (mem_filter.1 hA).2 i
  simp only [Pi.add_apply, Pi.one_apply] at this
  lia

/-- Shifting all offsets by one shifts the levels by one. -/
lemma coeffAt_add_one_succ (a : κ → ℕ) (k : ℕ) : B.coeffAt (a + 1) (k + 1) = B.coeffAt a k := by
  refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
  simp only [IsLevel, Pi.add_apply, Pi.one_apply]
  exact forall_congr' fun i => by lia

/-- Shifting every column offset by one multiplies `F_a` by `X`. -/
theorem poly_add_one [Nonempty κ] (a : κ → ℕ) : B.poly (a + 1) = X * B.poly a := by
  ext k
  rw [coeff_poly]
  cases k with
  | zero => rw [coeff_X_mul_zero, coeffAt_add_one_zero]
  | succ k => rw [coeff_X_mul, coeff_poly, coeffAt_add_one_succ]

/-! ### Cell deletion -/

/-- The weighted coefficient of the board with `e` used, as a sum over subsets
of the other cells. -/
lemma cellWeight_mul_coeffAt (e : ρ × κ) (a : κ → ℕ) (k : ℕ) :
    B.cellWeight e * ((B.eraseCell e).shiftRow e.1).coeffAt (a + Pi.single e.2 1) k =
      ∑ T ∈ (B.cells.erase e).powerset,
        if IsLevel a k (insert e T) then B.weight (insert e T) else 0 := by
  rw [coeffAt_eq_sum_ite, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have heT : e ∉ T := fun h => notMem_erase e B.cells (mem_powerset.1 hT h)
  simp only [isLevel_insert heT, weight_insert _ heT, weight_eraseCell_shiftRow, mul_ite, mul_zero]

/-- The sum over the subsets containing a fixed allowed cell `e`. -/
lemma cellWeight_mul_coeffAt_eq_sum {e : ρ × κ} (he : e ∈ B.cells) (a : κ → ℕ) (k : ℕ) :
    B.cellWeight e * ((B.eraseCell e).shiftRow e.1).coeffAt (a + Pi.single e.2 1) k =
      ∑ A ∈ B.cells.powerset, if IsLevel a k A ∧ e ∈ A then B.weight A else 0 := by
  rw [B.cellWeight_mul_coeffAt e a k]
  conv_rhs => rw [← insert_erase he]
  rw [sum_powerset_insert (notMem_erase e B.cells)]
  have h0 : ∑ T ∈ (B.cells.erase e).powerset,
      (if IsLevel a k T ∧ e ∈ T then B.weight T else 0) = 0 :=
    sum_eq_zero fun T hT => by
      have heT : e ∉ T := fun h => notMem_erase e B.cells (mem_powerset.1 hT h)
      simp [heT]
  rw [h0, zero_add]
  exact sum_congr rfl fun T _ => by simp

/-- Cell deletion at the level of coefficients. -/
lemma coeffAt_cell_deletion {e : ρ × κ} (he : e ∈ B.cells) (a : κ → ℕ) (k : ℕ) :
    B.coeffAt a k = (B.eraseCell e).coeffAt a k +
      B.cellWeight e * ((B.eraseCell e).shiftRow e.1).coeffAt (a + Pi.single e.2 1) k := by
  rw [B.cellWeight_mul_coeffAt e a k, coeffAt_eq_sum_ite, coeffAt_eq_sum_ite, eraseCell_cells,
    weight_eraseCell]
  conv_lhs => rw [← insert_erase he]
  rw [sum_powerset_insert (notMem_erase e B.cells)]

/-- Cell deletion: either the cell `e` is unused, or it is used and its row is shifted. -/
theorem poly_cell_deletion [Nonempty κ] {e : ρ × κ} (he : e ∈ B.cells) (a : κ → ℕ) :
    B.poly a = (B.eraseCell e).poly a +
      C (B.cellWeight e) * ((B.eraseCell e).shiftRow e.1).poly (a + Pi.single e.2 1) := by
  ext k
  simp only [coeff_add, coeff_C_mul, coeff_poly]
  exact B.coeffAt_cell_deletion he a k

/-! ### Theta identity -/

/-- The coefficients of the Euler operator `X * derivative`. -/
private lemma coeff_X_mul_derivative (p : ℝ[X]) (k : ℕ) :
    (X * derivative p).coeff k = k * p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

omit [Fintype ρ] [Fintype κ] in
/-- Counting the cells of `A` in column `i`. -/
lemma sum_colCells_ite {A : Finset (ρ × κ)} (hA : A ⊆ B.cells) (i : κ) (w : ℝ) :
    ∑ e ∈ B.colCells i, (if e ∈ A then w else 0) = colSize A i * w := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  unfold colSize colCells
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩
    exact ⟨h', h⟩
  · rintro ⟨h', h⟩
    exact ⟨⟨hA h', h⟩, h'⟩

/-- The theta identity at column `i`: each array of level `k` uses exactly `k - a i` cells of
column `i`. -/
theorem theta_identity [Nonempty κ] (a : κ → ℕ) (i : κ) :
    X * derivative (B.poly a) - C (a i : ℝ) * B.poly a =
      ∑ e ∈ B.colCells i, C (B.cellWeight e) *
        ((B.eraseCell e).shiftRow e.1).poly (a + Pi.single e.2 1) := by
  ext k
  simp only [coeff_sub, coeff_X_mul_derivative, coeff_C_mul, finsetSum_coeff, coeff_poly]
  have hmem : ∀ e ∈ B.colCells i, e ∈ B.cells := fun e he => (mem_filter.1 he).1
  rw [sum_congr rfl fun e he => B.cellWeight_mul_coeffAt_eq_sum (hmem e he) a k,
    sum_comm, ← sub_mul, coeffAt_eq_sum_ite, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  have hA' := mem_powerset.1 hA
  by_cases hl : IsLevel a k A
  · have hc : (colSize A i : ℝ) + a i = k := by exact_mod_cast hl i
    simp only [hl, true_and, ite_true]
    rw [B.sum_colCells_ite hA' i]
    congr 1
    linarith
  · simp [hl]

end Coefficients

/-! ### Support for positive weights -/

section Support

variable [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Level-`k` subsets exist exactly for `L a ≤ k ≤ U`: the columns are independent. -/
lemma exists_isLevel_iff (B : Board ρ κ) (a : κ → ℕ) (k : ℕ) :
    (∃ A ⊆ B.cells, IsLevel a k A) ↔ lowLevel a ≤ k ∧ k ≤ B.highLevel a := by
  simp only [lowLevel, highLevel, Finset.sup_le_iff, le_inf'_iff, mem_univ, forall_const]
  constructor
  · rintro ⟨A, hA, hl⟩
    refine ⟨fun i => by have := hl i; lia, fun i => ?_⟩
    have h1 := hl i
    have h2 : colSize A i ≤ B.colCount i := card_le_card (filter_subset_filter _ hA)
    lia
  · rintro ⟨h1, h2⟩
    classical
    have hex : ∀ i, ∃ t ⊆ B.colCells i, #t = k - a i := fun i =>
      exists_subset_card_eq (by have := h1 i; have := h2 i; unfold colCount at this; lia)
    choose t ht hcard using hex
    refine ⟨univ.biUnion t, biUnion_subset.2 fun i _ => (ht i).trans (filter_subset _ _),
      fun i => ?_⟩
    have hfil : (univ.biUnion t).filter (·.2 = i) = t i := by
      ext e
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩, he2⟩
        have hj2 : e.2 = j := (mem_filter.1 (ht j hj)).2
        rw [← he2, hj2]
        exact hj
      · intro he
        exact ⟨⟨i, he⟩, (mem_filter.1 (ht i he)).2⟩
    rw [colSize, hfil, hcard]
    have := h1 i
    lia

variable [Fintype ρ] [DecidableEq ρ] {B : Board ρ κ}

/-- With positive weights, the coefficient at `k` is positive exactly on `[L a, U]`. -/
theorem coeffAt_pos_iff (hc : B.CellPos) (hr : B.RowPos) (a : κ → ℕ) (k : ℕ) :
    0 < B.coeffAt a k ↔ lowLevel a ≤ k ∧ k ≤ B.highLevel a := by
  rw [← exists_isLevel_iff]
  constructor
  · intro hpos
    obtain ⟨A, hA⟩ := nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_powerset] at hA
    exact ⟨A, hA.1, hA.2⟩
  · rintro ⟨A, hA, hl⟩
    exact sum_pos (fun A' hA' => B.weight_pos (mem_powerset.1 (mem_filter.1 hA').1) hc hr)
      ⟨A, mem_filter.2 ⟨mem_powerset.2 hA, hl⟩⟩

/-- With positive weights, the coefficient of `X ^ k` in `F_a` is positive exactly on
`[L a, U]`. -/
theorem coeff_poly_pos_iff (hc : B.CellPos) (hr : B.RowPos) (a : κ → ℕ) (k : ℕ) :
    0 < (B.poly a).coeff k ↔ lowLevel a ≤ k ∧ k ≤ B.highLevel a := by
  rw [coeff_poly]
  exact coeffAt_pos_iff hc hr a k

/-- With positive weights, the coefficient of `X ^ k` in `F_a` vanishes exactly off
`[L a, U]`. -/
theorem coeff_poly_eq_zero_iff (hc : B.CellPos) (hr : B.RowPos) (a : κ → ℕ) (k : ℕ) :
    (B.poly a).coeff k = 0 ↔ ¬ (lowLevel a ≤ k ∧ k ≤ B.highLevel a) := by
  rw [← coeff_poly_pos_iff hc hr, not_lt]
  refine ⟨fun h => h.le, fun h => le_antisymm h ?_⟩
  exact B.coeff_poly_nonneg (fun e he => (hc e he).le) (fun h s => (hr h s).le) a k

/-- With positive weights, `F_a ≠ 0` iff `L a ≤ U`. -/
theorem poly_ne_zero_iff (hc : B.CellPos) (hr : B.RowPos) (a : κ → ℕ) :
    B.poly a ≠ 0 ↔ lowLevel a ≤ B.highLevel a := by
  constructor
  · intro hp
    by_contra hLU
    apply hp
    ext k
    rw [coeff_zero, coeff_poly_eq_zero_iff hc hr]
    lia
  · intro hLU hp
    have := (coeff_poly_pos_iff hc hr a (lowLevel a)).2 ⟨le_rfl, hLU⟩
    rw [hp, coeff_zero] at this
    exact lt_irrefl _ this

/-- With positive weights and `L a ≤ U`, the degree of `F_a` is `U`. -/
theorem natDegree_poly (hc : B.CellPos) (hr : B.RowPos) {a : κ → ℕ}
    (hLU : lowLevel a ≤ B.highLevel a) : (B.poly a).natDegree = B.highLevel a := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ((coeff_poly_pos_iff hc hr a _).2 ⟨hLU, le_rfl⟩).ne'
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_poly_eq_zero_iff hc hr]
  lia

/-- With positive weights and `L a ≤ U`, the lowest nonzero coefficient of `F_a` is at `L a`. -/
theorem natTrailingDegree_poly (hc : B.CellPos) (hr : B.RowPos) {a : κ → ℕ}
    (hLU : lowLevel a ≤ B.highLevel a) : (B.poly a).natTrailingDegree = lowLevel a := by
  refine le_antisymm (natTrailingDegree_le_of_ne_zero
    ((coeff_poly_pos_iff hc hr a _).2 ⟨le_rfl, hLU⟩).ne')
    (le_natTrailingDegree ((poly_ne_zero_iff hc hr a).2 hLU) fun m hm => ?_)
  rw [coeff_poly_eq_zero_iff hc hr]
  lia

end Support

/-! ### Row deletion -/

section RowDeletion

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (B : Board ρ κ)

omit [Fintype κ] in
/-- The weight of `T ∪ S` with `T` inside row `h` and `S` off row `h`. -/
lemma weight_union_row {h : ρ} {T S : Finset (ρ × κ)} (hT : T ⊆ B.rowCells h)
    (hS : S ⊆ (B.eraseRow h).cells) :
    B.weight (T ∪ S) =
      B.rowWeight h #T * ((∏ e ∈ T, B.cellWeight e) * (B.eraseRow h).weight S) := by
  have hTh : ∀ e ∈ T, e.1 = h := fun e he => (mem_filter.1 (hT he)).2
  have hSh : ∀ e ∈ S, e.1 ≠ h := fun e he => (mem_filter.1 (hS he)).2
  have hd : Disjoint T S := disjoint_left.2 fun e he he' => hSh e he' (hTh e he)
  have hrow_self : rowSize (T ∪ S) h = #T := by
    rw [rowSize_union hd]
    unfold rowSize
    rw [filter_true_of_mem hTh, filter_false_of_mem hSh, card_empty, add_zero]
  have hrow_ne : ∀ g, g ≠ h → rowSize (T ∪ S) g = rowSize S g := by
    intro g hg
    rw [rowSize_union hd]
    unfold rowSize
    rw [filter_false_of_mem fun e he => (hTh e he).trans_ne (Ne.symm hg), card_empty, zero_add]
  simp only [weight, prod_union hd, eraseRow_cellWeight]
  rw [Fintype.prod_eq_mul_prod_compl h,
    Fintype.prod_eq_mul_prod_compl h fun g => (B.eraseRow h).rowWeight g (rowSize S g),
    hrow_self, eraseRow_rowWeight_self, one_mul]
  have hrest : ∏ g ∈ {h}ᶜ, B.rowWeight g (rowSize (T ∪ S) g) =
      ∏ g ∈ {h}ᶜ, (B.eraseRow h).rowWeight g (rowSize S g) := by
    refine prod_congr rfl fun g hg => ?_
    have hgh : g ≠ h := by simpa using hg
    rw [hrow_ne g hgh, eraseRow_rowWeight_of_ne _ hgh]
  rw [hrest]
  ring

/-- Row deletion at the level of coefficients. -/
lemma coeffAt_row_deletion (h : ρ) (a : κ → ℕ) (k : ℕ) :
    B.coeffAt a k = ∑ j ∈ range (#(B.rowCells h) + 1), B.rowWeight h j *
      ∑ T ∈ (B.rowCells h).powerset with #T = j,
        (∏ e ∈ T, B.cellWeight e) * (B.eraseRow h).coeffAt (a + colSize T) k := by
  have hstep : ∀ T ∈ (B.rowCells h).powerset,
      ∑ S ∈ (B.eraseRow h).cells.powerset,
          (if IsLevel a k (T ∪ S) then B.weight (T ∪ S) else 0) =
        B.rowWeight h #T * ((∏ e ∈ T, B.cellWeight e) *
          (B.eraseRow h).coeffAt (a + colSize T) k) := by
    intro T hT
    rw [coeffAt_eq_sum_ite, mul_sum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hT' := mem_powerset.1 hT
    have hS' := mem_powerset.1 hS
    have hd : Disjoint T S := disjoint_left.2 fun e he he' =>
      (mem_filter.1 (hS' he')).2 (mem_filter.1 (hT' he)).2
    rw [B.weight_union_row hT' hS']
    simp only [isLevel_union hd, mul_ite, mul_zero]
  rw [coeffAt_eq_sum_ite, sum_powerset_filter B.cells (·.1 = h)]
  have hrows : B.cells.filter (·.1 = h) = B.rowCells h := rfl
  have hcells : B.cells.filter (fun x => ¬ x.1 = h) = (B.eraseRow h).cells := rfl
  rw [hrows, hcells, sum_congr rfl hstep]
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (#(B.rowCells h) + 1))
    fun T hT => mem_range.2 (Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hT)))]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [(mem_filter.1 hT).2]

/-- Row deletion: expand `F_a` by the set `T` of chosen cells in row `h`, grouped by `#T`. -/
theorem poly_row_deletion [Nonempty κ] (h : ρ) (a : κ → ℕ) :
    B.poly a = ∑ j ∈ range (#(B.rowCells h) + 1), C (B.rowWeight h j) * B.rowPart h a j := by
  ext k
  simp only [finsetSum_coeff, coeff_C_mul, rowPart, coeff_poly]
  exact B.coeffAt_row_deletion h a k

/-- `rowPart` does not depend on the weight sequence of the deleted row. -/
@[simp] lemma rowPart_withRowWeight (h : ρ) (v : ℕ → ℝ) (a : κ → ℕ) (j : ℕ) :
    (B.withRowWeight h v).rowPart h a j = B.rowPart h a j := by
  simp only [rowPart, eraseRow_withRowWeight, rowCells_withRowWeight, withRowWeight_cellWeight]

/-- `rowPart` does not see a shift of the deleted row. -/
@[simp] lemma rowPart_shiftRow (h : ρ) (a : κ → ℕ) (j : ℕ) :
    (B.shiftRow h).rowPart h a j = B.rowPart h a j :=
  B.rowPart_withRowWeight h _ a j

omit [Fintype ρ] [Fintype κ] [DecidableEq κ] in
/-- Erasing row `h` forgets a shift of row `h`. -/
@[simp] lemma eraseRow_shiftRow (h : ρ) : (B.shiftRow h).eraseRow h = B.eraseRow h :=
  B.eraseRow_withRowWeight h _

/-- The polynomial of `B.eraseRow h` does not depend on the weight sequence of row `h`. -/
lemma poly_eraseRow_withRowWeight (h : ρ) (v : ℕ → ℝ) (a : κ → ℕ) :
    ((B.withRowWeight h v).eraseRow h).poly a = (B.eraseRow h).poly a := by
  rw [eraseRow_withRowWeight]

end RowDeletion

end Board

end RealRooted.BalancedArrays
