/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.BalancedArrays.Claims
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Powerset
import RealRooted.BalancedArrays.Closure
import RealRooted.BalancedArrays.Main

/-!
# Balanced arrays with uniform row caps

For `d ≥ 1` let `a_{n,k}^{(r,d)}` (`balancedArrayCount n d r k`) count the zero-one arrays with
`n` rows and `d` columns whose column sums are all `k` and whose row sums are at most `r`, and
let `P_n^{(r,d)} = ∑_k a_{n,k} q ^ k` (`balancedArrayPoly n d r`). This is RealRooted
issue #2005.

* `coeff_zero_balancedArrayPoly`, `hasNonnegCoeffs_balancedArrayPoly`,
  `balancedArrayPoly_ne_zero`: constant term `1`, nonnegative coefficients.
* `natDegree_balancedArrayPoly_le_succ`, `natDegree_balancedArrayPoly_succ_le`: the degree grows
  by `0` or `1` with each new row.
* `natDegree_balancedArrayPoly`: for `r ≤ d` the degree is `⌊n r / d⌋` (fill the labels
  `t < n r` into row `t / r` and column `t % d`, then delete surplus cells).
* `balancedArrayPoly_splits_and_roots_neg`: `P_n` is real-rooted with negative roots.
* `strictInterl_balancedArrayPoly_succ`: `P_n ≪ P_{n+1}`.

The last two follow from the weighted theorem of #2966, `Board.claims`. On the full board
with rows `Fin (n + 1)` and unit cell weights, give the row weights `ε ^ (s - r)` (truncated
subtraction) and, in the last row, `ε ^ (s + (s - r))`. These are positive and log-concave
with nondecreasing ratio, so the `row` claim interlaces the two polynomials. Every coefficient
is a polynomial in `ε`; at `ε = 0` only the capped arrays (with empty last row, resp.) keep
weight `1`. The closure lemmas of `RealRooted.BalancedArrays.Closure` pass real-rootedness and
interlacing to the limit `ε → 0⁺`.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.BalancedArrays

/-! ### Definitions -/

/-- `a_{n,k}^{(r,d)}`: the number of `n × d` zero-one arrays (sets of cells) with all column sums
equal to `k` and all row sums at most `r`. -/
def balancedArrayCount (n d r k : ℕ) : ℕ :=
  #{A : Finset (Fin n × Fin d) | (∀ i, colSize A i = k) ∧ ∀ h, rowSize A h ≤ r}

/-- `P_n^{(r,d)}(q) = ∑_k a_{n,k}^{(r,d)} q ^ k`. -/
def balancedArrayPoly (n d r : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (balancedArrayCount n d r k : ℝ) * X ^ k

/-! ### Coefficients -/

section Coefficients

variable {n d r : ℕ}

/-- A column of an array with `n` rows has at most `n` cells. -/
theorem colSize_le_rows (A : Finset (Fin n × Fin d)) (i : Fin d) : colSize A i ≤ n := by
  unfold colSize
  calc #(A.filter (·.2 = i)) ≤ #(univ : Finset (Fin n)) :=
        card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx y hy hxy =>
          Prod.ext hxy (((mem_filter.1 hx).2).trans ((mem_filter.1 hy).2).symm)
    _ = n := by simp

/-- No column sum exceeds the number of rows. -/
theorem balancedArrayCount_eq_zero_of_lt (hd : 0 < d) {k : ℕ} (hk : n < k) :
    balancedArrayCount n d r k = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun A _ hA => ?_)
  have := colSize_le_rows A ⟨0, hd⟩
  rw [hA.1] at this
  lia

/-- The coefficient formula `[q ^ k] P_n = a_{n,k}`. -/
theorem coeff_balancedArrayPoly (hd : 0 < d) (k : ℕ) :
    (balancedArrayPoly n d r).coeff k = balancedArrayCount n d r k := by
  simp only [balancedArrayPoly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · rw [balancedArrayCount_eq_zero_of_lt hd (by lia), Nat.cast_zero]

/-- The empty array is the only array with column sums `0`. -/
theorem balancedArrayCount_zero : balancedArrayCount n d r 0 = 1 := by
  refine card_eq_one.2 ⟨∅, ?_⟩
  ext A
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hc, -⟩
    refine eq_empty_of_forall_notMem fun e he => ?_
    exact filter_eq_empty_iff.1 (card_eq_zero.1 (hc e.2)) he rfl
  · rintro rfl
    simp [colSize, rowSize]

/-- The constant coefficient of `P_n` is `1`. -/
theorem coeff_zero_balancedArrayPoly : (balancedArrayPoly n d r).coeff 0 = 1 := by
  simp [balancedArrayPoly, balancedArrayCount_zero]

/-- `P_n` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_balancedArrayPoly : HasNonnegCoeffs (balancedArrayPoly n d r) := by
  intro k
  simp only [balancedArrayPoly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs <;> positivity

/-- `P_n` is nonzero. -/
theorem balancedArrayPoly_ne_zero : balancedArrayPoly n d r ≠ 0 := fun h => by
  simpa [h] using (coeff_zero_balancedArrayPoly (n := n) (d := d) (r := r))

/-- All roots of `P_n` are negative: nonnegative coefficients and constant term `1`. -/
theorem roots_balancedArrayPoly_neg : ∀ x ∈ (balancedArrayPoly n d r).roots, x < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hasNonnegCoeffs_balancedArrayPoly
    (by rw [coeff_zero_balancedArrayPoly]; exact one_ne_zero)

end Coefficients

/-! ### Adding an empty row -/

section EmptyRow

variable {n d r : ℕ}

/-- The first `n` rows of `Fin (n + 1)`. -/
def rowEmb (n d : ℕ) : Fin n × Fin d ↪ Fin (n + 1) × Fin d :=
  ⟨fun p => (p.1.castSucc, p.2), fun p q h => by simpa [Prod.ext_iff] using h⟩

/-- `rowEmb` keeps the column and embeds the row. -/
@[simp] theorem rowEmb_apply (p : Fin n × Fin d) : rowEmb n d p = (p.1.castSucc, p.2) := rfl

/-- Embedding the rows keeps the column sizes. -/
theorem colSize_map_rowEmb (A : Finset (Fin n × Fin d)) (i : Fin d) :
    colSize (A.map (rowEmb n d)) i = colSize A i := by
  unfold colSize
  rw [filter_map, card_map]
  rfl

/-- Embedding the rows keeps the row sizes of the first `n` rows. -/
theorem rowSize_map_rowEmb_castSucc (A : Finset (Fin n × Fin d)) (h : Fin n) :
    rowSize (A.map (rowEmb n d)) h.castSucc = rowSize A h := by
  unfold rowSize
  rw [filter_map, card_map]
  congr 1

/-- After embedding the rows, the last row is empty. -/
theorem rowSize_map_rowEmb_last (A : Finset (Fin n × Fin d)) :
    rowSize (A.map (rowEmb n d)) (Fin.last n) = 0 := by
  unfold rowSize
  rw [filter_map, card_map, card_eq_zero, filter_eq_empty_iff]
  intro p _
  simp [Fin.castSucc_ne_last]

/-- The last row of `A` is empty iff no cell of `A` lies in it. -/
theorem rowSize_last_eq_zero_iff (A : Finset (Fin (n + 1) × Fin d)) :
    rowSize A (Fin.last n) = 0 ↔ ∀ p ∈ A, p.1 ≠ Fin.last n := by
  rw [rowSize, card_eq_zero, filter_eq_empty_iff]

/-- An array with empty last row is the image of its restriction to the first `n` rows. -/
theorem map_rowEmb_restrict {A : Finset (Fin (n + 1) × Fin d)}
    (hA : rowSize A (Fin.last n) = 0) :
    (univ.filter fun p => rowEmb n d p ∈ A).map (rowEmb n d) = A := by
  rw [rowSize_last_eq_zero_iff] at hA
  ext ⟨h, i⟩
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hpe⟩
    rwa [← hpe]
  · intro hhi
    obtain ⟨h', rfl⟩ := Fin.exists_castSucc_eq.2 (hA _ hhi)
    exact ⟨(h', i), hhi, rfl⟩

/-- `a_{n,k}` counts the arrays on `n + 1` rows with empty last row. -/
theorem balancedArrayCount_eq_card_lastEmpty (k : ℕ) :
    balancedArrayCount n d r k =
      #{A : Finset (Fin (n + 1) × Fin d) |
        ((∀ i, colSize A i = k) ∧ ∀ h, rowSize A h ≤ r) ∧ rowSize A (Fin.last n) = 0} := by
  refine card_nbij' (fun A => A.map (rowEmb n d)) (fun A => univ.filter fun p => rowEmb n d p ∈ A)
    ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hA ⊢
    refine ⟨⟨fun i => by rw [colSize_map_rowEmb, hA.1 i], fun h => ?_⟩,
      rowSize_map_rowEmb_last A⟩
    rcases Fin.eq_castSucc_or_eq_last h with ⟨h', rfl⟩ | rfl
    · rw [rowSize_map_rowEmb_castSucc]
      exact hA.2 h'
    · rw [rowSize_map_rowEmb_last]
      exact Nat.zero_le r
  · intro A hA
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hA ⊢
    have hmap := map_rowEmb_restrict hA.2
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rw [← colSize_map_rowEmb, hmap, hA.1.1 i]
    · rw [← rowSize_map_rowEmb_castSucc, hmap]
      exact hA.1.2 _
  · intro A _
    ext p
    simp
  · intro A hA
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hA
    exact map_rowEmb_restrict hA.2

/-- Adding a row cannot decrease the count: add an empty row. -/
theorem balancedArrayCount_le_succ (k : ℕ) :
    balancedArrayCount n d r k ≤ balancedArrayCount (n + 1) d r k := by
  rw [balancedArrayCount_eq_card_lastEmpty]
  exact card_le_card fun A hA => by
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact hA.1

/-- Deleting the last row lowers each column sum by at most one. -/
theorem colSize_filter_ne_last (A : Finset (Fin (n + 1) × Fin d)) (i : Fin d) :
    colSize A i ≤ colSize (A.filter (·.1 ≠ Fin.last n)) i + 1 := by
  have hsplit := colSize_union (disjoint_filter_filter_not A A (·.1 = Fin.last n)) i
  rw [filter_union_filter_not_eq] at hsplit
  have hle : colSize (A.filter (·.1 = Fin.last n)) i ≤ 1 := by
    refine card_le_one.2 fun p hp q hq => ?_
    simp only [mem_filter] at hp hq
    exact Prod.ext (hp.1.2.trans hq.1.2.symm) (hp.2.trans hq.2.symm)
  rw [hsplit]
  lia

/-- An array whose column sums are all at least `k` contains an array whose column sums are
all `k`. -/
theorem exists_subset_colSize_eq {m : ℕ} (hd : 0 < d) {A : Finset (Fin m × Fin d)} {k : ℕ}
    (hk : ∀ i, k ≤ colSize A i) : ∃ A' ⊆ A, ∀ i, colSize A' i = k := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B₀ : Board (Fin m) (Fin d) := ⟨A, fun _ => 1, fun _ _ => 1⟩
  obtain ⟨A', hsub, hlev⟩ := (Board.exists_isLevel_iff B₀ 0 k).2 ⟨by simp [lowLevel],
    (le_inf'_iff _ _).2 fun i _ => by
      change k ≤ 0 + colSize A i
      have := hk i
      lia⟩
  exact ⟨A', hsub, fun i => by simpa using hlev i⟩

/-- Row sizes are monotone in the array. -/
theorem rowSize_le_of_subset {m : ℕ} {A' A : Finset (Fin m × Fin d)} (h : A' ⊆ A) (g : Fin m) :
    rowSize A' g ≤ rowSize A g :=
  card_le_card (filter_subset_filter _ h)

/-- Delete the last row and then remove one cell from each column that still has `k + 1`
cells: an array on `n + 1` rows with column sums `k + 1` gives one on `n` rows with column
sums `k`. -/
theorem balancedArrayCount_pos_of_succ (hd : 0 < d) {k : ℕ}
    (hk : 0 < balancedArrayCount (n + 1) d r (k + 1)) : 0 < balancedArrayCount n d r k := by
  obtain ⟨A, hA⟩ := card_pos.1 hk
  simp only [mem_filter, mem_univ, true_and] at hA
  obtain ⟨A', hA'sub, hA'col⟩ := exists_subset_colSize_eq hd
    (A := A.filter (·.1 ≠ Fin.last n)) (k := k) fun i => by
      have h1 := colSize_filter_ne_last A i
      rw [hA.1 i] at h1
      lia
  rw [balancedArrayCount_eq_card_lastEmpty]
  refine card_pos.2 ⟨A', mem_filter.2 ⟨mem_univ _, ⟨hA'col, fun h => ?_⟩, ?_⟩⟩
  · exact (rowSize_le_of_subset (hA'sub.trans (filter_subset _ A)) h).trans (hA.2 h)
  · rw [rowSize_last_eq_zero_iff]
    exact fun p hp => (mem_filter.1 (hA'sub hp)).2

end EmptyRow

/-! ### Degrees -/

section Degree

variable {n d r : ℕ}

/-- If every nonzero coefficient of `f` is a nonzero coefficient of `g`, then
`deg f ≤ deg g`. -/
theorem natDegree_le_of_coeff_ne_zero {f g : ℝ[X]} (h : ∀ k, f.coeff k ≠ 0 → g.coeff k ≠ 0) :
    f.natDegree ≤ g.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact le_natDegree_of_ne_zero (h _ (by rwa [coeff_natDegree, ne_eq, leadingCoeff_eq_zero]))

/-- Adding a row does not lower the degree. -/
theorem natDegree_balancedArrayPoly_le_succ (hd : 0 < d) :
    (balancedArrayPoly n d r).natDegree ≤ (balancedArrayPoly (n + 1) d r).natDegree := by
  refine natDegree_le_of_coeff_ne_zero fun k hk => ?_
  rw [coeff_balancedArrayPoly hd, Nat.cast_ne_zero] at hk ⊢
  have := balancedArrayCount_le_succ (n := n) (d := d) (r := r) k
  lia

/-- Adding a row raises the degree by at most one. -/
theorem natDegree_balancedArrayPoly_succ_le (hd : 0 < d) :
    (balancedArrayPoly (n + 1) d r).natDegree ≤ (balancedArrayPoly n d r).natDegree + 1 := by
  cases hD : (balancedArrayPoly (n + 1) d r).natDegree with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlead : (balancedArrayPoly (n + 1) d r).coeff (k + 1) ≠ 0 := by
      rw [← hD, coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
      exact balancedArrayPoly_ne_zero
    rw [coeff_balancedArrayPoly hd, Nat.cast_ne_zero] at hlead
    have hpos := balancedArrayCount_pos_of_succ hd (Nat.pos_of_ne_zero hlead)
    have : k ≤ (balancedArrayPoly n d r).natDegree := le_natDegree_of_ne_zero (by
      rw [coeff_balancedArrayPoly hd, Nat.cast_ne_zero]
      lia)
    lia

/-- Consecutive degrees differ by `0` or `1`. -/
theorem natDegree_balancedArrayPoly_succ (hd : 0 < d) :
    (balancedArrayPoly (n + 1) d r).natDegree = (balancedArrayPoly n d r).natDegree ∨
      (balancedArrayPoly (n + 1) d r).natDegree = (balancedArrayPoly n d r).natDegree + 1 := by
  have h1 := natDegree_balancedArrayPoly_le_succ (n := n) (r := r) hd
  have h2 := natDegree_balancedArrayPoly_succ_le (n := n) (r := r) hd
  lia

end Degree

/-! ### The degree formula -/

section DegreeFormula

variable {n d r : ℕ}

/-- Counting the cells of an array by columns. -/
theorem card_eq_sum_colSize (A : Finset (Fin n × Fin d)) : #A = ∑ i, colSize A i :=
  card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)

/-- Counting the cells of an array by rows. -/
theorem card_eq_sum_rowSize (A : Finset (Fin n × Fin d)) : #A = ∑ h, rowSize A h :=
  card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)

/-- An array with column sums `k` and row sums at most `r` has `d k ≤ n r`. -/
theorem balancedArrayCount_eq_zero_of_mul_lt {k : ℕ} (hk : n * r < d * k) :
    balancedArrayCount n d r k = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun A _ hA => ?_)
  have h1 : #A = d * k := by
    rw [card_eq_sum_colSize]
    simp [hA.1]
  have h2 : #A ≤ n * r := by
    rw [card_eq_sum_rowSize]
    calc ∑ h, rowSize A h ≤ ∑ _h : Fin n, r := sum_le_sum fun h _ => hA.2 h
      _ = n * r := by simp
  lia

/-- The cyclic filling: the label `t` goes to row `t / r` (mod `n`) and column `t % d`. -/
def cyclicCell (n d r : ℕ) (hn : 0 < n) (hd : 0 < d) (t : ℕ) : Fin n × Fin d :=
  (⟨t / r % n, Nat.mod_lt _ hn⟩, ⟨t % d, Nat.mod_lt _ hd⟩)

/-- Labels `r` apart lie in different rows. -/
theorem div_lt_div_of_add_le (hr : 0 < r) {x y : ℕ} (h : x + r ≤ y) : x / r < y / r := by
  have := Nat.div_le_div_right (c := r) h
  rw [Nat.add_div_right _ hr] at this
  lia

/-- The cyclic filling of the labels `t < n r` in blocks of `r` has at least `⌊n r / d⌋` cells in
every column and at most `r` cells in every row (`r ≤ d`). -/
theorem exists_cyclic_array (hd : 0 < d) (hrd : r ≤ d) (hn : 0 < n) (hr : 0 < r) :
    ∃ A : Finset (Fin n × Fin d), (∀ i, n * r / d ≤ colSize A i) ∧ ∀ h, rowSize A h ≤ r := by
  set g := cyclicCell n d r hn hd with hg
  have hrow : ∀ t < n * r, ((g t).1 : ℕ) = t / r := fun t ht =>
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hr).2 ht)
  refine ⟨(range (n * r)).image g, fun i => ?_, fun h => ?_⟩
  · have hK : ∀ j < n * r / d, (i : ℕ) + d * j < n * r := fun j hj => by
      have h1 := i.isLt
      have h2 : d * j + d ≤ d * (n * r / d) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hj
      have h3 := Nat.mul_div_le (n * r) d
      lia
    have key : ∀ a b, a < b → (i : ℕ) + d * a + r ≤ i + d * b := fun a b hab => by
      have : d * a + d ≤ d * b := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hab
      lia
    calc n * r / d = #(range (n * r / d)) := (card_range _).symm
      _ ≤ colSize ((range (n * r)).image g) i := by
        refine card_le_card_of_injOn (fun j => g (i + d * j)) (fun j hj => ?_) ?_
        · refine mem_filter.2 ⟨mem_image_of_mem g (mem_range.2 (hK j (mem_range.1 hj))), ?_⟩
          ext
          simp [hg, cyclicCell, Nat.mod_eq_of_lt i.isLt]
        · intro a ha b hb hab
          have hab' := congrArg (fun p => (p.1 : ℕ)) hab
          simp only [hrow _ (hK a (mem_range.1 ha)), hrow _ (hK b (mem_range.1 hb))] at hab'
          rcases lt_trichotomy a b with h | h | h
          · exact absurd hab' (div_lt_div_of_add_le hr (key a b h)).ne
          · exact h
          · exact absurd hab' (div_lt_div_of_add_le hr (key b a h)).ne'
  · calc rowSize ((range (n * r)).image g) h
        ≤ #(((range (n * r)).filter fun t => t / r = h).image g) := by
          refine card_le_card fun p hp => ?_
          obtain ⟨hp, hph⟩ := mem_filter.1 hp
          obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
          refine mem_image_of_mem g (mem_filter.2 ⟨ht, ?_⟩)
          rw [← hrow t (mem_range.1 ht), hph]
      _ ≤ #((range (n * r)).filter fun t => t / r = h) := card_image_le
      _ ≤ #(range r) := by
        refine card_le_card_of_injOn (· % r) (fun t _ => mem_range.2 (Nat.mod_lt _ hr)) ?_
        intro a ha b hb hab
        have ha' := (mem_filter.1 ha).2
        have hb' := (mem_filter.1 hb).2
        calc a = r * (a / r) + a % r := (Nat.div_add_mod a r).symm
          _ = r * (b / r) + b % r := by rw [ha', hb']; exact congrArg _ hab
          _ = b := Nat.div_add_mod b r
      _ = r := card_range r

/-- **Degree formula (#2005).** For `1 ≤ d` and `r ≤ d`, `deg P_n^{(r,d)} = ⌊n r / d⌋`. -/
theorem natDegree_balancedArrayPoly (hd : 0 < d) (hrd : r ≤ d) (n : ℕ) :
    (balancedArrayPoly n d r).natDegree = n * r / d := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_) ?_
  · have := (Nat.div_lt_iff_lt_mul hd).1 hk
    rw [coeff_balancedArrayPoly hd, balancedArrayCount_eq_zero_of_mul_lt (by lia),
      Nat.cast_zero]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    obtain ⟨A, hcol, hrow⟩ := exists_cyclic_array hd hrd hn hr
    obtain ⟨A', hsub, hA'⟩ := exists_subset_colSize_eq hd hcol
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_balancedArrayPoly hd, Nat.cast_ne_zero]
    exact (card_pos.2 ⟨A', mem_filter.2 ⟨mem_univ _, hA',
      fun h => (rowSize_le_of_subset hsub h).trans (hrow h)⟩⟩).ne'

end DegreeFormula

/-! ### The `ε`-deformation -/

section Deformation

open Filter Topology

variable {m n d r : ℕ}

/-- The full board on rows `Fin m` and columns `Fin d` with unit cell weights and row weights
`ε ^ E h s`. -/
def powBoard (m d : ℕ) (E : Fin m → ℕ → ℕ) (ε : ℝ) : Board (Fin m) (Fin d) where
  cells := univ
  cellWeight := fun _ => 1
  rowWeight := fun h s => ε ^ E h s

/-- The exponents of the capped rows: `ε ^ (s - r)` with truncated subtraction. -/
def capExp (m r : ℕ) : Fin m → ℕ → ℕ := fun _ s => s - r

/-- Capped rows, except that the last row has weights `ε ^ (s + (s - r))`. -/
def lastEmptyExp (n r : ℕ) : Fin (n + 1) → ℕ → ℕ :=
  fun h s => if h = Fin.last n then s + (s - r) else s - r

/-- The degree of a board polynomial is at most `levelBound`. -/
theorem natDegree_poly_le {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (B : Board ρ κ) (a : κ → ℕ) : (B.poly a).natDegree ≤ B.levelBound a :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hk))

/-- The polynomials of `powBoard` have degree at most `m * d`. -/
theorem natDegree_powBoard_le (E : Fin m → ℕ → ℕ) (ε : ℝ) :
    ((powBoard m d E ε).poly 0).natDegree ≤ m * d :=
  (natDegree_poly_le _ _).trans (by simp [Board.levelBound, powBoard])

/-- The coefficients of `powBoard`: a sum over the arrays with all column sums `k`. -/
theorem coeff_powBoard (hd : 0 < d) (E : Fin m → ℕ → ℕ) (ε : ℝ) (k : ℕ) :
    ((powBoard m d E ε).poly 0).coeff k =
      ∑ A : Finset (Fin m × Fin d) with ∀ i, colSize A i = k, ∏ h, ε ^ E h (rowSize A h) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Board.coeff_poly]
  simp [Board.coeffAt, Board.weight, powBoard, IsLevel]

/-- Each coefficient of `powBoard` is continuous in `ε`. -/
theorem continuous_coeff_powBoard (hd : 0 < d) (E : Fin m → ℕ → ℕ) (k : ℕ) :
    Continuous fun ε => ((powBoard m d E ε).poly 0).coeff k := by
  simp only [coeff_powBoard hd]
  fun_prop

/-- At `ε = 0` only the arrays with all exponents `0` survive. -/
theorem coeff_powBoard_zero (hd : 0 < d) (E : Fin m → ℕ → ℕ) (k : ℕ) :
    ((powBoard m d E 0).poly 0).coeff k =
      #{A : Finset (Fin m × Fin d) | (∀ i, colSize A i = k) ∧ ∀ h, E h (rowSize A h) = 0} := by
  rw [coeff_powBoard hd]
  simp [zero_pow_eq, Finset.prod_boole, filter_filter]

/-- The coefficients converge as `ε → 0⁺`. -/
theorem tendsto_coeff_powBoard (hd : 0 < d) (E : Fin m → ℕ → ℕ) (k : ℕ) :
    Tendsto (fun ε => ((powBoard m d E ε).poly 0).coeff k) (𝓝[>] 0)
      (𝓝 (((powBoard m d E 0).poly 0).coeff k)) :=
  ((continuous_coeff_powBoard hd E k).tendsto 0).mono_left nhdsWithin_le_nhds

/-- With capped rows the limit is `P_m`. -/
theorem tendsto_coeff_powBoard_capExp (hd : 0 < d) (k : ℕ) :
    Tendsto (fun ε => ((powBoard m d (capExp m r) ε).poly 0).coeff k) (𝓝[>] 0)
      (𝓝 ((balancedArrayPoly m d r).coeff k)) := by
  convert tendsto_coeff_powBoard hd (capExp m r) k using 2
  rw [coeff_powBoard_zero hd, coeff_balancedArrayPoly hd, balancedArrayCount]
  congr 2
  exact filter_congr fun A _ => by simp [capExp, Nat.sub_eq_zero_iff_le]

/-- With an empty last row the limit is `P_n`. -/
theorem tendsto_coeff_powBoard_lastEmptyExp (hd : 0 < d) (k : ℕ) :
    Tendsto (fun ε => ((powBoard (n + 1) d (lastEmptyExp n r) ε).poly 0).coeff k) (𝓝[>] 0)
      (𝓝 ((balancedArrayPoly n d r).coeff k)) := by
  convert tendsto_coeff_powBoard hd (lastEmptyExp n r) k using 2
  rw [coeff_powBoard_zero hd, coeff_balancedArrayPoly hd, balancedArrayCount_eq_card_lastEmpty]
  congr 2
  refine filter_congr fun A _ => and_assoc.trans (and_congr_right fun _ => ?_)
  simp only [lastEmptyExp]
  constructor
  · rintro ⟨hr, hl⟩ h
    split_ifs with hh
    · subst hh
      simp [hl]
    · exact Nat.sub_eq_zero_of_le (hr h)
  · intro h
    refine ⟨fun g => ?_, by have := h (Fin.last n); simp only [↓reduceIte] at this; lia⟩
    have := h g
    split_ifs at this <;> lia

/-- A convex exponent sequence gives a log-concave weight sequence for `0 < ε ≤ 1`. -/
theorem weightLogConcave_pow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {e : ℕ → ℕ}
    (he : ∀ i j, i ≤ j → e j + e (i + 1) ≤ e i + e (j + 1)) :
    WeightLogConcave fun s => ε ^ e s := fun i j hij => by
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_of_le_one hε0.le hε1 (by have := he i j hij; lia)

/-- For `0 < ε ≤ 1` and convex exponents, `powBoard` is good. -/
theorem good_powBoard {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (E : Fin m → ℕ → ℕ)
    (hE : ∀ h i j, i ≤ j → E h j + E h (i + 1) ≤ E h i + E h (j + 1)) :
    (powBoard m d E ε).Good :=
  ⟨fun _ _ => one_pos, fun _ _ => pow_pos hε0 _,
    fun h => weightLogConcave_pow hε0 hε1 (hE h)⟩

/-- The capped exponents are convex. -/
theorem capExp_convex (h : Fin m) (i j : ℕ) (hij : i ≤ j) :
    capExp m r h j + capExp m r h (i + 1) ≤ capExp m r h i + capExp m r h (j + 1) := by
  simp only [capExp]
  lia

/-- The exponents with an empty last row are convex. -/
theorem lastEmptyExp_convex (h : Fin (n + 1)) (i j : ℕ) (hij : i ≤ j) :
    lastEmptyExp n r h j + lastEmptyExp n r h (i + 1) ≤
      lastEmptyExp n r h i + lastEmptyExp n r h (j + 1) := by
  simp only [lastEmptyExp]
  split_ifs <;> lia

/-- For positive `ε`, the polynomials of `powBoard` are nonzero. -/
theorem powBoard_poly_ne_zero (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (E : Fin m → ℕ → ℕ) :
    (powBoard m d E ε).poly 0 ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Board.poly_ne_zero_iff (fun _ _ => one_pos) (fun _ _ => pow_pos hε0 _)]
  simp [lowLevel]

/-- For positive `ε`, the polynomials of `powBoard` have nonnegative coefficients. -/
theorem hasNonnegCoeffs_powBoard (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (E : Fin m → ℕ → ℕ) :
    HasNonnegCoeffs ((powBoard m d E ε).poly 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact fun k => Board.coeff_poly_nonneg _ (fun _ _ => zero_le_one)
    (fun _ _ => (pow_pos hε0 _).le) 0 k

/-- Replacing the last row weights by the capped ones gives the capped board. -/
theorem powBoard_lastEmptyExp_withRowWeight (ε : ℝ) :
    (powBoard (n + 1) d (lastEmptyExp n r) ε).withRowWeight (Fin.last n)
        (fun s => ε ^ (s - r)) = powBoard (n + 1) d (capExp (n + 1) r) ε := by
  refine Board.ext rfl rfl (funext fun h => ?_)
  by_cases hh : h = Fin.last n
  · subst hh
    simp [powBoard, capExp]
  · simp [Board.withRowWeight, powBoard, lastEmptyExp, capExp, hh]

/-- For `0 < ε ≤ 1`, the board with empty last row is interlaced by the capped board. -/
theorem strictInterl_powBoard (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    StrictInterl ((powBoard (n + 1) d (lastEmptyExp n r) ε).poly 0)
      ((powBoard (n + 1) d (capExp (n + 1) r) ε).poly 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrow := (Board.claims (powBoard (n + 1) d (lastEmptyExp n r) ε)
    (good_powBoard hε0 hε1 _ lastEmptyExp_convex)).row 0 (Fin.last n)
    (fun s => ε ^ (s - r)) (fun _ => pow_pos hε0 _)
    (weightLogConcave_pow hε0 hε1 fun i j hij => by lia) (fun i j hij => by
      simp only [powBoard, lastEmptyExp, ↓reduceIte]
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hε0.le hε1 (by lia)) (powBoard_poly_ne_zero hd hε0 _)
  rwa [powBoard_lastEmptyExp_withRowWeight] at hrow

/-- Eventually `0 < ε ≤ 1` as `ε → 0⁺`. -/
theorem eventually_pos_le_one : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact ⟨hε.1, hε.2.le⟩

end Deformation

/-! ### Real-rootedness and interlacing -/

section Main

open Filter Topology

variable {d : ℕ}

/-- **Uniform caps (#2005).** For `d ≥ 1`, every `P_n^{(r,d)}` is real-rooted, and all its roots
are negative. -/
theorem balancedArrayPoly_splits_and_roots_neg (hd : 0 < d) (n r : ℕ) :
    (balancedArrayPoly n d r).Splits ∧ ∀ x ∈ (balancedArrayPoly n d r).roots, x < 0 := by
  refine ⟨?_, roots_balancedArrayPoly_neg⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact splits_of_tendsto_coeff (fun ε => natDegree_powBoard_le (capExp n r) ε)
    (tendsto_coeff_powBoard_capExp hd) (eventually_pos_le_one.mono fun ε hε =>
      (Board.claims (powBoard n d (capExp n r) _)
        (good_powBoard hε.1 hε.2 _ capExp_convex)).splits 0
        (powBoard_poly_ne_zero hd hε.1 _))

/-- **Consecutive interlacing (#2005).** For `d ≥ 1`, `P_n^{(r,d)} ≪ P_{n+1}^{(r,d)}`. -/
theorem strictInterl_balancedArrayPoly_succ (hd : 0 < d) (n r : ℕ) :
    StrictInterl (balancedArrayPoly n d r) (balancedArrayPoly (n + 1) d r) :=
  strictInterl_of_tendsto_coeff (fun ε => natDegree_powBoard_le (lastEmptyExp n r) ε)
    (fun ε => natDegree_powBoard_le (capExp (n + 1) r) ε)
    (tendsto_coeff_powBoard_lastEmptyExp hd) (tendsto_coeff_powBoard_capExp hd)
    (eventually_pos_le_one.mono fun _ hε => strictInterl_powBoard hd hε.1 hε.2)
    (eventually_pos_le_one.mono fun _ hε => hasNonnegCoeffs_powBoard hd hε.1 _)
    (eventually_pos_le_one.mono fun _ hε => hasNonnegCoeffs_powBoard hd hε.1 _)
    balancedArrayPoly_ne_zero balancedArrayPoly_ne_zero (natDegree_balancedArrayPoly_succ hd)

end Main

end RealRooted.BalancedArrays
