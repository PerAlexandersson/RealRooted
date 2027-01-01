module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-!
# Pairs of walks for alternating words

The second compound of the letter transition matrix has one sign.
We bound its fourth trace by encoding a closed walk using a multiset
of eight letters and four bits. This includes walks with equal letters.
-/

@[expose] public section

open Finset

noncomputable section

namespace RealRooted.ZigzagEulerian.WordPairs

variable {N : ℕ}

private abbrev Pair (N : ℕ) := Fin N × Fin N

/-- Two ordered pairs whose corresponding complementary letters interleave. -/
def Links (p q : Fin N × Fin N) : Prop :=
  p.1.val + q.2.val < N ∧ N ≤ p.2.val + q.2.val ∧ p.2.val + q.1.val < N

private theorem links_symm {p q : Pair N} : Links p q ↔ Links q p := by
  unfold Links
  lia

private abbrev Box (N : ℕ) := (Pair N × Pair N) × (Pair N × Pair N)

private def cycle (x : Box N) : Prop :=
  Links x.1.1 x.2.1 ∧ Links x.1.2 x.2.1 ∧ Links x.1.1 x.2.2 ∧ Links x.1.2 x.2.2

private def blocks (x : Box N) : Pair N × Pair N × Pair N × Pair N :=
  ((x.1.1.1, x.1.2.1), (x.2.1.2.rev, x.2.2.2.rev),
    (x.1.1.2, x.1.2.2), (x.2.1.1.rev, x.2.2.1.rev))

private theorem blocks_inj : Function.Injective (blocks (N := N)) := by
  rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ ⟨⟨⟨a',b'⟩,⟨c',d'⟩⟩,⟨⟨e',f'⟩,⟨g',h'⟩⟩⟩
  simp only [blocks, Prod.mk.injEq, Fin.rev_inj]
  tauto

private def lo (p : Pair N) := min p.1 p.2
private def hi (p : Pair N) := max p.1 p.2
private def bit (p : Pair N) := decide (p.1 ≤ p.2)

private theorem pair_inj {p q : Pair N} (hl : lo p = lo q) (hh : hi p = hi q)
    (hb : bit p = bit q) : p = q := by
  unfold lo hi bit at *
  rcases le_total p.1 p.2 with hp | hp <;> rcases le_total q.1 q.2 with hq | hq
  · rw [min_eq_left hp, min_eq_left hq] at hl
    rw [max_eq_right hp, max_eq_right hq] at hh
    exact Prod.ext hl hh
  · rw [min_eq_left hp, min_eq_right hq] at hl
    rw [max_eq_right hp, max_eq_left hq] at hh
    apply Prod.ext <;> grind
  · rw [min_eq_right hp, min_eq_left hq] at hl
    rw [max_eq_left hp, max_eq_right hq] at hh
    apply Prod.ext <;> grind
  · rw [min_eq_right hp, min_eq_right hq] at hl
    rw [max_eq_left hp, max_eq_left hq] at hh
    exact Prod.ext hh hl

private def sortedLetters (x : Box N) : List (Fin N) :=
  let (a,b,c,d) := blocks x
  [lo a, hi a, lo b, hi b, lo c, hi c, lo d, hi d]

private def bits (x : Box N) : Bool × Bool × Bool × Bool :=
  let (a,b,c,d) := blocks x
  (bit a, bit b, bit c, bit d)

private theorem ordered {a b : Pair N}
    (h1 : a.1 ≤ b.1) (h2 : a.1 ≤ b.2) (h3 : a.2 ≤ b.1) (h4 : a.2 ≤ b.2) :
    hi a ≤ lo b := max_le (le_min h1 h2) (le_min h3 h4)

private theorem sorted_of_cycle {x : Box N} (hx : cycle x) :
    (sortedLetters x).Pairwise (· ≤ ·) := by
  simp only [cycle, Links] at hx
  have hab : hi (blocks x).1 ≤ lo (blocks x).2.1 := by
    apply ordered <;> simp only [blocks, Fin.le_def, Fin.val_rev] <;> lia
  have hbc : hi (blocks x).2.1 ≤ lo (blocks x).2.2.1 := by
    apply ordered <;> simp only [blocks, Fin.le_def, Fin.val_rev] <;> lia
  have hcd : hi (blocks x).2.2.1 ≤ lo (blocks x).2.2.2 := by
    apply ordered <;> simp only [blocks, Fin.le_def, Fin.val_rev] <;> lia
  have h (a : Pair N) : lo a ≤ hi a := min_le_max
  apply List.IsChain.pairwise
  simp only [sortedLetters, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h _, hab, h _, hbc, h _, hcd, h _⟩

private def encode (x : Box N) : Sym (Fin N) 8 × Bool × Bool × Bool × Bool :=
  (Sym.mk (sortedLetters x) (by simp [sortedLetters]), bits x)

private theorem encode_inj : Set.InjOn (encode (N := N)) {x | cycle x} := by
  intro x hx y hy he
  have hm : (↑(sortedLetters x) : Multiset (Fin N)) = ↑(sortedLetters y) :=
    congrArg (fun z ↦ (z.1 : Multiset (Fin N))) he
  have hs := List.Perm.eq_of_pairwise' (sorted_of_cycle hx) (sorted_of_cycle hy)
    (Multiset.coe_eq_coe.mp hm)
  have hb : bits x = bits y := congrArg Prod.snd he
  simp only [sortedLetters, List.cons.injEq] at hs
  simp only [bits, Prod.mk.injEq] at hb
  apply blocks_inj
  exact Prod.ext (pair_inj hs.1 hs.2.1 hb.1)
    (Prod.ext (pair_inj hs.2.2.1 hs.2.2.2.1 hb.2.1)
      (Prod.ext (pair_inj hs.2.2.2.2.1 hs.2.2.2.2.2.1 hb.2.2.1)
        (pair_inj hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hb.2.2.2)))

open Classical in
private theorem count_cycles (N : ℕ) :
    ((univ.filter (cycle (N := N))).card : ℝ) ≤ ((N + 7 : ℝ) ^ 2 / 7) ^ 4 := by
  have hh : (univ.filter (cycle (N := N))).card ≤
      Fintype.card (Sym (Fin N) 8 × Bool × Bool × Bool × Bool) :=
    card_le_card_of_injOn encode (fun _ _ ↦ mem_univ _)
      (fun _ hx _ hy ↦ encode_inj (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin,
    show N + 8 - 1 = N + 7 by lia] at hh
  simp only [Fintype.card_prod, Fintype.card_bool] at hh
  apply le_trans (Nat.cast_le.mpr hh)
  push_cast
  have hc := Nat.choose_le_pow_div (α := ℝ) 8 (N + 7)
  norm_num [Nat.factorial] at hc
  nlinarith only [hc, show (0 : ℝ) ≤ (N + 7 : ℝ) ^ 8 by positivity]

private def link (p q : Pair N) : ℝ := by
  classical
  exact if Links p q then 1 else 0

private theorem link_symm (p q : Pair N) : link p q = link q p := by
  unfold link
  split_ifs with h h' h'
  · rfl
  · exact (h' (links_symm.mp h)).elim
  · exact (h (links_symm.mpr h')).elim
  · rfl

private def transfer (v : Pair N → ℝ) (p : Pair N) := ∑ q, link p q * v q

private def twice (p q : Pair N) : ℝ := ∑ r, link p r * link q r

private theorem fourth_trace (N : ℕ) :
    (∑ p : Pair N, ∑ q : Pair N, twice p q ^ 2) ≤ ((N + 7 : ℝ) ^ 2 / 7) ^ 4 := by
  classical
  refine le_trans (le_of_eq ?_) (count_cycles N)
  rw [← sum_boole]
  unfold Box
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  rw [twice, sq, Finset.sum_mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  unfold link cycle
  split_ifs <;> simp_all

private theorem adjoint (v w : Pair N → ℝ) :
    ∑ p, transfer v p * w p = ∑ p, v p * transfer w p := by
  simp only [transfer, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by rw [link_symm]; ring

private theorem contracted (v : Pair N → ℝ) :
    ∑ p, transfer v p ^ 2 ≤ ((N + 7 : ℝ) ^ 2 / 7) ^ 2 * ∑ p, v p ^ 2 := by
  have he (p : Pair N) : transfer (transfer v) p = ∑ q, twice p q * v q := by
    simp only [transfer, twice, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ by rw [link_symm r q, mul_assoc]
  have ht : ∑ p, transfer (transfer v) p ^ 2 ≤
      ((N + 7 : ℝ) ^ 2 / 7) ^ 4 * ∑ p, v p ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (fourth_trace N) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun p _ ↦ by rw [he]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hs : ∑ p, transfer v p ^ 2 = ∑ p, transfer (transfer v) p * v p := by
    rw [adjoint]
    simp only [sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs, mul_pow, ← pow_mul, show 2 * 2 = 4 by decide]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [sq (∑ p, v p ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

/-- The letter transition with alternate letters complemented. -/
def entry (a b : Fin N) : ℝ := if a.val + b.val < N then 1 else 0

/-- A vector of walk counts indexed by the initial letter. -/
def walks (N : ℕ) : ℕ → Fin N → ℝ
  | 0, _ => 1
  | m + 1, a => ∑ b, entry a b * walks N m b

/-- All walks with `m` edges, hence `m + 1` letters. -/
def total (N m : ℕ) : ℝ := ∑ a, walks N m a

private theorem entry_symm (a b : Fin N) : entry a b = entry b a := by
  rw [entry, entry, add_comm]

private theorem walk_dot (N i j : ℕ) :
    ∑ a, walks N i a * walks N j a = total N (i + j) := by
  induction i generalizing j with
  | zero => simp [walks, total]
  | succ i ih =>
    rw [show i + 1 + j = i + (j + 1) by lia, ← ih (j + 1)]
    simp only [walks, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [entry_symm]; ring

private def wedge (f g : Fin N → ℝ) (p : Pair N) : ℝ :=
  if p.1 < p.2 then f p.2 * g p.1 - f p.1 * g p.2 else 0

/-- The order-two Cauchy–Binet formula in alternating coordinates. -/
private theorem wedge_sum (f g v w : Fin N → ℝ) :
    ∑ p, wedge f g p * wedge v w p =
      (∑ i, f i * v i) * (∑ j, g j * w j) - (∑ i, f i * w i) * (∑ j, g j * v j) := by
  let t (i j : Fin N) := wedge f g (i,j) * wedge v w (i,j)
  let d (i j : Fin N) := f i * g j * (v i * w j - w i * v j)
  have he : ∀ i j, t i j + t j i = d i j + d j i := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [t, d, wedge, h, h.not_gt]; ring
    · subst j; simp [t, d, wedge]; ring
    · simp [t, d, wedge, h, h.not_gt]; ring
  have hsum : ∑ i, ∑ j, t i j = ∑ i, ∑ j, d i j := by
    have hh := congrArg (fun h : Fin N → Fin N → ℝ ↦ ∑ i, ∑ j, h i j)
      (funext fun i ↦ funext (he i))
    simp only [sum_add_distrib] at hh
    rw [sum_comm (f := fun i j ↦ t j i), sum_comm (f := fun i j ↦ d j i)] at hh
    linarith
  rw [Fintype.sum_prod_type, hsum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by unfold d; ring


private theorem link_eq {a b : Fin N} (h : a < b) (p : Pair N) :
    link (a,b) p = wedge (entry a) (entry b) p := by
  rcases p with ⟨c,d⟩
  simp only [link, Links, wedge, entry, Fin.lt_def]
  rw [Fin.lt_def] at h
  by_cases h1 : a.val + d.val < N <;>
    by_cases h2 : b.val + d.val < N <;>
    by_cases h3 : b.val + c.val < N <;>
    by_cases h4 : a.val + c.val < N <;>
    by_cases h5 : c < d <;>
    first | (exfalso; rw [Fin.lt_def] at h5; lia) |
      (simp [h1, h2, h3, h4, h5, ← not_lt])

private def diff (N i l : ℕ) := wedge (walks N i) (walks N (i + l))

private theorem diff_succ (i l : ℕ) (p : Pair N) :
    diff N (i + 1) l p = -transfer (diff N i l) p := by
  rcases p with ⟨a,b⟩
  by_cases hab : a < b
  · have hh := wedge_sum (entry a) (entry b) (walks N i) (walks N (i + l))
    unfold transfer diff
    simp_rw [link_eq hab]
    rw [hh, show i + 1 + l = i + l + 1 by lia, wedge, ite_eq_left hab]
    simp only [walks]
    ring
  · have he (q : Pair N) : link (a,b) q = 0 := by
      rw [link, ite_eq_right]
      simp only [Links]
      rw [Fin.not_lt] at hab
      lia
    rw [diff, wedge, ite_eq_right hab]
    simp [transfer, he]

private theorem diff_base (l : ℕ) (p : Pair N) : 0 ≤ diff N 0 l p := by
  have hn (k : ℕ) (a : Fin N) : 0 ≤ walks N k a := by
    induction k generalizing a with
    | zero => simp [walks]
    | succ k ih =>
      rw [walks]
      exact sum_nonneg fun b _ ↦ mul_nonneg (by unfold entry; split <;> norm_num) (ih b)
  simp only [diff, zero_add, wedge, walks, one_mul]
  split
  · rename_i h
    apply sub_nonneg.mpr
    cases l with
    | zero => simp [walks]
    | succ k =>
      rw [walks, walks]
      refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (hn _ b)
      rw [Fin.lt_def] at h
      unfold entry
      split_ifs <;> first | lia | norm_num
  · exact le_rfl

private theorem diff_sign (i l : ℕ) (p : Pair N) : 0 ≤ (-1 : ℝ) ^ i * diff N i l p := by
  induction i generalizing p with
  | zero => simpa using diff_base l p
  | succ i ih =>
    rw [diff_succ, pow_succ, mul_neg_one, neg_mul_neg, transfer, mul_sum]
    refine sum_nonneg fun q _ ↦ ?_
    rw [mul_left_comm]
    exact mul_nonneg (by unfold link; split <;> norm_num) (ih q)

private theorem determinant (N i l : ℕ) :
    total N i * total N (i + l + 1) - total N (i + l) * total N (i + 1) =
      ∑ p, diff N 0 1 p * diff N i l p := by
  rw [diff, diff, wedge_sum]
  simp only [walk_dot, zero_add, add_comm 1]

/-- The order-two word count determinants have alternating signs. -/
theorem determinant_sign (N i l : ℕ) :
    0 ≤ (-1 : ℝ) ^ i * (total N i * total N (i + l + 1) - total N (i + l) * total N (i + 1)) := by
  rw [determinant, mul_sum]
  refine sum_nonneg fun p _ ↦ ?_
  rw [mul_left_comm]
  exact mul_nonneg (diff_base _ p) (diff_sign _ _ p)

private theorem shift (N i : ℕ) :
    ∑ p, diff N 0 1 p * diff N (i + 1) 1 p = ∑ p, diff N 1 1 p * diff N i 1 p := by
  conv_lhs => arg 2; ext p; rw [diff_succ, mul_neg]
  conv_rhs => arg 2; ext p; rw [show 1 = 0 + 1 by rfl, diff_succ 0, neg_mul]
  rw [sum_neg_distrib, sum_neg_distrib, adjoint]

private theorem square_bound (N i : ℕ) :
    ∑ p, diff N (i + 1) 1 p ^ 2 ≤
      (((N + 7 : ℝ) ^ 2 / 7) ^ i) ^ 2 * ∑ p, diff N 1 1 p ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    conv_lhs => arg 2; ext p; rw [diff_succ (i + 1), neg_sq]
    rw [pow_succ _ i, mul_pow, mul_comm _ (((N + 7 : ℝ) ^ 2 / 7) ^ 2), mul_assoc]
    exact (contracted _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

/-- The four-pair count bounds every later adjacent determinant by the second one. -/
theorem determinant_le (N i : ℕ) :
    |total N (i + 2) * total N (i + 4) - total N (i + 3) ^ 2| ≤
      ((N + 7 : ℝ) ^ 2 / 7) ^ i * (total N 2 * total N 4 - total N 3 ^ 2) := by
  have he (k : ℕ) : total N (k + 2) * total N (k + 4) - total N (k + 3) ^ 2 =
      ∑ p, diff N 1 1 p * diff N (k + 1) 1 p := by
    rw [sq, determinant N (k + 2) 1, shift N (k + 1)]
  rw [he i, he 0]
  simp only [zero_add, ← sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, sq (∑ p, diff N 1 1 p ^ 2), mul_left_comm]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left (square_bound N i) (by positivity))


end RealRooted.ZigzagEulerian.WordPairs
