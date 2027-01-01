module

public import RealRooted.RootLocation.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges

/-!
# Rossi's descent–inversion polynomials and the q-permutohedron (issue #2971)

For `n ≥ 1` let `S_n(y) = ∑_{σ ∈ S_n} q ^ inv σ * (-y) ^ des σ`, and refine it by the first
entry: `v_{n,i}` collects the permutations starting with `i + 1`.  Deleting the first entry
gives the recurrence
`v_{n+1,i} = q ^ i * (S_n - (1 + y) * ∑_{j < i} v_{n,j})`, `v_{1,0} = 1`.
We define the rows by this recurrence: `rossiEntry q m i = v_{m+1,i}` and
`rossiInvDes q m = S_{m+1}` (the index is shifted by one, as for `generalizedEulerian`).

Following the second comment of RealRooted issue #2971 (G. Rossi, arXiv:2611.25741,
Conjecture 9.7) we prove:

* `rossiEntry_oneSignChange`: for `q > 0` and `y ≥ 0` every row has at most one sign change.
* `rossiInvDes_eval_mul_neg`: at a positive root of `S_{m+1}` the neighbours `S_m` and
  `S_{m+2}` have opposite signs.  Consequently (`exists_roots_rossiInvDes`,
  `rossiInvDes_isRealRootedIn`) every `S_m` has simple positive roots, and successive
  polynomials interlace strictly (in sign-alternation form).
* `one_add_pow_le_eval_rossiInvDes`: the amplitude bound `S_n(y) ≥ (1 + y) ^ (n - 1)` when
  all entries of row `n` are nonnegative, for `q > 1` with `(q - 1) (q ^ 2 - 1) ≥ 1`.
* `rossiChiQuot_isRealRootedIn`: for such `q` and `n ≥ 2`, Rossi's polynomial
  `χ_n(q;t) = t ^ n - ∑_σ q ^ inv σ (t - 1) ^ des σ t ^ (n - 1 - des σ)` divided by `t - 1`
  has only simple positive real roots.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted

/-! ### The first-entry refinement -/

/-- The first-entry refinement of Rossi's descent–inversion polynomial: `rossiEntry q m i`
is `v_{m+1,i}`, the sum of `q ^ inv σ * (-y) ^ des σ` over permutations of `m + 1` letters
starting with `i + 1`, defined by first-entry deletion. -/
def rossiEntry (q : ℝ) : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | m + 1, i => C (q ^ i) * (∑ j ∈ range (m + 1), rossiEntry q m j -
      (1 + X) * ∑ j ∈ range i, rossiEntry q m j)

/-- Rossi's descent–inversion polynomial `S_{m+1}(y) = ∑_σ q ^ inv σ * (-y) ^ des σ` over
permutations of `m + 1` letters, as the sum of the row `rossiEntry q m`. -/
def rossiInvDes (q : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ i ∈ range (m + 1), rossiEntry q m i

/-- The single entry of the first row. -/
theorem rossiEntry_zero (q : ℝ) (i : ℕ) : rossiEntry q 0 i = 1 := rfl

/-- First-entry deletion recurrence for the rows. -/
theorem rossiEntry_succ (q : ℝ) (m i : ℕ) :
    rossiEntry q (m + 1) i =
      C (q ^ i) * (rossiInvDes q m - (1 + X) * ∑ j ∈ range i, rossiEntry q m j) := rfl

/-- One letter: `S_1 = 1`. -/
theorem rossiInvDes_zero (q : ℝ) : rossiInvDes q 0 = 1 := by
  simp [rossiInvDes, rossiEntry_zero]

/-- The evaluated recurrence. -/
theorem eval_rossiEntry_succ (q y : ℝ) (m i : ℕ) :
    (rossiEntry q (m + 1) i).eval y = q ^ i * ((rossiInvDes q m).eval y -
      (1 + y) * ∑ j ∈ range i, (rossiEntry q m j).eval y) := by
  simp [rossiEntry_succ, eval_finsetSum]

/-- The evaluated row sum. -/
theorem eval_rossiInvDes (q y : ℝ) (m : ℕ) :
    (rossiInvDes q m).eval y = ∑ i ∈ range (m + 1), (rossiEntry q m i).eval y := by
  simp [rossiInvDes, eval_finsetSum]

/-! ### Sequences with one sign change -/

/-- Among the first `L` terms of `f`, no negative term precedes a positive one. -/
def PosThenNonpos (f : ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ i j, i < j → j < L → ¬ (f i < 0 ∧ 0 < f j)

/-- The first `L` terms of `f` change sign at most once, ignoring zeros. -/
def AtMostOneSignChange (f : ℕ → ℝ) (L : ℕ) : Prop :=
  PosThenNonpos f L ∨ PosThenNonpos (fun i => -f i) L

/-- Negating a sequence preserves the number of sign changes. -/
theorem atMostOneSignChange_neg {f : ℕ → ℝ} {L : ℕ} :
    AtMostOneSignChange (fun i => -f i) L ↔ AtMostOneSignChange f L := by
  simp only [AtMostOneSignChange, neg_neg]
  exact Or.comm

/-- Positive weights preserve the number of sign changes. -/
theorem AtMostOneSignChange.mul_pos {f w : ℕ → ℝ} {L : ℕ} (hf : AtMostOneSignChange f L)
    (hw : ∀ i, 0 < w i) : AtMostOneSignChange (fun i => w i * f i) L := by
  have key {g : ℕ → ℝ} (hg : PosThenNonpos g L) : PosThenNonpos (fun i => w i * g i) L := by
    intro i j hij hj ⟨hi, hj'⟩
    have := hw i
    have := hw j
    exact hg i j hij hj ⟨by nlinarith, by nlinarith⟩
  rcases hf with h | h
  · exact Or.inl (key h)
  · exact Or.inr (by simpa [mul_neg] using key h)

/-- Partial sums of a sequence with signs `+` then `-` are unimodal (a hill). -/
private theorem hill_of_posThenNonpos {f : ℕ → ℝ} {L : ℕ} (hf : PosThenNonpos f L) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) :
    min (∑ i ∈ range a, f i) (∑ i ∈ range c, f i) ≤ ∑ i ∈ range b, f i := by
  by_cases h : ∃ l ∈ Finset.Ico a b, f l < 0
  · obtain ⟨l, hl, hneg⟩ := h
    have hl' := Finset.mem_Ico.1 hl
    have hnp : ∑ i ∈ Finset.Ico b c, f i ≤ 0 := Finset.sum_nonpos fun t ht => by
      have ht' := Finset.mem_Ico.1 ht
      by_contra hpos
      exact hf l t (by lia) (by lia) ⟨hneg, by linarith⟩
    have := Finset.sum_range_add_sum_Ico f hbc
    exact min_le_of_right_le (by linarith)
  · push Not at h
    have hnn : 0 ≤ ∑ i ∈ Finset.Ico a b, f i := Finset.sum_nonneg h
    have := Finset.sum_range_add_sum_Ico f hab
    exact min_le_of_left_le (by linarith)

/-- A valley whose endpoints are `u 0` and `-y * u 0` changes sign at most once. -/
private theorem atMostOneSignChange_of_valley {u : ℕ → ℝ} {N : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hend : u N = -y * u 0)
    (hval : ∀ a b c, a ≤ b → b ≤ c → c ≤ N → u b ≤ max (u a) (u c)) :
    AtMostOneSignChange u (N + 1) := by
  rcases le_total 0 (u 0) with h0 | h0
  · refine Or.inl fun i j hij hj ⟨hi, hj'⟩ => ?_
    have := hval i j N hij.le (by lia) le_rfl
    have hN : u N ≤ 0 := by rw [hend]; nlinarith
    have := max_le hi.le hN
    linarith
  · refine Or.inr fun i j hij hj ⟨hi, hj'⟩ => ?_
    have := hval 0 i j (Nat.zero_le i) hij.le (by lia)
    have := max_le h0 (show u j ≤ 0 by linarith)
    linarith

private theorem atMostOneSignChange_step_of_posThenNonpos {a : ℕ → ℝ} {L : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (ha : PosThenNonpos a L) :
    AtMostOneSignChange
      (fun i => ∑ j ∈ range L, a j - (1 + y) * ∑ j ∈ range i, a j) (L + 1) := by
  apply atMostOneSignChange_of_valley hy
  · simp only [range_zero, sum_empty]
    ring
  · intro i j k hij hjk hk
    have := hill_of_posThenNonpos ha hij hjk hk
    rcases le_total (∑ l ∈ range i, a l) (∑ l ∈ range k, a l) with h | h
    · rw [min_eq_left h] at this
      exact le_max_of_le_left (by nlinarith)
    · rw [min_eq_right h] at this
      exact le_max_of_le_right (by nlinarith)

/-- The one-sign-change step: if a row changes sign at most once, so does
`i ↦ s - (1 + y) * (sum of its first i entries)`, where `s` is the full row sum. -/
private theorem atMostOneSignChange_step {a : ℕ → ℝ} {L : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (ha : AtMostOneSignChange a L) :
    AtMostOneSignChange
      (fun i => ∑ j ∈ range L, a j - (1 + y) * ∑ j ∈ range i, a j) (L + 1) := by
  rcases ha with h | h
  · exact atMostOneSignChange_step_of_posThenNonpos hy h
  · rw [← atMostOneSignChange_neg]
    convert atMostOneSignChange_step_of_posThenNonpos hy h using 2 with i
    simp only [sum_neg_distrib]
    ring

/-- **One-sign-change lemma.** For `q > 0` and `y ≥ 0`, every row `v_{m+1,·}(y)` changes sign
at most once (ignoring zeros). -/
theorem rossiEntry_oneSignChange {q y : ℝ} (hq : 0 < q) (hy : 0 ≤ y) (m : ℕ) :
    AtMostOneSignChange (fun i => (rossiEntry q m i).eval y) (m + 1) := by
  induction m with
  | zero => exact Or.inl fun i j hij hj => by lia
  | succ m ih =>
    have hrow : (fun i => (rossiEntry q (m + 1) i).eval y) = fun i => q ^ i *
        (∑ j ∈ range (m + 1), (rossiEntry q m j).eval y -
          (1 + y) * ∑ j ∈ range i, (rossiEntry q m j).eval y) := by
      funext i
      rw [eval_rossiEntry_succ, eval_rossiInvDes]
    rw [hrow]
    exact (atMostOneSignChange_step hy ih).mul_pos fun i => pow_pos hq i

/-! ### Signs at the roots -/

/-- Partial sums of a `+`-starting one-sign-change sequence with total sum zero are
nonnegative. -/
private theorem partialSum_nonneg {b : ℕ → ℝ} {L : ℕ} (hb : AtMostOneSignChange b (L + 1))
    (hsum : ∑ i ∈ range (L + 1), b i = 0) (h0 : 0 < b 0) {i : ℕ} (hi : i ≤ L + 1) :
    0 ≤ ∑ j ∈ range i, b j := by
  rcases hb with h | h
  · simpa [hsum] using hill_of_posThenNonpos h (Nat.zero_le i) hi le_rfl
  · exfalso
    have hpos : ∀ j ∈ range L, 0 ≤ b (j + 1) := fun j hj => by
      have := h 0 (j + 1) (by lia) (by simp at hj; lia)
      by_contra hneg
      exact this ⟨by linarith, by linarith⟩
    rw [sum_range_succ'] at hsum
    linarith [sum_nonneg hpos]

private theorem weighted_partialSum_pos {q : ℝ} (hq : 0 < q) {b : ℕ → ℝ} {L : ℕ}
    (hb : AtMostOneSignChange b (L + 1)) (hsum : ∑ i ∈ range (L + 1), b i = 0)
    (h0 : 0 < b 0) : 0 < ∑ i ∈ range (L + 2), q ^ i * ∑ j ∈ range i, b j := by
  have hnn : ∀ i ∈ range (L + 2), 0 ≤ q ^ i * ∑ j ∈ range i, b j := fun i hi =>
    mul_nonneg (pow_pos hq i).le (partialSum_nonneg hb hsum h0 (by simp at hi; lia))
  calc 0 < q ^ 1 * ∑ j ∈ range 1, b j := by simp [hq, h0]
    _ ≤ _ := single_le_sum hnn (by simp)

/-- At a root of `S_{k+2}` the next row is `-(1 + y) q ^ i` times the partial sums of the
current row. -/
private theorem eval_rossiInvDes_of_root {q y : ℝ} (k : ℕ)
    (hroot : (rossiInvDes q (k + 1)).eval y = 0) :
    (rossiInvDes q (k + 2)).eval y = -(1 + y) * ∑ i ∈ range (k + 3),
      q ^ i * ∑ j ∈ range i, (rossiEntry q (k + 1) j).eval y := by
  rw [eval_rossiInvDes, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_rossiEntry_succ, hroot]
  ring

private theorem rossiEntry_succ_zero_eval (q y : ℝ) (k : ℕ) :
    (rossiEntry q (k + 1) 0).eval y = (rossiInvDes q k).eval y := by
  simp [eval_rossiEntry_succ]

/-- **Sign lemma.** At a positive root of `S_{k+2}` where `S_{k+1}` does not vanish, the
polynomials `S_{k+1}` and `S_{k+3}` have opposite signs. -/
theorem rossiInvDes_eval_mul_neg {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (k : ℕ)
    (hroot : (rossiInvDes q (k + 1)).eval y = 0) (hne : (rossiInvDes q k).eval y ≠ 0) :
    (rossiInvDes q k).eval y * (rossiInvDes q (k + 2)).eval y < 0 := by
  set b : ℕ → ℝ := fun i => (rossiEntry q (k + 1) i).eval y with hbdef
  have hb := rossiEntry_oneSignChange hq hy.le (k + 1)
  have hsum : ∑ i ∈ range (k + 1 + 1), b i = 0 := by rw [← eval_rossiInvDes]; exact hroot
  have hb0 : b 0 = (rossiInvDes q k).eval y := rossiEntry_succ_zero_eval q y k
  rw [eval_rossiInvDes_of_root k hroot]
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hb' : AtMostOneSignChange (fun i => -b i) (k + 1 + 1) :=
      atMostOneSignChange_neg.2 hb
    have := weighted_partialSum_pos hq hb' (by simp only [sum_neg_distrib, hsum, neg_zero])
      (by rw [hb0]; linarith)
    simp only [sum_neg_distrib, mul_neg] at this
    have h3 : ∑ i ∈ range (k + 3), q ^ i * ∑ j ∈ range i, b j < 0 := by linarith
    have h := mul_pos (mul_pos (neg_pos.2 hneg) hy1) (neg_pos.2 h3)
    nlinarith [h]
  · have h3 : 0 < ∑ i ∈ range (k + 3), q ^ i * ∑ j ∈ range i, b j :=
      weighted_partialSum_pos hq hb hsum (by rw [hb0]; exact hpos)
    have h := mul_pos (mul_pos hpos hy1) h3
    nlinarith [h]

/-- At a positive root of `S_{k+2}` where `S_{k+1}` is negative, every entry of row `k + 3` is
nonnegative. -/
theorem rossiEntry_eval_nonneg_of_root {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (k : ℕ)
    (hroot : (rossiInvDes q (k + 1)).eval y = 0) (hneg : (rossiInvDes q k).eval y < 0)
    {i : ℕ} (hi : i ≤ k + 2) : 0 ≤ (rossiEntry q (k + 2) i).eval y := by
  set b : ℕ → ℝ := fun i => (rossiEntry q (k + 1) i).eval y with hbdef
  have hb : AtMostOneSignChange (fun i => -b i) (k + 1 + 1) :=
    atMostOneSignChange_neg.2 (rossiEntry_oneSignChange hq hy.le (k + 1))
  have hsum : ∑ i ∈ range (k + 1 + 1), b i = 0 := by rw [← eval_rossiInvDes]; exact hroot
  have hb0 : b 0 = (rossiInvDes q k).eval y := rossiEntry_succ_zero_eval q y k
  have := partialSum_nonneg hb (by simp only [sum_neg_distrib, hsum, neg_zero])
    (by rw [hb0]; linarith) hi
  have key : ∑ j ∈ range i, (rossiEntry q (k + 1) j).eval y ≤ 0 := by
    simp only [sum_neg_distrib, b] at this
    linarith
  rw [eval_rossiEntry_succ, hroot]
  have h := mul_nonneg (pow_pos hq i).le
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + y) (neg_nonneg.2 key))
  nlinarith [h]

/-! ### Degree, leading coefficient and constant term -/

/-- The last entry of a row is `-q ^ (m + 1) * y * S_{m+1}`. -/
theorem rossiEntry_succ_self (q : ℝ) (m : ℕ) :
    rossiEntry q (m + 1) (m + 1) = -(C (q ^ (m + 1)) * (X * rossiInvDes q m)) := by
  rw [rossiEntry_succ]
  change C _ * (rossiInvDes q m - (1 + X) * rossiInvDes q m) = _
  ring

private theorem natDegree_rossi (q : ℝ) (m : ℕ) :
    (rossiInvDes q m).natDegree ≤ m ∧ ∀ i ≤ m, (rossiEntry q (m + 1) i).natDegree ≤ m := by
  induction m with
  | zero =>
    refine ⟨by simp [rossiInvDes_zero], fun i hi => ?_⟩
    obtain rfl : i = 0 := by lia
    simp [rossiEntry_succ, rossiInvDes_zero]
  | succ m ih =>
    obtain ⟨hS, hE⟩ := ih
    have hS' : (rossiInvDes q (m + 1)).natDegree ≤ m + 1 := by
      rw [rossiInvDes, sum_range_succ, rossiEntry_succ_self]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
          (hE i (by simp at hi; lia)).trans (by lia)
      · rw [natDegree_neg]
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have := natDegree_X_le (R := ℝ)
        lia
    refine ⟨hS', fun i hi => ?_⟩
    rw [rossiEntry_succ]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hS' ?_))
    refine natDegree_mul_le.trans ?_
    have h1 : (1 + X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    have h2 : (∑ j ∈ range i, rossiEntry q (m + 1) j).natDegree ≤ m :=
      natDegree_sum_le_of_forall_le _ _ fun j hj => hE j (by simp at hj; lia)
    lia

/-- `S_{m+1}` has degree at most `m`. -/
theorem natDegree_rossiInvDes_le (q : ℝ) (m : ℕ) : (rossiInvDes q m).natDegree ≤ m :=
  (natDegree_rossi q m).1

/-- The top coefficient of `S_{m+1}` has sign `(-1) ^ m` (it is `(-1) ^ m q ^ (m (m + 1) / 2)`,
coming from the decreasing permutation). -/
theorem neg_one_pow_mul_coeff_rossiInvDes_pos {q : ℝ} (hq : 0 < q) (m : ℕ) :
    0 < (-1) ^ m * (rossiInvDes q m).coeff m := by
  induction m with
  | zero => simp [rossiInvDes_zero]
  | succ m ih =>
    have hz : ∀ i ∈ range (m + 1), (rossiEntry q (m + 1) i).coeff (m + 1) = 0 := fun i hi =>
      coeff_eq_zero_of_natDegree_lt
        (((natDegree_rossi q m).2 i (by simp at hi; lia)).trans_lt (by lia))
    rw [rossiInvDes, sum_range_succ, coeff_add, finsetSum_coeff, sum_eq_zero hz, zero_add,
      rossiEntry_succ_self, coeff_neg, coeff_C_mul, coeff_X_mul, pow_succ]
    have := pow_pos hq (m + 1)
    nlinarith

/-- For `q > 0` the polynomial `S_{m+1}` has degree exactly `m`. -/
theorem natDegree_rossiInvDes {q : ℝ} (hq : 0 < q) (m : ℕ) :
    (rossiInvDes q m).natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_rossiInvDes_le q m) fun h => by
    simpa [h] using neg_one_pow_mul_coeff_rossiInvDes_pos hq m

/-- The constant terms of the first-entry rows: only the entry of index `0` is nonzero. -/
theorem eval_zero_rossiEntry (q : ℝ) (m : ℕ) :
    ∀ i ≤ m, (rossiEntry q m i).eval 0 = if i = 0 then 1 else 0 := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by lia
    simp [rossiEntry_zero]
  | succ m ih =>
    have hS : (rossiInvDes q m).eval 0 = 1 := by
      rw [eval_rossiInvDes, sum_congr rfl fun i hi => ih i (by simp at hi; lia)]
      simp
    intro i hi
    rw [eval_rossiEntry_succ, hS, sum_congr rfl fun j hj => ih j (by simp at hj; lia)]
    rcases i with _ | i <;> simp

/-- The constant term: `S_{m+1}(0) = 1` (only the identity has no descent). -/
theorem eval_zero_rossiInvDes (q : ℝ) (m : ℕ) : (rossiInvDes q m).eval 0 = 1 := by
  rw [eval_rossiInvDes,
    sum_congr rfl fun i hi => eval_zero_rossiEntry q m i (by simp at hi; lia)]
  simp

/-! ### Strict interlacing of successive polynomials -/

private theorem mul_neg_of_signs {a b : ℝ} {k : ℕ} (ha : 0 < (-1) ^ k * a)
    (hb : 0 < (-1) ^ (k + 1) * b) : a * b < 0 := by
  rw [pow_succ] at hb
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] at ha hb <;> nlinarith

private theorem exists_gt_eval_pos {p : ℝ[X]} (hp : 0 < p.leadingCoeff) (a : ℝ) :
    ∃ R, a < R ∧ 0 < p.eval R := by
  have hlead : ∀ᶠ t : ℝ in Filter.atTop, 0 < p.leadingCoeff * t ^ p.natDegree := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact _root_.mul_pos hp (pow_pos ht _)
  have hpos := p.isEquivalent_atTop_lead.eventually_pos hlead
  obtain ⟨R, hR, hR'⟩ := ((Filter.eventually_gt_atTop a).and hpos).exists
  exact ⟨R, hR, hR'⟩

private theorem next_signs {q : ℝ} (hq : 0 < q) {m : ℕ} {r : Fin m → ℝ}
    (hrpos : ∀ i, 0 < r i) (hroot : ∀ i, (rossiInvDes q m).IsRoot (r i))
    (hprev : ∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * (rossiInvDes q (m - 1)).eval (r i))
    (i : Fin m) : 0 < (-1) ^ ((i : ℕ) + 1) * (rossiInvDes q (m + 1)).eval (r i) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.2; lia⟩
  have hU : 0 < (-1) ^ (i : ℕ) * (rossiInvDes q k).eval (r i) := hprev i
  have hne : (rossiInvDes q k).eval (r i) ≠ 0 := fun h0 => by simp [h0] at hU
  have h : (rossiInvDes q k).eval (r i) * (rossiInvDes q (k + 1 + 1)).eval (r i) < 0 :=
    rossiInvDes_eval_mul_neg hq (hrpos i) k (hroot i) hne
  rw [pow_succ]
  rcases neg_one_pow_eq_or ℝ (i : ℕ) with h1 | h1 <;> rw [h1] at hU ⊢ <;> nlinarith

/-- The inductive invariant: simple positive roots `r`, the gap signs of `S_{m+1}`, and the
alternating signs of `S_m` at the roots of `S_{m+1}`. -/
private def RootData (q : ℝ) (m : ℕ) : Prop :=
  ∃ r : Fin m → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, (rossiInvDes q m).IsRoot (r i)) ∧
    (∀ x : ℝ, ∀ k ≤ m, (∀ i : Fin m, ((i : ℕ) < k → r i < x) ∧ (k ≤ (i : ℕ) → x < r i)) →
      0 < (-1) ^ k * (rossiInvDes q m).eval x) ∧
    (∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * (rossiInvDes q (m - 1)).eval (r i)) ∧
    IsRealRootedIn (Set.Ioi 0) (rossiInvDes q m) ∧ (rossiInvDes q m).roots.Nodup ∧
    ∀ z, (rossiInvDes q m).IsRoot z → ∃ i, z = r i

private theorem rootData_zero (q : ℝ) : RootData q 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x k hk _ => ?_,
    fun i => i.elim0, ?_, ?_, fun z hz => ?_⟩
  · obtain rfl : k = 0 := by lia
    simp [rossiInvDes_zero]
  · rw [rossiInvDes_zero]
    exact IsRealRootedIn.one
  · simp [rossiInvDes_zero]
  · simp [rossiInvDes_zero] at hz

private theorem rootData_succ {q : ℝ} (hq : 0 < q) {m : ℕ} (h : RootData q m) :
    RootData q (m + 1) := by
  obtain ⟨r, hr, hrpos, hroot, hgap, hprev, -, -, -⟩ := h
  set T := rossiInvDes q (m + 1) with hT
  have hTr : ∀ i : Fin m, 0 < (-1) ^ ((i : ℕ) + 1) * T.eval (r i) :=
    next_signs hq hrpos hroot hprev
  have hlc : 0 < (C ((-1 : ℝ) ^ (m + 1)) * T).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hT, natDegree_rossiInvDes hq]
    exact neg_one_pow_mul_coeff_rossiInvDes_pos hq (m + 1)
  obtain ⟨R, hR, hRsign⟩ := exists_gt_eval_pos hlc (∑ i, |r i|)
  simp only [eval_mul, eval_C] at hRsign
  have hrR : ∀ i, r i < R := fun i => (le_abs_self _).trans_lt
    ((single_le_sum (fun j _ => abs_nonneg (r j)) (mem_univ i)).trans_lt hR)
  have hR0 : 0 < R := (sum_nonneg fun j _ => abs_nonneg (r j)).trans_lt hR
  set xs : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc r R : Fin (m + 1) → ℝ) with hxs
  have hxs_r : ∀ i : Fin m, xs i.castSucc.succ = r i := by simp [xs]
  have hsnoc_mono : StrictMono (Fin.snoc r R : Fin (m + 1) → ℝ) := by
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a => simpa using hrR a
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast a => simpa using hr (Fin.castSucc_lt_castSucc_iff.1 hab)
  have hxs_mono : StrictMono xs := by
    refine Fin.strictMono_cons.2 ⟨fun j => ?_, hsnoc_mono⟩
    induction j using Fin.lastCases with
    | last => simpa using hR0
    | cast a => simpa using hrpos a
  have hxs_sign : ∀ j : Fin (m + 2), 0 < (-1) ^ (j : ℕ) * T.eval (xs j) := by
    intro j
    induction j using Fin.cases with
    | zero => simp [xs, T, eval_zero_rossiInvDes]
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa [xs] using hRsign
      | cast i => simpa [xs] using hTr i
  have hsign : ∀ i : Fin (m + 1), T.eval (xs i.castSucc) * T.eval (xs i.succ) < 0 := fun i =>
    mul_neg_of_signs (hxs_sign i.castSucc) (by simpa using hxs_sign i.succ)
  have hT0 : T ≠ 0 := fun h0 => by simpa [h0] using hxs_sign 0
  obtain ⟨⟨-, hsplit, hnodup, hbounds⟩, ρ, hρmono, hρ, hall⟩ :=
    Polynomial.splits_nodup_ordered_roots_of_strict_sign_changes hT0
      (natDegree_rossiInvDes_le q (m + 1)) xs hxs_mono hsign
  have hρ0 : 0 < ρ 0 := by simpa [xs] using (hρ 0).1
  refine ⟨ρ, hρmono, fun i => hρ0.trans_le (hρmono.monotone (Fin.zero_le i)),
    fun i => (hρ i).2.2, ?_, ?_, ⟨hT0, hsplit, fun z hz => ?_⟩, hnodup,
    fun z hz => hall z ((mem_roots hT0).2 hz)⟩
  · intro x k hk hgap'
    by_contra hcon
    push Not at hcon
    have hkz := hxs_sign ⟨k, by lia⟩
    have hzgap : ∀ i : Fin (m + 1), ((i : ℕ) < k → ρ i < xs ⟨k, by lia⟩) ∧
        (k ≤ (i : ℕ) → xs ⟨k, by lia⟩ < ρ i) := fun i =>
      ⟨fun hik => (hρ i).2.1.trans_le (hxs_mono.monotone (by simp [Fin.le_iff_val_le_val]; lia)),
        fun hki => (hxs_mono.monotone (by simp [Fin.le_iff_val_le_val]; lia)).trans_lt (hρ i).1⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc
      ((continuous_const.mul T.continuous).continuousOn
        (s := Set.uIcc x (xs ⟨k, by lia⟩)))
      (Set.mem_uIcc.2 (Or.inl ⟨hcon, hkz.le⟩))
    have hTw : T.IsRoot w := by
      have h0 : (-1 : ℝ) ^ k * T.eval w = 0 := hw0
      simpa [IsRoot] using h0
    obtain ⟨i, rfl⟩ := hall w ((mem_roots hT0).2 hTw)
    have h1 := hgap' i
    have h2 := hzgap i
    rw [Set.mem_uIcc] at hw
    rcases lt_or_ge (i : ℕ) k with hik | hik
    · rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith [h1.1 hik, h2.1 hik]
    · rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith [h1.2 hik, h2.2 hik]
  · intro i
    change 0 < (-1) ^ (i : ℕ) * (rossiInvDes q m).eval (ρ i)
    refine hgap (ρ i) i (by have := i.2; lia) fun i' => ⟨fun hlt => ?_, fun hle => ?_⟩
    · rw [← hxs_r i']
      exact (hxs_mono.monotone (by simp [Fin.le_iff_val_le_val]; lia)).trans_lt (hρ i).1
    · rw [← hxs_r i']
      exact (hρ i).2.1.trans_le (hxs_mono.monotone (by simp [Fin.le_iff_val_le_val]; lia))
  · simpa [xs] using (hbounds z hz).1

private theorem rootData (q : ℝ) (hq : 0 < q) (m : ℕ) : RootData q m := by
  induction m with
  | zero => exact rootData_zero q
  | succ m ih => exact rootData_succ hq ih

/-- **Strict interlacing.** For `q > 0` the polynomial `S_{m+1}` has `m` simple positive roots
`r 0 < ⋯ < r (m - 1)`; the previous polynomial `S_m` alternates in sign at them starting
positive, and the next one `S_{m+2}` alternates starting negative. -/
theorem exists_roots_rossiInvDes {q : ℝ} (hq : 0 < q) (m : ℕ) :
    ∃ r : Fin m → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, (rossiInvDes q m).IsRoot (r i)) ∧
      (∀ z, (rossiInvDes q m).IsRoot z → ∃ i, z = r i) ∧
      (∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * (rossiInvDes q (m - 1)).eval (r i)) ∧
      ∀ i : Fin m, 0 < (-1) ^ ((i : ℕ) + 1) * (rossiInvDes q (m + 1)).eval (r i) := by
  obtain ⟨r, hr, hrpos, hroot, -, hprev, -, -, hall⟩ := rootData q hq m
  exact ⟨r, hr, hrpos, hroot, hall, hprev, next_signs hq hrpos hroot hprev⟩

/-- For `q > 0`, Rossi's descent–inversion polynomial has only simple positive real roots. -/
theorem rossiInvDes_isRealRootedIn {q : ℝ} (hq : 0 < q) (m : ℕ) :
    IsRealRootedIn (Set.Ioi 0) (rossiInvDes q m) ∧ (rossiInvDes q m).roots.Nodup := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := rootData q hq m
  exact ⟨h1, h2⟩

/-! ### The amplitude bound -/

/-- The coefficients `e_i(p, p ^ 2, …, p ^ N)` with `p = q⁻¹`, through the recursion
`∏_{j ≤ N+1} (1 + p ^ j z) = (1 + p z) ∏_{j ≤ N} (1 + p ^ j (p z))`. -/
private def ampCoeff (q : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | _ + 1, 0 => 1
  | N + 1, i + 1 => (q ^ (i + 1))⁻¹ * (ampCoeff q N (i + 1) + ampCoeff q N i)

private theorem ampCoeff_eq_zero (q : ℝ) : ∀ N i, N < i → ampCoeff q N i = 0
  | 0, i, h => by simp [ampCoeff, show i ≠ 0 by lia]
  | _ + 1, 0, h => by lia
  | N + 1, i + 1, h => by
    rw [ampCoeff, ampCoeff_eq_zero q N (i + 1) (by lia), ampCoeff_eq_zero q N i (by lia)]
    simp

private theorem ampCoeff_zero_right (q : ℝ) (N : ℕ) : ampCoeff q N 0 = 1 := by
  cases N <;> simp [ampCoeff]

/-- Recovering a row from its successor: `(1 + y) v_{N,i} = p ^ i v_{N+1,i} - p ^ (i+1)
v_{N+1,i+1}`. -/
private theorem rossiEntry_backward {q y : ℝ} (hq : q ≠ 0) (N i : ℕ) :
    (1 + y) * (rossiEntry q N i).eval y = (q ^ i)⁻¹ * (rossiEntry q (N + 1) i).eval y -
      (q ^ (i + 1))⁻¹ * (rossiEntry q (N + 1) (i + 1)).eval y := by
  rw [eval_rossiEntry_succ, eval_rossiEntry_succ, inv_mul_cancel_left₀ (pow_ne_zero _ hq),
    inv_mul_cancel_left₀ (pow_ne_zero _ hq), sum_range_succ]
  ring

/-- Iterating the backward relation at index zero:
`(1 + y) ^ N = ∑_i (-1) ^ i c_i v_{N+1,i}`. -/
private theorem amp_identity {q y : ℝ} (hq : q ≠ 0) (N : ℕ) :
    ∑ i ∈ range (N + 1), (-1) ^ i * ampCoeff q N i * (rossiEntry q N i).eval y =
      (1 + y) ^ N := by
  induction N with
  | zero => simp [ampCoeff, rossiEntry_zero]
  | succ N ih =>
    have hA (f : ℕ → ℝ) (hf : f (N + 1) = 0) :
        ∑ i ∈ range (N + 1), f i = ∑ i ∈ range (N + 1), f (i + 1) + f 0 := by
      rw [sum_range_succ' f N, sum_range_succ (fun i => f (i + 1)) N, hf, add_zero]
    have hterm : ∀ i ∈ range (N + 1),
        (-1) ^ i * ampCoeff q N i * (rossiEntry q N i).eval y * (1 + y) =
          (-1) ^ i * ampCoeff q N i * ((q ^ i)⁻¹ * (rossiEntry q (N + 1) i).eval y) -
            (-1) ^ i * ampCoeff q N i *
              ((q ^ (i + 1))⁻¹ * (rossiEntry q (N + 1) (i + 1)).eval y) := fun i _ => by
      rw [mul_assoc _ _ (1 + y), mul_comm _ (1 + y), rossiEntry_backward hq]
      ring
    rw [pow_succ, ← ih, sum_mul, sum_congr rfl hterm, sum_sub_distrib,
      hA (fun i => (-1) ^ i * ampCoeff q N i * ((q ^ i)⁻¹ * (rossiEntry q (N + 1) i).eval y))
        (by simp [ampCoeff_eq_zero q N (N + 1) (by lia)]),
      sum_range_succ' _ (N + 1)]
    have hL : ∀ i ∈ range (N + 1),
        (-1) ^ (i + 1) * ampCoeff q (N + 1) (i + 1) * (rossiEntry q (N + 1) (i + 1)).eval y =
          (-1) ^ (i + 1) * ampCoeff q N (i + 1) *
              ((q ^ (i + 1))⁻¹ * (rossiEntry q (N + 1) (i + 1)).eval y) -
            (-1) ^ i * ampCoeff q N i *
              ((q ^ (i + 1))⁻¹ * (rossiEntry q (N + 1) (i + 1)).eval y) := fun i _ => by
      simp only [ampCoeff]
      ring
    rw [sum_congr rfl hL, sum_sub_distrib]
    simp only [pow_zero, ampCoeff_zero_right, inv_one, one_mul]
    ring

private theorem ampCoeff_nonneg {q : ℝ} (hq : 0 < q) : ∀ N i, 0 ≤ ampCoeff q N i
  | 0, i => by
    unfold ampCoeff
    split_ifs <;> norm_num
  | _ + 1, 0 => by simp [ampCoeff]
  | N + 1, i + 1 => by
    rw [ampCoeff]
    exact mul_nonneg (inv_nonneg.2 (pow_pos hq _).le)
      (add_nonneg (ampCoeff_nonneg hq N _) (ampCoeff_nonneg hq N _))

/-- The bound `∏_{j ≤ i} (q ^ j - 1)⁻¹`. -/
private def ampBound (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => ampBound q i / (q ^ (i + 1) - 1)

private theorem ampBound_nonneg {q : ℝ} (hq : 1 < q) : ∀ i, 0 ≤ ampBound q i
  | 0 => zero_le_one
  | i + 1 => div_nonneg (ampBound_nonneg hq i) (sub_nonneg.2 (one_le_pow₀ hq.le))

/-- `e_i(p, …, p ^ N) ≤ e_i(p, p ^ 2, …) = ∏_{j ≤ i} (q ^ j - 1)⁻¹`. -/
private theorem ampCoeff_le_ampBound {q : ℝ} (hq : 1 < q) :
    ∀ N i, ampCoeff q N i ≤ ampBound q i
  | 0, i => by
    unfold ampCoeff
    split_ifs with h
    · subst h
      exact le_rfl
    · exact ampBound_nonneg hq i
  | _ + 1, 0 => by simp [ampCoeff, ampBound]
  | N + 1, i + 1 => by
    have hQ : 1 < q ^ (i + 1) := one_lt_pow₀ hq (by lia)
    have hQ0 : q ^ (i + 1) ≠ 0 := by positivity
    have hQ1 : q ^ (i + 1) - 1 ≠ 0 := (sub_pos.2 hQ).ne'
    have key : (q ^ (i + 1))⁻¹ * (ampBound q (i + 1) + ampBound q i) = ampBound q (i + 1) := by
      simp only [ampBound]
      field_simp
      ring
    rw [ampCoeff, ← key]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (ampCoeff_le_ampBound hq N (i + 1)) (ampCoeff_le_ampBound hq N i))
      (inv_nonneg.2 (by positivity))

private theorem ampBound_even_le_one {q : ℝ} (hq : 1 < q) (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1)) :
    ∀ l, ampBound q (2 * l) ≤ 1
  | 0 => le_rfl
  | l + 1 => by
    have h1 : q - 1 ≤ q ^ (2 * l + 1) - 1 := by
      have := le_self_pow₀ hq.le (by lia : 2 * l + 1 ≠ 0)
      linarith
    have h2 : q ^ 2 - 1 ≤ q ^ (2 * l + 1 + 1) - 1 := by
      have := pow_le_pow_right₀ hq.le (by lia : 2 ≤ 2 * l + 1 + 1)
      linarith
    have hprod : 1 ≤ (q ^ (2 * l + 1) - 1) * (q ^ (2 * l + 1 + 1) - 1) :=
      hq2.trans (mul_le_mul h1 h2 (by nlinarith) (by linarith))
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, ampBound, ampBound, div_div]
    exact (div_le_self (ampBound_nonneg hq _) hprod).trans (ampBound_even_le_one hq hq2 l)

/-- **Amplitude bound.** For `q > 1` with `(q - 1) (q ^ 2 - 1) ≥ 1`, if all entries of the row
`v_{N+1,·}(y)` are nonnegative then `S_{N+1}(y) ≥ (1 + y) ^ N`. -/
theorem one_add_pow_le_eval_rossiInvDes {q y : ℝ} (hq : 1 < q)
    (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1)) (N : ℕ)
    (hnn : ∀ i ≤ N, 0 ≤ (rossiEntry q N i).eval y) :
    (1 + y) ^ N ≤ (rossiInvDes q N).eval y := by
  rw [← amp_identity (y := y) (by linarith : (0 : ℝ) < q).ne' N, eval_rossiInvDes]
  refine sum_le_sum fun i hi => ?_
  have ha := hnn i (by simp at hi; lia)
  have hc := ampCoeff_nonneg (by linarith : (0 : ℝ) < q) N i
  rcases Nat.even_or_odd i with ⟨l, rfl⟩ | ho
  · have hle : ampCoeff q N (l + l) ≤ 1 := (ampCoeff_le_ampBound hq N _).trans
      (by simpa [two_mul] using ampBound_even_le_one hq hq2 l)
    rw [Even.neg_one_pow ⟨l, rfl⟩, one_mul]
    nlinarith
  · rw [ho.neg_one_pow]
    nlinarith

/-- At a positive root of `S_{k+2}` where `S_{k+1} < 0`, the amplitude bound gives
`(1 + y) S_{k+3}(y) > 1`. -/
theorem one_lt_mul_eval_rossiInvDes_of_root {q y : ℝ} (hq : 1 < q)
    (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1)) (hy : 0 < y) (k : ℕ)
    (hroot : (rossiInvDes q (k + 1)).eval y = 0) (hneg : (rossiInvDes q k).eval y < 0) :
    1 < (1 + y) * (rossiInvDes q (k + 2)).eval y := by
  have hamp := one_add_pow_le_eval_rossiInvDes hq hq2 (k + 2) fun j hj =>
    rossiEntry_eval_nonneg_of_root (by linarith) hy k hroot hneg hj
  have h1 : 1 < (1 + y) ^ (k + 2 + 1) := one_lt_pow₀ (by linarith) (by lia)
  rw [pow_succ] at h1
  nlinarith

/-! ### Rossi's characteristic polynomial -/

/-- Rossi's polynomial
`χ_n(q;t) = t ^ n - ∑_{σ ∈ S_n} q ^ inv σ (t - 1) ^ des σ t ^ (n - 1 - des σ)`.  Writing
`S_n(y) = ∑_k c_k y ^ k` (so `c_k = (-1) ^ k ∑_{des σ = k} q ^ inv σ`), the sum is
`∑_k c_k (1 - t) ^ k t ^ (n - 1 - k)`. -/
def rossiChi (q : ℝ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ k ∈ range n, C ((rossiInvDes q (n - 1)).coeff k) * (1 - X) ^ k * X ^ (n - 1 - k)

/-- The quotient `χ_n(q;t) / (t - 1)`. -/
def rossiChiQuot (q : ℝ) (n : ℕ) : ℝ[X] :=
  rossiChi q n /ₘ (X - C 1)

private theorem natDegree_rossiChi_sum_le (q : ℝ) (n : ℕ) :
    (∑ k ∈ range n, C ((rossiInvDes q (n - 1)).coeff k) * (1 - X) ^ k *
      X ^ (n - 1 - k)).natDegree ≤ n - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k < n := by simpa using hk
  refine natDegree_mul_le.trans ?_
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h2 : ((1 - X : ℝ[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k h1)
  have h3 := natDegree_C_mul_le ((rossiInvDes q (n - 1)).coeff k) ((1 - X : ℝ[X]) ^ k)
  have h4 : (X ^ (n - 1 - k) : ℝ[X]).natDegree ≤ n - 1 - k := natDegree_X_pow_le _
  lia

/-- `χ_n(q;t)` is monic. -/
theorem rossiChi_monic (q : ℝ) {n : ℕ} (hn : 1 ≤ n) : (rossiChi q n).Monic :=
  (monic_X_pow n).sub_of_left (degree_lt_degree (by
    rw [natDegree_X_pow]
    exact (natDegree_rossiChi_sum_le q n).trans_lt (by lia)))

/-- Evaluation of `χ_n(q;t)` through `S_n` at `y = (1 - t) / t`. -/
theorem eval_rossiChi {q t : ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : t ≠ 0) :
    (rossiChi q n).eval t =
      t ^ n - t ^ (n - 1) * (rossiInvDes q (n - 1)).eval ((1 - t) / t) := by
  rw [eval_eq_sum_range' (n := n) ((natDegree_rossiInvDes_le q (n - 1)).trans_lt (by lia)),
    mul_sum]
  simp only [rossiChi, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, eval_one]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - 1 := by simp at hk; lia
  have ht' : t ^ (n - 1) = t ^ (n - 1 - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
  rw [ht', div_pow]
  field_simp

/-- `χ_n(q;0)` is minus the top coefficient of `S_n`. -/
theorem eval_zero_rossiChi (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (rossiChi q n).eval 0 = -(rossiInvDes q (n - 1)).coeff (n - 1) := by
  simp only [rossiChi, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, eval_one,
    sub_zero, one_pow, mul_one]
  rw [sum_eq_single (n - 1)]
  · simp [zero_pow (by lia : n ≠ 0)]
  · intro k hk hne
    simp only [mem_range] at hk
    rw [zero_pow (by lia)]
    ring
  · intro h
    simp at h
    lia

/-- `t = 1` is a root of `χ_n(q;t)`. -/
theorem eval_one_rossiChi (q : ℝ) {n : ℕ} (hn : 1 ≤ n) : (rossiChi q n).eval 1 = 0 := by
  simp only [rossiChi, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, eval_one,
    sub_self, one_pow, mul_one]
  rw [sum_eq_single 0]
  · simp [coeff_zero_eq_eval_zero, eval_zero_rossiInvDes]
  · intro k hk hne
    rw [zero_pow hne]
    ring
  · intro h
    simp at h
    lia

/-- `χ_n(q;t) = (t - 1) * rossiChiQuot q n`. -/
theorem X_sub_C_one_mul_rossiChiQuot (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (X - C 1) * rossiChiQuot q n = rossiChi q n :=
  mul_divByMonic_eq_iff_isRoot.2 (eval_one_rossiChi q hn)

/-- The quotient `χ_n(q;t) / (t - 1)` is monic. -/
theorem rossiChiQuot_monic (q : ℝ) {n : ℕ} (hn : 1 ≤ n) : (rossiChiQuot q n).Monic :=
  (monic_X_sub_C 1).of_mul_monic_left (by
    rw [X_sub_C_one_mul_rossiChiQuot q hn]
    exact rossiChi_monic q hn)

/-- The quotient `χ_n(q;t) / (t - 1)` has degree at most `n - 1`. -/
theorem natDegree_rossiChiQuot_le (q : ℝ) (n : ℕ) : (rossiChiQuot q n).natDegree ≤ n - 1 := by
  rw [rossiChiQuot, natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C]
  have : (rossiChi q n).natDegree ≤ n := (natDegree_sub_le _ _).trans
    (max_le (natDegree_X_pow_le n) ((natDegree_rossiChi_sum_le q n).trans (Nat.sub_le n 1)))
  lia

/-- Decreasing sample points with alternating signs determine all the roots. -/
private theorem isRealRootedIn_of_strictAnti_signs {p : ℝ[X]} {K : ℕ} (hdeg : p.natDegree ≤ K)
    (s : Fin (K + 1) → ℝ) (hs : StrictAnti s)
    (hsign : ∀ j : Fin (K + 1), 0 < (-1) ^ (j : ℕ) * p.eval (s j)) :
    IsRealRootedIn (Set.Ioi (s (Fin.last K))) p ∧ p.roots.Nodup := by
  have hp : p ≠ 0 := fun h => by simpa [h] using hsign 0
  have hx : StrictMono fun i : Fin (K + 1) => s i.rev := fun a b hab =>
    hs (Fin.rev_lt_rev.2 hab)
  obtain ⟨-, hsplit, hnodup, hbounds⟩ :=
    Polynomial.splits_nodup_roots_of_strict_sign_changes hp hdeg (fun i => s i.rev) hx
      fun i : Fin K => by
        have h1 := hsign i.rev.castSucc
        have h2 := hsign i.rev.succ
        simp only [Fin.rev_castSucc, Fin.rev_succ]
        rw [mul_comm]
        exact mul_neg_of_signs (by simpa using h1) (by simpa using h2)
  exact ⟨⟨hp, hsplit, fun z hz => by simpa using (hbounds z hz).1⟩, hnodup⟩

/-- The signs of `(1 + y) S_{m+2}(y) - 1` at the roots of `S_{m+1}` alternate, provided
`(1 + y) S_{m+2}(y) > 1` at those roots where `S_m(y) < 0`; the other signs are automatic. -/
theorem rossiInvDes_sample_signs_of_bound {q : ℝ} {m : ℕ} {r : Fin m → ℝ}
    (hrpos : ∀ i, 0 < r i)
    (hprev : ∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * (rossiInvDes q (m - 1)).eval (r i))
    (hnext : ∀ i : Fin m, 0 < (-1) ^ ((i : ℕ) + 1) * (rossiInvDes q (m + 1)).eval (r i))
    (hbound : ∀ i : Fin m, (rossiInvDes q (m - 1)).eval (r i) < 0 →
      1 < (1 + r i) * (rossiInvDes q (m + 1)).eval (r i))
    (i : Fin m) :
    0 < (-1) ^ ((i : ℕ) + 1) * ((1 + r i) * (rossiInvDes q (m + 1)).eval (r i) - 1) := by
  have hy := hrpos i
  have h1 := hnext i
  rw [pow_succ] at h1 ⊢
  rcases Nat.even_or_odd (i : ℕ) with he | ho
  · rw [he.neg_one_pow] at h1 ⊢
    have h := _root_.mul_pos (by linarith : (0 : ℝ) < 1 + r i) (by linarith :
      0 < -(rossiInvDes q (m + 1)).eval (r i))
    nlinarith
  · rw [ho.neg_one_pow] at h1 ⊢
    have h0 : 0 < -1 * (rossiInvDes q (m - 1)).eval (r i) := by
      have := hprev i
      rwa [ho.neg_one_pow] at this
    have h2 := hbound i (by linarith)
    linarith

/-- At `t = 1 / (1 + y)` with `y > 0`, the quotient `χ_{m+2}(q;t) / (t - 1)` has the sign of
`(1 + y) S_{m+2}(y) - 1`. -/
theorem rossiChiQuot_eval_inv_pos {q y ε : ℝ} (hy : 0 < y) (m : ℕ)
    (h : 0 < ε * ((1 + y) * (rossiInvDes q (m + 1)).eval y - 1)) :
    0 < ε * (rossiChiQuot q (m + 2)).eval (1 + y)⁻¹ := by
  set τ := (1 + y)⁻¹ with hτ
  have hτpos : 0 < τ := inv_pos.2 (by linarith)
  have hfac : (rossiChi q (m + 2)).eval τ = (τ - 1) * (rossiChiQuot q (m + 2)).eval τ := by
    rw [← X_sub_C_one_mul_rossiChiQuot q (by lia : 1 ≤ m + 2)]
    simp
  have h1 : (1 - τ) / τ = y := by
    simp only [hτ]
    field_simp
    ring
  have hchi := eval_rossiChi (q := q) (by lia : 1 ≤ m + 2) hτpos.ne'
  rw [h1, hfac, show m + 2 - 1 = m + 1 by lia] at hchi
  have hτ1 : τ * (1 + y) = 1 := by
    simp only [hτ]
    field_simp
  have hpow : τ ^ (m + 1) = τ ^ (m + 2) * (1 + y) := by
    rw [show m + 2 = m + 1 + 1 from rfl, pow_succ]
    linear_combination (-(τ ^ (m + 1))) * hτ1
  rw [hpow] at hchi
  have key : (1 - τ) * (ε * (rossiChiQuot q (m + 2)).eval τ) =
      τ ^ (m + 2) * (ε * ((1 + y) * (rossiInvDes q (m + 1)).eval y - 1)) := by
    linear_combination (-ε) * hchi
  have hprod : 0 < (1 - τ) * (ε * (rossiChiQuot q (m + 2)).eval τ) := by
    rw [key]
    exact _root_.mul_pos (pow_pos hτpos _) h
  exact pos_of_mul_pos_right hprod (by linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + y)])

/-- The sign of `χ_{m+2}(q;t) / (t - 1)` at `t = 0` is `(-1) ^ (m + 1)`. -/
theorem neg_one_pow_mul_eval_zero_rossiChiQuot_pos {q : ℝ} (hq : 0 < q) (m : ℕ) :
    0 < (-1) ^ (m + 1) * (rossiChiQuot q (m + 2)).eval 0 := by
  have h := eval_zero_rossiChi q (by lia : 1 ≤ m + 2)
  rw [← X_sub_C_one_mul_rossiChiQuot q (by lia : 1 ≤ m + 2),
    show m + 2 - 1 = m + 1 by lia] at h
  have : (rossiChiQuot q (m + 2)).eval 0 = (rossiInvDes q (m + 1)).coeff (m + 1) := by
    simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at h
    linarith
  rw [this]
  exact neg_one_pow_mul_coeff_rossiInvDes_pos hq (m + 1)

/-- A monic polynomial of degree at most `K + 1` with alternating signs at decreasing points
`1 ≥ τ 0 > ⋯ > τ (K - 1) > 0` (negative at `τ 0`) and the matching sign at `0` has only simple
positive roots. -/
theorem isRealRootedIn_Ioi_zero_of_samples {g : ℝ[X]} (hg : g.Monic) {K : ℕ}
    (hdeg : g.natDegree ≤ K + 1) (τ : Fin K → ℝ) (hanti : StrictAnti τ)
    (hpos : ∀ i, 0 < τ i) (hle : ∀ i, τ i ≤ 1)
    (hsign : ∀ i : Fin K, 0 < (-1) ^ ((i : ℕ) + 1) * g.eval (τ i))
    (h0 : 0 < (-1) ^ (K + 1) * g.eval 0) :
    IsRealRootedIn (Set.Ioi 0) g ∧ g.roots.Nodup := by
  obtain ⟨R, hR1, hRpos⟩ := exists_gt_eval_pos (by rw [hg.leadingCoeff]; exact one_pos) 1
  set s : Fin (K + 2) → ℝ := Fin.cons R (Fin.snoc τ 0 : Fin (K + 1) → ℝ) with hs
  have hsnoc_anti : StrictAnti (Fin.snoc τ 0 : Fin (K + 1) → ℝ) := by
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a => simpa using hpos a
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast a => simpa using hanti (Fin.castSucc_lt_castSucc_iff.1 hab)
  have hsnoc_lt (j : Fin (K + 1)) : (Fin.snoc τ 0 : Fin (K + 1) → ℝ) j < R := by
    induction j using Fin.lastCases with
    | last => simpa using (by linarith : (0 : ℝ) < R)
    | cast a => simpa using (hle a).trans_lt hR1
  have hsanti : StrictAnti s := by
    intro a b hab
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b =>
      induction a using Fin.cases with
      | zero => simpa [s] using hsnoc_lt b
      | succ a => simpa [s] using hsnoc_anti (Fin.succ_lt_succ_iff.1 hab)
  have hssign : ∀ j : Fin (K + 2), 0 < (-1) ^ (j : ℕ) * g.eval (s j) := by
    intro j
    induction j using Fin.cases with
    | zero => simpa [s] using hRpos
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa [s] using h0
      | cast i => simpa [s] using hsign i
  obtain ⟨h1, h2⟩ := isRealRootedIn_of_strictAnti_signs (K := K + 1) hdeg s hsanti hssign
  have hlast : s (Fin.last (K + 1)) = 0 := by simp [s, ← Fin.succ_last]
  rw [hlast] at h1
  exact ⟨h1, h2⟩

/-- **Rossi's Conjecture 9.7 for `(q - 1) (q ^ 2 - 1) ≥ 1`.**  For real `q > 1` with
`(q - 1) (q ^ 2 - 1) ≥ 1` (that is, `q ≥ (1 + √5) / 2`) and `n ≥ 2`, the polynomial
`χ_n(q;t) / (t - 1)` has only simple positive real roots. -/
theorem rossiChiQuot_isRealRootedIn {q : ℝ} (hq : 1 < q) (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1))
    {n : ℕ} (hn : 2 ≤ n) :
    IsRealRootedIn (Set.Ioi 0) (rossiChiQuot q n) ∧ (rossiChiQuot q n).roots.Nodup := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  have hq0 : 0 < q := by linarith
  obtain ⟨r, hr, hrpos, hroot, -, hprev, hnext⟩ := exists_roots_rossiInvDes hq0 m
  have hF := rossiInvDes_sample_signs_of_bound hrpos hprev hnext fun i hneg => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.2; lia⟩
    exact one_lt_mul_eval_rossiInvDes_of_root hq hq2 (hrpos i) k (hroot i) hneg
  exact isRealRootedIn_Ioi_zero_of_samples (rossiChiQuot_monic q (by lia))
    ((natDegree_rossiChiQuot_le q (m + 2)).trans (by lia)) (fun i => (1 + r i)⁻¹)
    (fun a b hab => (inv_lt_inv₀ (by linarith [hrpos b]) (by linarith [hrpos a])).2
      (by linarith [hr hab]))
    (fun i => inv_pos.2 (by linarith [hrpos i]))
    (fun i => (inv_lt_one_of_one_lt₀ (by linarith [hrpos i])).le)
    (fun i => rossiChiQuot_eval_inv_pos (hrpos i) m (hF i))
    (neg_one_pow_mul_eval_zero_rossiChiQuot_pos hq0 m)

/-- Consequently `χ_n(q;t)` itself has only simple positive real roots in this range. -/
theorem rossiChi_isRealRootedIn {q : ℝ} (hq : 1 < q) (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1))
    {n : ℕ} (hn : 2 ≤ n) : IsRealRootedIn (Set.Ioi 0) (rossiChi q n) := by
  rw [← X_sub_C_one_mul_rossiChiQuot q (by lia : 1 ≤ n)]
  exact (IsRealRootedIn.X_sub_C (Set.mem_Ioi.2 one_pos)).mul
    (rossiChiQuot_isRealRootedIn hq hq2 hn).1

end RealRooted
