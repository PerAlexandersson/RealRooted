module

public import RealRooted.CombinatorialExamples.SubsequenceCounts.Basic
public import RealRooted.CoefficientShape
import Mathlib.Tactic

/-!
# Log-concavity of distinct subsequence counts

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.

Source: `Papers/arxiv_2608_22147/LogConcavity.lean`.
Vincent Vatter, *Log-concavity of subsequence counts of words*, arXiv:2608.22147.
The first-letter weighted-average proof establishes Chase's inequality;
the final theorems use RealRooted's existing coefficient-shape predicates.
-/

@[expose] public section

namespace List

/-! ### 1. Consecutive Subsequence Ratios and the Weighted-Average Formula -/

section SubseqRatio

variable {α : Type*}

/-- The consecutive subsequence count ratio $\rho_k(w) = \binom{w}{k} / \binom{w}{k - 1}$ in
$\mathbb{Q}$, guarded to equal $0$ when $k = 0$ or when the numerator $\binom{w}{k}$ is $0$. -/
noncomputable def subseqRatio (w : List α) (k : ℕ) : ℚ :=
  if k = 0 ∨ w.subseqCount k = 0 then 0
  else (w.subseqCount k : ℚ) / (w.subseqCount (k - 1) : ℚ)

/-- Definitional equation for `List.subseqRatio`. -/
lemma subseqRatio_def (w : List α) (k : ℕ) :
    w.subseqRatio k =
      if k = 0 ∨ w.subseqCount k = 0 then 0
      else (w.subseqCount k : ℚ) / (w.subseqCount (k - 1) : ℚ) := rfl

@[simp, grind =]
theorem subseqRatio_zero (w : List α) : w.subseqRatio 0 = 0 := by
  simp [subseqRatio]

/-- Whenever the numerator $\binom{w}{k}$ vanishes, $\rho_k(w) = 0$. -/
theorem subseqRatio_eq_zero_of_subseqCount_eq_zero {w : List α} {k : ℕ}
    (h : w.subseqCount k = 0) : w.subseqRatio k = 0 := by
  simp [subseqRatio, h]

@[simp, grind =]
theorem subseqRatio_nil (k : ℕ) : ([] : List α).subseqRatio k = 0 := by
  cases k with
  | zero => exact subseqRatio_zero []
  | succ m => exact subseqRatio_eq_zero_of_subseqCount_eq_zero (subseqCount_nil_succ m)

/-- For $k > |w|$, the ratio $\rho_k(w)$ vanishes. -/
theorem subseqRatio_eq_zero_of_length_lt {w : List α} {k : ℕ} (hk : w.length < k) :
    w.subseqRatio k = 0 :=
  subseqRatio_eq_zero_of_subseqCount_eq_zero (subseqCount_eq_zero_of_length_lt hk)

/-- Whenever `subseqRatio` enters its quotient branch ($k \ne 0$ and $\binom{w}{k} \ne 0$), the
denominator $\binom{w}{k - 1}$ is strictly positive, certifying absence of division by zero. -/
theorem subseqRatio_denom_pos {w : List α} {k : ℕ}
    (h : ¬ (k = 0 ∨ w.subseqCount k = 0)) : 0 < w.subseqCount (k - 1) := by
  push Not at h
  exact subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) (Nat.pos_of_ne_zero h.2)

/-- Quotient evaluation of $\rho_k(w)$ for $k \ge 1$ with positive numerator $\binom{w}{k} > 0$. -/
theorem subseqRatio_of_pos {w : List α} {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < w.subseqCount k) :
    w.subseqRatio k = (w.subseqCount k : ℚ) / (w.subseqCount (k - 1) : ℚ) := by
  rw [subseqRatio_def]
  refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
  rintro (rfl | hz)
  · lia
  · exact hpos.ne' hz

/-- Every subsequence count ratio $\rho_k(w)$ is nonnegative. -/
theorem subseqRatio_nonneg (w : List α) (k : ℕ) : 0 ≤ w.subseqRatio k := by
  rw [subseqRatio_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Strict positivity characterization: $\rho_k(w) > 0$ iff $1 \le k$ and $\binom{w}{k} > 0$. -/
theorem subseqRatio_pos_iff {w : List α} {k : ℕ} :
    0 < w.subseqRatio k ↔ 1 ≤ k ∧ 0 < w.subseqCount k := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hpos⟩ ↦ ?_⟩
  · refine ⟨Nat.pos_of_ne_zero fun hk0 ↦ ?_, Nat.pos_of_ne_zero fun hz ↦ ?_⟩
    · subst hk0
      exact h.ne' (subseqRatio_zero w)
    · exact h.ne' (subseqRatio_eq_zero_of_subseqCount_eq_zero hz)
  · have hprev : 0 < w.subseqCount (k - 1) :=
      subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) hpos
    rw [subseqRatio_of_pos hk hpos]
    positivity

/-- Vanishing characterization: $\rho_k(w) = 0$ iff $k = 0$ or $\binom{w}{k} = 0$. -/
theorem subseqRatio_eq_zero_iff {w : List α} {k : ℕ} :
    w.subseqRatio k = 0 ↔ k = 0 ∨ w.subseqCount k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hpos : 0 < w.subseqRatio k :=
      subseqRatio_pos_iff.mpr ⟨by lia, Nat.pos_of_ne_zero hne.2⟩
    exact hpos.ne' h
  · rcases h with rfl | hz
    · exact subseqRatio_zero w
    · exact subseqRatio_eq_zero_of_subseqCount_eq_zero hz

/-- Multiplicative clearing identity $\binom{w}{k} = \binom{w}{k - 1} \rho_k(w)$ in $\mathbb{Q}$
for every $k \ge 1$ (holding unconditionally whether $\binom{w}{k}$ is zero or positive). -/
theorem subseqCount_cast_eq_mul_subseqRatio {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    (w.subseqCount k : ℚ) = (w.subseqCount (k - 1) : ℚ) * w.subseqRatio k := by
  rcases Nat.eq_zero_or_pos (w.subseqCount k) with hz | hpos
  · rw [hz, subseqRatio_eq_zero_of_subseqCount_eq_zero hz]
    simp
  · have hprev : (w.subseqCount (k - 1) : ℚ) ≠ 0 := by
      exact_mod_cast (subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) hpos).ne'
    rw [subseqRatio_of_pos hk hpos, mul_div_cancel₀ _ hprev]

/-- At $k = 1$, $\rho_1(w)$ counts the distinct letters occurring in $w$. -/
@[simp, grind =]
theorem subseqRatio_one (w : List α) :
    w.subseqRatio 1 = (w.alphabetFinset.card : ℚ) := by
  have h := subseqCount_cast_eq_mul_subseqRatio (w := w) (k := 1) le_rfl
  simpa using h.symm

/-- Reversing a word preserves $\rho_k$. -/
@[simp, grind =]
theorem subseqRatio_reverse (w : List α) (k : ℕ) :
    w.reverse.subseqRatio k = w.subseqRatio k := by
  simp only [subseqRatio_def, subseqCount_reverse]

/-- For every word $w$ and every $k \ge 1$, the log-concavity inequality
$\binom{w}{k - 1} \binom{w}{k + 1} \le \binom{w}{k}^2$ is equivalent to the ratio inequality
$\rho_{k + 1}(w) \le \rho_k(w)$. -/
theorem subseqCount_mul_le_sq_iff_subseqRatio_le {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    w.subseqCount (k - 1) * w.subseqCount (k + 1) ≤ w.subseqCount k ^ 2 ↔
      w.subseqRatio (k + 1) ≤ w.subseqRatio k := by
  rcases Nat.eq_zero_or_pos (w.subseqCount k) with hk0 | hkpos
  · have hk1 : w.subseqCount (k + 1) = 0 := by
      by_contra hne
      exact absurd (subseqCount_pos_of_le_of_pos (Nat.le_succ k) (Nat.pos_of_ne_zero hne))
        (by simp [hk0])
    simp [hk0, hk1, subseqRatio_eq_zero_of_subseqCount_eq_zero]
  · rcases Nat.eq_zero_or_pos (w.subseqCount (k + 1)) with hk1_0 | hk1_pos
    · rw [hk1_0, mul_zero, subseqRatio_eq_zero_of_subseqCount_eq_zero hk1_0]
      exact ⟨fun _ ↦ subseqRatio_nonneg w k, fun _ ↦ Nat.zero_le _⟩
    · have hprev_pos : 0 < w.subseqCount (k - 1) :=
        subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) hkpos
      have hkpos_q : (0 : ℚ) < (w.subseqCount k : ℚ) := by exact_mod_cast hkpos
      have hprev_q : (0 : ℚ) < (w.subseqCount (k - 1) : ℚ) := by exact_mod_cast hprev_pos
      rw [subseqRatio_of_pos (by lia) hk1_pos, Nat.add_sub_cancel,
        subseqRatio_of_pos hk hkpos, div_le_div_iff₀ hkpos_q hprev_q,
        mul_comm (w.subseqCount (k + 1) : ℚ), ← sq]
      exact_mod_cast Iff.rfl

/-- For $k \ge 1$, summing $\binom{w_\ell}{k - 1}$ over distinct letters $\ell$ of $w$ recovers
$\binom{w}{k}$. -/
theorem sum_letterTail_subseqCount_pred {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ w.alphabetFinset, (w.letterTail a).subseqCount (k - 1) = w.subseqCount k := by
  have h := (subseqCount_succ_eq_sum_letterTail w (k - 1)).symm
  rwa [Nat.sub_add_cancel hk] at h

/-- First equality of the weighted-average display $(\dagger)$: for $k \ge 1$ and
$\binom{w}{k} > 0$, the total weight $\sum_\ell \binom{w_\ell}{k - 1}$ is strictly positive and
$\rho_{k + 1}(w) = \left(\sum_\ell \binom{w_\ell}{k}\right) /
\left(\sum_\ell \binom{w_\ell}{k - 1}\right)$. -/
theorem subseqRatio_succ_eq_sum_div_sum {w : List α} {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < w.subseqCount k) :
    0 < ∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ) ∧
      w.subseqRatio (k + 1) =
        (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount k : ℚ)) /
          (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ)) := by
  have hnum : (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount k : ℚ)) =
      (w.subseqCount (k + 1) : ℚ) := by
    exact_mod_cast (subseqCount_succ_eq_sum_letterTail w k).symm
  have hden : (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ)) =
      (w.subseqCount k : ℚ) := by
    exact_mod_cast sum_letterTail_subseqCount_pred hk
  refine ⟨by rw [hden]; exact_mod_cast hpos, ?_⟩
  rw [hnum, hden]
  rcases Nat.eq_zero_or_pos (w.subseqCount (k + 1)) with hk1_0 | hk1_pos
  · rw [subseqRatio_eq_zero_of_subseqCount_eq_zero hk1_0, hk1_0]
    simp
  · rw [subseqRatio_of_pos (by lia) hk1_pos, Nat.add_sub_cancel]

/-- Second equality of the weighted-average display $(\dagger)$: for $k \ge 1$ and
$\binom{w}{k} > 0$, the total weight $\sum_\ell \binom{w_\ell}{k - 1}$ is strictly positive and
$\rho_{k + 1}(w)$ equals the weighted average of $\rho_k(w_\ell)$ with weights
$\binom{w_\ell}{k - 1}$. -/
theorem subseqRatio_succ_eq_weighted_avg {w : List α} {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < w.subseqCount k) :
    0 < ∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ) ∧
      w.subseqRatio (k + 1) =
        (∑ a ∈ w.alphabetFinset,
            ((w.letterTail a).subseqCount (k - 1) : ℚ) * (w.letterTail a).subseqRatio k) /
          (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ)) := by
  obtain ⟨hden_pos, heq⟩ := subseqRatio_succ_eq_sum_div_sum hk hpos
  refine ⟨hden_pos, ?_⟩
  rw [heq]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ subseqCount_cast_eq_mul_subseqRatio hk

end SubseqRatio

/-! ### 2. Suffix Monotonicity of Consecutive Subsequence Ratios -/

section SuffixMonotonicity

/-- Algebraic weighted-average monotonicity: if a base sum has numerator $N \le W M$ over weight
$W$, and an additional term with numerator $N_a \le w_a M$ and weight $0 \le w_a \le W'$ (where
$0 < W + w_a$) has its value raised to $M$ and its weight increased to $W'$, the weighted average
cannot decrease. -/
private lemma weighted_avg_le_of_replace_and_increase_weight
    {N W N_a w_a W' M : ℚ}
    (hden : 0 < W + w_a) (hw_le : w_a ≤ W')
    (hN : N ≤ W * M) (hNa : N_a ≤ w_a * M) :
    (N + N_a) / (W + w_a) ≤ (N + W' * M) / (W + W') := by
  have hden' : 0 < W + W' := by linarith
  rw [div_le_div_iff₀ hden hden']
  have hstep1 : (N + N_a) * (W + W') ≤ (N + w_a * M) * (W + W') :=
    mul_le_mul_of_nonneg_right (by linarith) hden'.le
  have hdiff : 0 ≤ (N + W' * M) * (W + w_a) - (N + w_a * M) * (W + W') := by
    have hid : (N + W' * M) * (W + w_a) - (N + w_a * M) * (W + W') =
        (W' - w_a) * (W * M - N) := by ring
    rw [hid]
    exact mul_nonneg (by linarith) (by linarith)
  linarith

variable {α : Type*}

/-- The weighted average after prepending a letter, isolating its contribution. -/
private lemma subseqRatio_cons_eq_weighted_avg {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (a : α) (v : List α) (hv : 0 < v.subseqCount m) :
    (a :: v).subseqRatio (m + 1) =
      ((∑ b ∈ v.alphabetFinset.erase a,
          ((v.letterTail b).subseqCount (m - 1) : ℚ) * (v.letterTail b).subseqRatio m) +
        (v.subseqCount (m - 1) : ℚ) * v.subseqRatio m) /
      ((∑ b ∈ v.alphabetFinset.erase a, ((v.letterTail b).subseqCount (m - 1) : ℚ)) +
        (v.subseqCount (m - 1) : ℚ)) := by
  classical
  have hav : 0 < (a :: v).subseqCount m :=
    hv.trans_le ((suffix_cons a v).subseqCount_le m)
  obtain ⟨_, havg⟩ := subseqRatio_succ_eq_weighted_avg hm hav
  have halph : (a :: v).alphabetFinset = insert a (v.alphabetFinset.erase a) := by
    ext x
    simp
  have htail : ∀ b ∈ v.alphabetFinset.erase a, (a :: v).letterTail b = v.letterTail b :=
    fun b hb => letterTail_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hb)) v
  rw [havg, halph, Finset.sum_insert (Finset.notMem_erase a v.alphabetFinset),
    Finset.sum_insert (Finset.notMem_erase a v.alphabetFinset), letterTail_cons_self]
  simp_rw [Finset.sum_congr rfl (fun b hb => congrArg
    (fun t : List α => (t.subseqCount (m - 1) : ℚ) * t.subseqRatio m) (htail b hb)),
    Finset.sum_congr rfl (fun b hb => congrArg
      (fun t : List α => (t.subseqCount (m - 1) : ℚ)) (htail b hb))]
  rw [add_comm, add_comm (v.subseqCount (m - 1) : ℚ)]

/-- Core induction step comparing $\rho_{m + 1}(v)$ with $\rho_{m + 1}(a :: v)$ for $m \ge 1$ once
suffix monotonicity of $\rho_m$ is known. -/
private lemma subseqRatio_succ_le_cons_of_ih {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ u x : List α, x.subseqRatio m ≤ (u ++ x).subseqRatio m)
    (a : α) (v : List α) :
    v.subseqRatio (m + 1) ≤ (a :: v).subseqRatio (m + 1) := by
  classical
  have hsuf_le : ∀ {x : List α}, x <:+ v → x.subseqRatio m ≤ v.subseqRatio m := by
    rintro x ⟨u, rfl⟩
    exact ih u x
  rcases eq_or_lt_of_le (subseqRatio_nonneg v (m + 1)) with hv0 | hv_pos
  · rw [← hv0]
    exact subseqRatio_nonneg (a :: v) (m + 1)
  · have hcnt_v1 : 0 < v.subseqCount (m + 1) := (subseqRatio_pos_iff.mp hv_pos).2
    have hcnt_v : 0 < v.subseqCount m :=
      subseqCount_pos_of_le_of_pos (Nat.le_succ m) hcnt_v1
    let S : Finset α := v.alphabetFinset.erase a
    have haS : a ∉ S := Finset.notMem_erase a v.alphabetFinset
    let f : List α → α → ℚ := fun w b ↦
      ((w.letterTail b).subseqCount (m - 1) : ℚ) * (w.letterTail b).subseqRatio m
    let g : List α → α → ℚ := fun w b ↦ ((w.letterTail b).subseqCount (m - 1) : ℚ)
    let N : ℚ := ∑ b ∈ S, f v b
    let W : ℚ := ∑ b ∈ S, g v b
    let M : ℚ := v.subseqRatio m
    let W' : ℚ := (v.subseqCount (m - 1) : ℚ)
    have hN_le : N ≤ W * M := by
      calc N = ∑ b ∈ S, g v b * (v.letterTail b).subseqRatio m := rfl
        _ ≤ ∑ b ∈ S, g v b * M := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hsuf_le (v.letterTail_isSuffix b)) (by positivity)
        _ = W * M := (Finset.sum_mul S (g v) M).symm
    obtain ⟨hv_den_pos, hv_avg⟩ := subseqRatio_succ_eq_weighted_avg hm hcnt_v
    have hav_avg := subseqRatio_cons_eq_weighted_avg hm a v hcnt_v
    rw [hv_avg, hav_avg]
    change (∑ b ∈ v.alphabetFinset, f v b) / (∑ b ∈ v.alphabetFinset, g v b) ≤
      (N + W' * M) / (W + W')
    have hv_den_pos' : 0 < ∑ b ∈ v.alphabetFinset, g v b := hv_den_pos
    by_cases hav_in : a ∈ v
    · have hv_alph : v.alphabetFinset = insert a S :=
        (Finset.insert_erase (mem_alphabetFinset.mpr hav_in)).symm
      have hv_num : ∑ b ∈ v.alphabetFinset, f v b = f v a + N := by
        rw [hv_alph, Finset.sum_insert haS]
      have hv_den : ∑ b ∈ v.alphabetFinset, g v b = g v a + W := by
        rw [hv_alph, Finset.sum_insert haS]
      have hden_pos : 0 < W + g v a := by linarith
      have hwa_le : g v a ≤ W' := by
        dsimp only [g, W']
        exact_mod_cast (v.letterTail_isSuffix a).subseqCount_le (m - 1)
      have hNa_le : f v a ≤ g v a * M :=
        mul_le_mul_of_nonneg_left (hsuf_le (v.letterTail_isSuffix a)) (by positivity)
      rw [hv_num, hv_den, add_comm (f v a) N, add_comm (g v a) W]
      exact weighted_avg_le_of_replace_and_increase_weight hden_pos hwa_le hN_le hNa_le
    · have hv_alph : v.alphabetFinset = S :=
        (Finset.erase_eq_of_notMem (mt mem_alphabetFinset.mp hav_in)).symm
      have hv_num : ∑ b ∈ v.alphabetFinset, f v b = N := by rw [hv_alph]
      have hv_den : ∑ b ∈ v.alphabetFinset, g v b = W := by rw [hv_alph]
      have hden_pos : 0 < W + 0 := by linarith
      have hW'_nonneg : 0 ≤ W' := by positivity
      rw [hv_num, hv_den]
      simpa using weighted_avg_le_of_replace_and_increase_weight
        (N := N) (W := W) (N_a := 0) (w_a := 0) (W' := W') (M := M)
        hden_pos hW'_nonneg hN_le (by simp)

/-- Left-append monotonicity of $\rho_k$: for all words $u, v$ and every $k \in \mathbb{N}$,
$\rho_k(v) \le \rho_k(u \mathbin{+\!\!+} v)$. -/
theorem subseqRatio_le_append_left (u v : List α) (k : ℕ) :
    v.subseqRatio k ≤ (u ++ v).subseqRatio k := by
  induction k generalizing u v with
  | zero => simp
  | succ m ih =>
    have hcons : ∀ (a : α) (x : List α), x.subseqRatio (m + 1) ≤ (a :: x).subseqRatio (m + 1) := by
      intro a x
      cases m with
      | zero =>
        simp only [Nat.zero_add, subseqRatio_one, Nat.cast_le]
        exact card_alphabetFinset_le_cons a x
      | succ n =>
        exact subseqRatio_succ_le_cons_of_ih (Nat.succ_pos n) (fun p q ↦ ih p q) a x
    induction u with
    | nil => simp
    | cons a u' ihu =>
      simpa only [cons_append] using ihu.trans (hcons a (u' ++ v))

/-- Prepending a single letter cannot decrease $\rho_k$. -/
theorem subseqRatio_le_cons (a : α) (v : List α) (k : ℕ) :
    v.subseqRatio k ≤ (a :: v).subseqRatio k := by
  simpa using subseqRatio_le_append_left [a] v k

/-- If $w = u \mathbin{+\!\!+} v$ for words $u$ and $v$, then $\rho_k(v) \le \rho_k(w)$. -/
theorem subseqRatio_le_of_eq_append {w u v : List α} (hw : w = u ++ v) (k : ℕ) :
    v.subseqRatio k ≤ w.subseqRatio k := by
  subst hw
  exact subseqRatio_le_append_left u v k

/-- Every suffix $v$ of $w$ satisfies $\rho_k(v) \le \rho_k(w)$. -/
theorem IsSuffix.subseqRatio_le {v w : List α} (h : v <:+ w) (k : ℕ) :
    v.subseqRatio k ≤ w.subseqRatio k := by
  obtain ⟨u, rfl⟩ := h
  exact subseqRatio_le_append_left u v k

/-- Right-append monotonicity of $\rho_k$ via reversal symmetry:
$\rho_k(v) \le \rho_k(v \mathbin{+\!\!+} u)$. -/
theorem subseqRatio_le_append_right (v u : List α) (k : ℕ) :
    v.subseqRatio k ≤ (v ++ u).subseqRatio k := by
  rw [← subseqRatio_reverse v k, ← subseqRatio_reverse (v ++ u) k, reverse_append]
  exact subseqRatio_le_append_left u.reverse v.reverse k

/-- Every prefix $v$ of $w$ satisfies $\rho_k(v) \le \rho_k(w)$. -/
theorem IsPrefix.subseqRatio_le {v w : List α} (h : v <+: w) (k : ℕ) :
    v.subseqRatio k ≤ w.subseqRatio k := by
  obtain ⟨u, rfl⟩ := h
  exact subseqRatio_le_append_right v u k

end SuffixMonotonicity

/-! ### 3. Chase's Log-Concavity Theorem, Unimodality, and Concrete Witnesses -/

section MainTheorem

variable {α : Type*}

/-- Antitonicity of consecutive subsequence ratios: for every word $w$ and every $k \ge 1$,
$\rho_{k + 1}(w) \le \rho_k(w)$. -/
theorem subseqRatio_succ_le (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    w.subseqRatio (k + 1) ≤ w.subseqRatio k := by
  rcases Nat.eq_zero_or_pos (w.subseqCount k) with hk0 | hkpos
  · have hk1 : w.subseqCount (k + 1) = 0 := by
      by_contra hne
      exact absurd (subseqCount_pos_of_le_of_pos (Nat.le_succ k) (Nat.pos_of_ne_zero hne))
        (by simp [hk0])
    rw [subseqRatio_eq_zero_of_subseqCount_eq_zero hk1]
    exact subseqRatio_nonneg w k
  · obtain ⟨hden_pos, havg⟩ := subseqRatio_succ_eq_weighted_avg hk hkpos
    rw [havg, div_le_iff₀ hden_pos, mul_comm (w.subseqRatio k), Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((w.letterTail_isSuffix a).subseqRatio_le k) (by positivity)

/-- Chase's log-concavity inequality for word subsequence counts: for every word $w$ and every
$k \ge 1$, $\binom{w}{k - 1} \binom{w}{k + 1} \le \binom{w}{k}^2$. -/
theorem mul_subseqCount_le_sq (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    w.subseqCount (k - 1) * w.subseqCount (k + 1) ≤ w.subseqCount k ^ 2 :=
  (subseqCount_mul_le_sq_iff_subseqRatio_le hk).mpr (w.subseqRatio_succ_le hk)

/-- Shifted index-free form of Chase's log-concavity inequality:
$\binom{w}{k} \binom{w}{k + 2} \le \binom{w}{k + 1}^2$ for all $k \in \mathbb{N}$. -/
theorem mul_subseqCount_add_two_le_sq (w : List α) (k : ℕ) :
    w.subseqCount k * w.subseqCount (k + 2) ≤ w.subseqCount (k + 1) ^ 2 :=
  w.mul_subseqCount_le_sq (k := k + 1) (Nat.succ_pos k)

/-- Chase's theorem in the coefficient-shape API, for every finite prefix. -/
theorem coeffLogConcaveUpTo_subseqCount (w : List α) (d : ℕ) :
    RealRooted.CoeffLogConcaveUpTo d (fun k => (w.subseqCount k : ℝ)) := by
  intro k hk _
  change (w.subseqCount (k - 1) : ℝ) * (w.subseqCount (k + 1) : ℝ) ≤
    (w.subseqCount k : ℝ) ^ 2
  exact_mod_cast w.mul_subseqCount_le_sq hk

/-- The nonzero subsequence counts form an initial interval. -/
theorem coeffNoInternalZerosUpTo_subseqCount (w : List α) (d : ℕ) :
    RealRooted.CoeffNoInternalZerosUpTo d (fun k => (w.subseqCount k : ℝ)) := by
  intro i j k _ hjk _ _ hk
  change (w.subseqCount k : ℝ) ≠ 0 at hk
  change (w.subseqCount j : ℝ) ≠ 0
  have hkpos : 0 < w.subseqCount k := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hk)
  exact Nat.cast_ne_zero.mpr (subseqCount_pos_of_le_of_pos hjk.le hkpos).ne'

/-- Every finite prefix of the distinct-subsequence counts is unimodal. -/
theorem coeffUnimodalUpTo_subseqCount (w : List α) (d : ℕ) :
    RealRooted.CoeffUnimodalUpTo d (fun k => (w.subseqCount k : ℝ)) :=
  (w.coeffLogConcaveUpTo_subseqCount d).unimodal
    (fun _ _ => Nat.cast_nonneg _) (w.coeffNoInternalZerosUpTo_subseqCount d)

end MainTheorem

end List
