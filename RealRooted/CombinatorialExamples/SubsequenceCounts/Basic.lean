module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Distinct subsequences and first-letter decomposition

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.

Source: `Papers/arxiv_2608_22147/TailDecomposition.lean`.
Vincent Vatter, *Log-concavity of subsequence counts of words*, arXiv:2608.22147.
Counts are of distinct words, including when letters repeat.
-/

@[expose] public section

namespace List

/-! ### 1. Distinct Scattered Subsequence Sets and Counts -/

section SubseqCount

variable {α : Type*}

/-- The set of distinct words arising as length-$k$ scattered subsequences of $w$. -/
def subseqSet (w : List α) (k : ℕ) : Set (List α) :=
  {s : List α | s <+ w ∧ s.length = k}

/-- Definitional equation for `List.subseqSet`. -/
lemma subseqSet_def (w : List α) (k : ℕ) :
    w.subseqSet k = {s : List α | s <+ w ∧ s.length = k} := rfl

@[simp, grind =]
lemma mem_subseqSet {w : List α} {k : ℕ} {s : List α} :
    s ∈ w.subseqSet k ↔ s <+ w ∧ s.length = k := Iff.rfl

/-- `w.subseqSet k` coincides with the set of entries of `w.sublistsLen k`. -/
theorem subseqSet_eq_setOf_mem_sublistsLen (w : List α) (k : ℕ) :
    w.subseqSet k = {s : List α | s ∈ w.sublistsLen k} := by
  ext s
  simp

/-- Every scattered subsequence set `w.subseqSet k` is finite, without any finiteness or
decidable-equality assumption on $\alpha$. -/
theorem finite_subseqSet (w : List α) (k : ℕ) : (w.subseqSet k).Finite := by
  rw [subseqSet_eq_setOf_mem_sublistsLen]
  exact (w.sublistsLen k).finite_toSet

@[simp, grind =]
lemma subseqSet_zero (w : List α) : w.subseqSet 0 = {[]} := by
  ext s
  simp only [mem_subseqSet, length_eq_zero_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
  rintro rfl
  exact nil_sublist w

@[simp, grind =]
lemma subseqSet_nil_succ (k : ℕ) : ([] : List α).subseqSet (k + 1) = ∅ := by
  ext s
  simp only [mem_subseqSet, sublist_nil, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  simp

/-- When $k > |w|$, `w` has no scattered subsequences of length $k$. -/
theorem subseqSet_eq_empty_of_length_lt {w : List α} {k : ℕ} (hk : w.length < k) :
    w.subseqSet k = ∅ := by
  ext s
  simp only [mem_subseqSet, Set.mem_empty_iff_false, iff_false, not_and]
  intro hsub hlen
  exact (hk.trans_eq hlen.symm).not_ge hsub.length_le

@[simp, grind =]
lemma subseqSet_length (w : List α) : w.subseqSet w.length = {w} := by
  ext s
  simp only [mem_subseqSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨hsub, hlen⟩ ↦ hsub.eq_of_length hlen, ?_⟩
  rintro rfl
  exact ⟨Sublist.refl s, rfl⟩

/-- Monotonicity of `List.subseqSet` with respect to the scattered sublist relation. -/
theorem Sublist.subseqSet_subset {u w : List α} (h : u <+ w) (k : ℕ) :
    u.subseqSet k ⊆ w.subseqSet k :=
  fun _ ⟨hsub, hlen⟩ ↦ ⟨hsub.trans h, hlen⟩

/-- The number $\binom{w}{k}$ of distinct words arising as length-$k$ scattered subsequences of
$w$. -/
noncomputable def subseqCount (w : List α) (k : ℕ) : ℕ :=
  (w.subseqSet k).ncard

/-- Definitional equation for `List.subseqCount`. -/
lemma subseqCount_def (w : List α) (k : ℕ) :
    w.subseqCount k = (w.subseqSet k).ncard := rfl

@[simp, grind =]
theorem subseqCount_zero (w : List α) : w.subseqCount 0 = 1 := by
  simp [subseqCount]

@[simp, grind =]
theorem subseqCount_nil_succ (k : ℕ) : ([] : List α).subseqCount (k + 1) = 0 := by
  simp [subseqCount]

/-- For $k > |w|$, the subsequence count $\binom{w}{k}$ vanishes. -/
theorem subseqCount_eq_zero_of_length_lt {w : List α} {k : ℕ} (hk : w.length < k) :
    w.subseqCount k = 0 := by
  rw [subseqCount, subseqSet_eq_empty_of_length_lt hk, Set.ncard_empty]

@[simp, grind =]
theorem subseqCount_length (w : List α) : w.subseqCount w.length = 1 := by
  simp [subseqCount]

/-- The subsequence count $\binom{w}{k}$ is strictly positive if and only if $k \le |w|$. -/
theorem subseqCount_pos_iff {w : List α} {k : ℕ} :
    0 < w.subseqCount k ↔ k ≤ w.length := by
  refine ⟨fun hpos ↦ le_of_not_gt fun hlt ↦ ?_, fun hk ↦ ?_⟩
  · exact hpos.ne' (subseqCount_eq_zero_of_length_lt hlt)
  · rw [subseqCount, Set.ncard_pos (w.finite_subseqSet k)]
    exact ⟨w.take k, take_sublist k w, length_take_of_le hk⟩

/-- The subsequence count $\binom{w}{k}$ vanishes if and only if $|w| < k$. -/
theorem subseqCount_eq_zero_iff {w : List α} {k : ℕ} :
    w.subseqCount k = 0 ↔ w.length < k :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ (subseqCount_pos_iff.mpr hle).ne' h,
    subseqCount_eq_zero_of_length_lt⟩

/-- Downward support persistence: if $j \le k$ and $\binom{w}{k} > 0$, then $\binom{w}{j} > 0$. -/
theorem subseqCount_pos_of_le_of_pos {w : List α} {j k : ℕ} (hjk : j ≤ k)
    (hk : 0 < w.subseqCount k) : 0 < w.subseqCount j :=
  subseqCount_pos_iff.mpr (hjk.trans (subseqCount_pos_iff.mp hk))

/-- Monotonicity of $\binom{w}{k}$ along scattered sublists $u <+ w$. -/
theorem Sublist.subseqCount_le {u w : List α} (h : u <+ w) (k : ℕ) :
    u.subseqCount k ≤ w.subseqCount k :=
  Set.ncard_le_ncard (h.subseqSet_subset k) (w.finite_subseqSet k)

/-- Monotonicity of $\binom{w}{k}$ along suffixes $u <:+ w$. -/
theorem IsSuffix.subseqCount_le {u w : List α} (h : u <:+ w) (k : ℕ) :
    u.subseqCount k ≤ w.subseqCount k :=
  h.sublist.subseqCount_le k

/-- Reversing a word preserves the number of distinct length-$k$ subsequences. -/
@[simp, grind =]
theorem subseqCount_reverse (w : List α) (k : ℕ) :
    w.reverse.subseqCount k = w.subseqCount k := by
  rw [subseqCount, subseqCount]
  have himg : List.reverse '' w.subseqSet k = w.reverse.subseqSet k := by
    ext s
    simp only [Set.mem_image, mem_subseqSet]
    refine ⟨fun ⟨t, ⟨ht, hlen⟩, hts⟩ ↦ ?_, fun ⟨hs, hlen⟩ ↦ ⟨s.reverse, ?_, reverse_reverse s⟩⟩
    · subst hts
      exact ⟨reverse_sublist.mpr ht, by simp [hlen]⟩
    · exact ⟨reverse_sublist.mp (by simpa using hs), by simp [hlen]⟩
  rw [← himg, Set.ncard_image_of_injective _ reverse_injective]

end SubseqCount

section DecidableSubseqCount

variable {α : Type*} [DecidableEq α]

/-- Computable finset of distinct length-$k$ scattered subsequences of $w$. -/
def subseqFinset (w : List α) (k : ℕ) : Finset (List α) :=
  (w.sublistsLen k).toFinset

/-- Definitional equation for `List.subseqFinset`. -/
lemma subseqFinset_def (w : List α) (k : ℕ) :
    w.subseqFinset k = (w.sublistsLen k).toFinset := rfl

@[simp, grind =]
lemma mem_subseqFinset {w : List α} {k : ℕ} {s : List α} :
    s ∈ w.subseqFinset k ↔ s <+ w ∧ s.length = k := by
  simp [subseqFinset]

@[simp]
lemma coe_subseqFinset (w : List α) (k : ℕ) :
    (w.subseqFinset k : Set (List α)) = w.subseqSet k := by
  ext s
  simp

/-- Computable cardinality formula $\binom{w}{k} = |\mathrm{subseqFinset}\,w\,k|$. -/
theorem subseqCount_eq_card_subseqFinset (w : List α) (k : ℕ) :
    w.subseqCount k = (w.subseqFinset k).card := by
  rw [subseqCount, ← coe_subseqFinset, Set.ncard_coe_finset]

/-- Computable deduplicated-list formula for $\binom{w}{k}$. -/
theorem subseqCount_eq_length_dedup (w : List α) (k : ℕ) :
    w.subseqCount k = (w.sublistsLen k).dedup.length := by
  rw [subseqCount_eq_card_subseqFinset, subseqFinset, List.card_toFinset]

end DecidableSubseqCount

section BinomialComparison

variable {α : Type*}

/-- Every word $w$ has at most $\binom{|w|}{k}$ distinct length-$k$ subsequences. -/
theorem subseqCount_le_choose_length (w : List α) (k : ℕ) :
    w.subseqCount k ≤ w.length.choose k := by
  classical
  rw [subseqCount_eq_length_dedup, ← length_sublistsLen k w]
  exact (dedup_sublist (w.sublistsLen k)).length_le

/-- When all letters of $w$ are distinct, $\binom{w}{k}$ equals the classical binomial coefficient
$\binom{|w|}{k}$. -/
theorem Nodup.subseqCount_eq_choose {w : List α} (hw : w.Nodup) (k : ℕ) :
    w.subseqCount k = w.length.choose k := by
  classical
  have hnodup : ∀ (m : ℕ) {l : List α}, l.Nodup → (l.sublistsLen m).Nodup := by
    intro m l
    induction m generalizing l with
    | zero => intro _; simp
    | succ n ih =>
      induction l with
      | nil => intro _; simp
      | cons a tl ihtl =>
        intro hcons
        obtain ⟨ha, htl⟩ := nodup_cons.mp hcons
        rw [sublistsLen_succ_cons]
        refine Nodup.append (ihtl htl) ((ih htl).map (cons_injective (a := a))) fun s hs₁ hs₂ ↦ ?_
        obtain ⟨t, _, rfl⟩ := mem_map.mp hs₂
        exact ha ((mem_sublistsLen.mp hs₁).1.subset mem_cons_self)
  rw [subseqCount_eq_length_dedup, (hnodup k hw).dedup, length_sublistsLen]

end BinomialComparison

/-! ### 2. Distinct Letters, First-Occurrence Letter Tails, and First-Letter Decomposition -/

section LetterTail

variable {α : Type*}

/-- The finset of distinct letters occurring in a word $w$. -/
noncomputable def alphabetFinset (w : List α) : Finset α := by
  classical exact w.toFinset

/-- Definitional equation for `List.alphabetFinset`. -/
lemma alphabetFinset_def (w : List α) :
    w.alphabetFinset = (by classical exact w.toFinset) := rfl

@[simp, grind =]
lemma mem_alphabetFinset {w : List α} {a : α} :
    a ∈ w.alphabetFinset ↔ a ∈ w := by
  classical simp [alphabetFinset]

@[simp, grind =]
lemma alphabetFinset_nil : ([] : List α).alphabetFinset = ∅ := by
  ext a
  simp

/-- Agreement of `List.alphabetFinset` with `List.toFinset` when `[DecidableEq α]` is present. -/
theorem alphabetFinset_eq_toFinset [DecidableEq α] (w : List α) :
    w.alphabetFinset = w.toFinset := by
  ext a
  simp

/-- Prepending a letter enlarges `List.alphabetFinset` by subset inclusion. -/
theorem alphabetFinset_subset_cons (a : α) (v : List α) :
    v.alphabetFinset ⊆ (a :: v).alphabetFinset := by
  intro x hx
  exact mem_alphabetFinset.mpr (mem_cons_of_mem a (mem_alphabetFinset.mp hx))

/-- Prepending a letter cannot decrease the number of distinct letters. -/
theorem card_alphabetFinset_le_cons (a : α) (v : List α) :
    v.alphabetFinset.card ≤ (a :: v).alphabetFinset.card :=
  Finset.card_le_card (alphabetFinset_subset_cons a v)

/-- The $a$-tail $w_a$ of a word $w$: the suffix of $w$ strictly following the first occurrence of
$a$ in $w$ (or `[]` if $a \notin w$). -/
noncomputable def letterTail : List α → α → List α
  | [], _ => []
  | b :: v, a => by classical exact if b = a then v else letterTail v a

@[simp, grind =]
lemma letterTail_nil (a : α) : ([] : List α).letterTail a = [] := rfl

/-- Equation for `List.letterTail` on a `cons` cell. -/
lemma letterTail_cons (b : α) (v : List α) (a : α) :
    (b :: v).letterTail a = (by classical exact if b = a then v else v.letterTail a) := rfl

@[simp, grind =]
lemma letterTail_cons_self (a : α) (v : List α) : (a :: v).letterTail a = v := by
  classical simp [letterTail_cons]

/-- If the head letter $b$ differs from $a$, `letterTail` skips $b$. -/
lemma letterTail_cons_of_ne {a b : α} (h : b ≠ a) (v : List α) :
    (b :: v).letterTail a = v.letterTail a := by
  classical simp [letterTail_cons, h]

/-- If $a$ does not occur in $w$, then $w_a = []$. -/
theorem letterTail_eq_nil_of_notMem {w : List α} {a : α} (h : a ∉ w) :
    w.letterTail a = [] := by
  induction w with
  | nil => rfl
  | cons b v ih =>
    rw [mem_cons, not_or] at h
    rw [letterTail_cons_of_ne (Ne.symm h.1), ih h.2]

/-- Every letter tail $w_a$ is a suffix of $w$. -/
theorem letterTail_isSuffix (w : List α) (a : α) : w.letterTail a <:+ w := by
  induction w with
  | nil => exact nil_suffix
  | cons b v ih =>
    by_cases hba : b = a
    · subst hba
      rw [letterTail_cons_self]
      exact suffix_cons b v
    · rw [letterTail_cons_of_ne hba]
      exact ih.trans (suffix_cons b v)

/-- Every letter tail $w_a$ is a scattered sublist of $w$. -/
theorem letterTail_sublist (w : List α) (a : α) : w.letterTail a <+ w :=
  (w.letterTail_isSuffix a).sublist

/-- When $a \in w$, the $a$-tail $w_a$ is strictly shorter than $w$. -/
theorem length_letterTail_lt_of_mem {w : List α} {a : α} (ha : a ∈ w) :
    (w.letterTail a).length < w.length := by
  induction w with
  | nil => cases ha
  | cons b v ih =>
    by_cases hba : b = a
    · subst hba
      simp
    · rw [letterTail_cons_of_ne hba]
      exact (ih (mem_of_ne_of_mem (Ne.symm hba) ha)).trans (Nat.lt_succ_self v.length)

/-- Unique first-occurrence factorization: if $w = p \mathbin{+\!\!+} a :: s$ with $a \notin p$,
then $s = w_a$. -/
theorem letterTail_eq_of_notMem_prefix {p s : List α} {a : α} (hp : a ∉ p) :
    (p ++ a :: s).letterTail a = s := by
  induction p with
  | nil => simp
  | cons b q ih =>
    rw [mem_cons, not_or] at hp
    rw [cons_append, letterTail_cons_of_ne (Ne.symm hp.1), ih hp.2]

/-- Every letter $a \in w$ determines a unique prefix $p$ with $a \notin p$ such that
$w = p \mathbin{+\!\!+} a :: w_a$. -/
theorem existsUnique_prefix_letterTail {w : List α} {a : α} (ha : a ∈ w) :
    ∃! p : List α, a ∉ p ∧ w = p ++ a :: w.letterTail a := by
  induction w with
  | nil => cases ha
  | cons b v ih =>
    by_cases hba : b = a
    · subst hba
      refine ⟨[], ⟨not_mem_nil, by simp⟩, fun p ⟨hp, heq⟩ ↦ ?_⟩
      rcases p with _ | ⟨c, q⟩
      · rfl
      · simp only [cons_append, cons.injEq] at heq
        exact absurd (heq.1 ▸ mem_cons_self) hp
    · obtain ⟨p, ⟨hp, hv⟩, huniq⟩ := ih (mem_of_ne_of_mem (Ne.symm hba) ha)
      rw [letterTail_cons_of_ne hba]
      refine ⟨b :: p, ⟨not_mem_cons_of_ne_of_not_mem (Ne.symm hba) hp, by rw [cons_append, ← hv]⟩,
        fun q ⟨hq, heq⟩ ↦ ?_⟩
      rcases q with _ | ⟨c, r⟩
      · simp only [nil_append, cons.injEq] at heq
        exact absurd heq.1 hba
      · simp only [cons_append, cons.injEq] at heq
        obtain ⟨rfl, hr⟩ := heq
        exact congrArg (cons b) (huniq r ⟨not_mem_of_not_mem_cons hq, hr⟩)

/-- A nonempty word $a :: t$ is a scattered subsequence of $w$ if and only if $a$ occurs in $w$
and $t$ is a scattered subsequence of the first-occurrence tail $w_a$. -/
theorem cons_sublist_iff_mem_and_sublist_letterTail {w : List α} {a : α} {t : List α} :
    a :: t <+ w ↔ a ∈ w ∧ t <+ w.letterTail a := by
  induction w with
  | nil => simp
  | cons b v ih =>
    by_cases hba : b = a
    · subst hba
      rw [letterTail_cons_self]
      refine ⟨fun h ↦ ⟨mem_cons_self, ?_⟩, fun ⟨_, ht⟩ ↦ Sublist.cons_cons b ht⟩
      cases h with
      | cons _ hsub => exact (sublist_cons_self b t).trans hsub
      | cons_cons _ hsub => exact hsub
    · rw [letterTail_cons_of_ne hba]
      refine ⟨fun h ↦ ?_, fun ⟨hmem, hsub⟩ ↦ ?_⟩
      · cases h with
        | cons _ hsub =>
          obtain ⟨hmem, ht⟩ := ih.mp hsub
          exact ⟨mem_cons_of_mem b hmem, ht⟩
        | cons_cons _ _ => exact absurd rfl hba
      · rcases mem_cons.mp hmem with rfl | hmem_v
        · exact absurd rfl hba
        · exact Sublist.cons b (ih.mpr ⟨hmem_v, hsub⟩)

/-- First-letter decomposition of subsequence counts: for every word $w$ and every $k \in
\mathbb{N}$, $\binom{w}{k + 1} = \sum_{\ell \in \mathrm{alph}(w)} \binom{w_\ell}{k}$. -/
theorem subseqCount_succ_eq_sum_letterTail (w : List α) (k : ℕ) :
    w.subseqCount (k + 1) = ∑ a ∈ w.alphabetFinset, (w.letterTail a).subseqCount k := by
  classical
  simp_rw [subseqCount_eq_card_subseqFinset]
  let part : α → Finset (List α) :=
    fun a ↦ ((w.letterTail a).subseqFinset k).map ⟨cons a, cons_injective⟩
  have hdisj : (w.alphabetFinset : Set α).PairwiseDisjoint part := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun s hsa hsb ↦ ?_
    obtain ⟨ta, _, rfl⟩ := Finset.mem_map.mp hsa
    obtain ⟨tb, _, heq⟩ := Finset.mem_map.mp hsb
    exact hab (cons.inj heq).1.symm
  have hunion : w.subseqFinset (k + 1) = w.alphabetFinset.biUnion part := by
    ext s
    simp only [mem_subseqFinset, Finset.mem_biUnion, mem_alphabetFinset, part, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rcases s with _ | ⟨a, t⟩
    · simp
    · simp only [length_cons, Nat.add_right_cancel_iff,
        cons_sublist_iff_mem_and_sublist_letterTail]
      refine ⟨fun ⟨⟨ha, ht⟩, hlen⟩ ↦ ⟨a, ha, t, ⟨ht, hlen⟩, rfl⟩,
        fun ⟨b, hb, u, ⟨hu, hlen⟩, heq⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := cons.inj heq
      exact ⟨⟨hb, hu⟩, hlen⟩
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.card_map _

/-- The number $\binom{w}{1}$ of length-$1$ subsequences of $w$ equals the number of distinct
letters in $w$. -/
@[simp, grind =]
theorem subseqCount_one_eq_card_alphabetFinset (w : List α) :
    w.subseqCount 1 = w.alphabetFinset.card := by
  rw [subseqCount_succ_eq_sum_letterTail w 0]
  simp

end LetterTail

end List
