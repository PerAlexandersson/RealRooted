module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.LiuOppositeSigns.JensenRootCount
import RealRooted.CommonInterleaver.RootDesc
import RealRooted.RootContinuity
import RealRooted.Wagner.LeftSum
import RealRooted.WagnerRightSum
import RealRooted.Linear

/-!
# Root counts and strict interlacing

For a real polynomial `f` and a threshold `x`, `rootCount f x` is the number of roots of `f`
(with multiplicity) strictly above `x`.  This file collects the toolkit used by the
balanced-array interlacing proof:

* the sign rule `0 < (-1) ^ rootCount f x * f.eval x` for split `f` with positive leading
  coefficient at a non-root `x`;
* right-continuity of root counts for finite families, so that statements about counts need
  only be checked away from the roots;
* the count characterization of `StrictInterl`;
* positive combinations of polynomials with a common interleaver, and the resulting
  sandwich for their root counts;
* the effect of a factor `X` and of nonnegative coefficients on root counts.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.BalancedArrays

/-- The number of roots of `f`, counted with multiplicity, strictly above `x`. -/
def rootCount (f : ℝ[X]) (x : ℝ) : ℕ :=
  (f.roots.filter (x < ·)).card

/-- The zero polynomial has no roots above any threshold. -/
@[simp] theorem rootCount_zero (x : ℝ) : rootCount 0 x = 0 := by
  simp [rootCount]

/-- The root count above `x` is at most the degree. -/
theorem rootCount_le_natDegree (f : ℝ[X]) (x : ℝ) : rootCount f x ≤ f.natDegree :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_roots' f)

/-- Nonzero scalar multiples have the same root counts. -/
theorem rootCount_C_mul {f : ℝ[X]} {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    rootCount (C c * f) x = rootCount f x := by
  rw [rootCount, rootCount, roots_C_mul _ hc]

/-- If every root lies strictly above `x`, the count above `x` is the degree of a split
polynomial. -/
theorem rootCount_eq_natDegree_of_forall_lt {f : ℝ[X]} (hf : f.Splits) {x : ℝ}
    (hx : ∀ r ∈ f.roots, x < r) : rootCount f x = f.natDegree := by
  rw [rootCount, Multiset.filter_eq_self.mpr hx, splits_iff_card_roots.mp hf]

/-! ## Item 1: the sign rule -/

/-- **Sign rule.** A split polynomial with positive leading coefficient has sign
`(-1) ^ rootCount f x` at every non-root `x`. -/
theorem neg_one_pow_rootCount_mul_eval_pos {f : ℝ[X]} (hf : f.Splits)
    (hlc : 0 < f.leadingCoeff) {x : ℝ} (hx : f.eval x ≠ 0) :
    0 < (-1 : ℝ) ^ rootCount f x * f.eval x := by
  have h := hf.eval_mul_leadingCoeff_neg_one_pow_pos (leadingCoeff_ne_zero.mp hlc.ne') hx
  exact (mul_pos_iff_of_pos_right hlc).mp (by rw [rootCount]; convert h using 1; ring)

/-- Two numbers of the same sign pattern and differing by at most one are equal. -/
private theorem eq_of_neg_one_pow_mul_pos {a b : ℕ} {v : ℝ}
    (ha : 0 < (-1 : ℝ) ^ a * v) (hb : 0 < (-1 : ℝ) ^ b * v)
    (hab : a ≤ b + 1) (hba : b ≤ a + 1) : a = b := by
  rcases (by lia : a = b ∨ a = b + 1 ∨ b = a + 1) with h | rfl | rfl
  · exact h
  · have : (-1 : ℝ) ^ (b + 1) * v = -((-1 : ℝ) ^ b * v) := by ring
    linarith
  · have : (-1 : ℝ) ^ (a + 1) * v = -((-1 : ℝ) ^ a * v) := by ring
    linarith

/-! ## Item 2: right-continuity -/

/-- A nonzero polynomial has no root in some interval `(x, y]` with `x < y`. -/
theorem exists_gt_forall_not_isRoot {P : ℝ[X]} (hP : P ≠ 0) (x : ℝ) :
    ∃ y, x < y ∧ ∀ z, x < z → z ≤ y → ¬ P.IsRoot z := by
  classical
  set T := P.roots.toFinset.filter (x < ·) with hT_def
  have hmem : ∀ z, x < z → P.IsRoot z → z ∈ T := fun z hxz hz =>
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz), hxz⟩
  by_cases hT : T.Nonempty
  · have hxm : x < T.min' hT := (Finset.mem_filter.mp (T.min'_mem hT)).2
    refine ⟨(x + T.min' hT) / 2, by linarith, fun z hxz hzy hz => ?_⟩
    have := T.min'_le z (hmem z hxz hz)
    linarith
  · exact ⟨x + 1, by linarith, fun z hxz _ hz => hT ⟨z, hmem z hxz hz⟩⟩

/-- **Right-continuity of root counts.** For a finite family of nonzero polynomials and any
`x`, there is `y > x` at which every count is unchanged and no member vanishes. -/
theorem exists_gt_rootCount_eq {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, p i ≠ 0) (x : ℝ) :
    ∃ y, x < y ∧ ∀ i ∈ s, rootCount (p i) y = rootCount (p i) x ∧ (p i).eval y ≠ 0 := by
  obtain ⟨y, hxy, hy⟩ := exists_gt_forall_not_isRoot (Finset.prod_ne_zero_iff.mpr hp) x
  have hno : ∀ i ∈ s, ∀ z, x < z → z ≤ y → ¬ (p i).IsRoot z := by
    intro i hi z hxz hzy hz
    apply hy z hxz hzy
    simp only [IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero hi hz
  exact ⟨y, hxy, fun i hi =>
    ⟨(card_roots_filter_gt_eq_of_no_isRoot_Ioc hxy.le (hno i hi)).symm,
      hno i hi y hxy le_rfl⟩⟩

/-- Right-continuity for a pair of nonzero polynomials. -/
theorem exists_gt_rootCount_eq_pair {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) (x : ℝ) :
    ∃ y, x < y ∧ rootCount f y = rootCount f x ∧ rootCount g y = rootCount g x ∧
      f.eval y ≠ 0 ∧ g.eval y ≠ 0 := by
  obtain ⟨y, hxy, hy⟩ := exists_gt_forall_not_isRoot (mul_ne_zero hf hg) x
  have hnf : ∀ z, x < z → z ≤ y → ¬ f.IsRoot z := fun z hxz hzy hz =>
    hy z hxz hzy (by simp [IsRoot.def, hz.eq_zero])
  have hng : ∀ z, x < z → z ≤ y → ¬ g.IsRoot z := fun z hxz hzy hz =>
    hy z hxz hzy (by simp [IsRoot.def, hz.eq_zero])
  exact ⟨y, hxy, (card_roots_filter_gt_eq_of_no_isRoot_Ioc hxy.le hnf).symm,
    (card_roots_filter_gt_eq_of_no_isRoot_Ioc hxy.le hng).symm, hnf y hxy le_rfl,
    hng y hxy le_rfl⟩

/-- A predicate on the tuple of root counts of a finite family of nonzero polynomials that
holds at every point where no member vanishes holds at every point. -/
theorem forall_rootCount_of_forall_eval_ne_zero {ι : Type*} [Finite ι] (p : ι → ℝ[X])
    (hp : ∀ i, p i ≠ 0) (Q : (ι → ℕ) → Prop)
    (hQ : ∀ y, (∀ i, (p i).eval y ≠ 0) → Q (fun i => rootCount (p i) y)) (x : ℝ) :
    Q (fun i => rootCount (p i) x) := by
  have := Fintype.ofFinite ι
  obtain ⟨y, -, hy⟩ := exists_gt_rootCount_eq Finset.univ p (fun i _ => hp i) x
  have he : (fun i => rootCount (p i) y) = fun i => rootCount (p i) x :=
    funext fun i => (hy i (Finset.mem_univ i)).1
  simpa [he] using hQ y fun i => (hy i (Finset.mem_univ i)).2

/-! ## Item 3: the count characterization of `StrictInterl` -/

/-- Forward direction: interlacing orients the root counts.  This is
`rootCountAboveOriented_of_strictInterl` stated with `rootCount` over `ℕ`. -/
theorem rootCount_bounds_of_strictInterl {f g : ℝ[X]} (h : StrictInterl f g) (x : ℝ) :
    rootCount f x ≤ rootCount g x ∧ rootCount g x ≤ rootCount f x + 1 := by
  have hx := rootCountAboveOriented_of_strictInterl h x
  exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩

private theorem rootCount_eq_countP (f : ℝ[X]) (x : ℝ) :
    rootCount f x = (rootSeqDesc f).countP (fun r => x < r) := by
  rw [rootCount, ← Multiset.countP_eq_card_filter, rootSeqDesc_eq_sort_ge]
  conv_lhs => rw [← Multiset.sort_eq f.roots (· ≥ ·)]
  rw [Multiset.coe_countP]

/-- In a weakly decreasing list, a threshold below the entry at index `l` is exceeded by
at least `l + 1` entries. -/
private theorem le_countP_of_lt_getD :
    ∀ {L : List ℝ} {l : ℕ} {x : ℝ}, L.Pairwise (· ≥ ·) → l < L.length →
      x < L.getD l 0 → l + 1 ≤ L.countP (fun r => x < r)
  | [], _, _, _, hl, _ => by simp at hl
  | a :: L, 0, x, _, _, hx => by
      simp only [List.getD_cons_zero] at hx
      simp [hx]
  | a :: L, l + 1, x, hL, hl, hx => by
      simp only [List.getD_cons_succ] at hx
      rw [List.pairwise_cons] at hL
      have hlL : l < L.length := by simpa using hl
      have hmem : L.getD l 0 ∈ L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlL, Option.getD_some]
        exact List.getElem_mem hlL
      have ha : x < a := lt_of_lt_of_le hx (hL.1 _ hmem)
      have := le_countP_of_lt_getD hL.2 hlL hx
      simp only [List.countP_cons, ha, decide_true, ite_true]
      lia

/-- In a weakly decreasing list, a threshold at or above the entry at index `l` is exceeded
by at most `l` entries. -/
private theorem countP_le_of_getD_le :
    ∀ {L : List ℝ} {l : ℕ} {x : ℝ}, L.Pairwise (· ≥ ·) → l < L.length →
      L.getD l 0 ≤ x → L.countP (fun r => x < r) ≤ l
  | [], _, _, _, hl, _ => by simp at hl
  | a :: L, 0, x, hL, _, hx => by
      simp only [List.getD_cons_zero] at hx
      rw [List.pairwise_cons] at hL
      have h0 : L.countP (fun r => x < r) = 0 :=
        List.countP_eq_zero.mpr fun r hr => by
          have := hL.1 r hr
          simp only [decide_eq_true_eq, not_lt]
          linarith
      simp [h0, not_lt.mpr hx]
  | a :: L, l + 1, x, hL, hl, hx => by
      simp only [List.getD_cons_succ] at hx
      rw [List.pairwise_cons] at hL
      have := countP_le_of_getD_le hL.2 (by simpa using hl) hx
      rw [List.countP_cons]
      split_ifs <;> lia

/-- **Count characterization, converse.**  Two nonzero split polynomials whose root counts
satisfy `rootCount f x ≤ rootCount g x ≤ rootCount f x + 1` at every `x` interlace. -/
theorem strictInterl_of_rootCount_bounds {f g : ℝ[X]} (hf : f ≠ 0) (hfs : f.Splits)
    (hg : g ≠ 0) (hgs : g.Splits)
    (h : ∀ x, rootCount f x ≤ rootCount g x ∧ rootCount g x ≤ rootCount f x + 1) :
    StrictInterl f g := by
  classical
  have hfL := rootSeqDesc_length hfs
  have hgL := rootSeqDesc_length hgs
  have hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1 := by
    obtain ⟨b, hb⟩ := (f.roots + g.roots).toFinset.bddBelow
    have hlow : ∀ r ∈ f.roots + g.roots, b - 1 < r := fun r hr => by
      have := hb (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr hr))
      linarith
    have hf' := rootCount_eq_natDegree_of_forall_lt hfs fun r hr =>
      hlow r (Multiset.mem_add.mpr (Or.inl hr))
    have hg' := rootCount_eq_natDegree_of_forall_lt hgs fun r hr =>
      hlow r (Multiset.mem_add.mpr (Or.inr hr))
    have := h (b - 1)
    lia
  refine strictInterl_iff_rootSeqDesc.mpr ⟨⟨hf, hfs⟩, ⟨hg, hgs⟩, hdeg, ?_, ?_⟩
  · intro l hl
    by_contra hlt
    push Not at hlt
    have h1 := le_countP_of_lt_getD rootSeqDesc_pairwise (by lia) hlt
    have h2 := countP_le_of_getD_le (L := rootSeqDesc g) (l := l) rootSeqDesc_pairwise
      (by lia) le_rfl
    have := (h ((rootSeqDesc g).getD l 0)).1
    rw [rootCount_eq_countP, rootCount_eq_countP] at this
    lia
  · intro l hl hl2
    by_contra hlt
    push Not at hlt
    have h1 := le_countP_of_lt_getD rootSeqDesc_pairwise (by lia) hlt
    have h2 := countP_le_of_getD_le (L := rootSeqDesc f) (l := l) rootSeqDesc_pairwise
      (by lia) le_rfl
    have := (h ((rootSeqDesc f).getD l 0)).2
    rw [rootCount_eq_countP, rootCount_eq_countP] at this
    lia

/-- **Count characterization of `StrictInterl`** for nonzero split polynomials. -/
theorem strictInterl_iff_rootCount_bounds {f g : ℝ[X]} (hf : f ≠ 0) (hfs : f.Splits)
    (hg : g ≠ 0) (hgs : g.Splits) :
    StrictInterl f g ↔
      ∀ x, rootCount f x ≤ rootCount g x ∧ rootCount g x ≤ rootCount f x + 1 :=
  ⟨rootCount_bounds_of_strictInterl, strictInterl_of_rootCount_bounds hf hfs hg hgs⟩

/-- Count characterization with the bounds assumed only where neither polynomial
vanishes. -/
theorem strictInterl_of_rootCount_bounds_of_eval_ne_zero {f g : ℝ[X]} (hf : f ≠ 0)
    (hfs : f.Splits) (hg : g ≠ 0) (hgs : g.Splits)
    (h : ∀ x, f.eval x ≠ 0 → g.eval x ≠ 0 →
      rootCount f x ≤ rootCount g x ∧ rootCount g x ≤ rootCount f x + 1) :
    StrictInterl f g := by
  refine strictInterl_of_rootCount_bounds hf hfs hg hgs fun x => ?_
  obtain ⟨y, -, hfy, hgy, hfy0, hgy0⟩ := exists_gt_rootCount_eq_pair hf hg x
  rw [← hfy, ← hgy]
  exact h y hfy0 hgy0

/-! ## Item 4: positive sums with a common interleaver -/

private theorem sum_left_aux {ι : Type*} (s : Finset ι) {f : ℝ[X]} {g : ι → ℝ[X]}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl f (g i) ∧ 0 < (g i).leadingCoeff) :
    (∀ i ∈ s, g i = 0) ∨
      (StrictInterl f (∑ i ∈ s, C (c i) * g i) ∧
        0 < (∑ i ∈ s, C (c i) * g i).leadingCoeff) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have ih' := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    by_cases hga : g a = 0
    · rcases ih' with h0 | h1
      · exact Or.inl fun i hi => (Finset.mem_insert.mp hi).elim (· ▸ hga) (h0 i)
      · simpa [hga] using Or.inr h1
    · obtain ⟨hfa, hpa⟩ := hg a (Finset.mem_insert_self a s) hga
      have hca := hc a (Finset.mem_insert_self a s)
      have ht : StrictInterl f (C (c a) * g a) := hfa.C_mul_right hca.ne'
      have htp : HasPosLeadingCoeff (C (c a) * g a) := hasPosLeadingCoeff_C_mul hca hpa
      right
      rcases ih' with h0 | ⟨hs, hsp⟩
      · rw [Finset.sum_eq_zero fun i hi => by simp [h0 i hi], add_zero]
        exact ⟨ht, htp⟩
      · exact ⟨StrictInterl.add_of_left ht hs htp hsp, (htp.add_and_natDegree hsp).1⟩

private theorem sum_right_aux {ι : Type*} (s : Finset ι) {f : ℝ[X]} {g : ι → ℝ[X]}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl (g i) f ∧ 0 < (g i).leadingCoeff) :
    (∀ i ∈ s, g i = 0) ∨
      (StrictInterl (∑ i ∈ s, C (c i) * g i) f ∧
        0 < (∑ i ∈ s, C (c i) * g i).leadingCoeff) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have ih' := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    by_cases hga : g a = 0
    · rcases ih' with h0 | h1
      · exact Or.inl fun i hi => (Finset.mem_insert.mp hi).elim (· ▸ hga) (h0 i)
      · simpa [hga] using Or.inr h1
    · obtain ⟨hfa, hpa⟩ := hg a (Finset.mem_insert_self a s) hga
      have hca := hc a (Finset.mem_insert_self a s)
      have ht : StrictInterl (C (c a) * g a) f := hfa.C_mul_left hca.ne'
      have htp : HasPosLeadingCoeff (C (c a) * g a) := hasPosLeadingCoeff_C_mul hca hpa
      right
      rcases ih' with h0 | ⟨hs, hsp⟩
      · rw [Finset.sum_eq_zero fun i hi => by simp [h0 i hi], add_zero]
        exact ⟨ht, htp⟩
      · exact ⟨StrictInterl.add_of_right_of_posLeadingCoeff ht hs htp hsp,
          (htp.add_and_natDegree hsp).1⟩

private theorem exists_ne_zero_of_sum_ne_zero {ι : Type*} {s : Finset ι} {g : ι → ℝ[X]}
    {c : ι → ℝ} (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) : ∃ i ∈ s, g i ≠ 0 := by
  by_contra h
  push Not at h
  exact hS (Finset.sum_eq_zero fun i hi => by simp [h i hi])

/-- **Common left interleaver.**  If `f ≪ g i` for every nonzero `g i` (`i ∈ s`), each with
positive leading coefficient, then every nonzero positive combination of the `g i` is
interlaced by `f` and has positive leading coefficient.  Zero terms are skipped. -/
theorem strictInterl_sum_of_strictInterl_left {ι : Type*} (s : Finset ι) {f : ℝ[X]}
    {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl f (g i) ∧ 0 < (g i).leadingCoeff)
    (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) :
    StrictInterl f (∑ i ∈ s, C (c i) * g i) ∧ 0 < (∑ i ∈ s, C (c i) * g i).leadingCoeff := by
  refine (sum_left_aux s hc hg).resolve_left fun h0 => ?_
  obtain ⟨i, hi, hgi⟩ := exists_ne_zero_of_sum_ne_zero hS
  exact hgi (h0 i hi)

/-- **Common right interleaver.**  If `g i ≪ f` for every nonzero `g i` (`i ∈ s`), each with
positive leading coefficient, then every nonzero positive combination of the `g i`
interlaces `f` and has positive leading coefficient.  Zero terms are skipped. -/
theorem strictInterl_sum_of_strictInterl_right {ι : Type*} (s : Finset ι) {f : ℝ[X]}
    {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl (g i) f ∧ 0 < (g i).leadingCoeff)
    (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) :
    StrictInterl (∑ i ∈ s, C (c i) * g i) f ∧ 0 < (∑ i ∈ s, C (c i) * g i).leadingCoeff := by
  refine (sum_right_aux s hc hg).resolve_left fun h0 => ?_
  obtain ⟨i, hi, hgi⟩ := exists_ne_zero_of_sum_ne_zero hS
  exact hgi (h0 i hi)

/-- Common left interleaver, nonempty form: all terms interlaced by `f`. -/
theorem strictInterl_sum_of_strictInterl_left_of_nonempty {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f : ℝ[X]} {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, StrictInterl f (g i) ∧ 0 < (g i).leadingCoeff) :
    StrictInterl f (∑ i ∈ s, C (c i) * g i) ∧ 0 < (∑ i ∈ s, C (c i) * g i).leadingCoeff := by
  refine (sum_left_aux s hc fun i hi _ => hg i hi).resolve_left fun h0 => ?_
  obtain ⟨i, hi⟩ := hs
  exact (hg i hi).1.2.1.1 (h0 i hi)

/-- Common right interleaver, nonempty form: all terms interlace `f`. -/
theorem strictInterl_sum_of_strictInterl_right_of_nonempty {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f : ℝ[X]} {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, StrictInterl (g i) f ∧ 0 < (g i).leadingCoeff) :
    StrictInterl (∑ i ∈ s, C (c i) * g i) f ∧ 0 < (∑ i ∈ s, C (c i) * g i).leadingCoeff := by
  refine (sum_right_aux s hc fun i hi _ => hg i hi).resolve_left fun h0 => ?_
  obtain ⟨i, hi⟩ := hs
  exact (hg i hi).1.1.1 (h0 i hi)

/-! ## Item 5: count sandwich for sums -/

/-- If every nonzero term of a positive combination is split, has positive leading
coefficient, does not vanish at `x` and has `k` roots above `x`, then the combination has
sign `(-1) ^ k` at `x`. -/
theorem neg_one_pow_mul_eval_sum_pos {ι : Type*} (s : Finset ι) {g : ι → ℝ[X]}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i) {x : ℝ} {k : ℕ}
    (hg : ∀ i ∈ s, g i ≠ 0 → (g i).Splits ∧ 0 < (g i).leadingCoeff ∧ (g i).eval x ≠ 0 ∧
      rootCount (g i) x = k)
    (hex : ∃ i ∈ s, g i ≠ 0) :
    0 < (-1 : ℝ) ^ k * (∑ i ∈ s, C (c i) * g i).eval x := by
  have hterm : ∀ i ∈ s, g i ≠ 0 → 0 < c i * ((-1 : ℝ) ^ k * (g i).eval x) := by
    intro i hi hgi
    obtain ⟨hs, hlc, hx, hk⟩ := hg i hi hgi
    exact mul_pos (hc i hi) (hk ▸ neg_one_pow_rootCount_mul_eval_pos hs hlc hx)
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_pos' (fun i hi => ?_) ?_
  · by_cases hgi : g i = 0
    · simp [hgi]
    · have := hterm i hi hgi
      simp only [eval_mul, eval_C]
      linarith [show (-1 : ℝ) ^ k * (c i * (g i).eval x) =
        c i * ((-1 : ℝ) ^ k * (g i).eval x) by ring]
  · obtain ⟨i, hi, hgi⟩ := hex
    refine ⟨i, hi, ?_⟩
    have := hterm i hi hgi
    simp only [eval_mul, eval_C]
    linarith [show (-1 : ℝ) ^ k * (c i * (g i).eval x) =
      c i * ((-1 : ℝ) ^ k * (g i).eval x) by ring]

/-- **Equal counts pass to the sum (common left interleaver).**  In the situation of
`strictInterl_sum_of_strictInterl_left`, at a point `x` where the sum and every nonzero
`g i` are nonzero and all nonzero `g i` have `k` roots above `x`, so does the sum. -/
theorem rootCount_sum_eq_of_strictInterl_left {ι : Type*} (s : Finset ι) {f : ℝ[X]}
    {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl f (g i) ∧ 0 < (g i).leadingCoeff)
    (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) {x : ℝ} (hSx : (∑ i ∈ s, C (c i) * g i).eval x ≠ 0)
    {k : ℕ} (hk : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0 ∧ rootCount (g i) x = k) :
    rootCount (∑ i ∈ s, C (c i) * g i) x = k := by
  obtain ⟨hfS, hSlc⟩ := strictInterl_sum_of_strictInterl_left s hc hg hS
  obtain ⟨i, hi, hgi⟩ := exists_ne_zero_of_sum_ne_zero hS
  have hsign := neg_one_pow_mul_eval_sum_pos s hc (k := k) (x := x)
    (fun j hj hgj => ⟨(hg j hj hgj).1.2.1.2, (hg j hj hgj).2, hk j hj hgj⟩) ⟨i, hi, hgi⟩
  have hS1 := neg_one_pow_rootCount_mul_eval_pos hfS.2.1.2 hSlc hSx
  have hb1 := rootCount_bounds_of_strictInterl hfS x
  have hb2 := rootCount_bounds_of_strictInterl (hg i hi hgi).1 x
  have hki := (hk i hi hgi).2
  exact eq_of_neg_one_pow_mul_pos hS1 hsign (by lia) (by lia)

/-- **Equal counts pass to the sum (common right interleaver).**  In the situation of
`strictInterl_sum_of_strictInterl_right`, at a point `x` where the sum and every nonzero
`g i` are nonzero and all nonzero `g i` have `k` roots above `x`, so does the sum. -/
theorem rootCount_sum_eq_of_strictInterl_right {ι : Type*} (s : Finset ι) {f : ℝ[X]}
    {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl (g i) f ∧ 0 < (g i).leadingCoeff)
    (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) {x : ℝ} (hSx : (∑ i ∈ s, C (c i) * g i).eval x ≠ 0)
    {k : ℕ} (hk : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0 ∧ rootCount (g i) x = k) :
    rootCount (∑ i ∈ s, C (c i) * g i) x = k := by
  obtain ⟨hSf, hSlc⟩ := strictInterl_sum_of_strictInterl_right s hc hg hS
  obtain ⟨i, hi, hgi⟩ := exists_ne_zero_of_sum_ne_zero hS
  have hsign := neg_one_pow_mul_eval_sum_pos s hc (k := k) (x := x)
    (fun j hj hgj => ⟨(hg j hj hgj).1.1.2, (hg j hj hgj).2, hk j hj hgj⟩) ⟨i, hi, hgi⟩
  have hS1 := neg_one_pow_rootCount_mul_eval_pos hSf.1.2 hSlc hSx
  have hb1 := rootCount_bounds_of_strictInterl hSf x
  have hb2 := rootCount_bounds_of_strictInterl (hg i hi hgi).1 x
  have hki := (hk i hi hgi).2
  exact eq_of_neg_one_pow_mul_pos hS1 hsign (by lia) (by lia)

/-- **Count sandwich (common left interleaver).**  At a point where the sum and all nonzero
`g i` are nonzero, the count of the sum lies between the counts of two nonzero terms, and
it lies in `{rootCount f x, rootCount f x + 1}` (as does every nonzero term, by
`rootCount_bounds_of_strictInterl`). -/
theorem rootCount_sum_sandwich_of_strictInterl_left {ι : Type*} (s : Finset ι) {f : ℝ[X]}
    {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl f (g i) ∧ 0 < (g i).leadingCoeff)
    (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) {x : ℝ} (hSx : (∑ i ∈ s, C (c i) * g i).eval x ≠ 0)
    (hgx : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0) :
    (∃ i ∈ s, g i ≠ 0 ∧ rootCount (g i) x ≤ rootCount (∑ i ∈ s, C (c i) * g i) x) ∧
    (∃ j ∈ s, g j ≠ 0 ∧ rootCount (∑ i ∈ s, C (c i) * g i) x ≤ rootCount (g j) x) ∧
    rootCount f x ≤ rootCount (∑ i ∈ s, C (c i) * g i) x ∧
    rootCount (∑ i ∈ s, C (c i) * g i) x ≤ rootCount f x + 1 := by
  set S := ∑ i ∈ s, C (c i) * g i with hS_def
  have hfS := (strictInterl_sum_of_strictInterl_left s hc hg hS).1
  have hb := rootCount_bounds_of_strictInterl hfS x
  have hbi : ∀ i ∈ s, g i ≠ 0 →
      rootCount f x ≤ rootCount (g i) x ∧ rootCount (g i) x ≤ rootCount f x + 1 :=
    fun i hi hgi => rootCount_bounds_of_strictInterl (hg i hi hgi).1 x
  obtain ⟨i₀, hi₀, hgi₀⟩ := exists_ne_zero_of_sum_ne_zero hS
  refine ⟨?_, ?_, hb⟩
  · by_contra hne
    push Not at hne
    have hall : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0 ∧ rootCount (g i) x = rootCount f x + 1 :=
      fun i hi hgi => ⟨hgx i hi hgi, by have := hne i hi hgi; have := hbi i hi hgi; lia⟩
    have := rootCount_sum_eq_of_strictInterl_left s hc hg hS hSx hall
    have := hne i₀ hi₀ hgi₀
    have := hbi i₀ hi₀ hgi₀
    lia
  · by_contra hne
    push Not at hne
    have hall : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0 ∧ rootCount (g i) x = rootCount f x :=
      fun i hi hgi => ⟨hgx i hi hgi, by have := hne i hi hgi; have := hbi i hi hgi; lia⟩
    have := rootCount_sum_eq_of_strictInterl_left s hc hg hS hSx hall
    have := hne i₀ hi₀ hgi₀
    have := hbi i₀ hi₀ hgi₀
    lia

/-- **Count sandwich (common right interleaver).**  At a point where the sum and all
nonzero `g i` are nonzero, the count of the sum lies between the counts of two nonzero
terms, and it lies in `{rootCount f x - 1, rootCount f x}` (as does every nonzero term, by
`rootCount_bounds_of_strictInterl`). -/
theorem rootCount_sum_sandwich_of_strictInterl_right {ι : Type*} (s : Finset ι) {f : ℝ[X]}
    {g : ι → ℝ[X]} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i)
    (hg : ∀ i ∈ s, g i ≠ 0 → StrictInterl (g i) f ∧ 0 < (g i).leadingCoeff)
    (hS : ∑ i ∈ s, C (c i) * g i ≠ 0) {x : ℝ} (hSx : (∑ i ∈ s, C (c i) * g i).eval x ≠ 0)
    (hgx : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0) :
    (∃ i ∈ s, g i ≠ 0 ∧ rootCount (g i) x ≤ rootCount (∑ i ∈ s, C (c i) * g i) x) ∧
    (∃ j ∈ s, g j ≠ 0 ∧ rootCount (∑ i ∈ s, C (c i) * g i) x ≤ rootCount (g j) x) ∧
    rootCount (∑ i ∈ s, C (c i) * g i) x ≤ rootCount f x ∧
    rootCount f x ≤ rootCount (∑ i ∈ s, C (c i) * g i) x + 1 := by
  set S := ∑ i ∈ s, C (c i) * g i with hS_def
  have hSf := (strictInterl_sum_of_strictInterl_right s hc hg hS).1
  have hb := rootCount_bounds_of_strictInterl hSf x
  have hbi : ∀ i ∈ s, g i ≠ 0 →
      rootCount (g i) x ≤ rootCount f x ∧ rootCount f x ≤ rootCount (g i) x + 1 :=
    fun i hi hgi => rootCount_bounds_of_strictInterl (hg i hi hgi).1 x
  obtain ⟨i₀, hi₀, hgi₀⟩ := exists_ne_zero_of_sum_ne_zero hS
  refine ⟨?_, ?_, hb⟩
  · by_contra hne
    push Not at hne
    have hall : ∀ i ∈ s, g i ≠ 0 → (g i).eval x ≠ 0 ∧ rootCount (g i) x = rootCount f x :=
      fun i hi hgi => ⟨hgx i hi hgi, by have := hne i hi hgi; have := hbi i hi hgi; lia⟩
    have := rootCount_sum_eq_of_strictInterl_right s hc hg hS hSx hall
    have := hne i₀ hi₀ hgi₀
    have := hbi i₀ hi₀ hgi₀
    lia
  · by_contra hne
    push Not at hne
    have hall : ∀ i ∈ s, g i ≠ 0 →
        (g i).eval x ≠ 0 ∧ rootCount (g i) x = rootCount S x - 1 :=
      fun i hi hgi => ⟨hgx i hi hgi, by have := hne i hi hgi; have := hbi i hi hgi; lia⟩
    have := rootCount_sum_eq_of_strictInterl_right s hc hg hS hSx hall
    have := hne i₀ hi₀ hgi₀
    lia

/-! ## Items 6 and 7: the factor `X` and nonnegative coefficients -/

/-- Multiplying by `X` adds the root `0`, which lies above every negative threshold. -/
theorem rootCount_X_mul {f : ℝ[X]} (hf : f ≠ 0) {x : ℝ} (hx : x < 0) :
    rootCount (X * f) x = rootCount f x + 1 := by
  rw [rootCount, rootCount, roots_mul (mul_ne_zero X_ne_zero hf), roots_X,
    Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
  simp [hx, Nat.add_comm]

/-- A nonzero polynomial with nonnegative coefficients has positive leading coefficient.
This restates `HasNonnegCoeffs.pos_leadingCoeff`. -/
theorem leadingCoeff_pos_of_hasNonnegCoeffs {f : ℝ[X]} (hf : HasNonnegCoeffs f)
    (h0 : f ≠ 0) : 0 < f.leadingCoeff :=
  hf.pos_leadingCoeff h0

/-- A polynomial with nonnegative coefficients has no root above a nonnegative threshold
(by `roots_nonpos_of_hasNonnegCoeffs`). -/
theorem rootCount_eq_zero_of_hasNonnegCoeffs {f : ℝ[X]} (hf : HasNonnegCoeffs f) {x : ℝ}
    (hx : 0 ≤ x) : rootCount f x = 0 := by
  rw [rootCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro r hr
  have := roots_nonpos_of_hasNonnegCoeffs hf r hr
  linarith

end RealRooted.BalancedArrays
