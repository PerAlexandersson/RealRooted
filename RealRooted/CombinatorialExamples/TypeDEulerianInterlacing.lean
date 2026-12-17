module

public import RealRooted.StaircaseSum
public import RealRooted.SimpleRoots
import RealRooted.RowThresholdOne
import RealRooted.Mathlib.Algebra.Polynomial.BigOperators
import RealRooted.CommonInterleaver.RootDesc
import RealRooted.Interlacing.OuterDifference
import RealRooted.PosCombo
import RealRooted.Tactic.InterlacesExplicit
import Mathlib.Tactic

/-!+# Consecutive type D Eulerian polynomials

The refinement and first-entry argument follow Dawson Metzger-Fleetwood (2026),
*Interlacing in type D Eulerian polynomials*. The unweighted refinement below is
one half of the Savage--Visontai / Yang--Zhang row, so its sum is the usual
type D descent polynomial. Rank two starts with `[1, X, X, X²]`.
This enumerative identification is Yang--Zhang, Lemma 3.3 at `q = 1`;
the combinatorial bijection is not formalized here. Instead, the module
`RealRooted.CombinatorialExamples.TypeDEulerianFormula` derives the closed form of
the refined rows and Brenti's exponential generating function of the type D
Eulerian polynomials. All root assertions below
are proved directly from the recurrence, without assuming row interlacing.
The threshold list `0, ..., m, m, ..., 2m` is the integer form of
`ceil(m i / (m + 1))` for `0 ≤ i ≤ 2m + 1`.

The library predicate `StrictInterl` allows shared roots. Strictness of root
inequalities therefore additionally requires absence of common roots.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.TypeDEulerian

/-- The cutoffs in the transition from rank `m` to rank `m + 1`. -/
def cutoffs (m : ℕ) : List ℕ :=
  List.range (m + 1) ++ (List.range (m + 1)).map (m + ·)

/-- The normalized refined row of rank `k + 2`. -/
def row : ℕ → List ℝ[X]
  | 0 => [1, X, X, X ^ 2]
  | k + 1 => (cutoffs (k + 2)).map (staircaseSum (row k))

/-- Type D Eulerian polynomials in the unshifted descent convention.
For ranks at least two, this is the sum of the normalized refined row.
The values at ranks zero and one are harmless constant conventions. -/
def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | k + 2 => (row k).sum

lemma length_row (k : ℕ) : (row k).length = 2 * (k + 2) := by
  cases k with
  | zero => rfl
  | succ k => simp only [row, List.length_map, cutoffs, List.length_append,
      List.length_range]; lia

lemma mem_cutoffs {m j : ℕ} : j ∈ cutoffs m ↔ j ≤ 2 * m := by
  simp only [cutoffs, List.mem_append, List.mem_range, List.mem_map]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩) <;> lia
  · intro h
    by_cases hj : j ≤ m
    · exact Or.inl (by lia)
    · exact Or.inr ⟨j - m, by lia, by lia⟩

lemma pairwise_cutoffs (m : ℕ) : (cutoffs m).Pairwise (· ≤ ·) := by
  rw [cutoffs, List.pairwise_append]
  refine ⟨List.pairwise_lt_range.imp (fun h => h.le), ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by lia)
  · intro a ha b hb
    simp only [List.mem_range] at ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    lia

lemma staircaseSum_sub (fs : List ℝ[X]) (j : ℕ) (hj : j < fs.length) :
    staircaseSum fs (j + 1) - staircaseSum fs j = (X - 1) * fs[j] := by
  have ht : fs.take (j + 1) = fs.take j ++ [fs[j]] := by simp
  have hd : fs.drop j = fs[j] :: fs.drop (j + 1) := List.drop_eq_getElem_cons hj
  simp only [staircaseSum, ht, hd, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  ring

lemma eval_staircaseSum_one (fs : List ℝ[X]) (j : ℕ) :
    (staircaseSum fs j).eval 1 = fs.sum.eval 1 := by
  simp only [staircaseSum, eval_add, eval_mul, eval_X, one_mul]
  rw [← eval_add, ← List.sum_append, List.take_append_drop]

lemma row_first (k : ℕ) : (row (k + 1))[0]'(by rw [length_row]; lia) = (row k).sum := by
  simp [row, cutoffs, List.range_succ_eq_map]

lemma polynomial_two : polynomial 2 = 1 + 2 * X + X ^ 2 := by
  simp only [polynomial, row, List.sum_cons, List.sum_nil]
  ring

lemma polynomial_three : polynomial 3 = 1 + 11 * X + 11 * X ^ 2 + X ^ 3 := by
  norm_num [polynomial, row, cutoffs, List.range_succ, staircaseSum]
  ring

/-- The exceptional rank-two pair interlaces weakly, with the common root `-1`. -/
theorem interlaces_two_three : Interlaces (polynomial 2) (polynomial 3) := by
  rw [polynomial_two, polynomial_three]
  rr_interlaces_explicit

private lemma eval_sum_nonneg (fs : List ℝ[X]) (r : ℝ)
    (h : ∀ p ∈ fs, 0 ≤ p.eval r) : 0 ≤ fs.sum.eval r := by
  induction fs with
  | nil => simp only [List.sum_nil, eval_zero, le_refl]
  | cons p fs ih =>
    rw [List.sum_cons, eval_add]
    exact add_nonneg (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private lemma eval_sum_pos (fs : List ℝ[X]) (r : ℝ) (hne : fs ≠ [])
    (h : ∀ p ∈ fs, 0 < p.eval r) : 0 < fs.sum.eval r := by
  cases fs with
  | nil => exact False.elim (hne rfl)
  | cons p fs =>
    rw [List.sum_cons, eval_add]
    exact add_pos_of_pos_of_nonneg (h p (by simp))
      (eval_sum_nonneg fs r fun q hq => (h q (by simp [hq])).le)

lemma row_eval_one_pos (k : ℕ) :
    (∀ p ∈ row k, 0 < p.eval 1) ∧ 0 < (row k).sum.eval 1 := by
  induction k with
  | zero => norm_num [row]
  | succ k ih =>
    have hpos : ∀ p ∈ row (k + 1), 0 < p.eval 1 := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      rw [eval_staircaseSum_one]
      exact ih.2
    refine ⟨hpos, eval_sum_pos _ _ ?_ hpos⟩
    intro heq
    have := length_row (k + 1)
    rw [heq, List.length_nil] at this
    lia

lemma row_ne_zero (k : ℕ) {p : ℝ[X]} (hp : p ∈ row k) : p ≠ 0 := by
  intro heq
  have := (row_eval_one_pos k).1 p hp
  rw [heq, eval_zero] at this
  exact lt_irrefl _ this

lemma sum_row_ne_zero (k : ℕ) : (row k).sum ≠ 0 := by
  intro heq
  have := (row_eval_one_pos k).2
  rw [heq, eval_zero] at this
  exact lt_irrefl _ this

lemma row_nonneg (k : ℕ) : ∀ p ∈ row k, HasNonnegCoeffs p := by
  induction k with
  | zero =>
    intro p hp
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hasNonnegCoeffs_one
    · exact hasNonnegCoeffs_X
    · exact hasNonnegCoeffs_X
    · simpa only [pow_two] using hasNonnegCoeffs_X.mul hasNonnegCoeffs_X
  | succ k ih =>
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ((hasNonnegCoeffs_sum _ fun p hp => ih p (List.mem_of_mem_take hp)).X_mul).add
      (hasNonnegCoeffs_sum _ fun p hp => ih p (List.mem_of_mem_drop hp))

/-- A common zero would propagate through the consecutive threshold differences
to the constant first entry of rank two. -/
theorem not_common_row_root (k : ℕ) {r : ℝ} (hr : r ≠ 1) :
    ¬ ∀ p ∈ row k, p.eval r = 0 := by
  induction k with
  | zero =>
    intro h
    have := h 1 (by simp [row])
    simp only [eval_one, one_ne_zero] at this
  | succ k ih =>
    intro h
    have hG : ∀ j, j ≤ (row k).length → (staircaseSum (row k) j).eval r = 0 := by
      intro j hj
      apply h
      apply List.mem_map.mpr
      refine ⟨j, mem_cutoffs.mpr ?_, rfl⟩
      rw [length_row] at hj
      exact hj
    apply ih
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hd := congrArg (fun p : ℝ[X] => p.eval r) (staircaseSum_sub (row k) j hj)
    rw [eval_sub, hG (j + 1) (by lia), hG j (by lia), sub_self,
      eval_mul, eval_sub, eval_X, eval_one] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (sub_ne_zero.mpr hr)

private def seed : ℕ → ℝ[X]
  | 0 => 1 + 11 * X + 11 * X ^ 2 + X ^ 3
  | 1 => 10 * X + 12 * X ^ 2 + 2 * X ^ 3
  | 2 => 7 * X + 14 * X ^ 2 + 3 * X ^ 3
  | 3 => 5 * X + 14 * X ^ 2 + 5 * X ^ 3
  | 4 => 5 * X + 14 * X ^ 2 + 5 * X ^ 3
  | 5 => 3 * X + 14 * X ^ 2 + 7 * X ^ 3
  | 6 => 2 * X + 12 * X ^ 2 + 10 * X ^ 3
  | _ => X + 11 * X ^ 2 + 11 * X ^ 3 + X ^ 4

private lemma row_two : row 2 = (List.range 8).map seed := by
  norm_num [row, cutoffs, List.range_succ, staircaseSum, seed]
  ring_nf
  trivial

private lemma seed_nonneg {i : ℕ} (hi : i < 8) : HasNonnegCoeffs (seed i) := by
  apply row_nonneg 2
  rw [row_two]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private lemma seed_consecutive (i : ℕ) (hi : i < 7) :
    StrictInterl (seed i) (seed (i + 1)) := by
  by_cases heq : i = 6
  · subst i
    apply Interlaces.toStrictInterl
    simp only [seed]
    rr_interlaces_explicit
  · have hil : i < 6 := by lia
    apply strictInterl_of_strictInterl_mul_X_of_sameDegree_of_roots_nonpos
    · apply Interlaces.toStrictInterl
      interval_cases i <;> simp only [seed] <;> rr_interlaces_explicit
    · have hd : ∀ j < 7, (seed j).natDegree = 3 := by
        intro j hj
        interval_cases j <;> simp only [seed] <;> compute_degree!
      rw [hd i (by lia), hd (i + 1) (by lia)]
    · exact roots_nonpos_of_hasNonnegCoeffs (seed_nonneg (by lia))

private lemma seed_interlacing : IsInterlacingSeqNonneg (row 2) := by
  have hext : StrictInterl (seed 0) (seed 7) :=
    (by simp only [seed]; rr_interlaces_explicit : Interlaces (seed 0) (seed 7)).toStrictInterl
  have hpair := strictInterl_chain_of_consecutive_of_endpoint seed 0 7
    (fun k _ hk => seed_consecutive k hk) hext
  constructor
  · intro p hp
    rw [row_two] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' : i ≤ 7 := by simp only [List.mem_range] at hi; lia
    exact ⟨(hpair i i (by lia) le_rfl hi').1, seed_nonneg (by lia)⟩
  · rw [isInterlacingSeq_iff_pairwise, row_two]
    apply List.pairwise_iff_get.mpr
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hj : j.val < 8 := by simpa using j.isLt
    exact hpair i.val j.val (by lia) hij.le (by lia)

private lemma row_interlacing_succ {k : ℕ} (h : IsInterlacingSeqNonneg (row k)) :
    IsInterlacingSeqNonneg (row (k + 1)) := by
  have hin : IsInterlacingSeq0NonnegRealRooted (row k) :=
    ⟨h.toIsInterlacingSeq0Nonneg, fun p hp _ => h.realRooted p hp⟩
  have hout := thresholdMatrix_one_preserves_interlacing (cutoffs (k + 2))
    (pairwise_cutoffs _) (row k) rfl hin
  have heq : matPolyAction
      (thresholdMatrix (row k).length ((cutoffs (k + 2)).map (fun t => (t, 1))))
      (row k) = row (k + 1) := by
    simp only [matPolyAction, thresholdMatrix, List.map_map, Function.comp_def,
      thresholdRow_one_action_eq_staircaseSum, row]
  rw [heq] at hout
  exact hout.1.sublist_of_realRooted_of_ne (List.Sublist.refl _) hout.2
    (fun p hp => row_ne_zero (k + 1) hp)

/-- The normalized type D refined row is interlacing at every rank at least four. -/
theorem row_interlacing (k : ℕ) : IsInterlacingSeqNonneg (row (k + 2)) := by
  induction k with
  | zero => exact seed_interlacing
  | succ k ih => exact row_interlacing_succ ih

lemma sum_row_interlaces_entry {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p ∈ row (k + 1)) : StrictInterl (row k).sum p := by
  have hseq : IsInterlacingSeqNonneg (row (k + 1)) := by
    have heq : k - 1 + 2 = k + 1 := by lia
    simpa only [heq] using row_interlacing (k - 1)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  have hz : 0 < (row (k + 1)).length := by rw [length_row]; lia
  rw [← row_first k]
  by_cases hj0 : j = 0
  · subst j
    exact StrictInterl.refl (row_ne_zero _ (List.getElem_mem _))
      (hseq.realRooted _ (List.getElem_mem _)).2
  · exact List.pairwise_iff_get.mp (isInterlacingSeq_iff_pairwise.mp hseq.2)
      ⟨0, hz⟩ ⟨j, hj⟩ (by change 0 < j; lia)

/-- Consecutive row sums are in oriented proper position. The degree and
absence of common roots are established separately. -/
theorem sum_row_strictInterl_succ {k : ℕ} (hk : 1 ≤ k) :
    StrictInterl (row k).sum (row (k + 1)).sum := by
  apply StrictInterl.sum_left_of_common_left_signed
  · exact fun p hp => sum_row_interlaces_entry hk hp
  · exact fun p hp => (row_nonneg _ p hp).pos_leadingCoeff (row_ne_zero _ hp)
  · intro heq
    have := length_row (k + 1)
    rw [heq, List.length_nil] at this
    lia

/-- The first-entry argument also excludes repeated roots of each sum from rank three. -/
theorem sum_row_hasSimpleRoots {k : ℕ} (hk : 1 ≤ k) : HasSimpleRoots (row k).sum := by
  intro r hr
  have hr1 : r ≠ 1 := by
    intro heq
    subst r
    exact (ne_of_gt (row_eval_one_pos k).2) hr
  have hm := (Polynomial.rootMultiplicity_pos (sum_row_ne_zero k)).mpr hr
  by_contra hne
  have htwo : 2 ≤ (row k).sum.rootMultiplicity r := by lia
  apply not_common_row_root (k + 1) hr1
  intro p hp
  have hb := (sum_row_interlaces_entry hk hp).rootMultiplicity_bounds r
  have hpos : 0 < p.rootMultiplicity r := by lia
  exact (Polynomial.rootMultiplicity_pos (row_ne_zero _ hp)).mp hpos

private lemma sum_get (fs : List ℝ[X]) : (∑ i : Fin fs.length, fs.get i) = fs.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

/-- At a root of the preceding sum, all entries of the next row have the same
weak sign. Their sum can vanish only if every entry does. -/
theorem not_common_sum_root {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : (row k).sum.IsRoot r) : ¬ (row (k + 1)).sum.IsRoot r := by
  intro hnext
  have hder := (sum_row_hasSimpleRoots hk).eval_derivative_ne_zero hr
  have hpos : HasPosLeadingCoeff (row k).sum :=
    (hasNonnegCoeffs_sum _ (row_nonneg k)).pos_leadingCoeff (sum_row_ne_zero k)
  have hsign : ∀ i : Fin (row (k + 1)).length,
      ((row (k + 1)).get i).eval r * (row k).sum.derivative.eval r ≤ 0 := by
    intro i
    exact (sum_row_interlaces_entry hk (List.get_mem _ i)).eval_mul_derivative_nonpos_of_left_root
      hpos
        ((row_nonneg _ _ (List.get_mem _ i)).pos_leadingCoeff
          (row_ne_zero _ (List.get_mem _ i))) hr
  have hsum : (∑ i : Fin (row (k + 1)).length,
      ((row (k + 1)).get i).eval r * (row k).sum.derivative.eval r) = 0 := by
    rw [← Finset.sum_mul, ← eval_finsetSum, sum_get, hnext.eq_zero, zero_mul]
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hsign i).mp hsum
  have hr1 : r ≠ 1 := by
    intro heq
    subst r
    exact (ne_of_gt (row_eval_one_pos k).2) hr
  apply not_common_row_root (k + 1) hr1
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  exact (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_right hder

private lemma coeff_le_sum {fs : List ℝ[X]} (hnn : ∀ p ∈ fs, HasNonnegCoeffs p)
    {p : ℝ[X]} (hp : p ∈ fs) (n : ℕ) : p.coeff n ≤ fs.sum.coeff n := by
  induction fs with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q fs ih =>
    have htail : ∀ p ∈ fs, HasNonnegCoeffs p := fun p hp => hnn p (by simp [hp])
    rw [List.sum_cons, coeff_add]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_add_of_nonneg_right (hasNonnegCoeffs_sum fs htail n)
    · exact (ih htail hp).trans (le_add_of_nonneg_left (hnn q (by simp) n))

lemma row_degree_le (k : ℕ) : ∀ p ∈ row k, p.natDegree ≤ k + 2 := by
  induction k with
  | zero =>
    intro p hp
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> compute_degree <;> norm_num
  | succ k ih =>
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    have htake : ((row k).take j).sum.natDegree ≤ k + 2 := natDegree_list_sum_le_of_forall_le
      (fun p hp => ih p (List.mem_of_mem_take hp))
    have hdrop : ((row k).drop j).sum.natDegree ≤ k + 2 := natDegree_list_sum_le_of_forall_le
      (fun p hp => ih p (List.mem_of_mem_drop hp))
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le htake).trans
        (by lia)
    · exact hdrop.trans (by lia)

lemma X_mul_sum_mem (k : ℕ) : X * (row k).sum ∈ row (k + 1) := by
  rw [← staircaseSum_length, row]
  apply List.mem_map.mpr
  refine ⟨(row k).length, mem_cutoffs.mpr ?_, rfl⟩
  rw [length_row]

lemma coeff_sum_row_top_pos (k : ℕ) : 0 < (row k).sum.coeff (k + 2) := by
  induction k with
  | zero => norm_num [row, coeff_add, coeff_X_pow, coeff_one, coeff_X]
  | succ k ih =>
    have hle := coeff_le_sum (row_nonneg (k + 1)) (X_mul_sum_mem k) (k + 1 + 2)
    rw [show k + 1 + 2 = (k + 2) + 1 by lia, coeff_X_mul] at hle
    exact ih.trans_le hle

lemma natDegree_sum_row (k : ℕ) : (row k).sum.natDegree = k + 2 := by
  exact le_antisymm (natDegree_list_sum_le_of_forall_le (row_degree_le k))
    (Polynomial.le_natDegree_of_ne_zero (coeff_sum_row_top_pos k).ne')

lemma natDegree_polynomial (n : ℕ) (hn : 2 ≤ n) : (polynomial n).natDegree = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have heq : 2 + k = k + 2 := by lia
  rw [heq]
  exact natDegree_sum_row k

/-- Weak consecutive interlacing holds from rank two, including its double root. -/
theorem interlaces_succ (n : ℕ) (hn : 2 ≤ n) :
    Interlaces (polynomial n) (polynomial (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  by_cases hk : k = 0
  · subst k
    exact interlaces_two_three
  · have heq : 2 + k = k + 2 := by lia
    rw [heq]
    change Interlaces (row k).sum (row (k + 1)).sum
    exact (sum_row_strictInterl_succ (by lia)).toInterlaces
      (by rw [natDegree_sum_row, natDegree_sum_row])

/-- From rank three the consecutive pair has no common real root. Together
with `interlaces_succ`, this is strict interlacing in the root-inequality sense. -/
theorem no_common_root_succ (n : ℕ) (hn : 3 ≤ n) {r : ℝ}
    (hr : (polynomial n).IsRoot r) : ¬ (polynomial (n + 1)).IsRoot r := by
  have hn2 : 2 ≤ n := by lia
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
  have heq : 2 + k = k + 2 := by lia
  rw [heq] at hr ⊢
  exact not_common_sum_root (by lia) hr

lemma eval_sum_row_zero_ne (k : ℕ) : (row k).sum.eval 0 ≠ 0 := by
  intro hsum
  have hnonneg : ∀ i : Fin (row k).length, 0 ≤ ((row k).get i).eval 0 := by
    intro i
    rw [← coeff_zero_eq_eval_zero]
    exact row_nonneg k _ (List.get_mem _ i) 0
  have hsum' : (∑ i : Fin (row k).length, ((row k).get i).eval 0) = 0 := by
    rw [← eval_finsetSum, sum_get, hsum]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).mp hsum'
  apply not_common_row_root k (by norm_num : (0 : ℝ) ≠ 1)
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  exact hz i (Finset.mem_univ i)

/-- Every root of every type D Eulerian polynomial of rank at least two is negative. -/
theorem roots_neg (n : ℕ) (hn : 2 ≤ n) : ∀ r ∈ (polynomial n).roots, r < 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have heq : 2 + k = k + 2 := by lia
  rw [heq]
  exact roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (hasNonnegCoeffs_sum _ (row_nonneg k))
    (by rw [coeff_zero_eq_eval_zero]; exact eval_sum_row_zero_ne k)

/-- Every type D Eulerian polynomial from rank three has simple real roots. -/
theorem hasSimpleRoots (n : ℕ) (hn : 3 ≤ n) : HasSimpleRoots (polynomial n) := by
  have h := (interlaces_succ n (by lia)).toStrictInterl
  exact (h.hasSimpleRoots_of_no_common_root
    (fun _ hr => no_common_root_succ n hn hr.1 hr.2)).1

private lemma interleaves_lt_of_no_common :
    ∀ {ss rs : List ℝ}, List.Interleaves (· ≤ ·) ss rs →
      (∀ a ∈ ss, ∀ b ∈ rs, a ≠ b) → List.Interleaves (· < ·) ss rs
  | _, _, .nil_nil, _ => .nil_nil
  | _, _, .nil_singleton a, _ => .nil_singleton a
  | _, _, .cons_symm hab h, hne => by
    refine .cons_symm (lt_of_le_of_ne hab (hne _ (by simp) _ (by simp)).symm)
      (interleaves_lt_of_no_common h ?_)
    exact fun a ha b hb => (hne b hb a (by simp [ha])).symm

/-- Strict consecutive interlacing, with genuinely strict comparisons between
the canonical increasingly sorted root lists, for every rank at least three. -/
theorem strict_interlacing_succ (n : ℕ) (hn : 3 ≤ n) :
    List.Interleaves (· < ·) ((polynomial n).roots.sort (· ≤ ·))
      ((polynomial (n + 1)).roots.sort (· ≤ ·)) := by
  have h := (interlaces_succ n (by lia)).toStrictInterl
  have hdeg := (Interlaces.iff_strictInterl_and_natDegree.mp (interlaces_succ n (by lia))).2
  obtain ⟨ss, rs, _, _, _, hss, hrs, hssEq, hrsEq, hinter⟩ :=
    h.exists_interleaves_of_succDegree hdeg.symm
  have hne : ∀ a ∈ ss, ∀ b ∈ rs, a ≠ b := by
    intro a ha b hb heq
    subst b
    have ha' : (polynomial n).IsRoot a := by
      apply (mem_roots h.1.1).mp
      rw [← hssEq]
      exact Multiset.mem_coe.mpr ha
    have hb' : (polynomial (n + 1)).IsRoot a := by
      apply (mem_roots h.2.1.1).mp
      rw [← hrsEq]
      exact Multiset.mem_coe.mpr hb
    exact no_common_root_succ n hn ha' hb'
  have hstrict := interleaves_lt_of_no_common hinter hne
  have hssCan : ss = (polynomial n).roots.sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise' hss (Multiset.pairwise_sort _ _)
    exact Multiset.coe_eq_coe.mp (hssEq.trans (Multiset.sort_eq ..).symm)
  have hrsCan : rs = (polynomial (n + 1)).roots.sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise' hrs (Multiset.pairwise_sort _ _)
    exact Multiset.coe_eq_coe.mp (hrsEq.trans (Multiset.sort_eq ..).symm)
  rwa [hssCan, hrsCan] at hstrict

end RealRooted.TypeDEulerian
