module

public import RealRooted.CombinatorialExamples.ZigzagEulerian.Multiplication
public import RealRooted.CombinatorialExamples.ZigzagEulerian.Residues
public import RealRooted.Basic.ProperPosition
import RealRooted.CombinatorialExamples.ZigzagEulerian.EulerRatios
import RealRooted.CombinatorialExamples.ZigzagEulerian.TransitionBounds
import RealRooted.IntervalDifferential.LinearInsertion
import RealRooted.IntervalDifferential.MobiusRoots
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.Interlacing.MobiusTransform

/-!
# Interlacing from bounds on the zig-zag recurrence

We prove the induction for the actual permutation enumerators. Its scalar bounds
come from finite counts of weak alternating words, pairs of walks and
indecomposable legal words, together with formal series recurrences.
-/

public section

open Polynomial Finset RealRooted.IntervalDifferential

noncomputable section

namespace RealRooted.ZigzagEulerian

variable {n : ℕ} {u : ℝ}

private theorem leading_pos (n : ℕ) : HasPosLeadingCoeff (row n) := by
  unfold HasPosLeadingCoeff
  induction n with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (natDegree_row 0)
    have h := eval_row_one 0
    rw [he, eval_C, pow_zero] at h
    rw [he, leadingCoeff_C, h]
    exact one_pos
  | succ n ih =>
    have hh := leadingCoeff_row_succ n
    exact pos_of_mul_pos_right (hh.symm ▸ mul_pos (by positivity) ih :
      0 < ratio (n + 2) * (row (n + 1)).leadingCoeff) (ratio_pos _).le

private theorem leading_ratio (hr : ratio (n + 2) ≤ 8 / 5) (hn : 2 ≤ (row n).natDegree) :
    3 ≤ (row (n + 1)).leadingCoeff / (row n).leadingCoeff := by
  rw [natDegree_row] at hn
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (row n).leadingCoeff := leading_pos n
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (ratio_pos (n + 2))
  rw [leadingCoeff_row_succ]
  nlinarith [mul_le_mul_of_nonneg_right hr hp.le, mul_le_mul_of_nonneg_right hn' hp.le]

private theorem weighted_flux (h : IsRow (row n)) (hu : u ∈ (row n).roots) :
    ratio (n + 2) * flux (row n) (row (n + 1)) u +
      ∑ j ∈ range n, transition (n + 2) (j + 2) * flux (row n) (row j) u = 1 := by
  have he := congrArg (eval u) (zigzagOperator_row n)
  simp only [zigzagOperator_apply, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
    eval_C, (isRoot_of_mem_roots hu).eq_zero, mul_zero, add_zero, eval_finsetSum] at he
  have hd := mul_ne_zero (sub_ne_zero.mpr (h.sq_lt hu).ne) (h.deriv_ne hu)
  simp only [flux, ← mul_div_assoc, ← Finset.sum_div, ← add_div, ← he, div_self hd]

private theorem flux_bound (h : IsRow (row n)) (hu : u ∈ (row n).roots)
    (hr : ratio (n + 2) ≤ 8 / 5)
    (ha : ∑ j ∈ range n, |transition (n + 2) (j + 2)| ≤ 4 / 5)
    (hz : ∀ j ≤ n, 3 * energy (row n) (row j) +
      ((row j).eval 1 / (row n).eval 1) ^ 2 ≤ 1) :
    1 / 3 ≤ flux (row n) (row (n + 1)) u := by
  have hb : (∑ j ∈ range n, transition (n + 2) (j + 2) * flux (row n) (row j) u) ≤
      (∑ j ∈ range n, |transition (n + 2) (j + 2)|) * (7 / 12) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have he := hz j (mem_range.mp hj).le
    have hc : |flux (row n) (row j) u| ≤ 7 / 12 := by
      rw [abs_le]
      constructor <;> nlinarith [flux_sq_le_energy (row j) hu,
        sq_nonneg ((row j).eval 1 / (row n).eval 1)]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (ratio_pos (n + 2))
  linarith [weighted_flux h hu]

private theorem root_sign (h : IsRow (row n)) (hu : u ∈ (row n).roots)
    (hw : 1 / 3 ≤ flux (row n) (row (n + 1)) u) :
    (row (n + 1)).eval u * (row n).derivative.eval u < 0 := by
  have hpos : 0 < flux (row n) (row (n + 1)) u := by linarith
  have hd := h.deriv_ne hu
  have hx := h.sq_lt hu
  have he := div_mul_cancel₀ ((row (n + 1)).eval u)
    (mul_ne_zero (sub_ne_zero.mpr hx.ne) hd)
  rw [← he, ← flux, mul_assoc, mul_assoc, ← sq]
  exact mul_neg_of_pos_of_neg hpos (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (sq_pos_of_ne_zero hd))

private theorem step_of_flux (h : IsRow (row n))
    (hw : ∀ u ∈ (row n).roots, 1 / 3 ≤ flux (row n) (row (n + 1)) u) :
    IsStep (row n) (row (n + 1)) := by
  have hd : (row (n + 1)).natDegree = (row n).natDegree + 1 := by rw [natDegree_row, natDegree_row]
  have hr : (row (n + 1)).eval 1 = 2 * (row n).eval 1 := by
    rw [eval_row_one, eval_row_one, pow_succ, mul_comm]
  have hl : (row (n + 1)).eval (-1) = -2 * (row n).eval (-1) := by
    rw [eval_row_neg_one, eval_row_neg_one, hr, pow_succ]
    ring
  obtain ⟨hs, hn, hi⟩ := splits_nodup_interval_of_root_derivative_signs
    h.splits h.ne h.nodup h.inside hd (fun u hu ↦ root_sign h hu (hw u hu))
    (by rw [hl]; nlinarith [sq_pos_of_ne_zero h.ends.1])
    (by rw [hr]; nlinarith [sq_pos_of_ne_zero h.ends.2])
  exact ⟨h, ⟨row_ne _, hs, hn, hi⟩, hd, hr, hl, hw⟩

private theorem step_slope (h : IsStep (row n) (row (n + 1))) (hr : ratio (n + 2) ≤ 8 / 5)
    (hd : (row n).natDegree ≠ 0) :
    ∀ s ∈ (row (n + 1)).roots, 3 ≤ slope (row n) (row (n + 1)) s := by
  intro s hs
  apply h.three_le_slope _ _ (leading_ratio hr) hd hs
  · rw [natDegree_row, row_comp_neg_X]
  · rw [natDegree_row, row_comp_neg_X, pow_succ, mul_neg_one]

/-- The diagonal entry of the invariant, also valid for the constant row. -/
private theorem diagonal (n : ℕ) : 3 * energy (row n) (row n) +
    ((row n).eval 1 / (row n).eval 1) ^ 2 ≤ 1 := by
  rw [energy_self, eval_row_one, div_self (by positivity)]
  norm_num

-- The two inequalities concern only the entries of the change of basis.
-- We keep this part independent of how these estimates are obtained.
variable (hr : ∀ n : ℕ, ratio (n + 2) ≤ 8 / 5)
  (ha : ∀ n : ℕ, ∑ j ∈ range n, |transition (n + 2) (j + 2)| ≤ 4 / 5)

include hr ha in
/-- The induction starts with the constant row and no root evaluations. -/
theorem isStep_and_energy_bound (n : ℕ) :
    IsStep (row n) (row (n + 1)) ∧ ∀ j ≤ n, 3 * energy (row n) (row j) +
      ((row j).eval 1 / (row n).eval 1) ^ 2 ≤ 1 := by
  suffices hh : IsRow (row n) ∧ ∀ j ≤ n, 3 * energy (row n) (row j) +
      ((row j).eval 1 / (row n).eval 1) ^ 2 ≤ 1 from
    ⟨step_of_flux hh.1 fun _ hu ↦ flux_bound hh.1 hu (hr n) (ha n) hh.2, hh.2⟩
  induction n with
  | zero =>
    refine ⟨?_, fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj]; exact diagonal _⟩
    refine ⟨row_ne _, ?_, ?_, ?_⟩ <;> rw [eq_C_of_natDegree_eq_zero (natDegree_row 0)] <;> simp
  | succ n ih =>
    have h := step_of_flux ih.1 fun _ hu ↦ flux_bound ih.1 hu (hr n) (ha n) ih.2
    refine ⟨h.right, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact diagonal _
    · exact h.energy_bound (by rw [natDegree_row, natDegree_row]; lia)
        (eval_row_neg_one_sq _) (eval_row_neg_one_sq _) (step_slope h (hr n)) (ih.2 j (by lia))

private theorem mobius_strict : StrictMonoOn mobiusIntervalRoot (Set.Ioo (-1) 1) := by
  intro x hx y hy hxy
  have hx' := hx.1
  have hy' := hy.1
  unfold mobiusIntervalRoot
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

private theorem image_root (x : ℝ) (hx : -1 < x) (he : (row n).eval x = 0) :
    (zigzagEulerianPolynomial (n + 2)).eval (mobiusIntervalRoot x) = 0 := by
  have hx' : x + 1 ≠ 0 := by linarith
  rw [eval_row _ _ hx'] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx')

private theorem swap_roots (h : IsRow (row n)) :
    (zigzagEulerianPolynomial (n + 2)).natDegree = n ∧
      (zigzagEulerianPolynomial (n + 2)).Splits ∧
      (zigzagEulerianPolynomial (n + 2)).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial (n + 2)).roots, r < 0 := by
  have hd := zigzagEulerianPolynomial_natDegree_le_sub_two (by lia : 2 ≤ n + 2)
  rw [Nat.add_sub_cancel] at hd
  simpa only [natDegree_row] using splits_roots_nodup_neg_of_mobius_eval
    (zigzagEulerianPolynomial_ne_zero (n + 2)) (hd.trans_eq (natDegree_row n).symm)
    h.ne h.splits h.nodup h.inside fun z hz _ he ↦ image_root z hz he

private theorem roots_eq_map (h : IsRow (row n)) :
    (zigzagEulerianPolynomial (n + 2)).roots = (row n).roots.map mobiusIntervalRoot := by
  have hnd := h.nodup.map_on (f := mobiusIntervalRoot)
    fun x hx y hy ↦ mobius_strict.injOn (h.inside x hx) (h.inside y hy)
  symm
  apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).mpr ?_)
  · rw [Multiset.card_map, ← h.splits.natDegree_eq_card_roots, natDegree_row]
    exact (card_roots' _).trans_eq (swap_roots h).1
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact (mem_roots (zigzagEulerianPolynomial_ne_zero _)).mpr
      (image_root x (h.inside x hx).1 (isRoot_of_mem_roots hx))

private theorem interlaces_rows (h : IsStep (row n) (row (n + 1))) :
    Interlaces (row n) (row (n + 1)) := by
  refine interlaces_of_eval_mul_derivative_pos h.right.splits (leading_pos _)
    (by rw [h.degree]; lia) fun s hs ↦ ?_
  have hm := (mem_roots h.right.ne).mpr hs
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (h.two_le_slope hm)
  rw [slope, mul_div_assoc] at hp
  have hd := pos_of_mul_pos_right hp (sub_nonneg.mpr (h.right.sq_lt hm).le)
  rcases div_pos_iff.mp hd with h' | h'
  · exact mul_pos h'.2 h'.1
  · exact mul_pos_of_neg_of_neg h'.2 h'.1

private theorem interlaces_swaps (h : IsStep (row n) (row (n + 1))) :
    Interlaces (zigzagEulerianPolynomial (n + 2)) (zigzagEulerianPolynomial (n + 1 + 2)) := by
  obtain ⟨_, _, _, rs, ss, hr', hs', her, hes, hi⟩ := interlaces_rows h
  have hrI : ∀ x ∈ rs, x ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ h.right.inside x (by rw [← her]; exact hx)
  have hsI : ∀ x ∈ ss, x ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ h.left.inside x (by rw [← hes]; exact hx)
  have hm := mobius_strict.monotoneOn
  refine ⟨⟨zigzagEulerianPolynomial_ne_zero _, (swap_roots h.right).2.1⟩,
    ⟨zigzagEulerianPolynomial_ne_zero _, (swap_roots h.left).2.1⟩, ?_,
    rs.map mobiusIntervalRoot, ss.map mobiusIntervalRoot, ?_, ?_, ?_, ?_,
    listInterlaces_map_of_monotoneOn hm hi hsI hrI⟩
  · rw [(swap_roots h.left).1, (swap_roots h.right).1]
  · exact List.pairwise_map.mpr (hr'.imp_of_mem fun hx hy ↦ hm (hrI _ hx) (hrI _ hy))
  · exact List.pairwise_map.mpr (hs'.imp_of_mem fun hx hy ↦ hm (hsI _ hx) (hsI _ hy))
  · rw [roots_eq_map h.right, ← her, Multiset.map_coe]
  · rw [roots_eq_map h.left, ← hes, Multiset.map_coe]

include hr ha in
/-- The two scalar bounds imply the real-rootedness theorem for every positive size. -/
theorem zigzagEulerianPolynomial_roots_of_transition_le (m : ℕ) (hm : 1 ≤ m) :
    (zigzagEulerianPolynomial m).natDegree = m - 2 ∧
      (zigzagEulerianPolynomial m).Splits ∧
      (zigzagEulerianPolynomial m).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial m).roots, r < 0 := by
  by_cases he : m = 1
  · simp [he, zigzagEulerianPolynomial_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by lia : 2 ≤ m)
  rw [Nat.add_sub_cancel]
  exact swap_roots (isStep_and_energy_bound hr ha k).1.left

include hr ha in
/-- Coprimality at the level of roots makes the inequalities in the interlacing strict. -/
theorem interlaces_disjoint_of_transition_le (m : ℕ) (hm : 2 ≤ m) :
    Interlaces (zigzagEulerianPolynomial m) (zigzagEulerianPolynomial (m + 1)) ∧
    Disjoint (zigzagEulerianPolynomial m).roots (zigzagEulerianPolynomial (m + 1)).roots := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := (isStep_and_energy_bound hr ha k).1
  rw [show k + 2 + 1 = k + 1 + 2 by lia]
  refine ⟨interlaces_swaps h, ?_⟩
  rw [roots_eq_map h.left, roots_eq_map h.right, Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hz'
  have heq := mobius_strict.injOn (h.right.inside y hy) (h.left.inside x hx) he
  subst y
  exact h.eval_ne hx (isRoot_of_mem_roots hy)

/-- The partial fraction proof of simple negative roots of the swap polynomial,
including the constant polynomials of sizes one and two. -/
theorem zigzagEulerianPolynomial_roots_of_residues (m : ℕ) (hm : 1 ≤ m) :
    (zigzagEulerianPolynomial m).natDegree = m - 2 ∧
      (zigzagEulerianPolynomial m).Splits ∧
      (zigzagEulerianPolynomial m).roots.Nodup ∧
      ∀ r ∈ (zigzagEulerianPolynomial m).roots, r < 0 :=
  zigzagEulerianPolynomial_roots_of_transition_le ratio_le sum_abs_transition_le m hm

/-- Consecutive zig-zag Eulerian polynomials strictly interlace, starting with the
constant polynomial of size two. In particular, they have no common root. -/
theorem zigzagEulerianPolynomial_interlaces_disjoint (m : ℕ) (hm : 2 ≤ m) :
    Interlaces (zigzagEulerianPolynomial m) (zigzagEulerianPolynomial (m + 1)) ∧
    Disjoint (zigzagEulerianPolynomial m).roots (zigzagEulerianPolynomial (m + 1)).roots :=
  interlaces_disjoint_of_transition_le ratio_le sum_abs_transition_le m hm

end RealRooted.ZigzagEulerian
