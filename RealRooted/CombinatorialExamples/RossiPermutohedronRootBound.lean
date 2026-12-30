module

public import RealRooted.CombinatorialExamples.RossiPermutohedron
import Mathlib.Tactic
import RealRooted.CombinatorialExamples.RossiPermutohedronEulerian

/-!
# Rossi's Conjecture 9.7 below the golden ratio: reduction to a bound at roots (issue #2971)

Write `S_n(y)` for `rossiInvDes q (n - 1)` (Rossi's descent–inversion polynomial with `-y`
substituted) and `χ_n(q;t)` for `rossiChi q n` (G. Rossi, arXiv:2611.25741, Conjecture 9.7).
The merged results prove that `χ_n` has `n` simple positive roots for `q = 1` and for
`q ≥ (1 + √5) / 2`.  The golden-ratio proof samples `(1 + y) S_n(y) - 1` at the roots of
`S_{n-1}`: the negative signs there are automatic, and the positive signs come from the
amplitude bound, which needs `(q - 1) (q ^ 2 - 1) ≥ 1`.

Here we isolate exactly what is missing for `1 ≤ q < (1 + √5) / 2`, as in RealRooted issue #2971.

* `rossiChi_roots_nodup_of_root_bound`: for `q ≥ 1` and `n ≥ 3`, `χ_n` has `n` simple positive
  roots provided `(1 + y) S_n(y) > 1` at every positive root `y` of `S_{n-1}` with
  `S_{n-2}(y) < 0`.
* `neg_mul_le_eval_rossiInvDes_of_root`: at such a root, `S_n(y) ≥ q (1 + y) |S_{n-2}(y)|`
  (the first interior entry of the nonnegative row `n`).
* `rossiChi_roots_nodup_of_neighbour_bound`: hence it suffices that
  `q (1 + y) ^ 2 |S_{n-2}(y)| > 1` at these roots, a bound on two consecutive polynomials only.
* `rossiChi_roots_nodup_three`, `rossiChi_roots_nodup_four`, `rossiChi_roots_nodup_five`:
  Conjecture 9.7 for `n = 3, 4, 5` and every real `q ≥ 1`.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted

/-! ### Signs at the roots of `S_{n-1}` -/

/-- The sign pattern at the sample points, given the bound at roots for the positive signs. -/
private theorem sample_signs_of_bound {q : ℝ} {m : ℕ} {r : Fin m → ℝ} (hrpos : ∀ i, 0 < r i)
    (hroot : ∀ i, (rossiInvDes q m).IsRoot (r i))
    (hprev : ∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * (rossiInvDes q (m - 1)).eval (r i))
    (hnext : ∀ i : Fin m, 0 < (-1) ^ ((i : ℕ) + 1) * (rossiInvDes q (m + 1)).eval (r i))
    (hbound : ∀ y, 0 < y → (rossiInvDes q m).eval y = 0 → (rossiInvDes q (m - 1)).eval y < 0 →
      1 < (1 + y) * (rossiInvDes q (m + 1)).eval y)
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
    have h2 := hbound (r i) hy (hroot i) (by linarith)
    linarith

/-- **Reduction to the bound at roots.**  Let `q ≥ 1` and `n = m + 3`.  If `(1 + y) S_n(y) > 1`
at every positive root `y` of `S_{n-1}` where `S_{n-2}(y) < 0`, then `χ_n(q;t)` has `n` simple
positive real roots.  This is the inequality that the amplitude bound provides for
`q ≥ (1 + √5) / 2`. -/
theorem rossiChi_roots_nodup_of_root_bound {q : ℝ} (hq : 1 ≤ q) (m : ℕ)
    (hbound : ∀ y, 0 < y → (rossiInvDes q (m + 1)).eval y = 0 → (rossiInvDes q m).eval y < 0 →
      1 < (1 + y) * (rossiInvDes q (m + 2)).eval y) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q (m + 3)) ∧ (rossiChi q (m + 3)).roots.Nodup := by
  obtain ⟨r, hr, hrpos, hroot, -, hprev, hnext⟩ :=
    exists_roots_rossiInvDes (by linarith : (0 : ℝ) < q) (m + 1)
  have hF := sample_signs_of_bound hrpos hroot hprev hnext (by simpa using hbound)
  refine rossiChi_isRealRootedIn_of_samples hq (fun i : Fin m => r i.succ)
    (fun a b hab => hr (Fin.succ_lt_succ_iff.2 hab)) (fun i => hrpos _) fun i => ?_
  have := hF i.succ
  simpa [pow_succ] using this

/-! ### Reduction to two consecutive polynomials -/

/-- At a positive root `y` of `S_{k+2}` where `S_{k+1}(y) < 0`, the row of `S_{k+3}` is
nonnegative and its entry of index `1` is `-q (1 + y) S_{k+1}(y)`; hence
`S_{k+3}(y) ≥ q (1 + y) |S_{k+1}(y)|`. -/
theorem neg_mul_le_eval_rossiInvDes_of_root {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (k : ℕ)
    (hroot : (rossiInvDes q (k + 1)).eval y = 0) (hneg : (rossiInvDes q k).eval y < 0) :
    -(q * (1 + y) * (rossiInvDes q k).eval y) ≤ (rossiInvDes q (k + 2)).eval y := by
  have h1 : (rossiEntry q (k + 2) 1).eval y = -(q * (1 + y) * (rossiInvDes q k).eval y) := by
    rw [eval_rossiEntry_succ, hroot]
    simp [eval_rossiEntry_succ]
    ring
  have hnn : ∀ i ∈ range (k + 2 + 1), 0 ≤ (rossiEntry q (k + 2) i).eval y := fun i hi =>
    rossiEntry_eval_nonneg_of_root hq hy k hroot hneg (by simp at hi; lia)
  rw [eval_rossiInvDes q y (k + 2), ← h1]
  exact single_le_sum hnn (by simp)

/-- **Reduction to a neighbour bound.**  Let `q ≥ 1` and `n = m + 3`.  If
`q (1 + y) ^ 2 |S_{n-2}(y)| > 1` at every positive root `y` of `S_{n-1}` where `S_{n-2}(y) < 0`,
then `χ_n(q;t)` has `n` simple positive real roots. -/
theorem rossiChi_roots_nodup_of_neighbour_bound {q : ℝ} (hq : 1 ≤ q) (m : ℕ)
    (hbound : ∀ y, 0 < y → (rossiInvDes q (m + 1)).eval y = 0 → (rossiInvDes q m).eval y < 0 →
      1 < -(q * (1 + y) ^ 2 * (rossiInvDes q m).eval y)) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q (m + 3)) ∧ (rossiChi q (m + 3)).roots.Nodup := by
  refine rossiChi_roots_nodup_of_root_bound hq m fun y hy hroot hneg => ?_
  have h := neg_mul_le_eval_rossiInvDes_of_root (by linarith) hy m hroot hneg
  have h2 := hbound y hy hroot hneg
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h hy1.le]

/-! ### Small cases for every `q ≥ 1` -/

/-- `S_2(y) = 1 - q y`. -/
private theorem eval_rossiInvDes_one (q y : ℝ) : (rossiInvDes q 1).eval y = 1 - q * y := by
  simp [rossiInvDes, rossiEntry_succ, sum_range_succ, rossiEntry_zero]
  ring

/-- `S_3(y) = 1 - 2 q (1 + q) y + q ^ 3 y ^ 2`. -/
private theorem eval_rossiInvDes_two (q y : ℝ) :
    (rossiInvDes q 2).eval y = 1 - 2 * q * (1 + q) * y + q ^ 3 * y ^ 2 := by
  simp [rossiInvDes, rossiEntry_succ, sum_range_succ, rossiEntry_zero]
  ring

/-- **Conjecture 9.7 for `n = 3`.**  For every real `q ≥ 1`, `χ_3(q;t)` has three simple
positive real roots. -/
theorem rossiChi_roots_nodup_three {q : ℝ} (hq : 1 ≤ q) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q 3) ∧ (rossiChi q 3).roots.Nodup :=
  rossiChi_roots_nodup_of_root_bound hq 0 fun y _ _ hneg => by
    norm_num [rossiInvDes_zero] at hneg

/-- **Conjecture 9.7 for `n = 4`.**  For every real `q ≥ 1`, `χ_4(q;t)` has four simple
positive real roots.  At the larger root `y` of `S_3` we have `q y ≥ 1 + 1 / q`, so the
neighbour bound `q (1 + y) ^ 2 (q y - 1) ≥ (1 + y) ^ 2 > 1` holds. -/
theorem rossiChi_roots_nodup_four {q : ℝ} (hq : 1 ≤ q) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q 4) ∧ (rossiChi q 4).roots.Nodup := by
  refine rossiChi_roots_nodup_of_neighbour_bound hq 1 fun y hy hroot hneg => ?_
  rw [eval_rossiInvDes_two] at hroot
  rw [eval_rossiInvDes_one] at hneg ⊢
  have hq0 : 0 < q := by linarith
  -- `s = q y` solves `q s ^ 2 - 2 (1 + q) s + 1 = 0` and `s > 1`, hence `q s ≥ 1 + q`
  have hs : 1 + q ≤ q * (q * y) := by
    by_contra h
    push Not at h
    have h1 : q * (q * y) ^ 2 < (1 + q) * (q * y) := by nlinarith
    nlinarith
  have h1 : 1 ≤ q * (q * y - 1) := by nlinarith
  have h2 : 1 < (1 + y) ^ 2 := by nlinarith
  nlinarith

/-- `S_4(y) = 1 - q (q ^ 3 + 3 q ^ 2 + 4 q + 3) y + q ^ 2 (3 q ^ 3 + 4 q ^ 2 + 3 q + 1) y ^ 2 -
q ^ 6 y ^ 3`. -/
private theorem eval_rossiInvDes_three (q y : ℝ) :
    (rossiInvDes q 3).eval y = 1 - (q ^ 4 + 3 * q ^ 3 + 4 * q ^ 2 + 3 * q) * y +
      (3 * q ^ 5 + 4 * q ^ 4 + 3 * q ^ 3 + q ^ 2) * y ^ 2 - q ^ 6 * y ^ 3 := by
  simp [rossiInvDes, rossiEntry_succ, sum_range_succ, rossiEntry_zero]
  ring

/-- `S_4 < 0` between the root `1 / (q (q + 2))` of the remainder of `S_4` modulo `S_3` and
`1 / q ^ 2`. -/
private theorem eval_three_neg_of_mem {q y : ℝ} (hq : 1 ≤ q) (hy : 0 < y)
    (h0 : 1 < q * (q + 2) * y) (h1 : q ^ 2 * y < 1) :
    1 - (q ^ 4 + 3 * q ^ 3 + 4 * q ^ 2 + 3 * q) * y +
      (3 * q ^ 5 + 4 * q ^ 4 + 3 * q ^ 3 + q ^ 2) * y ^ 2 - q ^ 6 * y ^ 3 < 0 := by
  have ha : 0 < q * (q + 2) * y - 1 := by linarith
  have hb : 0 < 1 - q ^ 2 * y := by linarith
  have hab := mul_pos ha hb
  have hq0 : 0 < q := by linarith
  nlinarith [mul_pos hab hq0, mul_pos hab hy, mul_pos (mul_pos hab hy) hq0,
    mul_pos (mul_pos hab hq0) hq0, mul_nonneg (sub_nonneg.2 hq) hab.le, sq_nonneg (q - 1),
    mul_pos (mul_pos hq0 hq0) hy]

/-- **Conjecture 9.7 for `n = 5`.**  For every real `q ≥ 1`, `χ_5(q;t)` has five simple
positive real roots.  At the middle root `y` of `S_4` we have `q ^ 2 y ≥ 1`, and dividing `S_4`
by `S_3` then gives the neighbour bound. -/
theorem rossiChi_roots_nodup_five {q : ℝ} (hq : 1 ≤ q) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q 5) ∧ (rossiChi q 5).roots.Nodup := by
  refine rossiChi_roots_nodup_of_neighbour_bound hq 2 fun y hy hroot hneg => ?_
  rw [eval_rossiInvDes_three] at hroot
  rw [eval_rossiInvDes_two] at hneg ⊢
  have hq0 : 0 < q := by linarith
  set X := -(1 - 2 * q * (1 + q) * y + q ^ 3 * y ^ 2) with hX
  have hXpos : 0 < X := by linarith
  -- division of `S_4` by `S_3`
  have key : (q ^ 3 + 2 * q ^ 2 + 3 * q + 1 - q ^ 4 * y) * X =
      (q + 1) * (q ^ 2 + q + 1) * (q * (q + 2) * y - 1) := by
    linear_combination (-q) * hroot
  have hy2 : 1 ≤ q ^ 2 * y := by
    by_contra h
    push Not at h
    have hQ : 0 < q ^ 3 + 2 * q ^ 2 + 3 * q + 1 - q ^ 4 * y := by nlinarith
    rcases le_or_gt (q * (q + 2) * y) 1 with h0 | h0
    · have := mul_pos hQ hXpos
      nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < q + 1)
        (by positivity : (0 : ℝ) < q ^ 2 + q + 1)) hXpos]
    · linarith [eval_three_neg_of_mem hq hy h0 h]
  have hR : 2 * (q + 1) * (q ^ 2 + q + 1) ≤
      q * ((q + 1) * (q ^ 2 + q + 1) * (q * (q + 2) * y - 1)) := by
    have : 2 ≤ q * (q * (q + 2) * y - 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this
      (by positivity : (0 : ℝ) ≤ (q + 1) * (q ^ 2 + q + 1))]
  have hQle : q ^ 3 + 2 * q ^ 2 + 3 * q + 1 - q ^ 4 * y ≤ q ^ 3 + q ^ 2 + 3 * q + 1 := by
    nlinarith
  have hqX : 1 < q * X := by
    by_contra h
    push Not at h
    have hQ : 0 < q ^ 3 + 2 * q ^ 2 + 3 * q + 1 - q ^ 4 * y := by
      by_contra hQ
      push Not at hQ
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hQ hXpos.le]
    nlinarith [mul_le_mul_of_nonneg_left h hQ.le]
  have h1 : 1 ≤ (1 + y) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ q * X)]

end RealRooted
