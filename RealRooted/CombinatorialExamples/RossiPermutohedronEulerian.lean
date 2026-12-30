module

public import RealRooted.CombinatorialExamples.RossiPermutohedron
import Mathlib.Tactic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges

/-!
# Rossi's polynomial at `q = 1`: sample points and the Eulerian series (issue #2971)

This file prepares the proof of Rossi's Conjecture 6.16 (G. Rossi, arXiv:2611.25741), following
the first comment of RealRooted issue #2971.  Write `S_n(y)` for `rossiInvDes q (n - 1)` and
`B(y) = (1 + y) S_n(y)`.

* `rossiChi_isRealRootedIn_of_samples`: for `q ≥ 1`, if `B - 1` alternates in sign at points
  `0 < y_3 < ⋯ < y_{n-1}`, then `χ_n(q;t)` has `n` simple positive roots.  The two remaining roots
  come from `eval_one_rossiChiQuot_neg` (`χ_n/(t - 1) < 0` at `t = 1`).
* `rossiChi_roots_nodup_of_golden`: with the merged amplitude bound this gives Conjecture 9.7 for
  `q ≥ (1 + √5) / 2` in the full form (`n` simple positive roots of `χ_n`).
* `eval_rossiInvDes_one_eq_tsum`: the Eulerian series
  `S_{m+1}(y) = (1 + y) ^ (m + 2) ∑_j (j + 1) ^ (m + 1) (-y) ^ j` for `|y| < 1` at `q = 1`,
  proved from the first-entry recurrence.
* `eval_rossiInvDes_one_inv`: the palindromic symmetry `S_{m+1}(y) = (-y) ^ m S_{m+1}(1/y)`.
* `one_lt_alt_series_first_range` and `alt_series_lt_neg_one_two`: the sign estimates of the
  first range, at `y = e^{-n/k}` for `4 k ^ 2 ≤ n` and at `y = 3 / 2 ^ n` for `k = 2`.

The second range (Rossi's residue formula) is in `RossiPermutohedronResidue`.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted


/-! ### Private helpers copied from `RossiPermutohedron` -/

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

private theorem rossiEntry_eval_zero (q : ℝ) (m : ℕ) :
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

private theorem one_lt_mul_eval_of_root {q y : ℝ} (hq : 1 < q)
    (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1)) (hy : 0 < y) (k : ℕ)
    (hroot : (rossiInvDes q (k + 1)).eval y = 0) (hneg : (rossiInvDes q k).eval y < 0) :
    1 < (1 + y) * (rossiInvDes q (k + 2)).eval y := by
  have hamp := one_add_pow_le_eval_rossiInvDes hq hq2 (k + 2) fun j hj =>
    rossiEntry_eval_nonneg_of_root (by linarith) hy k hroot hneg hj
  have h1 : 1 < (1 + y) ^ (k + 2 + 1) := one_lt_pow₀ (by linarith) (by lia)
  rw [pow_succ] at h1
  nlinarith

private theorem sample_signs {q : ℝ} (hq : 1 < q) (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1)) {m : ℕ}
    {r : Fin m → ℝ} (hrpos : ∀ i, 0 < r i) (hroot : ∀ i, (rossiInvDes q m).IsRoot (r i))
    (hprev : ∀ i : Fin m, 0 < (-1) ^ (i : ℕ) * (rossiInvDes q (m - 1)).eval (r i))
    (hnext : ∀ i : Fin m, 0 < (-1) ^ ((i : ℕ) + 1) * (rossiInvDes q (m + 1)).eval (r i))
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
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.2; lia⟩
    have h0 : 0 < -1 * (rossiInvDes q k).eval (r i) := by
      have := hprev i
      rwa [ho.neg_one_pow] at this
    have h2 : 1 < (1 + r i) * (rossiInvDes q (k + 1 + 1)).eval (r i) :=
      one_lt_mul_eval_of_root hq hq2 hy k (hroot i) (by linarith)
    linarith

/-! ### The linear coefficient and the value of the quotient at `t = 1` -/

/-- The linear coefficients of the first-entry rows are nonpositive, and the linear
coefficient of `S_{m+1}` is at most `-m`, for `q ≥ 1`. -/
private theorem coeff_one_rossi {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    (∀ i ≤ m, (rossiEntry q m i).coeff 1 ≤ 0) ∧ (rossiInvDes q m).coeff 1 ≤ -(m : ℝ) := by
  induction m with
  | zero => simp [rossiEntry_zero, rossiInvDes_zero, coeff_one]
  | succ m ih =>
    obtain ⟨hE, hS⟩ := ih
    have hc0 : ∀ i ≤ m + 1, (∑ j ∈ range i, rossiEntry q m j).coeff 0 =
        if i = 0 then 0 else 1 := by
      intro i hi
      rw [finsetSum_coeff]
      simp_rw [coeff_zero_eq_eval_zero]
      rw [sum_congr rfl fun j hj => rossiEntry_eval_zero q m j (by simp at hj; lia)]
      rcases i with _ | i <;> simp
    have hrow : ∀ i ≤ m + 1, (rossiEntry q (m + 1) i).coeff 1 =
        q ^ i * ((rossiInvDes q m).coeff 1 - (∑ j ∈ range i, rossiEntry q m j).coeff 1 -
          (∑ j ∈ range i, rossiEntry q m j).coeff 0) := by
      intro i _
      rw [rossiEntry_succ, coeff_C_mul, coeff_sub, add_mul, one_mul, coeff_add,
        show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul]
      ring
    have htail : ∀ i ≤ m + 1, (rossiInvDes q m).coeff 1 -
        (∑ j ∈ range i, rossiEntry q m j).coeff 1 ≤ 0 := by
      intro i hi
      rw [rossiInvDes, finsetSum_coeff, finsetSum_coeff, ← sum_range_add_sum_Ico _ hi]
      have : ∑ j ∈ Ico i (m + 1), (rossiEntry q m j).coeff 1 ≤ 0 :=
        sum_nonpos fun j hj => hE j (by simp at hj; lia)
      linarith
    have hneg : ∀ i ∈ range (m + 1), (rossiEntry q (m + 1) (i + 1)).coeff 1 ≤ -1 := by
      intro i hi
      have hi' : i + 1 ≤ m + 1 := by simp at hi; lia
      rw [hrow _ hi', hc0 _ hi']
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      have h1 : 1 ≤ q ^ (i + 1) := one_le_pow₀ hq
      have h2 := htail _ hi'
      nlinarith
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases i with _ | i
      · rw [hrow 0 (by lia)]
        simp only [pow_zero, range_zero, sum_empty, coeff_zero, sub_zero, one_mul]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      · exact (hneg i (by simp; lia)).trans (by norm_num)
    · rw [rossiInvDes, finsetSum_coeff, sum_range_succ']
      have hsum : ∑ i ∈ range (m + 1), (rossiEntry q (m + 1) (i + 1)).coeff 1 ≤
          ∑ _i ∈ range (m + 1), (-1 : ℝ) := sum_le_sum hneg
      have h0 : (rossiEntry q (m + 1) 0).coeff 1 = (rossiInvDes q m).coeff 1 := by
        rw [hrow 0 (by lia)]
        simp
      simp only [sum_const, card_range, nsmul_eq_mul, mul_neg, mul_one] at hsum
      push_cast at hsum ⊢
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith

/-- An explicit cofactor: `χ_n(q;t) = (t - 1) G(t)` with
`G = t ^ (n - 1) + ∑_{k ≥ 1} c_k (1 - t) ^ (k - 1) t ^ (n - 1 - k)`. -/
private theorem rossiChi_eq_mul (q : ℝ) (n : ℕ) :
    rossiChi q (n + 1) = (X - C 1) * (X ^ n + ∑ k ∈ range n,
      C ((rossiInvDes q n).coeff (k + 1)) * (1 - X) ^ k * X ^ (n - 1 - k)) := by
  rw [rossiChi, sum_range_succ', Nat.add_sub_cancel, coeff_zero_eq_eval_zero,
    eval_zero_rossiInvDes, mul_add, mul_sum]
  have hterm : ∀ k ∈ range n, C ((rossiInvDes q n).coeff (k + 1)) * (1 - X) ^ (k + 1) *
      X ^ (n - (k + 1)) = -((X - C 1) * (C ((rossiInvDes q n).coeff (k + 1)) *
        (1 - X) ^ k * X ^ (n - 1 - k))) := by
    intro k _
    rw [show n - (k + 1) = n - 1 - k by lia, pow_succ]
    simp only [map_one]
    ring
  rw [sum_congr rfl hterm, sum_neg_distrib]
  simp only [map_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
  ring

/-- The quotient `χ_n(q;t) / (t - 1)` at `t = 1` is `1 + c_1`, with `c_1` the linear
coefficient of `S_n`. -/
theorem eval_one_rossiChiQuot (q : ℝ) (n : ℕ) :
    (rossiChiQuot q (n + 1)).eval 1 = 1 + (rossiInvDes q n).coeff 1 := by
  have h := X_sub_C_one_mul_rossiChiQuot q (by lia : 1 ≤ n + 1)
  rw [rossiChi_eq_mul] at h
  rw [mul_left_cancel₀ (X_sub_C_ne_zero 1) h]
  rcases n with _ | n
  · simp [rossiInvDes_zero, coeff_one]
  · simp only [eval_add, eval_pow, eval_X, one_pow, eval_finsetSum, eval_mul, eval_C,
      eval_sub, eval_one, sub_self, mul_one]
    rw [sum_range_succ']
    simp

/-- The value of the quotient at `t = 1` is negative for `q ≥ 1` and `n ≥ 3`. -/
theorem eval_one_rossiChiQuot_neg {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 2 ≤ n) :
    (rossiChiQuot q (n + 1)).eval 1 < 0 := by
  rw [eval_one_rossiChiQuot]
  have h := (coeff_one_rossi hq n).2
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Roots from sample points -/

/-- A monic polynomial of degree at most `K + 1` with alternating signs at decreasing points
`1 ≥ τ 0 > ⋯ > τ (K - 1) > 0` (negative at `τ 0`) and the matching sign at `0` has only simple
positive roots. -/
private theorem isRealRootedIn_of_samples {g : ℝ[X]} (hg : g.Monic) {K : ℕ}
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

/-- **Reduction to sample points.**  Let `q ≥ 1` and `n = m + 3`.  If there are points
`0 < y_3 < ⋯ < y_{n-1}` (here `r 0 < ⋯ < r (m - 1)`) at which `(1 + y) S_n(y) - 1` alternates
in sign, starting positive, then `χ_n(q;t)` has `n` simple positive real roots.  The two roots
not accounted for by the sample points come from `χ_n(q;t)/(t - 1)` being negative at `t = 1`
(`eval_one_rossiChiQuot_neg`) and monic. -/
theorem rossiChi_isRealRootedIn_of_samples {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (r : Fin m → ℝ)
    (hr : StrictMono r) (hrpos : ∀ i, 0 < r i)
    (hF : ∀ i : Fin m, 0 < (-1) ^ (i : ℕ) *
      ((1 + r i) * (rossiInvDes q (m + 2)).eval (r i) - 1)) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q (m + 3)) ∧ (rossiChi q (m + 3)).roots.Nodup := by
  have hq0 : 0 < q := by linarith
  set g := rossiChiQuot q (m + 3) with hg
  have hfac (t : ℝ) : (rossiChi q (m + 3)).eval t = (t - 1) * g.eval t := by
    rw [← X_sub_C_one_mul_rossiChiQuot q (by lia : 1 ≤ m + 3)]
    simp [hg]
  set τ : Fin m → ℝ := fun i => (1 + r i)⁻¹ with hτ
  have hτpos (i : Fin m) : 0 < τ i := inv_pos.2 (by linarith [hrpos i])
  have hτlt (i : Fin m) : τ i < 1 := inv_lt_one_of_one_lt₀ (by linarith [hrpos i])
  have hτanti : StrictAnti τ := fun a b hab => by
    simp only [hτ]
    exact (inv_lt_inv₀ (by linarith [hrpos b]) (by linarith [hrpos a])).2 (by linarith [hr hab])
  have hgτ (i : Fin m) : 0 < (-1) ^ (i : ℕ) * g.eval (τ i) := by
    have hy := hrpos i
    have h1 : (1 - τ i) / τ i = r i := by
      simp only [hτ]
      field_simp
      ring
    have hchi := eval_rossiChi (q := q) (by lia : 1 ≤ m + 3) (hτpos i).ne'
    rw [h1, hfac, show m + 3 - 1 = m + 2 by lia] at hchi
    have hτ1 : τ i * (1 + r i) = 1 := by simp only [hτ]; field_simp
    have hpow : τ i ^ (m + 2) = τ i ^ (m + 3) * (1 + r i) := by
      rw [show m + 3 = m + 2 + 1 from rfl, pow_succ]
      linear_combination (-(τ i ^ (m + 2))) * hτ1
    rw [hpow] at hchi
    have key : (1 - τ i) * ((-1) ^ (i : ℕ) * g.eval (τ i)) =
        τ i ^ (m + 3) * ((-1) ^ (i : ℕ) *
          ((1 + r i) * (rossiInvDes q (m + 2)).eval (r i) - 1)) := by
      linear_combination (-(-1 : ℝ) ^ (i : ℕ)) * hchi
    have hprod : 0 < (1 - τ i) * ((-1) ^ (i : ℕ) * g.eval (τ i)) := by
      rw [key]
      exact _root_.mul_pos (pow_pos (hτpos i) _) (hF i)
    exact pos_of_mul_pos_right hprod (by linarith [hτlt i])
  have hg0 : 0 < (-1) ^ (m + 2) * g.eval 0 := by
    have h := eval_zero_rossiChi q (by lia : 1 ≤ m + 3)
    rw [hfac, show m + 3 - 1 = m + 2 by lia] at h
    have hc := neg_one_pow_mul_coeff_rossiInvDes_pos hq0 (m + 2)
    have : g.eval 0 = (rossiInvDes q (m + 2)).coeff (m + 2) := by linarith
    rw [this]
    exact hc
  have hg1 : g.eval 1 < 0 := eval_one_rossiChiQuot_neg hq (by lia : 2 ≤ m + 2)
  -- the decreasing points `1 > τ 0 > ⋯ > τ (m - 1) > 0`
  set τ' : Fin (m + 1) → ℝ := Fin.cons 1 τ with hτ'
  have hτ'anti : StrictAnti τ' := by
    intro a b hab
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b =>
      induction a using Fin.cases with
      | zero => simpa [τ'] using hτlt b
      | succ a => simpa [τ'] using hτanti (Fin.succ_lt_succ_iff.1 hab)
  have hτ'pos (i : Fin (m + 1)) : 0 < τ' i := by
    induction i using Fin.cases with
    | zero => simp [τ']
    | succ i => simpa [τ'] using hτpos i
  have hτ'le (i : Fin (m + 1)) : τ' i ≤ 1 := by
    induction i using Fin.cases with
    | zero => simp [τ']
    | succ i => simpa [τ'] using (hτlt i).le
  have hτ'sign (i : Fin (m + 1)) : 0 < (-1) ^ ((i : ℕ) + 1) * g.eval (τ' i) := by
    induction i using Fin.cases with
    | zero => simpa [τ'] using hg1
    | succ i =>
      have := hgτ i
      simpa [τ', pow_succ] using this
  obtain ⟨hgr, hgn⟩ := isRealRootedIn_of_samples (rossiChiQuot_monic q (by lia))
    ((natDegree_rossiChiQuot_le q (m + 3)).trans (by lia)) τ' hτ'anti hτ'pos hτ'le hτ'sign
    (by simpa using hg0)
  rw [← X_sub_C_one_mul_rossiChiQuot q (by lia : 1 ≤ m + 3)]
  refine ⟨(IsRealRootedIn.X_sub_C (Set.mem_Ioi.2 one_pos)).mul hgr, ?_⟩
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) hgr.1), roots_X_sub_C,
    Multiset.singleton_add, Multiset.nodup_cons]
  exact ⟨fun h => by
    have := (mem_roots hgr.1).1 h
    rw [IsRoot] at this
    linarith, hgn⟩

/-- **Rossi's Conjecture 9.7 for `q ≥ (1 + √5) / 2`, full form.**  For real `q > 1` with
`(q - 1) (q ^ 2 - 1) ≥ 1` and `n ≥ 3`, `χ_n(q;t)` has `n` simple positive real roots (so `t = 1`
is a simple root, and `χ_n(q;t)/(t - 1)` has a root above `1`). -/
theorem rossiChi_roots_nodup_of_golden {q : ℝ} (hq : 1 < q)
    (hq2 : 1 ≤ (q - 1) * (q ^ 2 - 1)) {n : ℕ} (hn : 3 ≤ n) :
    IsRealRootedIn (Set.Ioi 0) (rossiChi q n) ∧ (rossiChi q n).roots.Nodup := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by lia⟩
  obtain ⟨r, hr, hrpos, hroot, -, hprev, hnext⟩ :=
    exists_roots_rossiInvDes (by linarith : (0 : ℝ) < q) (m + 1)
  have hF := sample_signs hq hq2 hrpos hroot hprev hnext
  refine rossiChi_isRealRootedIn_of_samples hq.le (fun i : Fin m => r i.succ)
    (fun a b hab => hr (Fin.succ_lt_succ_iff.2 hab)) (fun i => hrpos _) fun i => ?_
  have := hF i.succ
  simpa [pow_succ] using this



/-! ### The Eulerian series at `q = 1` -/

private theorem summable_series (a b : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ a * (j : ℝ) ^ b * x ^ j := by
  have hx' : ‖|x|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (a + b) hx'
  have h2 := summable_pow_mul_geometric_of_norm_lt_one b hx'
  refine Summable.of_norm_bounded ((h1.add h2).mul_left (2 ^ a)) fun j => ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpow : ((j : ℝ) + 1) ^ a ≤ 2 ^ a * ((j : ℝ) ^ a + 1) := by
    have h := add_pow_le hj zero_le_one a
    rw [one_pow] at h
    have h2a : (2 : ℝ) ^ (a - 1) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (Nat.sub_le a 1)
    have : 0 ≤ (j : ℝ) ^ a + 1 := by positivity
    nlinarith
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1), abs_of_nonneg hj]
  have hxj : 0 ≤ |x| ^ j := by positivity
  have hjb : 0 ≤ (j : ℝ) ^ b := by positivity
  calc ((j : ℝ) + 1) ^ a * (j : ℝ) ^ b * |x| ^ j
      ≤ 2 ^ a * ((j : ℝ) ^ a + 1) * (j : ℝ) ^ b * |x| ^ j := by gcongr
    _ = 2 ^ a * ((j : ℝ) ^ (a + b) * |x| ^ j + (j : ℝ) ^ b * |x| ^ j) := by ring

/-- `∑_{l < i} (u + 1) ^ (m - l) u ^ l = (u + 1) ^ (m + 1) - (u + 1) ^ (m + 1 - i) u ^ i`. -/
private theorem geom_partial (u : ℝ) {m i : ℕ} (hi : i ≤ m + 1) :
    ∑ l ∈ range i, (u + 1) ^ (m - l) * u ^ l =
      (u + 1) ^ (m + 1) - (u + 1) ^ (m + 1 - i) * u ^ i := by
  have h := geom_sum₂_mul u (u + 1) i
  have hterm : ∀ l ∈ range i, (u + 1) ^ (m - l) * u ^ l =
      (u + 1) ^ (m + 1 - i) * (u ^ l * (u + 1) ^ (i - 1 - l)) := by
    intro l hl
    have : l < i := mem_range.1 hl
    rw [show m - l = (m + 1 - i) + (i - 1 - l) by lia, pow_add]
    ring
  have h2 : ∑ l ∈ range i, u ^ l * (u + 1) ^ (i - 1 - l) = (u + 1) ^ i - u ^ i := by
    linear_combination (-1 : ℝ) * h
  rw [sum_congr rfl hterm, ← mul_sum, h2, mul_sub, ← pow_add, Nat.sub_add_cancel hi]

/-- Shifting the series: `∑_j j ^ (m + 1) x ^ j = x ∑_j (j + 1) ^ (m + 1) x ^ j`. -/
private theorem tsum_pow_succ_shift (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ 0 * (j : ℝ) ^ (m + 1) * x ^ j =
      x * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (j : ℝ) ^ 0 * x ^ j := by
  rw [(summable_series 0 (m + 1) hx).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [zero_pow (Nat.succ_ne_zero m), zero_add]
  refine tsum_congr fun j => ?_
  ring

/-- The partial sums of a row, given the series form of the row. -/
private theorem partial_sum_series {y : ℝ} (hy : |y| < 1) {m : ℕ}
    (ih : ∀ l ≤ m, (rossiEntry 1 m l).eval y =
      (1 + y) ^ (m + 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m - l) * (j : ℝ) ^ l * (-y) ^ j)
    {i : ℕ} (hi : i ≤ m + 1) :
    ∑ l ∈ range i, (rossiEntry 1 m l).eval y = (1 + y) ^ (m + 1) *
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (j : ℝ) ^ 0 * (-y) ^ j -
        ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1 - i) * (j : ℝ) ^ i * (-y) ^ j) := by
  have hx : |(-y)| < 1 := by rwa [abs_neg]
  rw [sum_congr rfl fun l hl => ih l (by simp at hl; lia), ← mul_sum,
    ← Summable.tsum_finsetSum fun l _ => summable_series _ _ hx,
    ← (summable_series _ _ hx).tsum_sub (summable_series _ _ hx)]
  congr 1
  refine tsum_congr fun j => ?_
  rw [← sum_mul, geom_partial (j : ℝ) hi]
  ring

/-- **Eulerian series for the rows at `q = 1`.**  For `|y| < 1`,
`v_{m+1,i}(y) = (1 + y) ^ (m + 1) ∑_j (j + 1) ^ (m - i) j ^ i (-y) ^ j`. -/
theorem eval_rossiEntry_one_eq_tsum {y : ℝ} (hy : |y| < 1) (m : ℕ) :
    ∀ i ≤ m, (rossiEntry 1 m i).eval y =
      (1 + y) ^ (m + 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m - i) * (j : ℝ) ^ i * (-y) ^ j := by
  have hx : |(-y)| < 1 := by rwa [abs_neg]
  have hy1 : 1 + y ≠ 0 := by
    have := (abs_lt.1 hy).1
    linarith
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by lia
    simp only [rossiEntry_zero, eval_one, zero_add, pow_one, Nat.zero_sub, pow_zero, one_mul]
    rw [tsum_geometric_of_abs_lt_one hx, sub_neg_eq_add, mul_inv_cancel₀ hy1]
  | succ m ih =>
    intro i hi
    have hS := partial_sum_series hy ih (le_refl (m + 1))
    have hP := partial_sum_series hy ih hi
    rw [eval_rossiEntry_succ, eval_rossiInvDes, hS, hP, Nat.sub_self,
      tsum_pow_succ_shift m hx, one_pow, one_mul]
    ring

/-- **Eulerian series at `q = 1`.**  For `|y| < 1`,
`S_{m+1}(y) = (1 + y) ^ (m + 2) ∑_j (j + 1) ^ (m + 1) (-y) ^ j`. -/
theorem eval_rossiInvDes_one_eq_tsum {y : ℝ} (hy : |y| < 1) (m : ℕ) :
    (rossiInvDes 1 m).eval y =
      (1 + y) ^ (m + 2) * ∑' j : ℕ, ((j : ℝ) + 1) ^ (m + 1) * (-y) ^ j := by
  have hx : |(-y)| < 1 := by rwa [abs_neg]
  rw [eval_rossiInvDes, partial_sum_series hy (eval_rossiEntry_one_eq_tsum hy m) le_rfl,
    Nat.sub_self, tsum_pow_succ_shift m hx]
  simp only [pow_zero, mul_one]
  ring



/-! ### Palindromic symmetry at `q = 1` -/

/-- At `q = 1` the rows are palindromic: `v_{m+1,i}(y) = (-y) ^ m v_{m+1,m-i}(1/y)`. -/
theorem eval_rossiEntry_one_inv : ∀ (m : ℕ) {y : ℝ}, y ≠ 0 → ∀ i ≤ m,
    (rossiEntry 1 m i).eval y = (-y) ^ m * (rossiEntry 1 m (m - i)).eval y⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro y _ i hi
    simp [rossiEntry_zero]
  | succ m ih =>
    intro y hy i hi
    have hinv : ∀ l ≤ m,
        (rossiEntry 1 m l).eval y⁻¹ = (-y⁻¹) ^ m * (rossiEntry 1 m (m - l)).eval y :=
      fun l hl => by simpa using ih (inv_ne_zero hy) l hl
    have hkey : (-y) ^ m * (-y⁻¹) ^ m = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ hy, one_pow]
    have hfull : ∑ l ∈ range (m + 1), (rossiEntry 1 m l).eval y⁻¹ =
        (-y⁻¹) ^ m * ∑ l ∈ range (m + 1), (rossiEntry 1 m l).eval y := by
      rw [sum_congr rfl fun l hl => hinv l (by simp at hl; lia), ← mul_sum]
      congr 1
      exact sum_range_reflect (fun l => (rossiEntry 1 m l).eval y) (m + 1)
    have hpart : ∑ l ∈ range (m + 1 - i), (rossiEntry 1 m l).eval y⁻¹ =
        (-y⁻¹) ^ m * (∑ l ∈ range (m + 1), (rossiEntry 1 m l).eval y -
          ∑ l ∈ range i, (rossiEntry 1 m l).eval y) := by
      rw [sum_congr rfl fun l hl => hinv l (by simp at hl; lia), ← mul_sum]
      congr 1
      rw [← sum_range_add_sum_Ico _ hi, add_sub_cancel_left, range_eq_Ico]
      have h := sum_Ico_reflect (fun l => (rossiEntry 1 m l).eval y) 0
        (show m + 1 - i ≤ m + 1 by lia)
      rw [show m + 1 - (m + 1 - i) = i by lia, Nat.sub_zero] at h
      exact h
    rw [eval_rossiEntry_succ, eval_rossiEntry_succ, eval_rossiInvDes, eval_rossiInvDes, hfull,
      hpart]
    simp only [one_pow, one_mul]
    have hy' : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    set S := ∑ l ∈ range (m + 1), (rossiEntry 1 m l).eval y
    set P := ∑ l ∈ range i, (rossiEntry 1 m l).eval y
    linear_combination (y * P - (S - P)) * hkey - (-y) ^ m * (-y⁻¹) ^ m * (S - P) * hy'

/-- At `q = 1` Rossi's polynomial is palindromic up to sign:
`S_{m+1}(y) = (-y) ^ m S_{m+1}(1/y)`. -/
theorem eval_rossiInvDes_one_inv (m : ℕ) {y : ℝ} (hy : y ≠ 0) :
    (rossiInvDes 1 m).eval y = (-y) ^ m * (rossiInvDes 1 m).eval y⁻¹ := by
  rw [eval_rossiInvDes, eval_rossiInvDes, mul_sum,
    sum_congr rfl fun i hi => eval_rossiEntry_one_inv m hy i (by simp at hi; lia), ← mul_sum,
    ← mul_sum]
  congr 1
  exact sum_range_reflect (fun i => (rossiEntry 1 m i).eval y⁻¹) (m + 1)

/-! ### Alternating sums with a single peak -/

/-- Partial sums of an alternating series with nonincreasing nonnegative terms lie between
`0` and the first term. -/
private theorem alt_partial_bounds : ∀ (L : ℕ) (c : ℕ → ℝ),
    (∀ t, t + 1 < L → c (t + 1) ≤ c t) → (∀ t ≤ L, 0 ≤ c t) →
      0 ≤ ∑ t ∈ range L, (-1) ^ t * c t ∧ ∑ t ∈ range L, (-1) ^ t * c t ≤ c 0
  | 0, c, _, hc0 => by simpa using hc0 0 le_rfl
  | L + 1, c, hc, hc0 => by
    obtain ⟨h1, h2⟩ := alt_partial_bounds L (fun t => c (t + 1))
      (fun t ht => hc (t + 1) (by lia)) (fun t ht => hc0 (t + 1) (by lia))
    have hsplit : ∑ t ∈ range (L + 1), (-1) ^ t * c t =
        c 0 - ∑ t ∈ range L, (-1) ^ t * c (t + 1) := by
      rw [sum_range_succ']
      simp only [pow_succ, pow_zero, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
      ring
    rw [hsplit]
    rcases L with _ | L
    · simpa using hc0 0 (by lia)
    · have := hc 0 (by lia)
      constructor <;> linarith

private theorem summable_alt {a : ℕ → ℝ} (hnn : ∀ j, 0 ≤ a j) (hs : Summable a) :
    Summable fun j => (-1) ^ j * a j :=
  Summable.of_norm_bounded hs fun j => by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (hnn j)]

/-- **Peak lemma.**  If `a ≥ 0` is summable, nondecreasing up to index `p - 1` and nonincreasing
from index `p + 1` on, then `(-1) ^ p ∑_j (-1) ^ j a_j ≥ a_p - a_{p-1} - a_{p+1}`. -/
private theorem alt_peak {a : ℕ → ℝ} (hnn : ∀ j, 0 ≤ a j) (hs : Summable a) {p : ℕ}
    (hp : 1 ≤ p) (hup : ∀ j, j + 1 < p → a j ≤ a (j + 1))
    (hdown : ∀ j, p < j → a (j + 1) ≤ a j) :
    a p - a (p - 1) - a (p + 1) ≤ (-1) ^ p * ∑' j, (-1) ^ j * a j := by
  have hsa := summable_alt hnn hs
  rw [← hsa.sum_add_tsum_nat_add (p + 1), sum_range_succ]
  -- the finite left part
  have hleft : -a (p - 1) ≤ (-1) ^ p * ∑ j ∈ range p, (-1) ^ j * a j := by
    have hb := (alt_partial_bounds p (fun t => a (p - 1 - t))
      (fun t ht => by
        have := hup (p - 1 - (t + 1)) (by lia)
        rwa [show p - 1 - (t + 1) + 1 = p - 1 - t by lia] at this)
      (fun t _ => hnn _)).2
    have hre : (-1) ^ p * ∑ j ∈ range p, (-1) ^ j * a j =
        -∑ t ∈ range p, (-1) ^ t * a (p - 1 - t) := by
      rw [mul_sum, ← sum_range_reflect, ← sum_neg_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht' : t < p := mem_range.1 ht
      rw [show p - 1 - t = p - 1 - t by rfl, ← mul_assoc, ← pow_add,
        show p + (p - 1 - t) = 2 * (p - 1 - t) + t + 1 by lia, pow_add, pow_add, pow_mul]
      simp
    rw [hre]
    simpa using hb
  -- the infinite right tail
  have htail : -a (p + 1) ≤ (-1) ^ p * ∑' t, (-1) ^ (t + (p + 1)) * a (t + (p + 1)) := by
    have hst : Summable fun t => (-1) ^ t * a (t + (p + 1)) :=
      summable_alt (fun t => hnn _) ((summable_nat_add_iff (p + 1)).2 hs)
    have hle : ∑' t, (-1) ^ t * a (t + (p + 1)) ≤ a (p + 1) := by
      refine hst.tsum_le_of_sum_range_le fun L => ?_
      have := (alt_partial_bounds L (fun t => a (t + (p + 1)))
        (fun t _ => by
          have := hdown (t + (p + 1)) (by lia)
          rwa [show t + (p + 1) + 1 = t + 1 + (p + 1) by lia] at this)
        (fun t _ => hnn _)).2
      simpa using this
    have hre : (-1) ^ p * ∑' t, (-1) ^ (t + (p + 1)) * a (t + (p + 1)) =
        -∑' t, (-1) ^ t * a (t + (p + 1)) := by
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun t => ?_
      rw [← mul_assoc, ← pow_add, show p + (t + (p + 1)) = 2 * p + t + 1 by lia, pow_add,
        pow_add, pow_mul]
      simp
    rw [hre]
    linarith
  have hmid : (-1) ^ p * ((-1) ^ p * a p) = a p := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [mul_add, mul_add, hmid]
  linarith

/-! ### Elementary exponential estimates -/

private theorem exp_le_cubic {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have := (abs_le.1 h).2
  linarith

private theorem one_sub_mul_exp_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1 - u) * Real.exp u ≤ 1 - u ^ 2 / 2 := by
  have h := exp_le_cubic (x := u) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have h2 : (1 - u) * Real.exp u ≤ (1 - u) * (1 + u + u ^ 2 / 2 + 2 / 9 * u ^ 3) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  nlinarith [pow_nonneg h0 3, pow_nonneg h0 4]

private theorem one_add_mul_exp_neg_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 3) :
    (1 + u) * Real.exp (-u) ≤ 1 - u ^ 2 / 5 := by
  have h := exp_le_cubic (x := -u) (by rw [abs_neg, abs_of_nonneg h0]; linarith)
  rw [abs_neg, abs_of_nonneg h0] at h
  have h2 : (1 + u) * Real.exp (-u) ≤ (1 + u) * (1 + -u + (-u) ^ 2 / 2 + 2 / 9 * u ^ 3) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, mul_nonneg (mul_nonneg h0 h0) h0]

/-- `(1 - v) ^ n ≤ 1 / (1 + n v)` for `0 ≤ v ≤ 1`. -/
private theorem one_sub_pow_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (n : ℕ) :
    (1 - v) ^ n * (1 + n * v) ≤ 1 := by
  have hb : 1 + n * v ≤ (1 + v) ^ n := one_add_mul_le_pow (by linarith) n
  have hsq : (1 - v) ^ n * (1 + v) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have : 0 ≤ (1 - v) ^ n := pow_nonneg (by linarith) n
  nlinarith

/-- If `0 ≤ x ≤ 1 - v` with `0 ≤ v ≤ 1` and `c ≤ n v`, then `x ^ n (1 + c) ≤ 1`. -/
private theorem pow_mul_one_add_le {x v c : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ 1 - v)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ n * v) : x ^ n * (1 + c) ≤ 1 := by
  have h1 : x ^ n ≤ (1 - v) ^ n := pow_le_pow_left₀ hx0 hx n
  have h2 := one_sub_pow_le hv0 hv1 n
  have h3 : 0 ≤ x ^ n := pow_nonneg hx0 n
  calc x ^ n * (1 + c) ≤ (1 - v) ^ n * (1 + n * v) :=
        mul_le_mul h1 (by linarith) (by linarith) (pow_nonneg (by linarith) n)
    _ ≤ 1 := h2

/-- **Dominant term.**  Let `b > 0` be such that `b ^ n` is summable, nondecreasing up to
index `p - 1` and nonincreasing from `p + 1` on.  If `b_{p-1} = α b_p`, `b_{p+1} = β b_p` with
`3 α ^ n ≤ 1`, `9 β ^ n ≤ 5` and `b_p ^ n > 9`, then `(-1) ^ p ∑_j (-1) ^ j b_j ^ n > 1`. -/
private theorem one_lt_alt_of_dominant {b : ℕ → ℝ} {n p : ℕ} (hb0 : ∀ j, 0 < b j)
    (hs : Summable fun j => b j ^ n) (hp : 1 ≤ p)
    (hup : ∀ j, j + 1 < p → b j ≤ b (j + 1)) (hdown : ∀ j, p < j → b (j + 1) ≤ b j)
    {α β : ℝ} (hα : b (p - 1) = b p * α) (hβ : b (p + 1) = b p * β)
    (hαn : α ^ n * 3 ≤ 1) (hβn : β ^ n * 9 ≤ 5) (hbig : 9 < b p ^ n) :
    1 < (-1) ^ p * ∑' j, (-1) ^ j * b j ^ n := by
  have key := alt_peak (fun j => (pow_pos (hb0 j) n).le) hs hp
    (fun j hj => pow_le_pow_left₀ (hb0 j).le (hup j hj) n)
    (fun j hj => pow_le_pow_left₀ (hb0 (j + 1)).le (hdown j hj) n)
  rw [hα, hβ, mul_pow, mul_pow] at key
  have hP := pow_pos (hb0 p) n
  nlinarith

private theorem first_range_up {k j : ℕ} {u E : ℝ} (hk0 : (0 : ℝ) < k) (hu : u = 1 / k)
    (hE0 : 0 < E) (hEle : E * (1 - u) ≤ 1) (hj : j + 1 < k - 1) :
    ((j : ℝ) + 1) * E ≤ (j : ℝ) + 2 := by
  have hj' : (j : ℝ) + 2 ≤ k := by exact_mod_cast (by lia : j + 2 ≤ k)
  have hu' : ((j : ℝ) + 2) * u ≤ 1 := by
    rw [hu, mul_one_div, div_le_one hk0]
    exact hj'
  have ha : (j : ℝ) + 1 ≤ ((j : ℝ) + 2) * (1 - u) := by linarith
  calc ((j : ℝ) + 1) * E ≤ ((j : ℝ) + 2) * (1 - u) * E :=
        mul_le_mul_of_nonneg_right ha hE0.le
    _ = ((j : ℝ) + 2) * (E * (1 - u)) := by ring
    _ ≤ ((j : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left hEle (by positivity)
    _ = (j : ℝ) + 2 := mul_one _

private theorem first_range_down {k j : ℕ} {u E : ℝ} (hk0 : (0 : ℝ) < k) (hu : u = 1 / k)
    (hE1 : 1 + u ≤ E) (hj : k - 1 < j) : (j : ℝ) + 2 ≤ ((j : ℝ) + 1) * E := by
  have hj' : (k : ℝ) ≤ j := by exact_mod_cast (by lia : k ≤ j)
  have hu' : 1 ≤ ((j : ℝ) + 1) * u := by
    rw [hu, mul_one_div, le_div_iff₀ hk0]
    linarith
  have : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  nlinarith

/-- `b_j = (j + 1) / E ^ j` satisfies `b_{j+1} (j + 1) E = b_j (j + 2)`. -/
private theorem ratio_succ {E : ℝ} (hE0 : 0 < E) (j : ℕ) :
    ((j + 1 : ℕ) + 1 : ℝ) / E ^ (j + 1) * (((j : ℝ) + 1) * E) =
      ((j : ℝ) + 1) / E ^ j * ((j : ℝ) + 2) := by
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem ratio_up {E : ℝ} (hE0 : 0 < E) {j : ℕ}
    (h : ((j : ℝ) + 1) * E ≤ (j : ℝ) + 2) :
    ((j : ℝ) + 1) / E ^ j ≤ (((j + 1 : ℕ) : ℝ) + 1) / E ^ (j + 1) := by
  push_cast
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < E ^ j := pow_pos hE0 j
  nlinarith

private theorem ratio_down {E : ℝ} (hE0 : 0 < E) {j : ℕ}
    (h : (j : ℝ) + 2 ≤ ((j : ℝ) + 1) * E) :
    (((j + 1 : ℕ) : ℝ) + 1) / E ^ (j + 1) ≤ ((j : ℝ) + 1) / E ^ j := by
  push_cast
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < E ^ j := pow_pos hE0 j
  nlinarith

private theorem first_range_big {n k : ℕ} (hk : 3 ≤ k) (hn : 4 * k ^ 2 ≤ n) {E : ℝ}
    (hE1 : 1 + 1 / (k : ℝ) ≤ E) : 9 < (k * E / Real.exp 1) ^ n := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h4 : 1.47 ≤ k * E / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have : (k : ℝ) * (1 + 1 / k) ≤ k * E := mul_le_mul_of_nonneg_left hE1 hk0.le
    have hku2 : (k : ℝ) * (1 + 1 / k) = k + 1 := by field_simp
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hn36 : (36 : ℝ) ≤ n := by
    have : 36 ≤ n := by nlinarith
    exact_mod_cast this
  have hber : 1 + n * 0.47 ≤ (1 + 0.47 : ℝ) ^ n := one_add_mul_le_pow (by norm_num) n
  have : (1 + 0.47 : ℝ) ^ n ≤ (k * E / Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by linarith) n
  nlinarith

/-! ### The sample point in the first range -/

/-- **First range.**  For `k ≥ 3` and `4 k ^ 2 ≤ n`, at `y = exp (-n / k)` the alternating
Eulerian series `∑_j (j + 1) ^ n (-y) ^ j` has sign `(-1) ^ (k - 1)` and modulus above `1`:
its `k`-th term dominates. -/
theorem one_lt_alt_series_first_range {n k : ℕ} (hk : 3 ≤ k) (hn : 4 * k ^ 2 ≤ n) :
    1 < (-1) ^ (k - 1) *
      ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-Real.exp (-((n : ℝ) / k))) ^ j := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by lia : 0 < k)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set u : ℝ := 1 / k with hu
  have hu0 : 0 < u := by positivity
  have hu3 : u ≤ 1 / 3 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hk3
  set E := Real.exp u with hE
  have hE0 : 0 < E := Real.exp_pos u
  have hEk : E ^ k = Real.exp 1 := by
    rw [hE, ← Real.exp_nat_mul, hu]
    field_simp
  have hy : Real.exp (-((n : ℝ) / k)) = (E ^ n)⁻¹ := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_neg, hu]
    ring_nf
  set b : ℕ → ℝ := fun j => ((j : ℝ) + 1) / E ^ j with hb
  have hb0 (j : ℕ) : 0 < b j := by positivity
  have hterm (j : ℕ) : ((j : ℝ) + 1) ^ n * (-Real.exp (-((n : ℝ) / k))) ^ j =
      (-1) ^ j * b j ^ n := by
    rw [hy, neg_pow, hb, div_pow, ← pow_mul, mul_comm j n, pow_mul, inv_pow]
    ring
  simp_rw [hterm]
  have hratio (j : ℕ) : b (j + 1) * (((j : ℝ) + 1) * E) = b j * ((j : ℝ) + 2) :=
    ratio_succ hE0 j
  have hE1 : 1 + u ≤ E := by rw [hE]; linarith [Real.add_one_le_exp u]
  have hEle : E * (1 - u) ≤ 1 := by
    have := Real.add_one_le_exp (-u)
    rw [hE]
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hsum : Summable fun j => b j ^ n := by
    have hy1 : |Real.exp (-((n : ℝ) / k))| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.2 (by have := div_pos hn0 hk0; linarith)
    refine (summable_series n 0 hy1).congr fun j => ?_
    rw [hb, div_pow, ← pow_mul, mul_comm j n, pow_mul, hy, inv_pow]
    simp [div_eq_mul_inv]
  have hk1 : E ^ k = E ^ (k - 1) * E := by rw [← pow_succ, Nat.sub_add_cancel (by lia)]
  have hbk : b (k - 1) = k * E / Real.exp 1 := by
    have hb' : b (k - 1) = (((k - 1 : ℕ) : ℝ) + 1) / E ^ (k - 1) := rfl
    have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      rw [Nat.cast_sub (by lia)]
      ring
    rw [hb', this, ← hEk, hk1]
    field_simp
  have hku : (1 - u) * k = k - 1 := by rw [hu]; field_simp
  have hku' : (1 + u) * k = k + 1 := by rw [hu]; field_simp
  have hleft : b (k - 1 - 1) = b (k - 1) * ((1 - u) * E) := by
    have h := hratio (k - 1 - 1)
    rw [show k - 1 - 1 + 1 = k - 1 by lia] at h
    have hc : ((k - 1 - 1 : ℕ) : ℝ) + 1 = k - 1 := by
      rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia)]
      ring
    have hc2 : ((k - 1 - 1 : ℕ) : ℝ) + 2 = k := by
      rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia)]
      ring
    rw [hc, hc2] at h
    apply mul_right_cancel₀ hk0.ne'
    calc b (k - 1 - 1) * k = b (k - 1) * ((k - 1) * E) := h.symm
      _ = b (k - 1) * ((1 - u) * E) * k := by rw [← hku]; ring
  have hright : b (k - 1 + 1) = b (k - 1) * ((1 + u) * Real.exp (-u)) := by
    have h := hratio (k - 1)
    have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      rw [Nat.cast_sub (by lia)]
      ring
    have hc2 : ((k - 1 : ℕ) : ℝ) + 2 = k + 1 := by
      rw [Nat.cast_sub (by lia)]
      ring
    rw [hc, hc2] at h
    have hEi : E * Real.exp (-u) = 1 := by rw [hE, ← Real.exp_add]; simp
    apply mul_right_cancel₀ hk0.ne'
    calc b (k - 1 + 1) * k = b (k - 1 + 1) * (k * E) * Real.exp (-u) := by
          rw [mul_assoc _ (k * E), mul_assoc (k : ℝ), hEi]; ring
      _ = b (k - 1) * (k + 1) * Real.exp (-u) := by rw [h]
      _ = b (k - 1) * ((1 + u) * Real.exp (-u)) * k := by rw [← hku']; ring
  have hnu : 4 ≤ (n : ℝ) * u ^ 2 := by
    rw [hu]
    have : (4 * k ^ 2 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp
    linarith
  have hE' : (1 - u) * E ≤ 1 - u ^ 2 / 2 := one_sub_mul_exp_le hu0.le (by linarith)
  have hα : ((1 - u) * E) ^ n * (1 + 2) ≤ 1 :=
    pow_mul_one_add_le (by nlinarith) hE' (by positivity) (by nlinarith) (by norm_num)
      (by nlinarith)
  have hβ : ((1 + u) * Real.exp (-u)) ^ n * (1 + 4 / 5) ≤ 1 :=
    pow_mul_one_add_le (by positivity) (one_add_mul_exp_neg_le hu0.le hu3) (by positivity)
      (by nlinarith) (by norm_num) (by nlinarith)
  have hbig : 9 < b (k - 1) ^ n := by
    rw [hbk]
    exact first_range_big hk hn (by rw [← hu]; exact hE1)
  exact one_lt_alt_of_dominant hb0 hsum (by lia)
    (fun j hj => ratio_up hE0 (first_range_up hk0 hu hE0 hEle hj))
    (fun j hj => ratio_down hE0 (first_range_down hk0 hu hE1 hj))
    hleft hright (by linarith) (by linarith) hbig

/-- **The sample point `k = 2`.**  For `n ≥ 8`, at `y = 3 / 2 ^ n` the alternating Eulerian series
is below `-1`. -/
theorem alt_series_lt_neg_one_two {n : ℕ} (hn : 8 ≤ n) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-(3 / 2 ^ n)) ^ j < -1 := by
  set y : ℝ := 3 / 2 ^ n with hy
  have hy0 : 0 < y := by positivity
  have h2n : (256 : ℝ) ≤ 2 ^ n := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hy1 : |y| < 1 := by
    rw [abs_of_pos hy0, hy, div_lt_one (by positivity)]
    linarith
  set a : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ n * y ^ j with ha
  have ha0 (j : ℕ) : 0 ≤ a j := by positivity
  have hterm (j : ℕ) : ((j : ℝ) + 1) ^ n * (-y) ^ j = (-1) ^ j * a j := by
    rw [ha, neg_pow]
    ring
  simp_rw [hterm]
  have hsum : Summable a := (summable_series n 0 hy1).congr fun j => by simp [ha]
  have key := alt_peak ha0 hsum (p := 1) le_rfl (fun j hj => by lia) (fun j hj => by
    -- `(j + 2) ^ n y ≤ (j + 1) ^ n` for `j ≥ 2`
    simp only [ha]
    have hj : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : (3 * ((j : ℝ) + 2)) ^ n ≤ (4 * ((j : ℝ) + 1)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have h2 : 3 * (4 : ℝ) ^ n ≤ 6 ^ n := by
      have h3 : (3 : ℝ) * 4 ^ 3 ≤ 6 ^ 3 := by norm_num
      have h4 : (4 : ℝ) ^ n * 6 ^ 3 ≤ 6 ^ n * 4 ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 6)
          (n - 3)
        calc (4 : ℝ) ^ n * 6 ^ 3 = 4 ^ (n - 3) * 6 ^ 3 * 4 ^ 3 := by
              rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by lia)]
          _ ≤ 6 ^ (n - 3) * 6 ^ 3 * 4 ^ 3 := by gcongr
          _ = 6 ^ n * 4 ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by lia)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
    rw [mul_pow, mul_pow] at h1
    have hyj : 0 < y ^ j := pow_pos hy0 j
    have hP : 0 < ((j : ℝ) + 1) ^ n := by positivity
    have h6 : (6 : ℝ) ^ n = 3 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have hstep : ((j : ℝ) + 1 + 1) ^ n * y ≤ ((j : ℝ) + 1) ^ n := by
      rw [hy, mul_div_assoc', div_le_iff₀ (by positivity), show (j : ℝ) + 1 + 1 = j + 2 by ring]
      have h3n : 0 < (3 : ℝ) ^ n := by positivity
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
    push_cast
    calc ((j : ℝ) + 1 + 1) ^ n * y ^ (j + 1) = (((j : ℝ) + 1 + 1) ^ n * y) * y ^ j := by
          rw [pow_succ]; ring
      _ ≤ ((j : ℝ) + 1) ^ n * y ^ j := by gcongr)
  simp only [ha, pow_one, Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one, Nat.sub_self,
    Nat.cast_one] at key
  -- `a 1 = 3`, `a 0 = 1`, `a 2 = 9 (3/4) ^ n ≤ 9 (3/4) ^ 8`
  have h1 : (2 : ℝ) ^ n * y = 3 := by
    rw [hy]
    field_simp
  have h2 : (3 : ℝ) ^ n * y ^ 2 ≤ 59049 / 65536 := by
    rw [hy, div_pow, ← pow_mul, mul_comm n 2, pow_mul]
    have h34 : ((3 : ℝ) / 4) ^ n ≤ (3 / 4) ^ 8 := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hn
    have : (3 : ℝ) ^ n * (3 ^ 2 / (2 ^ 2) ^ n) = 9 * (3 / 4) ^ n := by
      rw [div_pow]
      norm_num
      ring
    rw [this]
    norm_num at h34 ⊢
    linarith
  norm_num at key
  have hrw : ∑' j, (-1) ^ j * a j = ∑' j : ℕ, (-1) ^ j * (((j : ℝ) + 1) ^ n * y ^ j) := rfl
  linarith

end RealRooted
