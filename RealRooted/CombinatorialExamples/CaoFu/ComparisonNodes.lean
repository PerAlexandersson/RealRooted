/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.CombinatorialExamples.CaoFu.Roots
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# The comparison nodes of the Cao–Fu pencil

We formalize the choice and the ordering of the comparison points in Cao–Fu,
*Real-rooted Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*,
arXiv:2610.40496v1, Section 4.4, equation (wh:nodes). For rank `r` and
`1 ≤ j ≤ r - 1`, the node is `s_j = 2r log((j+2)/(j+1))` when `(j+1)(j+2) ≤ r`
(the dominant-eigenvalue range, Lemma 4.2) and `s_j = π cot(π(j+3/2)/(2r+1))`
otherwise (the conjugate-pole range, Lemma 4.5). The comparison point is
`t_j = -exp(-s_j)`.

We prove that the nodes decrease strictly to `s_(r-1) = 0`, including the joint
between the two ranges, and the pole-range bound (wh:pole-range)
`s_j^2 + π^2 ≤ 5r` in the second range. Combined with Lemma 4.1, this reduces
the general-rank wheel–whirl theorem to the two comparison lemmas exactly as
stated in the paper (`pencil_rank_roots_of_comparisons`). RealRooted issue #2189.
-/

public section

noncomputable section

open Polynomial Real

namespace RealRooted.CaoFu

/-- The dominant-eigenvalue comparison node `2r log((j+2)/(j+1))` of Cao–Fu, (wh:nodes). -/
def interiorNode (r j : ℕ) : ℝ := 2 * r * Real.log (((j : ℝ) + 2) / (j + 1))

/-- The conjugate-pole comparison node `π cot(π(j+3/2)/(2r+1))` of Cao–Fu, (wh:nodes). -/
@[expose] def centralNode (r j : ℕ) : ℝ := π * Real.cot (π * ((j : ℝ) + 3 / 2) / (2 * r + 1))

/-- The comparison node `s_j` of Cao–Fu, equation (wh:nodes). -/
def comparisonNode (r j : ℕ) : ℝ :=
  if (j + 1) * (j + 2) ≤ r then interiorNode r j else centralNode r j

/-- Lemma 4.1 of Cao–Fu with comparison points `-exp(-s_j)`, in paper-rank indices.
Strictly decreasing nodes ending at `s_(r-1) = 0` with strict sign domination give
`2r-2` simple negative roots for every member of the wheel–whirl segment. -/
theorem pencil_rank_roots_of_exp_nodes {r : ℕ} (hr : 3 ≤ r) (s : ℕ → ℝ)
    (hanti : ∀ j, 1 ≤ j → j + 1 ≤ r - 1 → s (j + 1) < s j) (hlast : s (r - 1) = 0)
    (hdom : ∀ j, 1 ≤ j → j ≤ r - 1 →
      |(correction (r - 2)).eval (-Real.exp (-s j))| <
        (-1) ^ j * (crownPolynomial (r - 2)).eval (-Real.exp (-s j)))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil (r - 2) lam).natDegree = 2 * r - 2 ∧ (pencil (r - 2) lam).Splits ∧
      (pencil (r - 2) lam).roots.Nodup ∧ ∀ z ∈ (pencil (r - 2) lam).roots, z < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by lia⟩
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by lia,
    show 2 * (n + 2) - 2 = 2 * (n + 1) by lia] at *
  let x : Fin (n + 2) → ℝ := fun i =>
    if i.val = n + 1 then 0 else -Real.exp (-s (n + 1 - i.val))
  have hx : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have hi := i.isLt
    simp only [x, Fin.val_castSucc, Fin.val_succ, show (i : ℕ) ≠ n + 1 by lia, ite_false]
    by_cases hin : (i : ℕ) + 1 = n + 1
    · rw [ite_eq_left hin]
      exact neg_neg_of_pos (Real.exp_pos _)
    · rw [ite_eq_right hin, neg_lt_neg_iff, Real.exp_lt_exp, neg_lt_neg_iff]
      have h := hanti (n - i) (by lia) (by lia)
      rwa [show n - (i : ℕ) + 1 = n + 1 - i by lia, show n - (i : ℕ) = n + 1 - (i + 1) by lia]
        at h
  refine pencil_roots_of_sign_domination (by lia) x hx ?_ ?_ ?_ hlam hlam₁
  · simp [x, hlast]
  · simp [x]
  · intro i
    by_cases hi : (i : ℕ) = n + 1
    · have hx0 : x i = 0 := by simp [x, hi]
      rw [hx0, hi, Nat.sub_self, pow_zero, one_mul, correction_eval_zero, abs_zero,
        ← coeff_zero_eq_eval_zero, crownPolynomial_coeff_zero]
      norm_num
    · have hxi : x i = -Real.exp (-s (n + 1 - i)) := by simp [x, hi]
      rw [hxi]
      exact hdom (n + 1 - i) (by lia) (by lia)

/-- The interior comparison point is `-((j+1)/(j+2))^(2r)`. -/
theorem exp_neg_interiorNode (r j : ℕ) :
    Real.exp (-interiorNode r j) = (((j : ℝ) + 1) / (j + 2)) ^ (2 * r) := by
  have h : -interiorNode r j = ((2 * r : ℕ) : ℝ) * Real.log (((j : ℝ) + 1) / (j + 2)) := by
    rw [interiorNode, show ((j : ℝ) + 1) / (j + 2) = (((j : ℝ) + 2) / (j + 1))⁻¹ by
      rw [inv_div], Real.log_inv]
    push_cast
    ring
  rw [h, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- The interior nodes decrease strictly in `j`. -/
theorem interiorNode_succ_lt {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    interiorNode r (j + 1) < interiorNode r j := by
  unfold interiorNode
  have hr' : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                   linarith
  apply mul_lt_mul_of_pos_left _ hr'
  apply Real.log_lt_log (by positivity)
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The cotangent decreases strictly on `(0, π/2]`. -/
private theorem cot_lt_cot {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π / 2) :
    Real.cot b < Real.cot a := by
  have hpi := Real.pi_pos
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsab : Real.sin a < Real.sin b :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hb hab
  have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hb⟩
  have hcab : Real.cos b < Real.cos a :=
    Real.cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith) hab
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_lt_div_iff₀ (hsa.trans hsab) hsa]
  nlinarith

/-- The central angle `π(j+3/2)/(2r+1)` lies in `(0, π/2]` for `j ≤ r - 1`. -/
theorem centralAngle_mem {r j : ℕ} (hj : j + 1 ≤ r) :
    0 < π * ((j : ℝ) + 3 / 2) / (2 * r + 1) ∧
      π * ((j : ℝ) + 3 / 2) / (2 * r + 1) ≤ π / 2 := by
  have hpi := Real.pi_pos
  have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The central nodes decrease strictly in `j` while `j + 1 ≤ r - 1`. -/
theorem centralNode_succ_lt {r j : ℕ} (hj : j + 2 ≤ r) :
    centralNode r (j + 1) < centralNode r j := by
  have hpi := Real.pi_pos
  unfold centralNode
  apply mul_lt_mul_of_pos_left _ hpi
  apply cot_lt_cot (centralAngle_mem (by lia)).1 _ (by
    have := (centralAngle_mem (r := r) (j := j + 1) (by lia)).2
    exact_mod_cast this)
  push_cast
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- The last central node is zero: `θ_(r-1) = π/2`. -/
theorem centralNode_last {r : ℕ} (hr : 1 ≤ r) : centralNode r (r - 1) = 0 := by
  have h : π * (((r - 1 : ℕ) : ℝ) + 3 / 2) / (2 * r + 1) = π / 2 := by
    rw [Nat.cast_sub hr, div_eq_div_iff (by positivity) (by norm_num)]
    push_cast
    ring
  rw [centralNode, h, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero]

/-- The two ranges join in the right order: the last interior node exceeds the first
central node, as in the proof of Cao–Fu, Theorems 1.1–1.2. -/
theorem centralNode_succ_lt_interiorNode {r j : ℕ} (hj : j + 3 ≤ r) :
    centralNode r (j + 1) < interiorNode r j := by
  have hpi := Real.pi_pos
  have hjr : (j : ℝ) + 3 ≤ r := by exact_mod_cast hj
  set u : ℝ := j + 3 / 2 with hu
  have hu0 : 0 < u := by positivity
  obtain ⟨hθ0, hθ⟩ := centralAngle_mem (r := r) (j := j + 1) (by lia)
  push_cast at hθ0 hθ
  set θ : ℝ := π * ((j : ℝ) + 1 + 3 / 2) / (2 * r + 1) with hθdef
  -- `π cot θ < π / θ = (2r+1)/(u+1)`
  have hcot : π * Real.cot θ < (2 * r + 1) / (u + 1) := by
    have hθ' : π / θ = (2 * r + 1) / (u + 1) := by
      rw [hθdef, hu]
      field_simp
      ring
    rw [← hθ']
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have hc : Real.cot θ < 1 / θ := by
      rcases hθ.lt_or_eq with hlt | heq
      · have htan := Real.lt_tan hθ0 hlt
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
        rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
        rw [Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsin hθ0]
        linarith
      · rw [heq, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
        positivity
    calc π * Real.cot θ < π * (1 / θ) := mul_lt_mul_of_pos_left hc hpi
      _ = π / θ := by ring
  -- `log((u+1/2)/(u-1/2)) ≥ 1/(u+1/2)`
  have hlog : 1 / (u + 1 / 2) ≤ Real.log (((j : ℝ) + 2) / (j + 1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := ((j : ℝ) + 2) / (j + 1)) (by positivity)
    rw [inv_div] at h
    refine le_trans (le_of_eq ?_) h
    rw [hu]
    field_simp
    ring
  have hmain : (2 * r + 1) / (u + 1) < 2 * r * (1 / (u + 1 / 2)) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold interiorNode
  calc centralNode r (j + 1) = π * Real.cot θ := by
        rw [centralNode, hθdef]
        push_cast
        ring_nf
    _ < (2 * r + 1) / (u + 1) := hcot
    _ < 2 * r * (1 / (u + 1 / 2)) := hmain
    _ ≤ 2 * r * Real.log (((j : ℝ) + 2) / (j + 1)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

/-- The comparison nodes decrease strictly, Cao–Fu, proof of Theorems 1.1–1.2. -/
theorem comparisonNode_succ_lt {r j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r - 1) :
    comparisonNode r (j + 1) < comparisonNode r j := by
  unfold comparisonNode
  by_cases h₂ : (j + 1 + 1) * (j + 1 + 2) ≤ r
  · rw [ite_eq_left h₂, ite_eq_left (le_trans (Nat.mul_le_mul (by lia) (by lia)) h₂)]
    exact interiorNode_succ_lt (by lia) j
  · rw [ite_eq_right h₂]
    by_cases h₁ : (j + 1) * (j + 2) ≤ r
    · rw [ite_eq_left h₁]
      exact centralNode_succ_lt_interiorNode (by nlinarith)
    · rw [ite_eq_right h₁]
      exact centralNode_succ_lt (by lia)

/-- The last comparison node is `s_(r-1) = 0`, so the last comparison point is `-1`. -/
theorem comparisonNode_last {r : ℕ} (hr : 1 ≤ r) : comparisonNode r (r - 1) = 0 := by
  rw [comparisonNode, ite_eq_right (by rw [show r - 1 + 1 = r by lia]; nlinarith),
    centralNode_last hr]

/-- The pole-range bound (wh:pole-range) of Cao–Fu: in the conjugate-pole range the
nearest pole satisfies `ρ^2 = s_j^2 + π^2 ≤ 5r`. -/
theorem centralNode_sq_add_pi_sq_le {r j : ℕ} (hr : 4 ≤ r) (hjr : j + 1 ≤ r)
    (hrange : r < (j + 1) * (j + 2)) :
    centralNode r j ^ 2 + π ^ 2 ≤ 5 * r := by
  have hpi := Real.pi_pos
  have hpi2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hθ0, hθ⟩ := centralAngle_mem (r := r) (j := j) hjr
  set θ : ℝ := π * ((j : ℝ) + 3 / 2) / (2 * r + 1) with hθdef
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hrho : centralNode r j ^ 2 + π ^ 2 = π ^ 2 / Real.sin θ ^ 2 := by
    rw [centralNode, ← hθdef, Real.cot_eq_cos_div_sin, eq_div_iff (by positivity)]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  -- it suffices that `r sin^2 θ ≥ 2`
  have hkey : 2 ≤ r * Real.sin θ ^ 2 := by
    by_cases hq : π / 4 ≤ θ
    · have h4 : Real.sin (π / 4) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ hq
      rw [Real.sin_pi_div_four] at h4
      have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have : 1 / 2 ≤ Real.sin θ ^ 2 := by
        rw [← h2]
        exact pow_le_pow_left₀ (by positivity) h4 2
      nlinarith
    · push Not at hq
      -- chord bound for the concave sine on `[0, π/4]`
      set t : ℝ := 4 * θ / π with ht
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by rw [ht, div_le_one hpi]; linarith
      have hchord := strictConcaveOn_sin_Icc.concaveOn.2
        (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, hpi.le⟩)
        (show π / 4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith⟩)
        (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four]
        at hchord
      have htθ : t * (π / 4) = θ := by rw [ht]; field_simp
      rw [htθ] at hchord
      have hs2 : t ^ 2 / 2 ≤ Real.sin θ ^ 2 := by
        have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h := mul_self_le_mul_self (by positivity) hchord
        rw [show t * (√2 / 2) * (t * (√2 / 2)) = t ^ 2 * (√2) ^ 2 / 4 by ring, hsq] at h
        nlinarith
      have htsq : t ^ 2 = 16 * ((j : ℝ) + 3 / 2) ^ 2 / (2 * r + 1) ^ 2 := by
        rw [ht, hθdef]
        field_simp
        norm_num
      have hu : (r : ℝ) + 5 / 4 ≤ ((j : ℝ) + 3 / 2) ^ 2 := by
        have : r + 1 ≤ (j + 1) * (j + 2) := hrange
        have : (r : ℝ) + 1 ≤ ((j : ℝ) + 1) * (j + 2) := by exact_mod_cast this
        nlinarith
      have h8 : 2 ≤ r * (t ^ 2 / 2) := by
        rw [htsq, show (r : ℝ) * (16 * ((j : ℝ) + 3 / 2) ^ 2 / (2 * r + 1) ^ 2 / 2) =
          8 * r * ((j : ℝ) + 3 / 2) ^ 2 / (2 * r + 1) ^ 2 by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
  rw [hrho, div_le_iff₀ (by positivity)]
  nlinarith

/-- The general-rank wheel–whirl theorem of Cao–Fu (Theorem 1.2 for explicit
polynomials) reduced to its two comparison lemmas as stated in the paper:
Lemma 4.2 (`hinterior`, the dominant-eigenvalue range `(j+1)(j+2) ≤ r` at
`x = ((j+1)/(j+2))^(2r)`) and Lemma 4.5 (`hcentral`, at `s = π cot(π(j+3/2)/(2r+1))`
whenever `s^2 + π^2 ≤ 5r`). The node ordering and pole-range bound are proved here. -/
theorem pencil_rank_roots_of_comparisons {r : ℕ} (hr : 4 ≤ r)
    (hinterior : ∀ j, 1 ≤ j → (j + 1) * (j + 2) ≤ r →
      |(correction (r - 2)).eval (-((((j : ℝ) + 1) / (j + 2)) ^ (2 * r)))| <
        (-1) ^ j * (crownPolynomial (r - 2)).eval (-((((j : ℝ) + 1) / (j + 2)) ^ (2 * r))))
    (hcentral : ∀ j, 1 ≤ j → j ≤ r - 1 → centralNode r j ^ 2 + π ^ 2 ≤ 5 * r →
      |(correction (r - 2)).eval (-Real.exp (-centralNode r j))| <
        (-1) ^ j * (crownPolynomial (r - 2)).eval (-Real.exp (-centralNode r j)))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil (r - 2) lam).natDegree = 2 * r - 2 ∧ (pencil (r - 2) lam).Splits ∧
      (pencil (r - 2) lam).roots.Nodup ∧ ∀ z ∈ (pencil (r - 2) lam).roots, z < 0 := by
  apply pencil_rank_roots_of_exp_nodes (by lia) (comparisonNode r)
    (fun j hj hjr => comparisonNode_succ_lt hj hjr) (comparisonNode_last (by lia)) _
    hlam hlam₁
  intro j hj hjr
  by_cases hA : (j + 1) * (j + 2) ≤ r
  · rw [comparisonNode, ite_eq_left hA, exp_neg_interiorNode]
    exact hinterior j hj hA
  · rw [comparisonNode, ite_eq_right hA]
    exact hcentral j hj hjr (centralNode_sq_add_pi_sq_le hr (by lia) (by lia))

end RealRooted.CaoFu
