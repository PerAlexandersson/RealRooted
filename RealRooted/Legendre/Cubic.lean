/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Legendre.Basic
import RealRooted.Legendre.CubicSections
public import RealRooted.Legendre.CubicBinomial
public import RealRooted.SimpleRoots
import RealRooted.Legendre.CubicRows
import RealRooted.Legendre.CubicExtrema
import RealRooted.Legendre.CubicSignGrid
import RealRooted.Legendre.Roots
import RealRooted.Bezoutian.RootEvaluation
import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
import Mathlib.Tactic

/-!
# Independent bounded perturbations of binomial-square rows

We prove Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`, with the precise constants and small-degree
cases confirmed in `REFEREE_REPORT.md`.

For `-1 ≤ q ≤ 1`, let `a₀ = 1`, `a₁ = q`, `a₂ = q²`, and independently
choose `|aⱼ| ≤ 1` for `j ≥ 3`. The degree-`n` row
`∑ⱼ (-1)ʲ aⱼ ∑ₖ choose(n-j,k) choose(n-j,n-k) Xᵏ`
has exactly `n` distinct strictly negative real roots.

The geometric specialization `aⱼ = qʲ` includes the signed A176331 rows,
the unsigned A119307 rows, and the squared Pascal rows A008459.
-/

public section

noncomputable section

open Polynomial Finset Set

namespace RealRooted.LegendrePerturbation

private theorem transformedPolynomial_roots (n : ℕ) {q : ℝ} {a : ℕ → ℝ}
    (hq : |q| ≤ 1) (ha0 : a 0 = 1) (ha1 : a 1 = q) (ha2 : a 2 = q ^ 2)
    (ha : ∀ j, 3 ≤ j → |a j| ≤ 1) :
    (transformedPolynomial n a).natDegree = n ∧ (transformedPolynomial n a).Splits ∧
      (transformedPolynomial n a).roots.Nodup ∧
      ∀ x ∈ (transformedPolynomial n a).roots, 0 < x ∧ x < 1 := by
  have hsmall (n : ℕ) (hn : n < 2) : transformedPolynomial n a = shiftedLegendreReal n := by
    rw [transformedPolynomial_eq_sum, show n / 2 = 0 by lia]
    simp only [zero_add, sum_range_one, ha0, map_one, one_mul, transformedSection_zero]
  rcases n with _ | _ | k
  · rw [hsmall 0 (by decide)]
    exact ⟨shiftedLegendreReal_natDegree 0, shiftedLegendreReal_splits 0,
      shiftedLegendreReal_roots_nodup 0, fun x hx =>
        shiftedLegendreReal_isRoot_mem_Ioo 0 (isRoot_of_mem_roots hx)⟩
  · rw [hsmall 1 (by decide)]
    exact ⟨shiftedLegendreReal_natDegree 1, shiftedLegendreReal_splits 1,
      shiftedLegendreReal_roots_nodup 1, fun x hx =>
        shiftedLegendreReal_isRoot_mem_Ioo 1 (isRoot_of_mem_roots hx)⟩
  · apply splits_nodup_of_sign_at_legendre_extrema k
    · exact natDegree_mobiusTransform_le _ _ _ _ _ (natDegree_polynomial_le _ _)
    · exact (transformedPolynomial_eval_endpoints _ ha0).1
    · exact (transformedPolynomial_eval_endpoints _ ha0).2
    · intro x hx
      exact transformedPolynomial_eval_mul_pos k hq ha0 ha1 ha2 ha hx

/-- Independent bounded tail perturbations have exactly `n` distinct negative
roots. This is the full generality of the manuscript's Theorem 1. -/
theorem polynomial_roots (n : ℕ) {q : ℝ} {a : ℕ → ℝ}
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (ha0 : a 0 = 1) (ha1 : a 1 = q)
    (ha2 : a 2 = q ^ 2) (ha : ∀ j, 3 ≤ j → |a j| ≤ 1) :
    (polynomial n a).natDegree = n ∧ (polynomial n a).Splits ∧
      (polynomial n a).roots.Nodup ∧ (polynomial n a).roots.card = n ∧
      ∀ x, (polynomial n a).IsRoot x → x < 0 := by
  classical
  have hFne := polynomial_ne_zero (a := a) n (by rw [ha0]; norm_num)
  have hFdeg := natDegree_polynomial (a := a) n (by rw [ha0]; norm_num)
  obtain ⟨hQdeg, hQsplit, hQnodup, hQloc⟩ :=
    transformedPolynomial_roots n (abs_le.mpr ⟨hq0, hq1⟩) ha0 ha1 ha2 ha
  obtain ⟨s, hsmono, hsroot⟩ := Polynomial.exists_strictMono_roots hQsplit hQdeg hQnodup
  have hsbound (i : Fin n) : 0 < s i ∧ s i < 1 :=
    hQloc (s i) ((mem_roots (by
      intro hzero
      have he := (transformedPolynomial_eval_endpoints n ha0).1
      simp [hzero] at he)).mpr (hsroot i))
  let r : Fin n → ℝ := fun i => -(s i) / (1 - s i)
  have hrneg (i : Fin n) : r i < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (hsbound i).1) (sub_pos.mpr (hsbound i).2)
  have hrroot (i : Fin n) : (polynomial n a).IsRoot (r i) := by
    have h := hsroot i
    change (mobiusTransform n (-1) 0 (-1) 1 (polynomial n a)).eval (s i) = 0 at h
    rw [eval_mobiusTransform n (-1) 0 (-1) 1 (natDegree_polynomial_le n a)
      (by linarith [(hsbound i).2]),
      show (-1 : ℝ) * s i + 1 = 1 - s i by ring,
      show (-1 : ℝ) * s i + 0 = -s i by ring] at h
    exact (mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (ne_of_gt (sub_pos.mpr (hsbound i).2)))
  have hrinj : Function.Injective r := by
    intro i j hij
    have hdi : 1 - s i ≠ 0 := ne_of_gt (sub_pos.mpr (hsbound i).2)
    have hdj : 1 - s j ≠ 0 := ne_of_gt (sub_pos.mpr (hsbound j).2)
    have he := (div_eq_div_iff hdi hdj).mp hij
    apply hsmono.injective
    nlinarith only [he]
  let t : Finset ℝ := univ.image r
  have htcard : t.card = n := by
    rw [Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin]
  have htsub : t ⊆ (polynomial n a).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hFne).mpr (hrroot i))
  have hcount : (polynomial n a).roots.card = n := by
    have hl := Finset.card_le_card htsub
    have hm := Multiset.toFinset_card_le (polynomial n a).roots
    have hh := card_roots' (polynomial n a)
    lia
  have hnodup : (polynomial n a).roots.Nodup := by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    have hl := Finset.card_le_card htsub
    have hm := Multiset.toFinset_card_le (polynomial n a).roots
    lia
  have hteq : t = (polynomial n a).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le htsub
    have hm := Multiset.toFinset_card_le (polynomial n a).roots
    lia
  refine ⟨hFdeg, splits_iff_card_roots.mpr (by lia), hnodup, hcount, ?_⟩
  intro x hx
  have hxt : x ∈ t := by
    rw [hteq]
    exact Multiset.mem_toFinset.mpr ((mem_roots hFne).mpr hx)
  obtain ⟨i, _, rfl⟩ := mem_image.mp hxt
  exact hrneg i

/-- The independent bounded perturbation rows split over the reals. -/
theorem polynomial_splits (n : ℕ) {q : ℝ} {a : ℕ → ℝ}
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (ha0 : a 0 = 1) (ha1 : a 1 = q)
    (ha2 : a 2 = q ^ 2) (ha : ∀ j, 3 ≤ j → |a j| ≤ 1) :
    (polynomial n a).Splits :=
  (polynomial_roots n hq0 hq1 ha0 ha1 ha2 ha).2.1

/-- Every real root of an admissible weighted row is simple. -/
theorem polynomial_hasSimpleRoots (n : ℕ) {q : ℝ} {a : ℕ → ℝ}
    (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (ha0 : a 0 = 1) (ha1 : a 1 = q)
    (ha2 : a 2 = q ^ 2) (ha : ∀ j, 3 ≤ j → |a j| ≤ 1) :
    HasSimpleRoots (polynomial n a) :=
  HasSimpleRoots.of_roots_nodup (polynomial_ne_zero (a := a) n (by rw [ha0]; norm_num))
    (polynomial_roots n hq0 hq1 ha0 ha1 ha2 ha).2.2.1

/-- The geometric-weight specialization has `n` distinct negative roots for
all `-1 ≤ q ≤ 1`, including both parameter endpoints. -/
theorem polynomial_pow_roots (n : ℕ) {q : ℝ} (hq0 : -1 ≤ q) (hq1 : q ≤ 1) :
    (polynomial n (fun j => q ^ j)).natDegree = n ∧
      (polynomial n (fun j => q ^ j)).Splits ∧
      (polynomial n (fun j => q ^ j)).roots.Nodup ∧
      (polynomial n (fun j => q ^ j)).roots.card = n ∧
      ∀ x, (polynomial n (fun j => q ^ j)).IsRoot x → x < 0 := by
  apply polynomial_roots n hq0 hq1 (by simp) (by simp) rfl
  intro j _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hq0, hq1⟩)

/-- The parameter `q = -1` selects the unsigned sum of binomial sections. -/
theorem polynomial_neg_one_eq_sum (n : ℕ) :
    polynomial n (fun j => (-1 : ℝ) ^ j) =
      ∑ j ∈ range (n / 2 + 1), binomialSection n j := by
  rw [polynomial]
  apply sum_congr rfl
  intro j _
  rw [← pow_add, show j + j = 2 * j by lia, pow_mul, neg_one_sq,
    one_pow, map_one, one_mul]

/-- The unsigned binomial-section rows, OEIS A119307, have `n` distinct
strictly negative roots. -/
theorem sum_binomialSection_roots (n : ℕ) :
    (∑ j ∈ range (n / 2 + 1), binomialSection n j).natDegree = n ∧
      (∑ j ∈ range (n / 2 + 1), binomialSection n j).Splits ∧
      (∑ j ∈ range (n / 2 + 1), binomialSection n j).roots.Nodup ∧
      (∑ j ∈ range (n / 2 + 1), binomialSection n j).roots.card = n ∧
      ∀ x, (∑ j ∈ range (n / 2 + 1), binomialSection n j).IsRoot x → x < 0 := by
  have h := polynomial_pow_roots n (q := -1) (by norm_num) (by norm_num)
  rwa [polynomial_neg_one_eq_sum] at h

end RealRooted.LegendrePerturbation
