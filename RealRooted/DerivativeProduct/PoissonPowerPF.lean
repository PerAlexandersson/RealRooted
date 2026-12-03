module

import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.PFPolynomial
import RealRooted.DerivativeProduct.PoissonPowerTransforms
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.Basic.Coefficients
import RealRooted.RootLocation.Basic
import RealRooted.MultiplierSequence.ProperPositionPF
import RealRooted.PFPolynomial.CoefficientShape
import RealRooted.NarayanaTransformation.Basis
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# Whole-cone classification of Poisson power maps

The sequence map preserves every PF polynomial exactly for nonnegative affine kernels,
including constant and zero kernels. Necessity follows from coefficient log-concavity of
all nonnegative constant translates. Source: RealRooted issue #2364, whole-PF classification.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted.Poisson

private theorem natDegree_le_one_of_isPFPolynomial_add_C {g : ℝ[X]}
    (h : ∀ r : ℝ, 0 ≤ r → IsPFPolynomial (g + C r)) : g.natDegree ≤ 1 := by
  by_contra hd
  have hdeg : 2 ≤ g.natDegree := by lia
  have hg : IsPFPolynomial g := by simpa only [map_zero, add_zero] using h 0 le_rfl
  have h1 := h 1 zero_le_one
  have hc : 0 < (g + C 1).coeff 0 := by
    simp only [coeff_add, coeff_C_zero]
    linarith [hg.hasNonnegCoeffs 0]
  have h2 : 0 < g.coeff 2 := by
    simpa only [coeff_add, coeff_C_of_ne_zero (by norm_num : 2 ≠ 0), add_zero] using
      h1.coeff_pos_of_coeff_zero_pos (k := 2) hc (by rw [natDegree_add_C]; exact hdeg)
  let r := g.coeff 1 ^ 2 / g.coeff 2 + 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hlog := (h r hr).hasLogConcaveCoeffs 1 (by norm_num) (by
    rw [natDegree_add_C]
    lia)
  norm_num only [Nat.sub_self, Nat.reduceAdd, coeff_add, coeff_C_zero,
    coeff_C_of_ne_zero (by norm_num : 2 ≠ 0),
    coeff_C_of_ne_zero (by norm_num : 1 ≠ 0), add_zero] at hlog
  have he : r * g.coeff 2 = g.coeff 1 ^ 2 + g.coeff 2 := by
    dsimp [r]
    field_simp
  nlinarith [mul_nonneg (hg.hasNonnegCoeffs 0) h2.le]

/-- The Poisson sequence map preserves the entire PF cone if and only if its kernel is
`a + bX` with both coefficients nonnegative. Zero outputs are allowed. -/
theorem forall_isPFPolynomial_starCPowMap_iff (g : ℝ[X]) :
    (∀ p : ℝ[X], IsPFPolynomial p → IsPFPolynomial (starCPowMap 1 g p)) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ g = C a + C b * X := by
  constructor
  · intro h
    have hX : starCPowMap 1 g X = g := by
      simpa only [pow_one] using
        derivProductPowMap_X_pow (w := X) (c := fun k => 1 ^ k / (k.factorial : ℝ))
          (g := g) 1 |>.trans (derivProductPow_one (by norm_num))
    have hg : IsPFPolynomial g := by simpa only [hX] using h X isPFPolynomial_X
    have hlevel : ∀ r : ℝ, 0 ≤ r → IsPFPolynomial (g + C r) := by
      intro r hr
      have hm : starCPowMap 1 g (X + C r) = g + C r := by
        rw [map_add, hX, derivProductPowMap_C]
      simpa only [hm] using h _ (isPFPolynomial_X_add_C hr)
    have hd := natDegree_le_one_of_isPFPolynomial_add_C hlevel
    exact ⟨g.coeff 0, g.coeff 1, hg.hasNonnegCoeffs 0, hg.hasNonnegCoeffs 1,
      by simpa only [add_comm] using eq_X_add_C_of_natDegree_le_one hd⟩
  · rintro ⟨a, b, ha, hb, rfl⟩ p hp
    rcases hb.eq_or_lt with rfl | hb
    · rw [map_zero, zero_mul, add_zero, starCPowMap_C]
      exact IsPFPolynomial.of_C_nonneg (hp.hasNonnegCoeffs.eval_nonneg ha)
    · rw [starCPowMap_affine_eq_touchard]
      have hc := hp.comp_C_mul_X_add_C hb ha
      rw [add_comm] at hc
      exact hc.basisTransform_touchard

/-- Constant Poisson kernels preserve PF exactly at nonnegative evaluation points. -/
theorem forall_isPFPolynomial_starCPowMap_C_iff (a : ℝ) :
    (∀ p : ℝ[X], IsPFPolynomial p → IsPFPolynomial (starCPowMap 1 (C a) p)) ↔ 0 ≤ a := by
  constructor
  · intro h
    have hp := (h X isPFPolynomial_X).hasNonnegCoeffs 0
    simpa only [starCPowMap_C, eval_X, coeff_C_zero] using hp
  · intro ha p hp
    rw [starCPowMap_C]
    exact IsPFPolynomial.of_C_nonneg (hp.hasNonnegCoeffs.eval_nonneg ha)

/-- Positive constant kernels never annihilate a nonzero PF input. -/
theorem starCPowMap_C_ne_zero {a : ℝ} (ha : 0 < a) {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hne : p ≠ 0) : starCPowMap 1 (C a) p ≠ 0 := by
  rw [starCPowMap_C, ne_eq, C_eq_zero]
  intro he
  have hr : a ∈ p.roots := (mem_roots hne).mpr he
  linarith [hp.roots_nonpos a hr]

/-- A constant kernel is nonvanishing on every nonzero PF input exactly when the
evaluation point is positive. -/
theorem forall_starCPowMap_C_ne_zero_iff (a : ℝ) :
    (∀ p : ℝ[X], IsPFPolynomial p → p ≠ 0 → starCPowMap 1 (C a) p ≠ 0) ↔ 0 < a := by
  constructor
  · intro h
    by_contra ha
    have hp : IsPFPolynomial (X - C a) := by
      simpa only [map_neg, sub_eq_add_neg] using
        isPFPolynomial_X_add_C (neg_nonneg.mpr (le_of_not_gt ha))
    have hn := h _ hp (X_sub_C_ne_zero a)
    apply hn
    rw [starCPowMap_C]
    simp only [eval_sub, eval_X, eval_C, sub_self, map_zero]
  · exact fun ha p hp hn => starCPowMap_C_ne_zero ha hp hn

/-- The zero kernel extracts the input constant coefficient. It may therefore annihilate
nonzero PF inputs. -/
theorem starCPowMap_zero (p : ℝ[X]) : starCPowMap 1 0 p = C (p.coeff 0) := by
  simpa only [map_zero, coeff_zero_eq_eval_zero] using starCPowMap_C 0 p

/-- Every real constant kernel preserves root location with zero outputs allowed,
independently of coefficient signs and of the source roots. -/
theorem starCPowMap_C_eq_zero_or_isRealRootedIn (a : ℝ) (p : ℝ[X]) (S : Set ℝ) :
    starCPowMap 1 (C a) p = 0 ∨ IsRealRootedIn S (starCPowMap 1 (C a) p) := by
  rw [starCPowMap_C]
  by_cases h : p.eval a = 0
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (IsRealRootedIn.C h)

end RealRooted.Poisson
