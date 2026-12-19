module

public import RealRooted.Tactic.WagnerX.Core
import RealRooted.Tactic.Finish
import RealRooted.Tactic.SideGoals
import RealRooted.Tactic.Lookup
import RealRooted.SequenceClosure
import RealRooted.AffineFamily.Boundary
import RealRooted.Derivative.Algebra
import RealRooted.WagnerX.NonnegativeRoots
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Basic.PolynomialFacts

/-!
# Wagner `X`-shift obstructions
-/

public section

open Polynomial

namespace RealRooted

/-!
### The `X^2 * P'` derivative-lag obstruction

A natural attempt to extend the derivative-lag bridge to a cross-row lag is to
place the degree-matched tail `X^2 * f'`, where `f = P_{n-1}` and
`g = P_n` with `deg g = deg f + 1`, into proper position with the current row
`g`.  This fails in the generic OEIS case where `g.coeff 0 ≠ 0`: `X^2 * f'`
has `0` as a root, while a real-rooted nonnegative-coefficient `g` with
nonzero constant term has all roots strictly negative.
-/

/-- A nonnegative-coefficient real-rooted polynomial with nonzero constant term
has a strictly negative upper bound on its roots. -/
theorem exists_neg_root_upper_bound_of_nonneg_of_coeff_zero_ne {g : ℝ[X]}
    (hg0 : g ≠ 0)
    (hg : g.Splits)
    (hgnn : HasNonnegCoeffs g)
    (hdeg : 1 ≤ g.natDegree)
    (hgc0 : g.coeff 0 ≠ 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ r ∈ g.roots, r ≤ c := by
  obtain ⟨r0, hr0_root, hr0_max⟩ :=
    exists_rightmost_root_of_isRealRooted hg0 hg hdeg
  have hr0_mem : r0 ∈ g.roots := (mem_roots hg0).mpr hr0_root
  have hr0_le : r0 ≤ 0 := roots_nonpos_of_hasNonnegCoeffs hgnn r0 hr0_mem
  have hr0_ne : r0 ≠ 0 := by
    intro h0
    apply hgc0
    have : g.eval 0 = 0 := by simpa [h0, IsRoot] using hr0_root
    rwa [coeff_zero_eq_eval_zero]
  exact ⟨r0, lt_of_le_of_ne hr0_le hr0_ne, hr0_max⟩

/-- Obstruction in the orientation `X^2 * f' ≪ g`. -/
theorem not_strictInterl_X_sq_mul_derivative_left {f g : ℝ[X]}
    (hgnn : HasNonnegCoeffs g)
    (hgc0 : g.coeff 0 ≠ 0) :
    ¬ StrictInterl (X ^ 2 * f.derivative) g := by
  intro h
  have hg0 : g ≠ 0 := right_ne_zero_of_strictInterl h
  have hgs : g.Splits := right_splits_of_strictInterl h
  have hXf_ne : X ^ 2 * f.derivative ≠ 0 := left_ne_zero_of_strictInterl h
  have hfd : f.derivative ≠ 0 := by rr_nonzero
  have hXdeg : 2 ≤ (X ^ 2 * f.derivative).natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hfd, natDegree_pow, natDegree_X]
    lia
  have hb1 := h.natDegree_le
  have hgdeg : 1 ≤ g.natDegree := by lia
  obtain ⟨c, hc_neg, hc_max⟩ :=
    exists_neg_root_upper_bound_of_nonneg_of_coeff_zero_ne hg0 hgs hgnn hgdeg hgc0
  have hall : ∀ r ∈ (X ^ 2 * f.derivative).roots, r ≤ c :=
    h.roots_le_of_right hc_max
  have hzero_root : (X ^ 2 * f.derivative).IsRoot 0 := by simp [IsRoot]
  have hzero_mem : (0 : ℝ) ∈ (X ^ 2 * f.derivative).roots :=
    (mem_roots hXf_ne).mpr hzero_root
  have hzc : (0 : ℝ) ≤ c := hall 0 hzero_mem
  linarith

/-- Obstruction in the orientation `g ≪ X^2 * f'` for the degree-matched
cross-row derivative tail. -/
theorem not_strictInterl_X_sq_mul_derivative_right {f g : ℝ[X]}
    (hfnn : HasNonnegCoeffs f)
    (hgnn : HasNonnegCoeffs g)
    (hdeg : f.natDegree + 1 = g.natDegree)
    (hf2 : 2 ≤ f.natDegree)
    (hgc0 : g.coeff 0 ≠ 0) :
    ¬ StrictInterl g (X ^ 2 * f.derivative) := by
  intro h
  have hXf_ne : X ^ 2 * f.derivative ≠ 0 := right_ne_zero_of_strictInterl h
  have hfd : f.derivative ≠ 0 := fun h0 => by
    have := f.natDegree_derivative
    rw [h0, natDegree_zero] at this
    lia
  have hXf_deg : (X ^ 2 * f.derivative).natDegree = g.natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hfd, natDegree_pow, natDegree_X,
      f.natDegree_derivative]
    lia
  obtain ⟨uR, q, hq_eq, huR_root, huR_max, hint⟩ :=
    exists_rightmost_factor_interlaces_of_strictInterl_sameDegree h hXf_deg.symm (by lia)
  have huR0 : uR = 0 := le_antisymm
    (roots_nonpos_of_hasNonnegCoeffs (by rw [sq, mul_assoc]; exact hfnn.derivative.X_mul.X_mul) uR
      ((mem_roots hXf_ne).mpr huR_root))
    (huR_max 0 ((mem_roots hXf_ne).mpr (by simp [IsRoot])))
  have hq : q = X * f.derivative := by
    refine mul_left_cancel₀ X_ne_zero ?_
    rw [huR0, C_0, sub_zero] at hq_eq
    linear_combination -hq_eq
  obtain ⟨c, hc_neg, hc_max⟩ :=
    exists_neg_root_upper_bound_of_nonneg_of_coeff_zero_ne (left_ne_zero_of_strictInterl h)
      (left_splits_of_strictInterl h) hgnn (by lia) hgc0
  have := hint.toStrictInterl.roots_le_of_right hc_max 0
    ((mem_roots (by rw [hq]; exact mul_ne_zero X_ne_zero hfd)).mpr (by simp [hq, IsRoot]))
  linarith


end RealRooted

/- Deprecated theorem aliases retained for the #984 Prec migration. -/
namespace RealRooted

end RealRooted
