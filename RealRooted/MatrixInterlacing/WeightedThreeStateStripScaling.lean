module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripBoundary
public import RealRooted.MatrixInterlacing.WeightedThreeStateRows
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.Linear
import Mathlib.Tactic.Linarith

/-!
# Physical weighted rows in the full half-height strip

The positive argument substitution and row scaling transfer simple negative roots
and strict adjacent interlacing to the original parameters a,b,c,eta.
Source: RealRooted issue #2089; the series identification is in WeightedThreeStateSeries.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Consecutive physical rows interlace throughout the full half-height strip. -/
theorem weightedThreeStateRow_strictInterl_succ_halfHeight {a b c eta : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (heta : 0 ≤ eta)
    (hehalf : eta ≤ a / 2) (n : ℕ) :
    StrictInterl (weightedThreeStateRow a b c eta n)
      (weightedThreeStateRow a b c eta (n + 1)) := by
  have hrho : 0 ≤ b / (a * c) := div_nonneg hb (mul_pos ha hc).le
  have he : 0 ≤ eta / a := div_nonneg heta ha.le
  have he' : eta / a ≤ 1 / 2 := (div_le_iff₀ ha).mpr (by nlinarith)
  have hs : 0 < a / c ^ 2 := div_pos ha (sq_pos_of_pos hc)
  have hi := (weightedStripRow_strictInterl_succ hrho he he' n).comp_C_mul_X hs
  rw [weightedThreeStateRow_eq_strip_comp ha.ne' hc.ne' n,
    weightedThreeStateRow_eq_strip_comp ha.ne' hc.ne' (n + 1)]
  exact (hi.C_mul_left (pow_ne_zero n hc.ne')).C_mul_right (pow_ne_zero (n + 1) hc.ne')

/-- The physical adjacent rows have no shared real root, so their nonconstant
root lists strictly alternate rather than merely weakly interleave. -/
theorem weightedThreeStateRow_no_common_root_halfHeight {a b c eta : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (heta : 0 ≤ eta)
    (hehalf : eta ≤ a / 2) (n : ℕ) (x : ℝ)
    (hx : (weightedThreeStateRow a b c eta n).IsRoot x) :
    ¬ (weightedThreeStateRow a b c eta (n + 1)).IsRoot x := by
  have hrho : 0 ≤ b / (a * c) := div_nonneg hb (mul_pos ha hc).le
  have he : 0 ≤ eta / a := div_nonneg heta ha.le
  have he' : eta / a ≤ 1 / 2 := (div_le_iff₀ ha).mpr (by nlinarith)
  have hroot (m : ℕ) (hm : (weightedThreeStateRow a b c eta m).IsRoot x) :
      (weightedStripRow (b / (a * c)) (eta / a) m).IsRoot ((a / c ^ 2) * x) := by
    rw [weightedThreeStateRow_eq_strip_comp ha.ne' hc.ne' m, Polynomial.IsRoot.def,
      eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero m hc.ne')
  exact fun hnext => weightedStripRow_no_common_root hrho he he' n _
    (hroot n hx) (hroot (n + 1) hnext)

/-- Strict adjacent interlacing in the physical half-height strip, including
constants. The absence of common roots strengthens the library's weak-root
`StrictInterl` relation to strict inequalities between nonconstant root lists. -/
theorem weightedThreeStateRow_interlacing_halfHeight {a b c eta : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (heta : 0 ≤ eta)
    (hehalf : eta ≤ a / 2) (n : ℕ) :
    StrictInterl (weightedThreeStateRow a b c eta n)
        (weightedThreeStateRow a b c eta (n + 1)) ∧
      ∀ x, (weightedThreeStateRow a b c eta n).IsRoot x →
        ¬ (weightedThreeStateRow a b c eta (n + 1)).IsRoot x := by
  exact ⟨weightedThreeStateRow_strictInterl_succ_halfHeight ha hb hc heta hehalf n,
    fun x hx => weightedThreeStateRow_no_common_root_halfHeight ha hb hc heta hehalf n x hx⟩

/-- The full weighted A304429 half-height-strip theorem: nonnegative
coefficients, the prescribed constant term and degree, and simple negative
real roots for every row, including the vacuous constant cases. -/
theorem weightedThreeStateRow_roots_halfHeight {a b c eta : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (heta : 0 ≤ eta)
    (hehalf : eta ≤ a / 2) (n : ℕ) :
    HasNonnegCoeffs (weightedThreeStateRow a b c eta n) ∧
      (weightedThreeStateRow a b c eta n).coeff 0 = c ^ n ∧
      (weightedThreeStateRow a b c eta n).natDegree = n / 2 ∧
      (weightedThreeStateRow a b c eta n).Splits ∧
      HasSimpleRoots (weightedThreeStateRow a b c eta n) ∧
      ∀ x ∈ (weightedThreeStateRow a b c eta n).roots, x < 0 := by
  have hi := weightedThreeStateRow_strictInterl_succ_halfHeight ha hb hc heta hehalf n
  have hs := hi.hasSimpleRoots_of_no_common_root (by
    intro x h
    exact weightedThreeStateRow_no_common_root_halfHeight ha hb hc heta hehalf n x h.1 h.2)
  have hn := weightedThreeStateRow_hasNonnegCoeffs_halfHeight ha hb hc hehalf n
  refine ⟨hn, weightedThreeStateRow_coeff_zero a b c eta n,
    weightedThreeStateRow_natDegree_halfHeight ha hb hc hehalf n, hi.1.2, hs.1, ?_⟩
  intro x hx
  have hnonpos := roots_nonpos_of_hasNonnegCoeffs hn x hx
  refine lt_of_le_of_ne hnonpos ?_
  intro hx0
  subst x
  have hroot := (Polynomial.mem_roots hi.1.1).mp hx
  rw [Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero,
    weightedThreeStateRow_coeff_zero] at hroot
  exact (pow_ne_zero n hc.ne') hroot

end RealRooted
