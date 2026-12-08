module

public import RealRooted.PFPolynomial
import RealRooted.OperatorMatrix.Directed
import RealRooted.Interlacing.OuterDifference
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.ObreschkoffConverse.DegreeGap
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import Mathlib.Tactic

/-!
# The dense Ferrers order embedding

For PF inputs, the map `(p, q) ↦ (p + q, X * p + q)` reflects as well as preserves
ordered interlacing. This is the dense Ferrers criterion in
[issue #1944](https://github.com/PerAlexandersson/RealRooted/issues/1944#issuecomment-6311057023),
used by [issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990).

The converse uses Obreschkoff's theorem on the difference `(X - 1) * p`. Its positive root
selects the orientation; removing that root and applying the checked outer-difference theorem
recovers the input order. Repeated and common roots require no separate regularization here.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The dense Ferrers transformation reflects proper position on PF pairs. -/
theorem interl_of_interl_add_X_mul_add {p q : ℝ[X]}
    (hp : IsPFPolynomial p) (hq : IsPFPolynomial q)
    (h : Interl (p + q) (X * p + q)) : Interl p q := by
  by_cases hp0 : p = 0
  · rw [hp0]
    exact interl_zero_left _
  by_cases hq0 : q = 0
  · rw [hq0]
    exact interl_zero_right _
  have hpnn := hp.hasNonnegCoeffs
  have hqnn := hq.hasNonnegCoeffs
  have hYnn := hpnn.add hqnn
  have hY0 : p + q ≠ 0 :=
    add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero hpnn hqnn hq0
  have hF0 : X * p + q ≠ 0 :=
    add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero hpnn.X_mul hqnn hq0
  have hYF := h.toStrictInterl_of_ne hY0 hF0
  let D : ℝ[X] := (X - C 1) * p
  have hD0 : D ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) hp0
  have hD : D = (X * p + q) - (p + q) := by simp only [D, map_one]; ring
  have hall : AllComboRealRooted (p + q) D := by
    apply (allComboRealRooted_of_strictInterl hYF).linear_recombination
      (a := 1) (b := 0) (c := -1) (d := 1)
    · simp
    · rw [hD]
      simp only [map_neg, map_one, neg_one_mul, one_mul]
      ring
  have hDsplit := hall.right_splits
  have hnot : ¬ StrictInterl D (p + q) := by
    intro hrev
    have hb := hrev.roots_le_of_right (roots_nonpos_of_hasNonnegCoeffs hYnn)
    have hr : (1 : ℝ) ∈ D.roots := by
      apply (mem_roots hD0).mpr
      simp [D, Polynomial.IsRoot.def]
    have := hb 1 hr
    norm_num at this
  have hclose := natDegree_close_of_allComboRealRooted hall hY0 hD0
  have hYD : StrictInterl (p + q) D := by
    by_cases hd : (p + q).natDegree ≤ D.natDegree
    · have hor := strictInterl_of_allComboRealRooted hY0 hYF.1.2 hD0 hDsplit hall
        (by lia)
      exact hor.resolve_right hnot
    · have hor := strictInterl_of_allComboRealRooted hD0 hDsplit hY0 hYF.1.2 hall.comm
        (by lia)
      exact hor.resolve_left hnot
  have hp_pos := hpnn.pos_leadingCoeff hp0
  have hY_pos := hYnn.pos_leadingCoeff hY0
  have hp_le : ∀ s ∈ p.roots, s ≤ (1 : ℝ) :=
    fun s hs => (hp.roots_nonpos s hs).trans (by norm_num)
  have hY_le : ∀ s ∈ (p + q).roots, s ≤ (1 : ℝ) := by
    intro s hs
    exact (roots_nonpos_of_hasNonnegCoeffs hYnn s hs).trans (by norm_num)
  have hdegD : D.natDegree = p.natDegree + 1 := by
    dsimp [D]
    rw [natDegree_mul (X_sub_C_ne_zero 1) hp0, natDegree_X_sub_C]
    lia
  have hpY_le : p.natDegree ≤ (p + q).natDegree := by
    apply le_natDegree_of_ne_zero
    have hpos : 0 < (p + q).coeff p.natDegree := by
      rw [coeff_add, coeff_natDegree]
      exact add_pos_of_pos_of_nonneg hp_pos (hqnn _)
    exact hpos.ne'
  have hpY : StrictInterl p (p + q) := by
    rcases hYD.natDegree_eq_or_eq_succ with heq | hsucc
    · exact (strictInterl_iff_strictInterl_mul_X_sub_C_of_roots_le 1
        (hp.ne_zero_and_splits hp0).2 hYF.1.2 hp_pos hY_pos hp_le hY_le (by lia)).mpr hYD
    · apply hYD.of_mul_X_sub_C_of_sameDegree_of_roots_le
        (by lia) hp_pos hY_pos hp_le hY_le
  have hsub : HasPosLeadingCoeff ((p + q) - p) := by
    simpa only [add_sub_cancel_left] using hqnn.pos_leadingCoeff hq0
  simpa only [add_sub_cancel_left] using
    (StrictInterl.sub_of_triple_of_posLeadingCoeff
      (StrictInterl.refl hp0 (hp.ne_zero_and_splits hp0).2) hpY hpY
      hp_pos hp_pos hY_pos hsub).toInterl

/-- The dense Ferrers transformation is an order embedding on zero-aware PF pairs. -/
theorem interl_add_X_mul_add_iff {p q : ℝ[X]}
    (hp : IsPFPolynomial p) (hq : IsPFPolynomial q) :
    Interl (p + q) (X * p + q) ↔ Interl p q :=
  ⟨interl_of_interl_add_X_mul_add hp hq, interl_add_X_mul_add_of_interl hp hq⟩

end RealRooted
