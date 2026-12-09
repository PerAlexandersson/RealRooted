module

public import RealRooted.CombinatorialExamples.GeneralizedHyperbolic.Recurrence
public import RealRooted.SimpleRoots
import RealRooted.MaWang.StrictStep
import RealRooted.MaWang.CriticalSign
import RealRooted.EulerOperator.Polar.Pencil
import RealRooted.EulerOperator
import RealRooted.PFPolynomial
import RealRooted.Derivative.Algebra
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.MaWang.Weak.DerivativeSign
import Mathlib.Tactic

/-!
# Simple negative roots of reduced generalised hyperbolic polynomials

We prove the recurrence-defined polynomials have simple negative roots and record
the direction of consecutive interlacing. The growing-degree branch uses the
strict Ma--Wang step. For a vanishing first remainder, a positive combination of
the polynomial, its polar Euler derivative, and its derivative precedes the input.

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `Papers/arxiv_2610_37931/RealRootedness.lean` and
`Papers/arxiv_2610_37931/ReducedHyperbolicPoly.lean`.
Paper: Bishal Deb, *Generalised hyperbolic polynomials: combinatorial interpretation
and real-rootedness*, arXiv:2610.37931, Sections 3--4.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.GeneralizedHyperbolic

/-- Coefficients of the differential part, including the cancelling top term. -/
private lemma coeff_differentialStep (p q d s k : ℕ) (f : ℝ[X]) :
    (differentialStep p q d s f).coeff k =
      ((s : ℝ) + q * d - q * k) * f.coeff k +
        (p : ℝ) * (k + 1 : ℕ) * f.coeff (k + 1) := by
  simpa only [differentialStep, map_neg, neg_mul, sub_eq_add_neg,
    Nat.cast_add, Nat.cast_one] using
    coeff_C_mul_add_affine_mul_derivative f ((s : ℝ) + q * d) p (-q) k

/-- The differential part has no coefficient above the current degree. -/
private lemma differentialStep_degree_le {p q d s : ℕ} {f : ℝ[X]}
    (hd : f.natDegree = d) : (differentialStep p q d s f).natDegree ≤ d := by
  simpa only [differentialStep, map_neg, neg_mul, sub_eq_add_neg, hd] using
    natDegree_C_mul_add_affine_mul_derivative_le f ((s : ℝ) + q * d) p (-q)

/-- Nonnegative coefficients are preserved by the differential part. -/
private lemma differentialStep_nonneg {p q d s : ℕ} {f : ℝ[X]}
    (hd : f.natDegree = d) (hf : HasNonnegCoeffs f) :
    HasNonnegCoeffs (differentialStep p q d s f) := by
  intro k
  rw [coeff_differentialStep]
  by_cases hk : k ≤ d
  · have hkd : (k : ℝ) ≤ d := by exact_mod_cast hk
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hfac : 0 ≤ (s : ℝ) + q * d - q * k := by
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    exact add_nonneg (mul_nonneg hfac (hf k))
      (mul_nonneg (by positivity) (hf (k + 1)))
  · rw [coeff_eq_zero_of_natDegree_lt (by lia : f.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by lia : f.natDegree < k + 1)]
    simp

/-- The prospective leading coefficient is the second remainder times the old one. -/
private lemma coeff_differentialStep_top {p q d s : ℕ} {f : ℝ[X]}
    (hd : f.natDegree = d) :
    (differentialStep p q d s f).coeff d = (s : ℝ) * f.leadingCoeff := by
  rw [coeff_differentialStep, coeff_eq_zero_of_natDegree_lt (by lia : f.natDegree < d + 1),
    ← hd, coeff_natDegree]
  ring

/-- A zero second remainder cancels the top coefficient. -/
private lemma differentialStep_degree_le_pred {p q d : ℕ} {f : ℝ[X]}
    (hd : f.natDegree = d) : (differentialStep p q d 0 f).natDegree ≤ d - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hkd : k = d
  · subst k
    simp only [coeff_differentialStep_top hd, Nat.cast_zero, zero_mul]
  · exact coeff_eq_zero_of_natDegree_lt
      ((differentialStep_degree_le hd).trans_lt (by lia))

/-- When the degree is positive, the cancelling branch retains the next coefficient. -/
private lemma differentialStep_degree_pred {p q d : ℕ} {f : ℝ[X]}
    (hp : 0 < p) (hd : f.natDegree = d) (hdpos : d ≠ 0)
    (hf : HasNonnegCoeffs f) (hf0 : f ≠ 0) :
    (differentialStep p q d 0 f).natDegree = d - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (differentialStep_degree_le_pred hd)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos
  change f.natDegree = k + 1 at hd
  have hlead : 0 < f.coeff (k + 1) := by
    rw [← hd, coeff_natDegree]
    exact hf.pos_leadingCoeff hf0
  have heq : (differentialStep p q (k + 1) 0 f).coeff k =
      (q : ℝ) * f.coeff k + (p : ℝ) * (k + 1 : ℕ) * f.coeff (k + 1) := by
    rw [coeff_differentialStep]
    push_cast
    ring
  change (differentialStep p q (k + 1) 0 f).coeff k ≠ 0
  rw [heq]
  have hcoeff := hf k
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  exact (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'

/-- Positive second remainder keeps the differential part at the old degree. -/
private lemma differentialStep_degree {p q d s : ℕ} {f : ℝ[X]}
    (hs : s ≠ 0) (hd : f.natDegree = d) (hf0 : f ≠ 0) :
    (differentialStep p q d s f).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (differentialStep_degree_le hd)
  rw [coeff_differentialStep_top hd]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hs) (leadingCoeff_ne_zero.mpr hf0)

/-- A positive first remainder prevents cancellation after multiplication by `X`. -/
private lemma positiveStep_degree {p q d r s : ℕ} {f : ℝ[X]}
    (hr : r ≠ 0) (hd : f.natDegree = d) (hf : HasNonnegCoeffs f) (hf0 : f ≠ 0) :
    (C (r : ℝ) * f + X * differentialStep p q d s f).natDegree =
      if s = 0 then d else d + 1 := by
  have hnn := differentialStep_nonneg (p := p) (q := q) (s := s) hd hf
  by_cases hs : s = 0
  · subst s
    rw [ite_eq_left rfl]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      cases k with
      | zero => lia
      | succ k =>
          rw [coeff_add, coeff_C_mul, coeff_X_mul,
            coeff_eq_zero_of_natDegree_lt (by lia : f.natDegree < k + 1), mul_zero, zero_add]
          by_cases hkd : k = d
          · subst k
            simp only [coeff_differentialStep_top hd, Nat.cast_zero, zero_mul]
          · exact coeff_eq_zero_of_natDegree_lt
              ((differentialStep_degree_le hd).trans_lt (by lia))
    · have hpos : 0 < (C (r : ℝ) * f + X * differentialStep p q d 0 f).coeff d := by
        rw [coeff_add, coeff_C_mul]
        exact add_pos_of_pos_of_nonneg
          (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
            (by rw [← hd, coeff_natDegree]; exact hf.pos_leadingCoeff hf0))
          (hasNonnegCoeffs_X.mul hnn d)
      exact hpos.ne'
  · rw [ite_eq_right hs]
    have hHdeg := differentialStep_degree (p := p) (q := q) hs hd hf0
    have hH0 : differentialStep p q d s f ≠ 0 := by
      have hc := coeff_differentialStep_top (p := p) (q := q) (s := s) hd
      intro hz
      rw [hz, coeff_zero] at hc
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hs) (leadingCoeff_ne_zero.mpr hf0) hc.symm
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_X_mul hH0, hHdeg]
    · rw [natDegree_X_mul hH0, hHdeg]
      exact (natDegree_C_mul_le _ _).trans_lt (by lia)

/-- The differential part is a positive cone sum of three left interleavers. -/
private lemma differentialStep_interl {p q d s : ℕ} {f : ℝ[X]}
    (hd : f.natDegree = d) (hf : IsPFPolynomial f) (hf0 : 0 < f.coeff 0) :
    Interl (differentialStep p q d s f) f := by
  have hpolar : Interl (polarTheta d f) f := by
    by_cases hz : d = 0
    · have hder : f.derivative = 0 := derivative_eq_zero.mpr (hd.trans hz)
      rw [hz]
      simp only [polarTheta, Nat.cast_zero, C_0, zero_mul, theta, hder, mul_zero, sub_zero]
      exact interl_zero_left f
    · apply (strictInterl_polarTheta_self hf hd.le ?_).toInterl
      have hc : (reciprocalShift d f).coeff d ≠ 0 := by simpa using hf0.ne'
      exact (Nat.one_le_iff_ne_zero.mpr hz).trans (le_natDegree_of_ne_zero hc)
  have heq : differentialStep p q d s f =
      (C (s : ℝ) * f + C (q : ℝ) * polarTheta d f) + C (p : ℝ) * f.derivative := by
    simp only [differentialStep, polarTheta, theta, map_add, map_mul, map_natCast]
    ring
  rw [heq]
  have hpolarnn := (polarTheta_preserves_pf hf hd.le).hasNonnegCoeffs
  exact interl_add_left_of_common_right_of_nonneg
    (interl_add_left_of_common_right_of_nonneg
      (hf.interl_self.C_mul_left_of_nonneg (Nat.cast_nonneg s))
      (hpolar.C_mul_left_of_nonneg (Nat.cast_nonneg q))
      (hasNonnegCoeffs_C_mul (Nat.cast_nonneg s) hf.hasNonnegCoeffs)
      (hasNonnegCoeffs_C_mul (Nat.cast_nonneg q) hpolarnn))
    (hf.derivative_interl_self.C_mul_left_of_nonneg (Nat.cast_nonneg p))
    ((hasNonnegCoeffs_C_mul (Nat.cast_nonneg s) hf.hasNonnegCoeffs).add
      (hasNonnegCoeffs_C_mul (Nat.cast_nonneg q) hpolarnn))
    (hasNonnegCoeffs_C_mul (Nat.cast_nonneg p) hf.hasNonnegCoeffs.derivative)

/-- The positive derivative coefficient excludes common roots with the input. -/
private lemma differentialStep_no_common_root {p q d s : ℕ} {f : ℝ[X]}
    (hp : 0 < p) (hf : HasNonnegCoeffs f) (hf0 : 0 < f.coeff 0)
    (hsimple : HasSimpleRoots f) :
    ∀ x : ℝ, ¬ ((differentialStep p q d s f).IsRoot x ∧ f.IsRoot x) := by
  intro x hx
  have hxneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hf hf0.ne' x
    ((mem_roots hsimple.ne_zero).mpr hx.2)
  have hpos : 0 < (p : ℝ) - q * x := by
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hqx : (q : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) hxneg.le
    linarith
  have heval := hx.1.eq_zero
  simp only [differentialStep, eval_add, eval_mul, eval_C, eval_sub, eval_X,
    hx.2.eq_zero, mul_zero, zero_add] at heval
  exact mul_ne_zero hpos.ne' (hsimple.eval_derivative_ne_zero hx.2) heval

/-- The branch with positive first remainder follows the strict Ma--Wang criterion. -/
private lemma positiveStep_interl_and_simple {p q d r s : ℕ} {f : ℝ[X]}
    (hp : 0 < p) (hr : r ≠ 0) (hd : f.natDegree = d)
    (hf : HasNonnegCoeffs f) (hf0 : 0 < f.coeff 0)
    (hfs : f.Splits) (hsimple : HasSimpleRoots f) :
    StrictInterl f (C (r : ℝ) * f + X * differentialStep p q d s f) ∧
      HasSimpleRoots (C (r : ℝ) * f + X * differentialStep p q d s f) := by
  let F := C (r : ℝ) * f + X * differentialStep p q d s f
  have hnn : HasNonnegCoeffs F :=
    (hasNonnegCoeffs_C_mul (Nat.cast_nonneg r) hf).add
      (hasNonnegCoeffs_X.mul (differentialStep_nonneg hd hf))
  have hF0 : 0 < F.coeff 0 := by
    simpa only [F, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero] using
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)) hf0
  have hFne : F ≠ 0 := by intro hz; simp [hz] at hF0
  have hFpos := hnn.pos_leadingCoeff hFne
  have hfpos := hf.pos_leadingCoeff hsimple.ne_zero
  have hdeg := positiveStep_degree (p := p) (q := q) (s := s) hr hd hf hsimple.ne_zero
  change F.natDegree = _ at hdeg
  by_cases hd0 : d = 0
  · have hcap : F.natDegree ≤ 1 := by split_ifs at hdeg <;> lia
    exact ⟨StrictInterl.of_natDegree_eq_zero_left hsimple.ne_zero (hd.trans hd0) hFne hcap,
      hasSimpleRoots_of_natDegree_le_one hFne hcap⟩
  · have hrec : F = (C (r : ℝ) + C ((s : ℝ) + q * d) * X) * f +
        (X * (C (p : ℝ) - C (q : ℝ) * X)) * f.derivative := by
      dsimp [F, differentialStep]
      ring
    have hv : ∀ x, f.IsRoot x → (X * (C (p : ℝ) - C (q : ℝ) * X)).eval x < 0 := by
      intro x hx
      have hxneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hf hf0.ne' x
        ((mem_roots hsimple.ne_zero).mpr hx)
      simp only [eval_mul, eval_X, eval_sub, eval_C]
      apply mul_neg_of_neg_of_pos hxneg
      have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hqx : (q : ℝ) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) hxneg.le
      linarith
    by_cases hs : s = 0
    · have hsign : ∀ x, f.IsRoot x → F.eval x * f.derivative.eval x < 0 := by
        intro x hx
        rw [hrec, eval_add, eval_mul, hx.eq_zero, mul_zero, zero_add, eval_mul, mul_assoc]
        exact mul_neg_of_neg_of_pos (hv x hx)
          (mul_self_pos.mpr (hsimple.eval_derivative_ne_zero hx))
      have hinter := strictInterl_of_eval_mul_derivative_neg hfs hfpos hFpos
        (by lia) (by simp only [hs, ↓reduceIte] at hdeg; lia)
        (by simp only [hs, ↓reduceIte] at hdeg; lia) hsign
      refine ⟨hinter, (hinter.hasSimpleRoots_of_no_common_root ?_).2⟩
      intro x hx
      have h := hsign x hx.1
      rw [hx.2.eq_zero, zero_mul] at h
      exact (lt_irrefl 0) h
    · exact MaWang.strictInterl_and_hasSimpleRoots_of_eval_neg hfs hfpos hFpos
        (by lia) (by simp only [hs, ↓reduceIte] at hdeg; lia) hsimple hrec hv

/-- Simultaneous all-index induction, including the constant boundary rows. -/
private theorem polynomial_data {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    (polynomial p q n).natDegree = reducedDeg p q n ∧
      HasNonnegCoeffs (polynomial p q n) ∧ 0 < (polynomial p q n).coeff 0 ∧
      (polynomial p q n).Splits ∧ HasSimpleRoots (polynomial p q n) := by
  induction n with
  | zero =>
      rw [polynomial_zero, reducedDeg_zero]
      exact ⟨natDegree_one, hasNonnegCoeffs_one, by norm_num, Splits.one,
        hasSimpleRoots_of_natDegree_le_one one_ne_zero (by simp)⟩
  | succ n ih =>
      obtain ⟨hd, hnn, hf0, hfs, hsimple⟩ := ih
      have hne := hsimple.ne_zero
      have hHnn := differentialStep_nonneg (p := p) (q := q) (s := remS q n) hd hnn
      by_cases hr : remR p n = 0
      · rw [polynomial_succ_of_remR_eq_zero hr]
        have hH0 : 0 < (differentialStep p q (reducedDeg p q n) (remS q n)
            (polynomial p q n)).coeff 0 := by
          rw [coeff_differentialStep]
          simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, Nat.cast_one, mul_one]
          have hfac : 0 < (remS q n : ℝ) + q * reducedDeg p q n := by
            by_cases hs : remS q n = 0
            · have hdp := one_le_reducedDeg_of_remR_zero_remS_zero hp hq hr hs
              have hq' : (0 : ℝ) < q := by exact_mod_cast (by lia : 0 < q)
              have hd' : (0 : ℝ) < reducedDeg p q n := by exact_mod_cast hdp
              positivity
            · have hs' : (0 : ℝ) < remS q n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
              positivity
          exact add_pos_of_pos_of_nonneg (mul_pos hfac hf0)
            (mul_nonneg (Nat.cast_nonneg p) (hnn 1))
        have hHne : differentialStep p q (reducedDeg p q n) (remS q n)
            (polynomial p q n) ≠ 0 := by intro hz; simp [hz] at hH0
        have hinter := (differentialStep_interl hd
          (IsPFPolynomial.of_realRooted_nonneg hnn hfs) hf0).toStrictInterl_of_ne hHne hne
        refine ⟨?_, hHnn, hH0, hinter.1.2,
          (hinter.hasSimpleRoots_of_no_common_root
            (differentialStep_no_common_root (by lia) hnn hf0 hsimple)).1⟩
        by_cases hs : remS q n = 0
        · rw [hs, differentialStep_degree_pred (by lia) hd
            (by have h := one_le_reducedDeg_of_remR_zero_remS_zero hp hq hr hs; lia) hnn hne,
            reducedDeg_succ_zero_zero hp hq hr hs]
        · rw [differentialStep_degree hs hd hne,
            reducedDeg_succ_zero_pos hp hq hr (Nat.pos_of_ne_zero hs)]
      · rw [polynomial_succ_of_remR_ne_zero hr]
        have hinter := positiveStep_interl_and_simple (q := q) (s := remS q n)
          (by lia : 0 < p) hr hd hnn hf0 hfs hsimple
        refine ⟨?_, (hasNonnegCoeffs_C_mul (Nat.cast_nonneg _) hnn).add
          (hasNonnegCoeffs_X.mul hHnn), ?_, hinter.1.2.1.2, hinter.2⟩
        · rw [positiveStep_degree hr hd hnn hne]
          split_ifs with hs
          · exact (reducedDeg_succ_pos_zero hp hq (Nat.pos_of_ne_zero hr) hs).symm
          · exact (reducedDeg_succ_pos_pos hp hq (Nat.pos_of_ne_zero hr)
              (Nat.pos_of_ne_zero hs)).symm
        · simpa only [coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero] using
            mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)) hf0

/-- The reduced univariate polynomial has the explicit degree from the paper. -/
theorem polynomial_natDegree {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    (polynomial p q n).natDegree = reducedDeg p q n :=
  (polynomial_data hp hq n).1

/-- Every reduced univariate polynomial has nonnegative coefficients. -/
theorem polynomial_hasNonnegCoeffs {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    HasNonnegCoeffs (polynomial p q n) :=
  (polynomial_data hp hq n).2.1

/-- The leading coefficient of every reduced univariate polynomial is positive. -/
theorem polynomial_hasPosLeadingCoeff {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    HasPosLeadingCoeff (polynomial p q n) :=
  (polynomial_hasNonnegCoeffs hp hq n).pos_leadingCoeff
    (polynomial_data hp hq n).2.2.2.2.ne_zero

/-- Every reduced univariate polynomial has positive constant coefficient. -/
theorem polynomial_coeff_zero_pos {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    0 < (polynomial p q n).coeff 0 :=
  (polynomial_data hp hq n).2.2.1

/-- Deb's real-rootedness theorem for the recurrence-defined polynomials, extended
from `p, q, n ≥ 3` to `p, q ≥ 2` and all indices, including constant rows. -/
theorem polynomial_splits {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    (polynomial p q n).Splits :=
  (polynomial_data hp hq n).2.2.2.1

/-- The recurrence-defined reduced univariate polynomials have simple real roots. -/
theorem polynomial_hasSimpleRoots {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    HasSimpleRoots (polynomial p q n) :=
  (polynomial_data hp hq n).2.2.2.2

/-- The reduced univariate polynomials are nonzero, split, and have simple roots. -/
theorem polynomial_isSimpleRealRooted {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    IsSimpleRealRooted (polynomial p q n) :=
  ⟨(polynomial_hasSimpleRoots hp hq n).ne_zero, polynomial_splits hp hq n,
    polynomial_hasSimpleRoots hp hq n⟩

/-- All roots of the recurrence-defined reduced univariate polynomials are negative. -/
theorem polynomial_roots_neg {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    ∀ x ∈ (polynomial p q n).roots, x < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne (polynomial_hasNonnegCoeffs hp hq n)
    (polynomial_coeff_zero_pos hp hq n).ne'

/-- Consecutive rows interlace in the reverse direction when the first remainder vanishes. -/
theorem polynomial_strictInterl_of_remR_eq_zero {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : remR p n = 0) :
    StrictInterl (polynomial p q (n + 1)) (polynomial p q n) := by
  obtain ⟨hd, hnn, hf0, hfs, hsimple⟩ := polynomial_data hp hq n
  have hnext := (polynomial_hasSimpleRoots hp hq (n + 1)).ne_zero
  rw [polynomial_succ_of_remR_eq_zero hr] at hnext ⊢
  exact Interl.toStrictInterl_of_ne
    (differentialStep_interl hd (IsPFPolynomial.of_realRooted_nonneg hnn hfs) hf0)
    hnext hsimple.ne_zero

/-- Consecutive rows interlace forward when the first remainder is nonzero. -/
theorem polynomial_strictInterl_of_remR_ne_zero {p q n : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : remR p n ≠ 0) :
    StrictInterl (polynomial p q n) (polynomial p q (n + 1)) := by
  obtain ⟨hd, hnn, hf0, hfs, hsimple⟩ := polynomial_data hp hq n
  rw [polynomial_succ_of_remR_ne_zero hr]
  exact (positiveStep_interl_and_simple (by lia) hr hd hnn hf0 hfs hsimple).1

/-- Consecutive rows have no common real root; this makes their root separation strict. -/
theorem polynomial_no_common_root {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    ∀ x : ℝ, ¬ ((polynomial p q n).IsRoot x ∧ (polynomial p q (n + 1)).IsRoot x) := by
  intro x hx
  have hsimple := polynomial_hasSimpleRoots hp hq n
  have hxneg := polynomial_roots_neg hp hq n x ((mem_roots hsimple.ne_zero).mpr hx.1)
  have hHne := differentialStep_no_common_root (q := q) (d := reducedDeg p q n)
    (s := remS q n) (by lia : 0 < p) (polynomial_hasNonnegCoeffs hp hq n)
    (polynomial_coeff_zero_pos hp hq n) hsimple x
  by_cases hr : remR p n = 0
  · rw [polynomial_succ_of_remR_eq_zero hr] at hx
    exact hHne ⟨hx.2, hx.1⟩
  · rw [polynomial_succ_of_remR_ne_zero hr] at hx
    have hev := hx.2.eq_zero
    simp only [eval_add, eval_mul, eval_C, eval_X, hx.1.eq_zero, mul_zero, zero_add] at hev
    exact hHne ⟨(mul_eq_zero.mp hev).resolve_left hxneg.ne, hx.1⟩

end RealRooted.GeneralizedHyperbolic
