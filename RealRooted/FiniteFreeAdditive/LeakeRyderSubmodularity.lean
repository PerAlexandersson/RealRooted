module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
public import Mathlib.Algebra.Polynomial.Derivative
import RealRooted.FiniteFreeAdditive.LeakeRyderConcavity
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.LeakeRyderDeformation
import RealRooted.FiniteFreeAdditive.LeakeRyderDegrees
import RealRooted.FiniteFreeAdditive.LeakeRyderDifferential
import RealRooted.FiniteFreeAdditive.LeakeRyderExtremal
import RealRooted.FiniteFreeAdditive.LeakeRyderMatchedPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderRemainder
import RealRooted.FiniteFreeAdditive.LeakeRyderRootWindow
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-!
# Submodularity of the largest root under finite free additive convolution

This module proves the main results of Leake--Ryder, *On the Further Structure of the Finite
Free Convolutions*, arXiv:1811.06382v1 (RealRooted issue #2362):

* Theorem 1.10: `λ₁((p ⊞ₙ q) ⊞ₙ r) + λ₁(r) ≤ λ₁(p ⊞ₙ r) + λ₁(q ⊞ₙ r)` for split `p`, `q`, `r`
  of degree `n`;
* Corollary 4.9: the same inequality for deficient degrees with degree sum above `2 n`;
* Theorem 4.8: the case of one deficient input;
* Theorem 1.9 (Marcus--Spielman--Srivastava): the bound for `1 - α D`.

The paper's proof of Theorem 4.8 inducts on `deg p` and omits the extremal case
`p = (X - c) ^ k` with `k < n`. We follow the repaired route instead. Theorem 1.10 is proved
by induction on the ambient degree. The submodularity defect is maximized over root vectors
of `p`. A maximizer with two distinct roots is improved by matched pinching (Proposition
4.4). The pinching remainder has degree `n - 1`. It is handled by lowering the ambient degree,
by the induction hypothesis, and by the derivative lemma
`largestRoot_derivative_finiteFreeAdditiveConvolution_add_le`. Corollary 4.9 follows by
padding the inputs with factors `ε ^ 2 * X + 1`, whose roots escape to `-∞`, and continuity
of the largest root across the degree drop.
-/

public section

open Polynomial Filter Topology Set

namespace RealRooted

/-! ### Full-degree convolutions -/

/-- Two split inputs of full degree `n ≥ 1` have a split convolution of degree `n`. -/
private theorem conv_splits_natDegree {n : ℕ} (hn : 1 ≤ n) {p q : ℝ[X]} (hps : p.Splits)
    (hqs : q.Splits) (hpn : p.natDegree = n) (hqn : q.natDegree = n) :
    (finiteFreeAdditiveConvolution n p q).Splits ∧
      (finiteFreeAdditiveConvolution n p q).natDegree = n := by
  have h := finiteFreeAdditiveConvolution_ne_zero_and_natDegree
    (ne_zero_of_natDegree_gt (n := 0) (by lia : 0 < p.natDegree))
    (ne_zero_of_natDegree_gt (n := 0) (by lia : 0 < q.natDegree)) hpn.le hqn.le (by lia)
  exact ⟨splits_finiteFreeAdditiveConvolution n hps hqs hpn.le hqn.le, by rw [h.2]; lia⟩

/-- The convolution of two monic split polynomials of degree `n` is monic, split and of
degree `n`. -/
private theorem conv_monic {n : ℕ} {f g : ℝ[X]} (hf : f.Monic) (hg : g.Monic)
    (hfs : f.Splits) (hgs : g.Splits) (hfn : f.natDegree = n) (hgn : g.natDegree = n) :
    (finiteFreeAdditiveConvolution n f g).Monic ∧ (finiteFreeAdditiveConvolution n f g).Splits ∧
      (finiteFreeAdditiveConvolution n f g).natDegree = n := by
  refine ⟨?_, splits_finiteFreeAdditiveConvolution n hfs hgs hfn.le hgn.le, ?_⟩
  · rw [Monic.def, leadingCoeff_finiteFreeAdditiveConvolution_right hfn.le hf.ne_zero hg hgn]
    exact hf.leadingCoeff
  · rw [natDegree_finiteFreeAdditiveConvolution_right_eq hfn.le hf.ne_zero hg hgn, hfn]

/-- The product over a root vector is monic, split and of the expected degree. -/
private theorem prod_X_sub_C_monic_splits_natDegree {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, (X - C (x i))).Monic ∧ (∏ i, (X - C (x i))).Splits ∧
      (∏ i, (X - C (x i))).natDegree = n := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i),
    Splits.prod fun i _ => Splits.X_sub_C (x i), ?_⟩
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)]
  simp

/-- A split polynomial with positive leading coefficient which is negative at `t` has
largest root strictly above `t`. -/
private theorem lt_largestRoot_of_eval_neg {f : ℝ[X]} (hf : f.Splits)
    (hpos : HasPosLeadingCoeff f) (hdeg : 0 < f.natDegree) {t : ℝ} (ht : f.eval t < 0) :
    t < largestRoot f := by
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with hlt | heq
  · linarith [eval_pos_of_largestRoot_lt hf hpos hlt]
  · rw [← heq, (isRoot_of_mem_roots (largestRoot_mem_roots hf hdeg)).eq_zero] at ht
    exact lt_irrefl _ ht

/-! ### Lowering the ambient degree -/

/-- Lowering the ambient degree for an input of degree at most `n - 1`. -/
private theorem largestRoot_conv_eq_pred {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n - 1) (q : ℝ[X]) :
    largestRoot (finiteFreeAdditiveConvolution n p q) =
      largestRoot (finiteFreeAdditiveConvolution (n - 1) p (derivative q)) := by
  rw [finiteFreeAdditiveConvolution_eq_pred hn hp,
    largestRoot_C_mul _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by lia)))]

/-- Lowering the ambient degree of a triple convolution whose first input has degree at most
`n - 1`. -/
private theorem largestRoot_conv_conv_eq_pred {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n - 1) (q r : ℝ[X]) :
    largestRoot (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r) =
      largestRoot (finiteFreeAdditiveConvolution (n - 1)
        (finiteFreeAdditiveConvolution (n - 1) p (derivative q)) (derivative r)) := by
  rw [finiteFreeAdditiveConvolution_eq_pred hn hp q, finiteFreeAdditiveConvolution_C_mul_left,
    largestRoot_C_mul _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by lia))),
    largestRoot_conv_eq_pred hn (natDegree_finiteFreeAdditiveConvolution_le _ _ _)]

/-- The derivative of a convolution, seen at ambient degree `n - 1`. -/
private theorem largestRoot_derivative_conv_eq_pred {n : ℕ} (hn : 1 ≤ n) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) (r : ℝ[X]) :
    largestRoot (derivative (finiteFreeAdditiveConvolution n q r)) =
      largestRoot (finiteFreeAdditiveConvolution (n - 1) (derivative q) (derivative r)) := by
  rw [derivative_finiteFreeAdditiveConvolution_left n r hq,
    largestRoot_conv_eq_pred hn (by rw [natDegree_derivative]; lia)]

/-! ### Theorem 1.10 -/

/-- The inequality of Theorem 1.10 at ambient degree `n`. -/
private def SubmodularAt (n : ℕ) : Prop :=
  ∀ p q r : ℝ[X], p.Splits → q.Splits → r.Splits → p.natDegree = n → q.natDegree = n →
    r.natDegree = n →
    largestRoot (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r) +
        largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n p r) +
        largestRoot (finiteFreeAdditiveConvolution n q r)

/-- A degenerate input `(X - C c) ^ n` has zero submodularity defect: all three convolutions
with it are translations by `c`. -/
private theorem submodular_X_sub_C_pow {n : ℕ} (hn : 1 ≤ n) {q r : ℝ[X]} (hqs : q.Splits)
    (hrs : r.Splits) (hqn : q.natDegree = n) (hrn : r.natDegree = n) (c : ℝ) :
    largestRoot (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n ((X - C c) ^ n) q) r) + largestRoot r =
      largestRoot (finiteFreeAdditiveConvolution n ((X - C c) ^ n) r) +
        largestRoot (finiteFreeAdditiveConvolution n q r) := by
  have hshift : X - C c = X + C (-c) := by rw [C_neg, sub_eq_add_neg]
  obtain ⟨hqrs, hqrn⟩ := conv_splits_natDegree hn hqs hrs hqn hrn
  rw [finiteFreeAdditiveConvolution_X_sub_C_pow_left n c hqn.le,
    finiteFreeAdditiveConvolution_X_sub_C_pow_left n c hrn.le, hshift,
    finiteFreeAdditiveConvolution_comp_X_add_C_left n r hqn.le, ← hshift,
    largestRoot_comp_X_sub_C (roots_ne_zero_of_splits_of_natDegree_pos hqrs (by lia)),
    largestRoot_comp_X_sub_C (roots_ne_zero_of_splits_of_natDegree_pos hrs (by lia))]
  ring

/-- **Extremal step for Theorem 1.10.** Assume the inequality at ambient degree `n - 1`. Then
the submodularity defect of every monic split degree-`n` input is nonpositive. The defect is
maximized over a cube of root vectors. A maximizer with two distinct roots is strictly
improved by matched pinching (Proposition 4.4): the remainder is controlled by the
lower-degree inequality and the derivative lemma. A maximizer with one repeated root has
zero defect. -/
private theorem submodular_root_vector {n : ℕ} (hn : 1 ≤ n)
    (ih : 2 ≤ n → SubmodularAt (n - 1)) {q r : ℝ[X]} (hq : q.Monic) (hr : r.Monic)
    (hqs : q.Splits) (hrs : r.Splits) (hqn : q.natDegree = n) (hrn : r.natDegree = n)
    (x : Fin n → ℝ) :
    largestRoot (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n (∏ i, (X - C (x i))) q) r) + largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n (∏ i, (X - C (x i))) r) +
        largestRoot (finiteFreeAdditiveConvolution n q r) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℝ) → ℝ, ∀ y, Φ y =
      largestRoot (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) q) r) + largestRoot r -
        largestRoot (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r) -
        largestRoot (finiteFreeAdditiveConvolution n q r) := ⟨_, fun _ => rfl⟩
  have hP := fun y : Fin n → ℝ => prod_X_sub_C_monic_splits_natDegree y
  have hPq := fun y : Fin n → ℝ => conv_monic (hP y).1 hq (hP y).2.1 hqs (hP y).2.2 hqn
  have hPqr := fun y : Fin n → ℝ => conv_monic (hPq y).1 hr (hPq y).2.1 hrs (hPq y).2.2 hrn
  have hPr := fun y : Fin n → ℝ => conv_monic (hP y).1 hr (hP y).2.1 hrs (hP y).2.2 hrn
  have hcoeff : ∀ i ≤ n, Continuous fun y : Fin n → ℝ => (∏ k, (X - C (y k))).coeff i :=
    fun i _ => continuous_coeff_prod_X_sub_C i
  have hcont : ContinuousOn Φ (LeakeRyder.rootCube n (∑ i, |x i|)) := by
    have h₁ : Continuous fun y : Fin n → ℝ => largestRoot (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) q) r) :=
      continuous_largestRoot_of_natDegree_eq (by lia : 0 < n)
        (fun i _ => continuous_coeff_finiteFreeAdditiveConvolution n
          (fun j _ => continuous_coeff_finiteFreeAdditiveConvolution n hcoeff
            (fun _ _ => continuous_const) j) (fun _ _ => continuous_const) i)
        (fun y => (hPqr y).2.2) (fun y => (hPqr y).2.1)
    have h₂ : Continuous fun y : Fin n → ℝ =>
        largestRoot (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r) :=
      continuous_largestRoot_of_natDegree_eq (by lia : 0 < n)
        (fun i _ => continuous_coeff_finiteFreeAdditiveConvolution n hcoeff
          (fun _ _ => continuous_const) i)
        (fun y => (hPr y).2.2) (fun y => (hPr y).2.1)
    rw [show Φ = _ from funext hΦ]
    exact (((h₁.add continuous_const).sub h₂).sub continuous_const).continuousOn
  have himp : ∀ y ∈ LeakeRyder.rootCube n (∑ i, |x i|), 0 < Φ y →
      ∃ z ∈ LeakeRyder.rootCube n (∑ i, |x i|), Φ y < Φ z := by
    intro y hy hpos
    rw [hΦ] at hpos
    by_cases hdist : ∃ i j, y i < y j
    swap
    · exfalso
      push Not at hdist
      have hall : ∀ i, y i = y ⟨0, by lia⟩ := fun i => le_antisymm (hdist _ _) (hdist _ _)
      have hzero := submodular_X_sub_C_pow hn hqs hrs hqn hrn (y ⟨0, by lia⟩)
      rw [← LeakeRyder.prod_X_sub_C_eq_pow_of_forall_eq y _ hall] at hzero
      linarith
    obtain ⟨i, j, hab⟩ := hdist
    have hij : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hab
    have hpinch := LeakeRyder.prod_X_sub_C_eq_pinch y hij
    have hupd := LeakeRyder.prod_X_sub_C_update_update y hij
    have hhm : (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (y k))).Monic :=
      monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
    have hhs : (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (y k))).Splits :=
      Splits.prod fun k _ => Splits.X_sub_C _
    have hFQR := hPqr y
    have hFr := hPr y
    generalize ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (y k)) = h at hpinch hupd hhm hhs
    have hhn : h.natDegree + 2 = n := by
      have hdeg := (hP y).2.2
      rw [hpinch, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hhm.ne_zero,
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C] at hdeg
      lia
    obtain ⟨μ, hμ, hE1, hE2⟩ := LeakeRyder.exists_pinching_largestRoots_eq
      (hasPosLeadingCoeff_of_monic hhm) hhs hr hrs hrn hhn.le hab
    have hyi := (LeakeRyder.mem_rootCube.mp hy i).1
    have hyj := (LeakeRyder.mem_rootCube.mp hy j).2
    have hμR : μ ∈ Icc (-∑ i, |x i|) (∑ i, |x i|) :=
      ⟨by linarith [hμ.1], hμ.2.trans hyj⟩
    refine ⟨Function.update (Function.update y i μ) j μ,
      LeakeRyder.update_update_mem_rootCube hy i j hμR, ?_⟩
    have hGQR := hPqr (Function.update (Function.update y i μ) j μ)
    rw [hupd μ] at hGQR
    rw [hpinch] at hFQR hFr hpos
    rw [hΦ, hΦ, hupd μ, hpinch]
    obtain ⟨hFm, hFs, hFn⟩ := hFQR
    obtain ⟨hGm, hGs, hGn⟩ := hGQR
    -- The remainder `D = F - G` of the matched pinching.
    have hμmid : y i + y j < 2 * μ := by linarith [hμ.1]
    obtain ⟨hD0, hDs, hDn⟩ :=
      LeakeRyder.pinching_difference_ne_zero_splits_natDegree hhm.ne_zero hhs hμmid
    have hDpos := LeakeRyder.hasPosLeadingCoeff_pinching_difference
      (hasPosLeadingCoeff_of_monic hhm) hμmid
    have hDle : ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h).natDegree ≤ n - 1 := by
      rw [hDn]
      lia
    have hDle' : ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h).natDegree ≤ n :=
      hDle.trans (Nat.sub_le n 1)
    have h2 : 2 ≤ n := by lia
    -- Lower-degree inequality for the remainder, and the derivative lemma.
    have hIH := ih h2 _ (derivative q) (derivative r) hDs hqs.derivative hrs.derivative
      (by rw [hDn]; lia) (by rw [natDegree_derivative, hqn]) (by rw [natDegree_derivative, hrn])
    rw [← largestRoot_conv_conv_eq_pred hn hDle q r, ← largestRoot_conv_eq_pred hn hDle r,
      ← largestRoot_derivative_conv_eq_pred hn hqn.le r] at hIH
    have hDL := largestRoot_derivative_finiteFreeAdditiveConvolution_add_le h2 hqs hrs hqn hrn
    -- The remainder triple is positive at the largest root of the original triple.
    have hDQ0 := finiteFreeAdditiveConvolution_ne_zero_right hDle' hD0 hq.ne_zero hqn
    have hDQn := natDegree_finiteFreeAdditiveConvolution_le n
      ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) q
    have hDQRpos : HasPosLeadingCoeff (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n
          ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) q) r) := by
      change 0 < _
      rw [leadingCoeff_finiteFreeAdditiveConvolution_right hDQn hDQ0 hr hrn,
        leadingCoeff_finiteFreeAdditiveConvolution_right hDle' hD0 hq hqn]
      exact hDpos
    have hDQRs := splits_finiteFreeAdditiveConvolution n
      (splits_finiteFreeAdditiveConvolution n hDs hqs hDle' hqn.le) hrs hDQn hrn.le
    have hevalD := eval_pos_of_largestRoot_lt hDQRs hDQRpos
      (x := largestRoot (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n ((X - C (y i)) * (X - C (y j)) * h) q) r))
      (by linarith)
    have hTroot := (isRoot_of_mem_roots (largestRoot_mem_roots hFs (by lia))).eq_zero
    have hsplit : finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) q) r =
          finiteFreeAdditiveConvolution n
            (finiteFreeAdditiveConvolution n ((X - C (y i)) * (X - C (y j)) * h) q) r -
          finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n
            ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) q) r := by
      rw [← finiteFreeAdditiveConvolution_sub_left, ← finiteFreeAdditiveConvolution_sub_left,
        sub_sub_cancel]
    have hGeval : (finiteFreeAdditiveConvolution n
        (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) q) r).eval
          (largestRoot (finiteFreeAdditiveConvolution n
            (finiteFreeAdditiveConvolution n ((X - C (y i)) * (X - C (y j)) * h) q) r)) < 0 := by
      rw [hsplit, eval_sub, hTroot]
      linarith
    have hlt := lt_largestRoot_of_eval_neg hGs (hasPosLeadingCoeff_of_monic hGm) (by lia) hGeval
    linarith
  have hx : x ∈ LeakeRyder.rootCube n (∑ i, |x i|) := LeakeRyder.mem_rootCube.mpr fun i =>
    abs_le.mp (Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg (x k))
      (Finset.mem_univ i))
  have key := LeakeRyder.nonpos_of_forall_improve Φ hcont himp x hx
  rw [hΦ] at key
  linarith

/-- A nonzero split polynomial is a nonzero multiple of a monic split polynomial of the same
degree. -/
private theorem exists_monic_C_mul {p : ℝ[X]} (hp : p ≠ 0) (hps : p.Splits) :
    ∃ a : ℝ, ∃ p₀ : ℝ[X], a ≠ 0 ∧ p₀.Monic ∧ p₀.Splits ∧ p₀.natDegree = p.natDegree ∧
      p = C a * p₀ := by
  have ha := leadingCoeff_ne_zero.mpr hp
  refine ⟨p.leadingCoeff, C p.leadingCoeff⁻¹ * p, ha,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ ha), hps.C_mul _,
    natDegree_C_mul (inv_ne_zero ha), ?_⟩
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

/-- Theorem 1.10 reduces to monic inputs, since all largest roots are invariant under
nonzero scalars. -/
private theorem submodularAt_of_monic {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p q r : ℝ[X], p.Monic → q.Monic → r.Monic → p.Splits → q.Splits → r.Splits →
      p.natDegree = n → q.natDegree = n → r.natDegree = n →
      largestRoot (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r) +
          largestRoot r ≤
        largestRoot (finiteFreeAdditiveConvolution n p r) +
          largestRoot (finiteFreeAdditiveConvolution n q r)) :
    SubmodularAt n := by
  intro p q r hps hqs hrs hpn hqn hrn
  obtain ⟨a, p₀, ha, hp₀, hp₀s, hp₀n, rfl⟩ :=
    exists_monic_C_mul (ne_zero_of_natDegree_gt (n := 0) (by lia : 0 < p.natDegree)) hps
  obtain ⟨b, q₀, hb, hq₀, hq₀s, hq₀n, rfl⟩ :=
    exists_monic_C_mul (ne_zero_of_natDegree_gt (n := 0) (by lia : 0 < q.natDegree)) hqs
  obtain ⟨c, r₀, hc, hr₀, hr₀s, hr₀n, rfl⟩ :=
    exists_monic_C_mul (ne_zero_of_natDegree_gt (n := 0) (by lia : 0 < r.natDegree)) hrs
  have key := h p₀ q₀ r₀ hp₀ hq₀ hr₀ hp₀s hq₀s hr₀s (hp₀n.trans hpn) (hq₀n.trans hqn)
    (hr₀n.trans hrn)
  simpa [finiteFreeAdditiveConvolution_C_mul_left, finiteFreeAdditiveConvolution_C_mul_right,
    largestRoot_C_mul, ha, hb, hc] using key

/-- Theorem 1.10 at every positive ambient degree, by strong induction. -/
private theorem submodularAt (n : ℕ) (hn : 1 ≤ n) : SubmodularAt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine submodularAt_of_monic hn fun p q r hp hq hr hps hqs hrs hpn hqn hrn => ?_
    obtain ⟨x, hx, -⟩ := exists_eq_prod_X_sub_C hp hps
    rw [hx]
    clear hx
    revert x
    rw [hpn]
    exact submodular_root_vector hn (fun h2 => ih (n - 1) (by lia) (by lia)) hq hr hqs hrs
      hqn hrn

/-- **Submodularity of the largest root** (Leake--Ryder, Theorem 1.10). For split real
polynomials `p`, `q`, `r` of degree `n ≥ 1`,
`λ₁((p ⊞ₙ q) ⊞ₙ r) + λ₁(r) ≤ λ₁(p ⊞ₙ r) + λ₁(q ⊞ₙ r)`.
The proof follows the repaired route: induction on the ambient degree, with an extremal
pinching argument whose remainder is handled by the derivative lemma. -/
theorem largestRoot_finiteFreeAdditiveConvolution_submodular {n : ℕ} (hn : 1 ≤ n)
    {p q r : ℝ[X]} (hps : p.Splits) (hqs : q.Splits) (hrs : r.Splits)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) (hrn : r.natDegree = n) :
    largestRoot (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r) +
        largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n p r) +
        largestRoot (finiteFreeAdditiveConvolution n q r) :=
  submodularAt n hn p q r hps hqs hrs hpn hqn hrn

/-! ### Corollary 4.9: deficient degrees by approximation -/

/-- Raise a polynomial to degree `n` by factors `ε ^ 2 * X + 1`. Their roots `-1 / ε ^ 2`
escape to `-∞` as `ε → 0`, and at `ε = 0` the factors are `1`. -/
private noncomputable def degreePad (n : ℕ) (p : ℝ[X]) (ε : ℝ) : ℝ[X] :=
  p * (C (ε ^ 2) * X + C 1) ^ (n - p.natDegree)

/-- At `ε = 0` padding does nothing. -/
private theorem degreePad_zero (n : ℕ) (p : ℝ[X]) : degreePad n p 0 = p := by
  simp [degreePad]

/-- The padding factor is nonzero, split, and has nonpositive roots. -/
private theorem padFactor_props (ε : ℝ) :
    C (ε ^ 2) * X + C 1 ≠ 0 ∧ (C (ε ^ 2) * X + C 1).Splits ∧
      ∀ t ∈ (C (ε ^ 2) * X + C 1).roots, t ≤ 0 := by
  have hne : C (ε ^ 2) * X + C 1 ≠ 0 := fun h => by
    simpa using congrArg (fun f : ℝ[X] => f.coeff 0) h
  refine ⟨hne, Splits.of_natDegree_le_one natDegree_linear_le, fun t ht => ?_⟩
  have h := ((mem_roots hne).mp ht).eq_zero
  simp only [eval_add, eval_mul, eval_C, eval_X] at h
  nlinarith [sq_nonneg ε]

/-- A family of polynomials in the approximation of Corollary 4.9: continuous coefficients,
roots in `(-∞, U]`, and degrees between `d` and `n`. -/
private def ApproxFamily (n d : ℕ) (U : ℝ) (F : ℝ → ℝ[X]) : Prop :=
  (∀ i, Continuous fun ε => (F ε).coeff i) ∧ (∀ ε, IsRealRootedIn (Iic U) (F ε)) ∧
    ∀ ε, d ≤ (F ε).natDegree ∧ (F ε).natDegree ≤ n

/-- Products of coefficientwise continuous families are coefficientwise continuous. -/
private theorem continuous_coeff_mul' {f g : ℝ → ℝ[X]}
    (hf : ∀ i, Continuous fun ε => (f ε).coeff i)
    (hg : ∀ i, Continuous fun ε => (g ε).coeff i) (i : ℕ) :
    Continuous fun ε => (f ε * g ε).coeff i := by
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun ij _ => (hf ij.1).mul (hg ij.2)

/-- Powers of a coefficientwise continuous family are coefficientwise continuous. -/
private theorem continuous_coeff_pow' {f : ℝ → ℝ[X]}
    (hf : ∀ i, Continuous fun ε => (f ε).coeff i) (k : ℕ) :
    ∀ i, Continuous fun ε => (f ε ^ k).coeff i := by
  induction k with
  | zero =>
    intro i
    simp only [pow_zero]
    exact continuous_const
  | succ k ih =>
    intro i
    simp only [pow_succ]
    exact continuous_coeff_mul' ih hf i

/-- Padding keeps the coefficients continuous, the roots below `max (largestRoot p) 0`, and the
degree between `p.natDegree` and `n`. -/
private theorem approxFamily_degreePad {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hps : p.Splits)
    (hpn : p.natDegree ≤ n) :
    ApproxFamily n p.natDegree (max (largestRoot p) 0) (degreePad n p) := by
  have hlin (i : ℕ) : Continuous fun ε : ℝ => (C (ε ^ 2) * X + C 1).coeff i := by
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  refine ⟨fun i => continuous_coeff_mul' (fun _ => continuous_const)
    (continuous_coeff_pow' hlin _) i, fun ε => ?_, fun ε => ?_⟩
  · obtain ⟨hne, hs, hroots⟩ := padFactor_props ε
    have hne' : degreePad n p ε ≠ 0 := mul_ne_zero hp (pow_ne_zero _ hne)
    refine ⟨hne', hps.mul (hs.pow _), fun t ht => ?_⟩
    rw [degreePad, roots_mul hne', roots_pow, Multiset.mem_add] at ht
    rcases ht with ht | ht
    · exact (le_largestRoot ht).trans (le_max_left _ _)
    · exact (hroots t (Multiset.mem_of_mem_nsmul ht)).trans (le_max_right _ _)
  · have hdeg : (degreePad n p ε).natDegree =
        p.natDegree + (n - p.natDegree) * (C (ε ^ 2) * X + C 1).natDegree := by
      rw [degreePad, natDegree_mul hp (pow_ne_zero _ (padFactor_props ε).1), natDegree_pow]
    have hle : (C (ε ^ 2) * X + C 1).natDegree ≤ 1 := natDegree_linear_le
    have hmul := Nat.mul_le_mul_left (n - p.natDegree) hle
    rw [hdeg]
    constructor <;> lia

/-- Away from `ε = 0` the padded polynomial has full degree. -/
private theorem natDegree_degreePad {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hpn : p.natDegree ≤ n)
    {ε : ℝ} (hε : ε ≠ 0) : (degreePad n p ε).natDegree = n := by
  rw [degreePad, natDegree_mul hp (pow_ne_zero _ (padFactor_props ε).1), natDegree_pow,
    natDegree_linear (pow_ne_zero 2 hε)]
  lia

/-- Convolution of approximation families is an approximation family. -/
private theorem ApproxFamily.conv {n dF dG : ℕ} {U V : ℝ} {F G : ℝ → ℝ[X]}
    (hF : ApproxFamily n dF U F) (hG : ApproxFamily n dG V G) (hsum : n ≤ dF + dG) :
    ApproxFamily n (dF + dG - n) (U + V)
      fun ε => finiteFreeAdditiveConvolution n (F ε) (G ε) := by
  refine ⟨fun i => continuous_coeff_finiteFreeAdditiveConvolution n (fun j _ => hF.1 j)
    (fun j _ => hG.1 j) i, fun ε => ?_, fun ε => ?_⟩
  · obtain ⟨hF1, hF2⟩ := hF.2.2 ε
    obtain ⟨hG1, hG2⟩ := hG.2.2 ε
    exact (hF.2.1 ε).finiteFreeAdditiveConvolution_Iic_of_degree_sum (hG.2.1 ε) hF2 hG2
      (by lia)
  · obtain ⟨hF1, hF2⟩ := hF.2.2 ε
    obtain ⟨hG1, hG2⟩ := hG.2.2 ε
    have h := finiteFreeAdditiveConvolution_ne_zero_and_natDegree (hF.2.1 ε).ne_zero
      (hG.2.1 ε).ne_zero hF2 hG2 (by lia)
    exact ⟨by rw [h.2]; lia, natDegree_finiteFreeAdditiveConvolution_le _ _ _⟩

/-- The largest root of an approximation family is continuous at `0` when the limit is
nonconstant, even though the degree may drop there. -/
private theorem ApproxFamily.continuousAt_largestRoot {n d : ℕ} {U : ℝ} {F : ℝ → ℝ[X]}
    (hF : ApproxFamily n d U F) (h0 : 0 < (F 0).natDegree) :
    ContinuousAt (fun ε => largestRoot (F ε)) 0 :=
  continuousAt_largestRoot_of_roots_le (N := n) (U := U) (fun i _ => (hF.1 i).continuousAt)
    (Eventually.of_forall fun ε => (hF.2.2 ε).2)
    (Eventually.of_forall fun ε => (hF.2.1 ε).splits)
    (Eventually.of_forall fun ε t ht => (hF.2.1 ε).2.2 t ht) h0

/-- **Submodularity with deficient degrees** (Leake--Ryder, Corollary 4.9). For nonzero split
polynomials of degrees at most `n` whose degree sum exceeds `2 n`,
`λ₁((p ⊞ₙ q) ⊞ₙ r) + λ₁(r) ≤ λ₁(p ⊞ₙ r) + λ₁(q ⊞ₙ r)`. Each input is approximated by full
degree polynomials whose extra roots escape to `-∞`, and Theorem 1.10 passes to the limit. -/
theorem largestRoot_convolution_submodular_of_degree_sum {n : ℕ}
    {p q r : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hps : p.Splits) (hqs : q.Splits) (hrs : r.Splits)
    (hpn : p.natDegree ≤ n) (hqn : q.natDegree ≤ n) (hrn : r.natDegree ≤ n)
    (hsum : 2 * n < p.natDegree + q.natDegree + r.natDegree) :
    largestRoot (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r) +
        largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n p r) +
        largestRoot (finiteFreeAdditiveConvolution n q r) := by
  have hn : 1 ≤ n := by lia
  have hPp := approxFamily_degreePad hp hps hpn
  have hPq := approxFamily_degreePad hq hqs hqn
  have hPr := approxFamily_degreePad hr hrs hrn
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    finiteFreeAdditiveConvolution_submodularity_nonconstant hp hq hr hpn hqn hrn hsum
  have c₁ := ((hPp.conv hPq (by lia)).conv hPr (by lia)).continuousAt_largestRoot
    (by simpa only [degreePad_zero] using h₁)
  have c₂ := hPr.continuousAt_largestRoot (by simpa only [degreePad_zero] using h₂)
  have c₃ := (hPp.conv hPr (by lia)).continuousAt_largestRoot
    (by simpa only [degreePad_zero] using h₃)
  have c₄ := (hPq.conv hPr (by lia)).continuousAt_largestRoot
    (by simpa only [degreePad_zero] using h₄)
  have hlim : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      largestRoot (finiteFreeAdditiveConvolution n
          (finiteFreeAdditiveConvolution n (degreePad n p ε) (degreePad n q ε))
          (degreePad n r ε)) + largestRoot (degreePad n r ε) ≤
        largestRoot (finiteFreeAdditiveConvolution n (degreePad n p ε) (degreePad n r ε)) +
          largestRoot (finiteFreeAdditiveConvolution n (degreePad n q ε) (degreePad n r ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    exact largestRoot_finiteFreeAdditiveConvolution_submodular hn (hPp.2.1 ε).splits
      (hPq.2.1 ε).splits (hPr.2.1 ε).splits (natDegree_degreePad hp hpn hε')
      (natDegree_degreePad hq hqn hε') (natDegree_degreePad hr hrn hε')
  have hle := le_of_tendsto_of_tendsto ((c₁.add c₂).tendsto.mono_left nhdsWithin_le_nhds)
    ((c₃.add c₄).tendsto.mono_left nhdsWithin_le_nhds) hlim
  simpa only [degreePad_zero, Pi.add_apply] using hle

/-- **Submodularity for one deficient input** (Leake--Ryder, Theorem 4.8). If `q` and `r` have
degree `n` and `1 ≤ deg p ≤ n`, then
`λ₁((p ⊞ₙ q) ⊞ₙ r) + λ₁(r) ≤ λ₁(p ⊞ₙ r) + λ₁(q ⊞ₙ r)`. -/
theorem largestRoot_convolution_submodular_of_natDegree_le {n : ℕ}
    {p q r : ℝ[X]} (hps : p.Splits) (hqs : q.Splits) (hrs : r.Splits)
    (hp1 : 1 ≤ p.natDegree) (hpn : p.natDegree ≤ n) (hqn : q.natDegree = n)
    (hrn : r.natDegree = n) :
    largestRoot (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r) +
        largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n p r) +
        largestRoot (finiteFreeAdditiveConvolution n q r) :=
  largestRoot_convolution_submodular_of_degree_sum
    (ne_zero_of_natDegree_gt (n := 0) (by lia)) (ne_zero_of_natDegree_gt (n := 0) (by lia))
    (ne_zero_of_natDegree_gt (n := 0) (by lia)) hps hqs hrs hpn hqn.le hrn.le (by lia)

/-! ### Theorem 1.9 -/

/-- The MSS kernel `X ^ n - n α X ^ (n - 1)` splits, has degree `n`, and has largest root
`n α` when `α > 0`. -/
private theorem mss_kernel {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    (X ^ n - C ((n : ℝ) * α) * X ^ (n - 1)).Splits ∧
      (X ^ n - C ((n : ℝ) * α) * X ^ (n - 1)).natDegree = n ∧
      largestRoot (X ^ n - C ((n : ℝ) * α) * X ^ (n - 1)) = n * α := by
  have hfac : X ^ n - C ((n : ℝ) * α) * X ^ (n - 1) =
      X ^ (n - 1) * (X - C ((n : ℝ) * α)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    rw [Nat.add_sub_cancel]
    ring
  have hne : X ^ (n - 1) * (X - C ((n : ℝ) * α)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)
  have hs : (X ^ (n - 1) * (X - C ((n : ℝ) * α))).Splits :=
    (Splits.X_pow _).mul (Splits.X_sub_C _)
  have hdeg : (X ^ (n - 1) * (X - C ((n : ℝ) * α))).natDegree = n := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _), natDegree_X_pow,
      natDegree_X_sub_C]
    lia
  have hpos : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by lia)) hα
  rw [hfac]
  refine ⟨hs, hdeg, le_antisymm (largestRoot_le hs (by lia) fun t ht => ?_) (le_largestRoot ?_)⟩
  · rw [roots_mul hne, roots_X_pow, roots_X_sub_C, Multiset.mem_add] at ht
    rcases ht with ht | ht
    · rw [Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul ht)]
      exact hpos.le
    · exact (Multiset.mem_singleton.mp ht).le
  · rw [roots_mul hne, roots_X_sub_C]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))

/-- **The MSS bound** (Leake--Ryder, Theorem 1.9; Marcus--Spielman--Srivastava). For split
real polynomials `p`, `q` of degree `n ≥ 1` and `α > 0`,
`λ₁(U_α(p ⊞ₙ q)) + n α ≤ λ₁(U_α p) + λ₁(U_α q)`, where `U_α = 1 - α D`. This is
Theorem 1.10 with the kernel `r = X ^ n - n α X ^ (n - 1)`. -/
theorem largestRoot_sub_C_mul_derivative_convolution_le {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ[X]} (hps : p.Splits) (hqs : q.Splits) (hpn : p.natDegree = n)
    (hqn : q.natDegree = n) {α : ℝ} (hα : 0 < α) :
    largestRoot (finiteFreeAdditiveConvolution n p q -
        C α * derivative (finiteFreeAdditiveConvolution n p q)) + n * α ≤
      largestRoot (p - C α * derivative p) + largestRoot (q - C α * derivative q) := by
  obtain ⟨hrs, hrn, hrl⟩ := mss_kernel hn hα
  have h := largestRoot_finiteFreeAdditiveConvolution_submodular hn hps hqs hrs hpn hqn hrn
  rwa [hrl, finiteFreeAdditiveConvolution_X_pow_sub (by lia)
      (natDegree_finiteFreeAdditiveConvolution_le n p q),
    finiteFreeAdditiveConvolution_X_pow_sub (by lia) hpn.le,
    finiteFreeAdditiveConvolution_X_pow_sub (by lia) hqn.le] at h

end RealRooted
