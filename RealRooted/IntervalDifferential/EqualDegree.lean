/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.EndpointWeight
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.IntervalDifferential.DiagonalSteps
import RealRooted.Interlacing.OuterDifference
import RealRooted.Interlacing.Residue
import RealRooted.Interlacing.Multiplicity
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Operations
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.WagnerRightSum.Sign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Equal-degree diagonal interval steps

Let `T = (X² - 1) ∂ + c X - a` and `R = (X² - 1) ∂ + d X - b`, with
positive endpoint weights. If their affine difference lies in `[0, 2]` on
`(-1, 1)`, then `(F, E) ↦ (T F, R E)` preserves coprime ordered interlacing
of equal positive degrees, keeping all roots simple and interior.

The endpoint-normalized Lagrange expansion
`E = (E(1) / F(1)) F + ∑ᵣ (E(r) / ((r - 1) F'(r))) (X - 1) F/(X - r)`
has strictly positive coefficients for an ordered interval pair. Its transformed
summands have strictly negative signs at the roots of `T F`; this reduces the
result to the existing Ma--Wang derivative-sign theorem.

The paper classification and necessity constructions are recorded in
RealRooted issue #2669, comment 7307105863. This file proves sufficiency.
-/

public noncomputable section

open Polynomial

namespace RealRooted.IntervalDifferential

/-- Linear insertion respects addition. -/
theorem intervalLinearFactor_add (c a : ℝ) (F E : ℝ[X]) :
    intervalLinearFactor c a (F + E) =
      intervalLinearFactor c a F + intervalLinearFactor c a E := by
  simp only [intervalLinearFactor, map_add]
  ring

/-- Linear insertion commutes with real scalar multiplication. -/
theorem intervalLinearFactor_C_mul (c a t : ℝ) (F : ℝ[X]) :
    intervalLinearFactor c a (C t * F) = C t * intervalLinearFactor c a F := by
  have hscalar : intervalOperator c (C t * F) = C t * intervalOperator c F := by
    rw [← smul_eq_C_mul, (intervalOperator c).map_smul, smul_eq_C_mul]
  simp only [intervalLinearFactor, hscalar]
  ring

/-- Linear insertion commutes with a finite sum. -/
theorem intervalLinearFactor_sum {ι : Type*} (c a : ℝ) (S : Finset ι)
    (F : ι → ℝ[X]) :
    intervalLinearFactor c a (∑ i ∈ S, F i) =
      ∑ i ∈ S, intervalLinearFactor c a (F i) := by
  simp only [intervalLinearFactor, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Lagrange interpolation after subtracting the value ratio at the right endpoint. -/
private theorem eq_endpoint_root_deletion_sum {F E : ℝ[X]}
    (hF : F.Splits) (hnd : F.roots.Nodup) (hn : 1 ≤ F.natDegree)
    (hdeg : E.natDegree ≤ F.natDegree) (hF1 : F.eval 1 ≠ 0) :
    E = C (E.eval 1 / F.eval 1) * F +
      ∑ r ∈ F.roots.toFinset,
        C ((E.eval r / F.derivative.eval r) / (r - 1)) *
          ((X - 1) * (F /ₘ (X - C r))) := by
  classical
  let P := E - C (E.eval 1 / F.eval 1) * F
  let H := P /ₘ (X - C 1)
  have hP1 : P.IsRoot 1 := by
    simp [P, Polynomial.IsRoot.def, hF1]
  have hfactor : (X - 1) * H = P := by
    simpa [H] using mul_divByMonic_eq_iff_isRoot.mpr hP1
  have hPdeg : P.natDegree ≤ F.natDegree := by
    exact (natDegree_sub_le _ _).trans
      (max_le hdeg (natDegree_C_mul_le _ _))
  have hHdeg : H.degree < F.natDegree := by
    apply degree_le_natDegree.trans_lt
    have hHnat : H.natDegree < F.natDegree := by
      rw [show H = P /ₘ (X - C 1) by rfl, natDegree_divByMonic_X_sub_C]
      lia
    exact_mod_cast hHnat
  have hlag := lagInterp_eq_g hF hnd hn hHdeg
  have heval (r : ℝ) (hr : r ∈ F.roots) : H.eval r = E.eval r / (r - 1) := by
    have hFr : F.IsRoot r := isRoot_of_mem_roots hr
    have hr1 : r - 1 ≠ 0 := by
      intro hz
      have heq : r = 1 := sub_eq_zero.mp hz
      exact hF1 (heq ▸ hFr)
    have hid := congrArg (Polynomial.eval r) hfactor
    simp only [eval_mul, eval_sub, eval_X, eval_one, P, eval_C, hFr.eq_zero,
      mul_zero, sub_zero] at hid
    exact (eq_div_iff hr1).mpr (by simpa [mul_comm] using hid)
  calc
    E = C (E.eval 1 / F.eval 1) * F + (X - 1) * H := by
      rw [hfactor]
      dsimp [P]
      ring
    _ = _ := by
      rw [← hlag, lagInterp, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [heval r (Multiset.mem_toFinset.mp hr)]
      have hcoeff : (E.eval r / (r - 1)) / F.derivative.eval r =
          (E.eval r / F.derivative.eval r) / (r - 1) := by ring
      rw [hcoeff]
      ring

/-- The equal-degree residue numerator is positive even at either budget boundary. -/
private theorem equal_degree_kernel_pos {s r w : ℝ}
    (hs : -1 < s ∧ s < 1) (hr : -1 < r ∧ r < 1) (hw : 0 ≤ w ∧ w ≤ 2) :
    0 < (1 + s) * (1 - r) - w * (s - r) := by
  by_cases hrs : r ≤ s
  · have hprod := mul_nonneg (show 0 ≤ 2 - w by linarith) (sub_nonneg.mpr hrs)
    have hpos := mul_pos (show 0 < 1 - s by linarith) (show 0 < 1 + r by linarith)
    nlinarith
  · have hprod := mul_nonneg hw.1 (show 0 ≤ r - s by linarith)
    have hpos := mul_pos (show 0 < 1 + s by linarith) (show 0 < 1 - r by linarith)
    nlinarith

/-- A root deletion normalized at `1` gives the equal-degree diagonal kernel. -/
private theorem endpoint_cofactor_diagonal_identity (c a d b s r : ℝ) {F : ℝ[X]}
    (hr : F.IsRoot r) :
    (s - r) ^ 2 *
        (intervalLinearFactor d b ((X - 1) * (F /ₘ (X - C r)))).eval s =
      (s - 1) * (s - r) * (intervalLinearFactor c a F).eval s +
        F.eval s * (s - 1) *
          ((1 + s) * (1 - r) - (c * s - a - (d * s - b)) * (s - r)) := by
  have hfactor := mul_divByMonic_eq_iff_isRoot.mpr hr
  conv_rhs => rw [← hfactor]
  simp only [intervalLinearFactor_eval, eval_mul, eval_sub, eval_X, eval_C, eval_one,
    derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_one,
    sub_zero, one_mul, eval_add]
  ring

/-- Every endpoint-normalized root deletion has the opposite sign at a new left root. -/
private theorem endpoint_cofactor_eval_mul_neg (c a d b s r : ℝ) {F : ℝ[X]}
    (hs : -1 < s ∧ s < 1) (hr : -1 < r ∧ r < 1)
    (hw : 0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2)
    (hFr : F.IsRoot r) (hFs : F.eval s ≠ 0)
    (hT : (intervalLinearFactor c a F).eval s = 0) :
    (intervalLinearFactor d b ((X - 1) * (F /ₘ (X - C r)))).eval s * F.eval s < 0 := by
  have hid := endpoint_cofactor_diagonal_identity c a d b s r hFr
  rw [hT, mul_zero, zero_add] at hid
  have hk := equal_degree_kernel_pos hs hr hw
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hFs) (show s - 1 < 0 by linarith)) hk
  have heq : (s - r) ^ 2 *
      ((intervalLinearFactor d b ((X - 1) * (F /ₘ (X - C r)))).eval s * F.eval s) =
      F.eval s ^ 2 * (s - 1) *
        ((1 + s) * (1 - r) - (c * s - a - (d * s - b)) * (s - r)) := by
    linear_combination F.eval s * hid
  rw [← heq] at hneg
  exact neg_of_mul_neg_right hneg (sq_nonneg (s - r))

/-- The endpoint interpolation weights are strictly positive for a coprime ordered pair. -/
private theorem endpoint_residue_pos {F E : ℝ[X]} (hFE : StrictInterl F E)
    (hcop : IsCoprime F E) (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    {r : ℝ} (hr : r ∈ F.roots) (hr1 : r < 1) :
    0 < (E.eval r / F.derivative.eval r) / (r - 1) := by
  have hprod := hFE.eval_mul_derivative_neg_of_left_root_of_isCoprime
    hFpos hEpos hcop (isRoot_of_mem_roots hr)
  have hres : E.eval r / F.derivative.eval r < 0 :=
    (div_neg_iff).mpr (mul_neg_iff.mp hprod)
  exact div_pos_of_neg_of_neg hres (by linarith)

/-- Positive endpoint interpolation gives the opposite sign at every new left root. -/
private theorem equal_degree_eval_mul_neg (c a d b s : ℝ) {F E : ℝ[X]}
    (hFE : StrictInterl F E) (hcop : IsCoprime F E)
    (hdeg : F.natDegree = E.natDegree) (hn : 1 ≤ F.natDegree)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hEi : ∀ r ∈ E.roots, -1 < r ∧ r < 1)
    (hs : -1 < s ∧ s < 1) (hFs : F.eval s ≠ 0)
    (hw : 0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2)
    (hT : (intervalLinearFactor c a F).eval s = 0) :
    (intervalLinearFactor d b E).eval s * F.eval s < 0 := by
  classical
  have hsimple := hFE.hasSimpleRoots_of_isCoprime hcop
  have hF1 : 0 < F.eval 1 :=
    eval_pos_of_all_roots_lt hFE.1.1 hFE.1.2 hFpos (fun r hr => (hFi r hr).2)
  have hE1 : 0 < E.eval 1 :=
    eval_pos_of_all_roots_lt hFE.2.1.1 hFE.2.1.2 hEpos (fun r hr => (hEi r hr).2)
  have hexp := eq_endpoint_root_deletion_sum hFE.1.2 hsimple.1.roots_nodup
    hn hdeg.ge hF1.ne'
  have hbase : (intervalLinearFactor d b F).eval s * F.eval s ≤ 0 := by
    have hsame : (intervalLinearFactor d b F).eval s =
        -(c * s - a - (d * s - b)) * F.eval s := by
      rw [intervalLinearFactor_eval] at hT ⊢
      linear_combination hT
    rw [hsame]
    nlinarith [mul_nonneg hw.1 (sq_nonneg (F.eval s))]
  have hsum : (∑ r ∈ F.roots.toFinset,
      ((E.eval r / F.derivative.eval r) / (r - 1)) *
        ((intervalLinearFactor d b ((X - 1) * (F /ₘ (X - C r)))).eval s * F.eval s)) < 0 := by
    apply Finset.sum_neg
    · intro r hr
      have hrF := Multiset.mem_toFinset.mp hr
      exact mul_neg_of_pos_of_neg
        (endpoint_residue_pos hFE hcop hFpos hEpos hrF (hFi r hrF).2)
        (endpoint_cofactor_eval_mul_neg c a d b s r hs (hFi r hrF) hw
          (isRoot_of_mem_roots hrF) hFs hT)
    · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (hFE.1.2.roots_ne_zero (by lia))
      exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  conv_lhs => rw [hexp]
  rw [intervalLinearFactor_add, intervalLinearFactor_C_mul, intervalLinearFactor_sum,
    eval_add, eval_mul, eval_C, eval_finsetSum, add_mul, Finset.sum_mul]
  simp only [intervalLinearFactor_C_mul, eval_mul, eval_C, mul_assoc]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (div_pos hE1 hF1).le hbase) hsum

/-- Affine interval steps preserve coprime ordered interlacing in equal positive degree
when their difference lies in `[0, 2]`. Both outputs have simple roots in `(-1, 1)`.
The degree-zero case is excluded because identical operators map two constants to
proportional linear polynomials. -/
theorem intervalLinearFactor_strictInterl_of_sameDegree (c a d b : ℝ) {F E : ℝ[X]}
    (ha : |a| < c) (hb : |b| < d)
    (hbound : ∀ s : ℝ, -1 < s → s < 1 →
      0 ≤ c * s - a - (d * s - b) ∧ c * s - a - (d * s - b) ≤ 2)
    (hFE : StrictInterl F E) (hcop : IsCoprime F E)
    (hdeg : F.natDegree = E.natDegree) (hn : F.natDegree ≠ 0)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hEi : ∀ r ∈ E.roots, -1 < r ∧ r < 1) :
    StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E) ∧
      IsCoprime (intervalLinearFactor c a F) (intervalLinearFactor d b E) ∧
      (∀ r ∈ (intervalLinearFactor c a F).roots, -1 < r ∧ r < 1) ∧
      ∀ r ∈ (intervalLinearFactor d b E).roots, -1 < r ∧ r < 1 := by
  have hc : 0 < c := (abs_nonneg a).trans_lt ha
  have hd : 0 < d := (abs_nonneg b).trans_lt hb
  have hsimple := hFE.hasSimpleRoots_of_isCoprime hcop
  have hTgood := intervalLinearFactor_roots c a F hc hFE.1.2 hFE.1.1
    hsimple.1.roots_nodup hFi (abs_lt.mp ha)
  have hRgood := intervalLinearFactor_roots d b E hd hFE.2.1.2 hFE.2.1.1
    hsimple.2.roots_nodup hEi (abs_lt.mp hb)
  have hTpos := intervalLinearFactor_hasPosLeadingCoeff c a hc hFpos
  have hRpos := intervalLinearFactor_hasPosLeadingCoeff d b hd hEpos
  have hdegree : (intervalLinearFactor c a F).natDegree =
      (intervalLinearFactor d b E).natDegree := by
    rw [intervalLinearFactor_natDegree c a F hc hFE.1.1,
      intervalLinearFactor_natDegree d b E hd hFE.2.1.1, hdeg]
  have hsign (s : ℝ) (hTs : (intervalLinearFactor c a F).IsRoot s) :
      (intervalLinearFactor d b E).eval s *
        (intervalLinearFactor c a F).derivative.eval s < 0 := by
    have hs := hTgood.2.2 s ((mem_roots hTpos.ne_zero).mpr hTs)
    have hFs := intervalLinearFactor_eval_base_ne_zero c a s F hFE.1.1
      hsimple.1.roots_nodup hFi hTs
    have hval := equal_degree_eval_mul_neg c a d b s hFE hcop hdeg (by lia)
      hFpos hEpos hFi hEi hs hFs (hbound s hs.1 hs.2) hTs
    have hder := intervalLinearFactor_eval_derivative_mul_pos c a s F hc
      hFE.1.2 hFi hFs hTs
    have hprod : ((intervalLinearFactor d b E).eval s *
        (intervalLinearFactor c a F).derivative.eval s) * F.eval s ^ 2 < 0 := by
      nlinarith [mul_neg_of_neg_of_pos hval hder]
    exact neg_of_mul_neg_left hprod (sq_nonneg (F.eval s))
  have hout := strictInterl_of_eval_mul_derivative_nonpos hTpos hTgood.1 hTgood.2.1
    hRpos hdegree.le (by lia) (fun s hs => (hsign s hs).le)
  have hcopout : IsCoprime (intervalLinearFactor c a F) (intervalLinearFactor d b E) := by
    apply isCoprime_of_no_common_real_root_of_isRealRooted hTpos.ne_zero hTgood.1
    intro s hTs hRs
    have hneg := hsign s hTs
    rw [hRs.eq_zero, zero_mul] at hneg
    exact (lt_irrefl 0) hneg
  exact ⟨hout, hcopout, hTgood.2.2, hRgood.2.2⟩

/-- Four endpoint inequalities certify the equal-degree diagonal criterion. -/
theorem intervalLinearFactor_strictInterl_of_endpoint_bounds (c a d b : ℝ) {F E : ℝ[X]}
    (ha : |a| < c) (hb : |b| < d)
    (hleft : 0 ≤ d - c + b - a ∧ d - c + b - a ≤ 2)
    (hright : 0 ≤ c - d + b - a ∧ c - d + b - a ≤ 2)
    (hFE : StrictInterl F E) (hcop : IsCoprime F E)
    (hdeg : F.natDegree = E.natDegree) (hn : F.natDegree ≠ 0)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hEi : ∀ r ∈ E.roots, -1 < r ∧ r < 1) :
    StrictInterl (intervalLinearFactor c a F) (intervalLinearFactor d b E) ∧
      IsCoprime (intervalLinearFactor c a F) (intervalLinearFactor d b E) ∧
      (∀ r ∈ (intervalLinearFactor c a F).roots, -1 < r ∧ r < 1) ∧
      ∀ r ∈ (intervalLinearFactor d b E).roots, -1 < r ∧ r < 1 := by
  apply intervalLinearFactor_strictInterl_of_sameDegree c a d b ha hb ?_
    hFE hcop hdeg hn hFpos hEpos hFi hEi
  intro s hsL hsR
  have hL : 0 ≤ 1 - s := by linarith
  have hR : 0 ≤ 1 + s := by linarith
  constructor
  · nlinarith [mul_nonneg hL hleft.1, mul_nonneg hR hright.1]
  · nlinarith [mul_nonneg hL (show 0 ≤ 2 - (d - c + b - a) by linarith [hleft.2]),
      mul_nonneg hR (show 0 ≤ 2 - (c - d + b - a) by linarith [hright.2])]

/-- The shift `u - v = k (X + 1)`, `0 ≤ k ≤ 1`, preserves both degree types of
coprime ordered interval pairs. Requiring the right input to have positive degree
excludes only the constant-pair exception to genuine strictness. -/
theorem intervalLinearFactor_strictInterl_of_matched_shift (d b k : ℝ) {F E : ℝ[X]}
    (hb : |b| < d) (hk : 0 ≤ k ∧ k ≤ 1)
    (hFE : StrictInterl F E) (hcop : IsCoprime F E) (hn : E.natDegree ≠ 0)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 < r ∧ r < 1)
    (hEi : ∀ r ∈ E.roots, -1 < r ∧ r < 1) :
    StrictInterl (intervalLinearFactor (d + k) (b - k) F) (intervalLinearFactor d b E) ∧
      IsCoprime (intervalLinearFactor (d + k) (b - k) F) (intervalLinearFactor d b E) ∧
      (∀ r ∈ (intervalLinearFactor (d + k) (b - k) F).roots, -1 < r ∧ r < 1) ∧
      ∀ r ∈ (intervalLinearFactor d b E).roots, -1 < r ∧ r < 1 := by
  have ha : |b - k| < d + k := by
    rw [abs_lt] at hb ⊢
    constructor <;> linarith [hb.1, hb.2, hk.1]
  rcases hFE.natDegree_eq_or_eq_succ with hsame | hsucc
  · exact intervalLinearFactor_strictInterl_of_endpoint_bounds (d + k) (b - k) d b
      ha hb (by constructor <;> linarith) (by constructor <;> linarith [hk.1, hk.2])
      hFE hcop hsame.symm (by lia) hFpos hEpos hFi hEi
  · have hbound (s : ℝ) (hsL : -1 < s) (hsR : s < 1) :
        |(d + k) * s - (b - k) - (d * s - b) - s| ≤ 1 := by
      rw [abs_le]
      have hkl : 0 ≤ 1 - k := by linarith [hk.2]
      have hsl : 0 ≤ 1 + s := by linarith
      have hsr : 0 ≤ 1 - s := by linarith
      constructor
      · nlinarith [mul_nonneg hkl hsr, hk.1]
      · nlinarith [mul_nonneg hkl hsl]
    have hout := intervalLinearFactor_interlaces (d + k) (b - k) d b ha hb hbound
      (hFE.toInterlaces hsucc.symm) hcop hFpos hEpos hFi hEi
    exact ⟨hout.1.toStrictInterl, hout.2⟩

end RealRooted.IntervalDifferential
