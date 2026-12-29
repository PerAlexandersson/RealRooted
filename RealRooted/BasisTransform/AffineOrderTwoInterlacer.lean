module

public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.Basic.ProperPosition
public import RealRooted.SimpleRoots
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Complex.Polynomial.Basic
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import RealRooted.MaWang.CriticalSign
import RealRooted.BalancedArrays.Closure

/-!
# The common interlacer of an affine order-two basis

For `β, s ∈ ℝ`, `K > 0` and `η ≥ 0`, issue #2187 considers the basis
`Q 0 = 1`, `Q 1 = η y + s`, `Q (n + 2) = y Q (n + 1) + (β y + β ^ 2 - K) Q n`
and the basis map `U (u ^ n) = Q n` (`affineOrderTwoMap`).  Let `l₁, l₂` be the roots of
`l ^ 2 - y l - (β y + β ^ 2 - K)`.  The polynomial divided differences
`V_p = (p(l₁) - p(l₂)) / (l₁ - l₂)` and `F_p = (l₁ p(l₁) - l₂ p(l₂)) / (l₁ - l₂)`
(`affineOrderTwoV`, `affineOrderTwoF`) satisfy `U(p) = F_p + ((η - 1) y + s) V_p`.

Write `E = [-β - √K, -β + √K]` and `I = [-2β - 2√K, -2β + 2√K]`.  We prove:

* `affineOrderTwoV_root_of_closedDisk`: if the complex roots of `p` lie in the closed disk
  `|u + β| ≤ √K`, every complex zero of `V_p` is real and lies in `I`;
* `affineOrderTwoV_isRoot_mem_Ioo`, `affineOrderTwoF_eval_mul_derivative_neg`: for the open
  disk, the roots of `V_p` lie in the interior of `I`, and `F_p(ξ) V_p'(ξ) < 0` at each root;
* `affineOrderTwoMap_strictInterl`: for a monic input of positive degree with roots in the
  open disk and `η > 0`, `V_p` strictly interlaces `U(p)` and both have simple real roots;
* `affineOrderTwoMap_splits_of_closedDisk`, `affineOrderTwoMap_splits_of_roots_mem_Icc`: the
  sufficiency halves of items 1 and 2 of the issue, for every `η ≥ 0` and every `s`.

The issue's arrowhead-matrix argument is circular (it presupposes the ordered simple roots of
`V_p` and the alternating signs).  We use a local route instead.  Off the circle
`|μ| = √K`, inversion in that circle contracts distances to the roots, so
`|p(K / μ - β)| < |p(μ - β)|` (`norm_aeval_div_sub_lt`), and `V_p` has no zero off `I`.  At a
root `ξ = 2c - 2β` of `V_p`, differentiating
`(μ - K / μ) V_p(μ + K / μ - 2β) = p(μ - β) - p(K / μ - β)` at `μ = c + i √(K - c²)` expresses
`F_p(ξ) V_p'(ξ)` as a negative multiple of `Re (conj (p(l)) (l + β) p'(l))`, which is positive
because the logarithmic derivative points into the right half-plane.  We need no semicircle
phase theorem.  The boundary of the disk and the case `η = 0` follow by coefficient limits.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The divided-difference rows of the normalized order-two recurrence:
`D n (l₁ + l₂) = (l₁ ^ (n + 1) - l₂ ^ (n + 1)) / (l₁ - l₂)` whenever
`l₁ l₂ = -(β (l₁ + l₂) + β ^ 2 - K)`. -/
@[expose] def affineOrderTwoDiv (β K : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * affineOrderTwoDiv β K (n + 1) +
      (C β * X + C (β ^ 2 - K)) * affineOrderTwoDiv β K n

/-- The zeroth divided-difference row. -/
@[simp] theorem affineOrderTwoDiv_zero (β K : ℝ) : affineOrderTwoDiv β K 0 = 1 := rfl

/-- The first divided-difference row. -/
@[simp] theorem affineOrderTwoDiv_one (β K : ℝ) : affineOrderTwoDiv β K 1 = X := rfl

/-- The recurrence of the divided-difference rows. -/
theorem affineOrderTwoDiv_add_two (β K : ℝ) (n : ℕ) :
    affineOrderTwoDiv β K (n + 2) = X * affineOrderTwoDiv β K (n + 1) +
      (C β * X + C (β ^ 2 - K)) * affineOrderTwoDiv β K n := rfl

/-- The normalized affine order-two basis of issue #2187:
`Q 0 = 1`, `Q 1 = η y + s`, `Q (n + 2) = y Q (n + 1) + (β y + β ^ 2 - K) Q n`. -/
@[expose] def affineOrderTwoBasis (β K η s : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C η * X + C s
  | n + 2 => X * affineOrderTwoBasis β K η s (n + 1) +
      (C β * X + C (β ^ 2 - K)) * affineOrderTwoBasis β K η s n

/-- The zeroth basis row. -/
@[simp] theorem affineOrderTwoBasis_zero (β K η s : ℝ) : affineOrderTwoBasis β K η s 0 = 1 := rfl

/-- The recurrence of the basis rows. -/
theorem affineOrderTwoBasis_add_two (β K η s : ℝ) (n : ℕ) :
    affineOrderTwoBasis β K η s (n + 2) = X * affineOrderTwoBasis β K η s (n + 1) +
      (C β * X + C (β ^ 2 - K)) * affineOrderTwoBasis β K η s n := rfl

/-- The basis map `U (u ^ n) = Q n` of issue #2187. -/
@[expose] def affineOrderTwoMap (β K η s : ℝ) (p : ℝ[X]) : ℝ[X] :=
  basisTransform (affineOrderTwoBasis β K η s) p

/-- The polynomial divided difference `V_p = (p(l₁) - p(l₂)) / (l₁ - l₂)`. -/
@[expose] def affineOrderTwoV (β K : ℝ) (p : ℝ[X]) : ℝ[X] :=
  basisTransform (affineOrderTwoDiv β K) p.divX

/-- The polynomial divided difference `F_p = (l₁ p(l₁) - l₂ p(l₂)) / (l₁ - l₂)`. -/
@[expose] def affineOrderTwoF (β K : ℝ) (p : ℝ[X]) : ℝ[X] :=
  basisTransform (affineOrderTwoDiv β K) p

/-- Each basis row splits into two consecutive divided-difference rows. -/
theorem affineOrderTwoBasis_succ (β K η s : ℝ) (n : ℕ) :
    affineOrderTwoBasis β K η s (n + 1) = affineOrderTwoDiv β K (n + 1) +
      (C (η - 1) * X + C s) * affineOrderTwoDiv β K n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [affineOrderTwoBasis, affineOrderTwoDiv, map_sub]; ring
  | one => simp [affineOrderTwoBasis, affineOrderTwoDiv, map_sub]; ring
  | more n ih ih' =>
      rw [show n + 2 + 1 = n + 1 + 2 by rfl, affineOrderTwoBasis_add_two, ih, ih',
        affineOrderTwoDiv_add_two (n := n + 1)]
      linear_combination -(C (η - 1) * X + C s) * affineOrderTwoDiv_add_two β K n

/-- Every divided-difference row is monic of degree equal to its index. -/
theorem affineOrderTwoDiv_isMonicOfDegree (β K : ℝ) (n : ℕ) :
    (affineOrderTwoDiv β K n).IsMonicOfDegree n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact isMonicOfDegree_X ℝ
  | more n ih ih' =>
      rw [affineOrderTwoDiv_add_two]
      have h := (isMonicOfDegree_X ℝ).mul ih'
      rw [show 1 + (n + 1) = n + 2 by lia] at h
      refine h.add_right ?_
      refine (natDegree_mul_le).trans_lt ?_
      rw [ih.natDegree_eq]
      have : (C β * X + C (β ^ 2 - K)).natDegree ≤ 1 := natDegree_linear_le
      lia

private theorem basisTransform_X_mul (B : ℕ → ℝ[X]) (r : ℝ[X]) :
    basisTransform B (X * r) = basisTransform (fun n => B (n + 1)) r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, basisTransform_add, basisTransform_add, hp, hq]
  | monomial n a => rw [X_mul_monomial, basisTransform_monomial, basisTransform_monomial]

private theorem basisTransform_add_mul (A E : ℕ → ℝ[X]) (L r : ℝ[X]) :
    basisTransform (fun n => A n + L * E n) r =
      basisTransform A r + L * basisTransform E r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [basisTransform_add, basisTransform_add, basisTransform_add, hp, hq]; ring
  | monomial n a => simp only [basisTransform_monomial]; ring

/-- The basis map splits as `U(p) = F_p + ((η - 1) y + s) V_p`. -/
theorem affineOrderTwoMap_eq (β K η s : ℝ) (p : ℝ[X]) :
    affineOrderTwoMap β K η s p = affineOrderTwoF β K p +
      (C (η - 1) * X + C s) * affineOrderTwoV β K p := by
  have hU := congrArg (basisTransform (affineOrderTwoBasis β K η s)) (X_mul_divX_add p)
  have hF := congrArg (basisTransform (affineOrderTwoDiv β K)) (X_mul_divX_add p)
  rw [basisTransform_add, basisTransform_X_mul, basisTransform_C] at hU hF
  simp only [affineOrderTwoBasis_succ, basisTransform_add_mul] at hU
  rw [affineOrderTwoMap, affineOrderTwoF, affineOrderTwoV, ← hU, ← hF]
  simp [affineOrderTwoBasis, affineOrderTwoDiv]
  ring

/-- Evaluation of the divided-difference rows at the sum of the two characteristic roots. -/
theorem affineOrderTwoDiv_aeval {β K : ℝ} {l₁ l₂ y : ℂ} (hsum : l₁ + l₂ = y)
    (hprod : l₁ * l₂ = -(β * y + β ^ 2 - K)) (n : ℕ) :
    (l₁ - l₂) * aeval y (affineOrderTwoDiv β K n) = l₁ ^ (n + 1) - l₂ ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      rw [affineOrderTwoDiv_one, aeval_X, ← hsum]
      ring
  | more n ih ih' =>
      simp only [affineOrderTwoDiv_add_two, map_add, map_mul, aeval_X, aeval_C, map_sub, map_pow,
        Complex.coe_algebraMap]
      linear_combination y * ih' + (↑β * y + ↑β ^ 2 - ↑K) * ih +
        (l₂ ^ (n + 2) - l₁ ^ (n + 2)) * hsum + (l₁ ^ (n + 1) - l₂ ^ (n + 1)) * hprod

/-- The divided difference `F_p` evaluated through the characteristic roots. -/
theorem affineOrderTwoF_aeval {β K : ℝ} {l₁ l₂ y : ℂ} (hsum : l₁ + l₂ = y)
    (hprod : l₁ * l₂ = -(β * y + β ^ 2 - K)) (p : ℝ[X]) :
    (l₁ - l₂) * aeval y (affineOrderTwoF β K p) = l₁ * aeval l₁ p - l₂ * aeval l₂ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [affineOrderTwoF, basisTransform_add, map_add] at hp hq ⊢
      linear_combination hp + hq
  | monomial n a =>
      simp only [affineOrderTwoF, basisTransform_monomial, map_mul, aeval_C, aeval_monomial,
        Complex.coe_algebraMap]
      linear_combination (a : ℂ) * affineOrderTwoDiv_aeval hsum hprod n

/-- The divided difference `V_p` evaluated through the characteristic roots. -/
theorem affineOrderTwoV_aeval {β K : ℝ} {l₁ l₂ y : ℂ} (hsum : l₁ + l₂ = y)
    (hprod : l₁ * l₂ = -(β * y + β ^ 2 - K)) (p : ℝ[X]) :
    (l₁ - l₂) * aeval y (affineOrderTwoV β K p) = aeval l₁ p - aeval l₂ p := by
  have h := affineOrderTwoF_aeval hsum hprod p.divX
  have h₁ := congrArg (aeval l₁) (X_mul_divX_add p)
  have h₂ := congrArg (aeval l₂) (X_mul_divX_add p)
  simp only [map_add, map_mul, aeval_X, aeval_C] at h₁ h₂
  rw [affineOrderTwoV, ← h₁, ← h₂]
  rw [affineOrderTwoF] at h
  linear_combination h


/-- The basis map evaluated through the characteristic roots:
`(l₁ - l₂) U(p)(y) = (l₁ + (η - 1) y + s) p(l₁) - (l₂ + (η - 1) y + s) p(l₂)`. -/
theorem affineOrderTwoMap_aeval {β K η s : ℝ} {l₁ l₂ y : ℂ} (hsum : l₁ + l₂ = y)
    (hprod : l₁ * l₂ = -(β * y + β ^ 2 - K)) (p : ℝ[X]) :
    (l₁ - l₂) * aeval y (affineOrderTwoMap β K η s p) =
      (l₁ + ((η - 1) * y + s)) * aeval l₁ p - (l₂ + ((η - 1) * y + s)) * aeval l₂ p := by
  have hF := affineOrderTwoF_aeval hsum hprod p
  have hV := affineOrderTwoV_aeval hsum hprod p
  rw [affineOrderTwoMap_eq]
  simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
  push_cast
  linear_combination hF + ((η - 1) * y + s) * hV

/-! ### Complex estimates -/

private theorem aeval_conj (p : ℝ[X]) (z : ℂ) :
    aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
  simpa using aeval_algHom_apply Complex.conjAe z p

/-- Inversion in the circle of radius `√K` contracts distances to points of the closed disk. -/
private theorem norm_mul_norm_inv_sub_le {K : ℝ} (hK : 0 < K) {μ s : ℂ} (hμ : √K ≤ ‖μ‖)
    (hs : ‖s‖ ≤ √K) : ‖μ‖ * ‖K / starRingEnd ℂ μ - s‖ ≤ √K * ‖μ - s‖ := by
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 ((Real.sqrt_pos.2 hK).trans_le hμ)
  have hμ' : starRingEnd ℂ μ ≠ 0 := by simpa using hμ0
  have heq : ‖μ‖ * ‖K / starRingEnd ℂ μ - s‖ = ‖(K : ℂ) - s * starRingEnd ℂ μ‖ := by
    rw [← Complex.norm_conj μ, ← norm_mul]
    congr 1
    field_simp
  rw [heq]
  have hsq : ‖s‖ ^ 2 ≤ K := by
    calc ‖s‖ ^ 2 ≤ √K ^ 2 := by gcongr
      _ = K := Real.sq_sqrt hK.le
  have hμsq : K ≤ ‖μ‖ ^ 2 := by
    calc K = √K ^ 2 := (Real.sq_sqrt hK.le).symm
      _ ≤ ‖μ‖ ^ 2 := by gcongr
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hK.le]
  simp only [Complex.sq_norm, Complex.normSq_apply] at hsq hμsq ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hsq hμsq ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hμsq) (sub_nonneg.2 hsq)]

/-- The product form of the inversion estimate. -/
private theorem norm_prod_inv_le {K β : ℝ} (hK : 0 < K) {μ : ℂ} (hμ : √K ≤ ‖μ‖) :
    ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z + β‖ ≤ √K) →
      ‖μ‖ ^ S.card * ‖(S.map fun z => K / starRingEnd ℂ μ - β - z).prod‖ ≤
        √K ^ S.card * ‖(S.map fun z => μ - β - z).prod‖ := by
  intro S
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
      intro hS
      have h1 := norm_mul_norm_inv_sub_le hK hμ (hS a (Multiset.mem_cons_self a S))
      have h2 := ih fun z hz => hS z (Multiset.mem_cons_of_mem hz)
      rw [show μ - (a + β) = μ - β - a by ring,
        show (K : ℂ) / starRingEnd ℂ μ - (a + β) = K / starRingEnd ℂ μ - β - a by ring] at h1
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ]
      calc ‖μ‖ ^ S.card * ‖μ‖ * (‖(K : ℂ) / starRingEnd ℂ μ - β - a‖ *
            ‖(S.map fun z => K / starRingEnd ℂ μ - β - z).prod‖)
          = (‖μ‖ * ‖(K : ℂ) / starRingEnd ℂ μ - β - a‖) *
            (‖μ‖ ^ S.card * ‖(S.map fun z => K / starRingEnd ℂ μ - β - z).prod‖) := by ring
        _ ≤ (√K * ‖μ - β - a‖) * (√K ^ S.card * ‖(S.map fun z => μ - β - z).prod‖) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring

/-- Off the critical circle, a real input with roots in the closed disk takes values of
different size at a pair of reciprocal characteristic points. -/
theorem norm_aeval_div_sub_lt {β K : ℝ} (hK : 0 < K) {p : ℝ[X]} (hp : 0 < p.natDegree)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) {μ : ℂ} (hμ : √K < ‖μ‖) :
    ‖aeval ((K : ℂ) / μ - β) p‖ < ‖aeval (μ - β) p‖ := by
  set P := p.map (algebraMap ℝ ℂ) with hPdef
  have hP : P.Splits := IsAlgClosed.splits P
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp0
  have hcard : P.roots.card = p.natDegree := by
    rw [splits_iff_card_roots.1 hP, hPdef, natDegree_map]
  have hconj : ‖aeval ((K : ℂ) / μ - β) p‖ = ‖aeval ((K : ℂ) / starRingEnd ℂ μ - β) p‖ := by
    rw [← Complex.norm_conj, ← aeval_conj]
    simp [map_sub, map_div₀]
  rw [hconj, ← eval_map_algebraMap, ← eval_map_algebraMap, ← hPdef, hP.eval_eq_prod_roots,
    hP.eval_eq_prod_roots, norm_mul, norm_mul]
  refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.2 (leadingCoeff_ne_zero.2 hP0))
  have hle := norm_prod_inv_le (β := β) hK hμ.le P.roots fun z hz => hroots z hz
  have hpos : 0 < ‖(P.roots.map fun z => μ - β - z).prod‖ := by
    refine norm_pos_iff.2 (Multiset.prod_ne_zero fun h => ?_)
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
    have := hroots z hz
    rw [show z + β = μ by linear_combination -hz0] at this
    linarith
  have hlt : √K ^ P.roots.card < ‖μ‖ ^ P.roots.card :=
    pow_lt_pow_left₀ hμ (Real.sqrt_nonneg K) (by lia)
  have hμpos : 0 < ‖μ‖ ^ P.roots.card := pow_pos ((Real.sqrt_nonneg K).trans_lt hμ) _
  nlinarith

/-- The logarithmic derivative points into the right half-plane at points outside every root
circle. -/
private theorem re_conj_mul_derivative_pos {β : ℝ} {p : ℝ[X]} (hp : 0 < p.natDegree) {l : ℂ}
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < ‖l + β‖) :
    0 < (starRingEnd ℂ (aeval l p) * ((l + β) * aeval l (derivative p))).re := by
  set P := p.map (algebraMap ℝ ℂ) with hPdef
  have hP : P.Splits := IsAlgClosed.splits P
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp0
  have hev : P.eval l ≠ 0 := fun h => lt_irrefl _ (hroots l ((mem_roots hP0).2 h))
  have hder : aeval l (derivative p) = P.eval l * (P.roots.map fun z => 1 / (l - z)).sum := by
    rw [← eval_map_algebraMap, ← derivative_map, hP.eval_derivative_eq_eval_mul_sum hev]
  have hval : aeval l p = P.eval l := (eval_map_algebraMap p l).symm
  have hne : P.roots ≠ 0 := by
    intro h
    have := splits_iff_card_roots.1 hP
    rw [h, hPdef, natDegree_map] at this
    simp at this
    lia
  rw [hder, hval, show starRingEnd ℂ (P.eval l) * ((l + β) * (P.eval l *
      (P.roots.map fun z => 1 / (l - z)).sum)) = (Complex.normSq (P.eval l) : ℂ) *
      (P.roots.map fun z => (l + β) * (1 / (l - z))).sum by
    rw [Complex.normSq_eq_conj_mul_self, Multiset.sum_map_mul_left]; ring, Complex.re_ofReal_mul]
  refine mul_pos (Complex.normSq_pos.2 hev) ?_
  have hre : ∀ S : Multiset ℂ, S.sum.re = (S.map Complex.re).sum := fun S =>
    map_multiset_sum Complex.reAddGroupHom S
  rw [hre, Multiset.map_map]
  have h0 : (P.roots.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rw [← h0]
  refine Multiset.sum_lt_sum_of_nonempty hne fun z hz => ?_
  have hlt := hroots z hz
  simp only [Function.comp_apply]
  set m := l + β
  set w := z + β
  rw [show l - z = m - w by simp [m, w]]
  have hmw : m - w ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hlt; exact lt_irrefl _ hlt
  rw [mul_one_div, Complex.div_re]
  have hnum : m.re * (m - w).re + m.im * (m - w).im = ‖m‖ ^ 2 - (m * starRingEnd ℂ w).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hre_le : (m * starRingEnd ℂ w).re ≤ ‖m‖ * ‖w‖ := by
    simpa using Complex.re_le_norm (m * starRingEnd ℂ w)
  have hpos : 0 < ‖m‖ ^ 2 - (m * starRingEnd ℂ w).re := by
    nlinarith [norm_nonneg w]
  rw [← add_div, hnum]
  exact div_pos hpos (Complex.normSq_pos.2 hmw)

/-- The two characteristic points attached to a nonzero solution of
`μ + K / μ = y + 2 β`: `μ - β` and `K / μ - β` have sum `y` and product
`-(β y + β ^ 2 - K)`. -/
theorem affineOrderTwo_charPoints {β K : ℝ} {μ y : ℂ} (hμ : μ ≠ 0) (hy : μ + K / μ = y + 2 * β) :
    (μ - β) + (K / μ - β) = y ∧ (μ - β) * (K / μ - β) = -(β * y + β ^ 2 - K) := by
  refine ⟨by linear_combination hy, ?_⟩
  obtain rfl : y = μ + K / μ - 2 * β := by linear_combination -hy
  field_simp
  ring

/-- A zero of `V_p` forces both characteristic points onto the closed disk. -/
private theorem norm_le_of_aeval_V_eq_zero {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K)
    {y : ℂ} (hy : aeval y (affineOrderTwoV β K p) = 0) {μ : ℂ} (hμ : μ ≠ 0)
    (hμy : μ + K / μ = y + 2 * β) : ‖μ‖ ≤ √K := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hs, hpr⟩ := affineOrderTwo_charPoints hμ hμy
  have h := affineOrderTwoV_aeval hs hpr p
  rw [hy, mul_zero] at h
  have := norm_aeval_div_sub_lt hK hp hroots hlt
  rw [sub_eq_zero.1 h.symm] at this
  exact lt_irrefl _ this

/-- **Common interlacer, root location.** For a real input whose complex roots lie in the
closed disk `|u + β| ≤ √K`, every complex zero of `V_p` is real and lies in
`[-2β - 2√K, -2β + 2√K]`. -/
theorem affineOrderTwoV_root_of_closedDisk {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K)
    {y : ℂ} (hy : aeval y (affineOrderTwoV β K p) = 0) :
    y.im = 0 ∧ |y.re + 2 * β| ≤ 2 * √K := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (1 : ℂ) (-(y + 2 * β)) K) two_pos
  obtain ⟨μ, hμ⟩ := exists_quadratic_eq_zero (one_ne_zero (α := ℂ)) ⟨d, by rw [← hd]; ring⟩
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hK' (by simpa using hμ)
  have hμy : μ + K / μ = y + 2 * β := by
    field_simp
    linear_combination hμ
  have hKμ0 : (K : ℂ) / μ ≠ 0 := div_ne_zero hK' hμ0
  have hμy' : K / μ + K / (K / μ) = y + 2 * β := by
    rw [div_div_cancel₀ hK']
    linear_combination hμy
  have h1 := norm_le_of_aeval_V_eq_zero hK hp hroots hy hμ0 hμy
  have h2 := norm_le_of_aeval_V_eq_zero hK hp hroots hy hKμ0 hμy'
  have hsqrt := Real.sqrt_pos.2 hK
  have hμpos : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le, div_le_iff₀ hμpos] at h2
  have hnorm : ‖μ‖ = √K := by
    refine le_antisymm h1 (le_of_mul_le_mul_left ?_ hsqrt)
    rw [Real.mul_self_sqrt hK.le]
    linarith
  have hconj : (K : ℂ) / μ = starRingEnd ℂ μ := by
    have h : μ * starRingEnd ℂ μ = K := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, Real.sq_sqrt hK.le]
    field_simp
    linear_combination -h
  rw [hconj, Complex.add_conj] at hμy
  have hyre : y = ((2 * μ.re - 2 * β : ℝ) : ℂ) := by
    push_cast at hμy ⊢
    linear_combination -hμy
  subst hyre
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, sub_add_cancel, abs_mul,
    abs_two]
  rw [← hnorm]
  linarith [Complex.abs_re_le_norm μ]

/-- `V_p` is real-rooted for every real input with roots in the closed disk. -/
theorem affineOrderTwoV_splits {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) :
    (affineOrderTwoV β K p).Splits := by
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
  · rw [eq_C_of_natDegree_eq_zero hp, affineOrderTwoV, divX_C, basisTransform_zero]
    exact Splits.zero
  refine splits_of_all_roots_real fun z hz => ?_
  exact (affineOrderTwoV_root_of_closedDisk hK hp hroots
    (by rwa [← eval_map_algebraMap])).1

/-- Every real root of `V_p` lies in the target interval `I`. -/
theorem affineOrderTwoV_isRoot_mem_Icc {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K)
    {r : ℝ} (hr : (affineOrderTwoV β K p).IsRoot r) :
    r ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K) := by
  have h := (affineOrderTwoV_root_of_closedDisk hK hp hroots (y := r) (by
    rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl, aeval_algebraMap_apply_eq_algebraMap_eval,
      hr.eq_zero, map_zero])).2
  simp only [Complex.ofReal_re] at h
  constructor <;> linarith [abs_le.1 h]

/-- Differentiating the divided-difference identity along `μ ↦ μ + K / μ - 2 β`. -/
private theorem deriv_identity {β K : ℝ} (p : ℝ[X]) {μ : ℂ} (hμ : μ ≠ 0) :
    (1 + K / μ ^ 2) * aeval (μ + K / μ - 2 * β) (affineOrderTwoV β K p) +
      (μ - K / μ) * (1 - K / μ ^ 2) *
        aeval (μ + K / μ - 2 * β) (derivative (affineOrderTwoV β K p)) =
    aeval (μ - β) (derivative p) + K / μ ^ 2 * aeval (K / μ - β) (derivative p) := by
  set V := affineOrderTwoV β K p
  have hk : HasDerivAt (fun ν : ℂ => (K : ℂ) * ν⁻¹) (K * -(μ ^ 2)⁻¹) μ :=
    (hasDerivAt_inv hμ).const_mul _
  have hy : HasDerivAt (fun ν : ℂ => ν + K * ν⁻¹ - 2 * β) (1 + K * -(μ ^ 2)⁻¹) μ :=
    ((hasDerivAt_id μ).add hk).sub_const _
  have hf := ((hasDerivAt_id μ).sub hk).mul ((V.hasDerivAt_aeval _).comp μ hy)
  have hg := ((p.hasDerivAt_aeval _).comp μ ((hasDerivAt_id μ).sub_const (β : ℂ))).sub
    ((p.hasDerivAt_aeval _).comp μ (hk.sub_const (β : ℂ)))
  have hev : (fun ν : ℂ => (id ν - K * ν⁻¹) *
      ((fun x => aeval x V) ∘ fun ν : ℂ => ν + K * ν⁻¹ - 2 * β) ν) =ᶠ[nhds μ]
      fun ν => ((fun x => aeval x p) ∘ fun ν : ℂ => id ν - β) ν -
        ((fun x => aeval x p) ∘ fun ν : ℂ => K * ν⁻¹ - β) ν := by
    filter_upwards [eventually_ne_nhds hμ] with ν hν
    obtain ⟨hs, hpr⟩ :=
      affineOrderTwo_charPoints (β := β) (K := K) (y := ν + K / ν - 2 * β) hν (by ring)
    simpa [div_eq_mul_inv] using affineOrderTwoV_aeval hs hpr p
  have h := hf.unique (hg.congr_of_eventuallyEq hev)
  simp only [id, mul_one, div_eq_mul_inv, Pi.sub_apply, Function.comp_apply] at h ⊢
  linear_combination h

/-- At an endpoint `2 c - 2 β` of `I` (`c ^ 2 = K`), the divided difference `V_p` is the
derivative of `p` at the boundary point `c - β`. -/
theorem affineOrderTwoV_eval_endpoint {β K : ℝ} (hK : 0 < K) (p : ℝ[X]) {c : ℝ}
    (hc : c ^ 2 = K) :
    (affineOrderTwoV β K p).eval (2 * c - 2 * β) = (derivative p).eval (c - β) := by
  have hc0 : (c : ℂ) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; simp at hc; linarith
    exact_mod_cast this
  have hKc : (K : ℂ) / c = c := by
    rw [div_eq_iff hc0, ← hc]
    push_cast
    ring
  have hd := deriv_identity (β := β) (K := K) p hc0
  rw [hKc, show (K : ℂ) / (c : ℂ) ^ 2 = 1 by rw [← hc]; push_cast; field_simp,
    show (c : ℂ) + c - 2 * β = ((2 * c - 2 * β : ℝ) : ℂ) by push_cast; ring,
    show (c : ℂ) - β = ((c - β : ℝ) : ℂ) by push_cast; ring] at hd
  have hcast (f : ℝ[X]) (x : ℝ) : aeval (x : ℂ) f = ((f.eval x : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval x f
  simp only [hcast] at hd
  have h : (((affineOrderTwoV β K p).eval (2 * c - 2 * β) : ℝ) : ℂ) =
      (((derivative p).eval (c - β) : ℝ) : ℂ) := by
    linear_combination hd / 2
  exact_mod_cast h

/-- At the endpoints of `I`, `V_p` is nonzero for open-disk inputs. -/
private theorem affineOrderTwoV_eval_endpoint_ne_zero {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K)
    {c : ℝ} (hc : c ^ 2 = K) : (affineOrderTwoV β K p).eval (2 * c - 2 * β) ≠ 0 := by
  intro h
  rw [affineOrderTwoV_eval_endpoint hK p hc] at h
  have hP' : aeval ((c : ℂ) - β) (derivative p) = 0 := by
    rw [show (c : ℂ) - β = algebraMap ℝ ℂ (c - β) by simp,
      aeval_algebraMap_apply_eq_algebraMap_eval, h, map_zero]
  have hnorm : ‖((c : ℂ) - β) + β‖ = √K := by
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, ← hc, Real.sqrt_sq_eq_abs]
  have := re_conj_mul_derivative_pos hp (l := (c : ℂ) - β) (fun z hz => hnorm ▸ hroots z hz)
  simp [hP'] at this

/-- At an interior root `ξ` of `V_p`, `F_p(ξ)` and `V_p'(ξ)` have opposite signs. -/
private theorem affineOrderTwo_sign_interior {β K : ℝ} {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K)
    {c : ℝ} (hc : c ^ 2 < K) (hξ : (affineOrderTwoV β K p).eval (2 * c - 2 * β) = 0) :
    (affineOrderTwoF β K p).eval (2 * c - 2 * β) *
      (derivative (affineOrderTwoV β K p)).eval (2 * c - 2 * β) < 0 := by
  set V := affineOrderTwoV β K p with hVdef
  set Fv := (affineOrderTwoF β K p).eval (2 * c - 2 * β)
  set Vd := (derivative V).eval (2 * c - 2 * β) with hVd
  set b := √(K - c ^ 2)
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hb2 : b ^ 2 = K - c ^ 2 := Real.sq_sqrt (by linarith)
  set μ : ℂ := ⟨c, b⟩ with hμdef
  have hμ0 : μ ≠ 0 := fun h => by simpa [μ, hb.ne'] using congrArg Complex.im h
  have hKμ : (K : ℂ) = μ * starRingEnd ℂ μ := by
    rw [Complex.mul_conj, Complex.normSq_mk]
    exact_mod_cast (by nlinarith : K = c * c + b * b)
  have hKdiv : (K : ℂ) / μ = starRingEnd ℂ μ := by
    rw [hKμ]
    field_simp
  have hnormμ : ‖μ‖ = √K := by
    rw [← Real.sqrt_sq (norm_nonneg μ), Complex.sq_norm, Complex.normSq_mk]
    congr 1
    nlinarith
  have hy : μ + K / μ = ((2 * c - 2 * β : ℝ) : ℂ) + 2 * β := by
    rw [hKdiv, Complex.add_conj]
    push_cast
    ring
  obtain ⟨hs, hpr⟩ := affineOrderTwo_charPoints hμ0 hy
  have hcast (f : ℝ[X]) (x : ℝ) : aeval (x : ℂ) f = ((f.eval x : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval x f
  have hV := affineOrderTwoV_aeval hs hpr p
  have hF := affineOrderTwoF_aeval hs hpr p
  rw [hcast, ← hVdef, hξ, Complex.ofReal_zero, mul_zero] at hV
  rw [hcast] at hF
  have hl₂ : (K : ℂ) / μ - β = starRingEnd ℂ (μ - β) := by
    rw [hKdiv, map_sub, Complex.conj_ofReal]
  have hsub : μ - β - (K / μ - β) = ((2 * b : ℝ) : ℂ) * Complex.I := by
    rw [hKdiv]
    apply Complex.ext <;> simp [μ]
    ring
  have hsub0 : μ - β - (K / μ - β) ≠ 0 := by
    rw [hsub]
    exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * b) ≠ 0)) Complex.I_ne_zero
  have hpeq : aeval ((K : ℂ) / μ - β) p = aeval (μ - β) p := by linear_combination hV
  have hFv : (Fv : ℂ) = aeval (μ - β) p := by
    apply mul_left_cancel₀ hsub0
    rw [hF, hpeq]
    ring
  have hd := deriv_identity (β := β) (K := K) p hμ0
  rw [hy, add_sub_cancel_right, hcast, hcast, ← hVdef, hξ, hl₂, aeval_conj, ← hVd, hKdiv,
    show (K : ℂ) / μ ^ 2 = starRingEnd ℂ μ / μ by rw [pow_two, ← div_div, hKdiv],
    Complex.ofReal_zero, mul_zero, zero_add] at hd
  set Pd := aeval (μ - β) (derivative p)
  have hmc : μ - starRingEnd ℂ μ = 2 * b * Complex.I := by
    rw [← hKdiv]
    push_cast at hsub
    linear_combination hsub
  have hd' : (μ - starRingEnd ℂ μ) * (μ - starRingEnd ℂ μ) * Vd =
      μ * Pd + starRingEnd ℂ μ * starRingEnd ℂ Pd := by
    field_simp at hd
    linear_combination hd
  have hkey : ((-4 * b ^ 2 * Vd : ℝ) : ℂ) = ((2 * (μ * Pd).re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, map_mul]
    push_cast
    linear_combination hd' - (Vd : ℂ) * ((μ - starRingEnd ℂ μ) + 2 * b * Complex.I) * hmc -
      4 * b ^ 2 * Vd * Complex.I_sq
  have hkey' : -4 * b ^ 2 * Vd = 2 * (μ * Pd).re := by exact_mod_cast hkey
  have hL := re_conj_mul_derivative_pos hp (l := μ - β)
    (fun z hz => by rw [sub_add_cancel, hnormμ]; exact hroots z hz)
  rw [← hFv, Complex.conj_ofReal, sub_add_cancel, Complex.re_ofReal_mul] at hL
  change 0 < Fv * (μ * Pd).re at hL
  have hprod : Fv * Vd * (4 * b ^ 2) = -(2 * (Fv * (μ * Pd).re)) := by
    linear_combination -Fv * hkey'
  nlinarith [sq_pos_of_pos hb]

/-- **Common interlacer, interior.** For an input with roots in the open disk, every real root
of `V_p` lies in the interior of `I`. -/
theorem affineOrderTwoV_isRoot_mem_Ioo {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K)
    {r : ℝ} (hr : (affineOrderTwoV β K p).IsRoot r) :
    r ∈ Set.Ioo (-2 * β - 2 * √K) (-2 * β + 2 * √K) := by
  obtain ⟨h₁, h₂⟩ := affineOrderTwoV_isRoot_mem_Icc hK hp (fun z hz => (hroots z hz).le) hr
  have hsq := Real.sq_sqrt hK.le
  refine ⟨h₁.lt_of_ne fun h => ?_, h₂.lt_of_ne fun h => ?_⟩
  · refine affineOrderTwoV_eval_endpoint_ne_zero (β := β) hK hp hroots (c := -√K)
      (by rw [neg_sq, hsq]) ?_
    rw [show 2 * -√K - 2 * β = r by linarith]
    exact hr
  · refine affineOrderTwoV_eval_endpoint_ne_zero (β := β) hK hp hroots (c := √K) hsq ?_
    rw [show 2 * √K - 2 * β = r by linarith]
    exact hr

/-- **Common interlacer, root signs.** At every real root `r` of `V_p`, the values `F_p(r)`
and `V_p'(r)` have opposite signs. -/
theorem affineOrderTwoF_eval_mul_derivative_neg {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K)
    {r : ℝ} (hr : (affineOrderTwoV β K p).IsRoot r) :
    (affineOrderTwoF β K p).eval r * (derivative (affineOrderTwoV β K p)).eval r < 0 := by
  obtain ⟨h₁, h₂⟩ := affineOrderTwoV_isRoot_mem_Ioo hK hp hroots hr
  have hc : ((r + 2 * β) / 2) ^ 2 < K := by
    rw [← Real.sq_sqrt hK.le]
    exact sq_lt_sq' (by linarith) (by linarith)
  have h := affineOrderTwo_sign_interior hp hroots hc
    (by rw [show 2 * ((r + 2 * β) / 2) - 2 * β = r by ring]; exact hr)
  rwa [show 2 * ((r + 2 * β) / 2) - 2 * β = r by ring] at h

/-! ### Degrees -/

private theorem divX_monic {p : ℝ[X]} (hpm : p.Monic) (hp : 0 < p.natDegree) :
    p.divX.Monic ∧ p.divX.natDegree = p.natDegree - 1 := by
  have hdeg := natDegree_divX_eq_natDegree_tsub_one (p := p)
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, coeff_divX, Nat.sub_add_cancel hp]
  exact hpm.coeff_natDegree

/-- `V_p` of a monic input of positive degree `n` is monic of degree `n - 1`. -/
theorem affineOrderTwoV_monic (β K : ℝ) {p : ℝ[X]} (hpm : p.Monic) (hp : 0 < p.natDegree) :
    (affineOrderTwoV β K p).Monic ∧ (affineOrderTwoV β K p).natDegree = p.natDegree - 1 := by
  obtain ⟨hm, hd⟩ := divX_monic hpm hp
  have hdeg := fun n => (affineOrderTwoDiv_isMonicOfDegree β K n).natDegree_eq
  refine ⟨basisTransform_monic_of_monic hdeg
    (fun n => (affineOrderTwoDiv_isMonicOfDegree β K n).monic) hm, ?_⟩
  rw [affineOrderTwoV, basisTransform_natDegree_eq hdeg
    (fun n => (affineOrderTwoDiv_isMonicOfDegree β K n).ne_zero) hm.ne_zero, hd]

/-- The basis rows have degree at most their index. -/
theorem affineOrderTwoBasis_natDegree_le (β K η s : ℝ) (n : ℕ) :
    (affineOrderTwoBasis β K η s n).natDegree ≤ n := by
  rcases n with _ | n
  · simp
  rw [affineOrderTwoBasis_succ]
  refine (natDegree_add_le _ _).trans (max_le
    (affineOrderTwoDiv_isMonicOfDegree β K (n + 1)).natDegree_eq.le ?_)
  refine natDegree_mul_le.trans ?_
  have : (C (η - 1) * X + C s).natDegree ≤ 1 := natDegree_linear_le
  rw [(affineOrderTwoDiv_isMonicOfDegree β K n).natDegree_eq]
  lia

/-- The basis map does not raise degree. -/
theorem affineOrderTwoMap_natDegree_le (β K η s : ℝ) (p : ℝ[X]) :
    (affineOrderTwoMap β K η s p).natDegree ≤ p.natDegree :=
  basisTransform_natDegree_le_of_natDegree_le (affineOrderTwoBasis_natDegree_le β K η s) p

/-- The top coefficient of `U(p)` for a monic input of positive degree is `η`. -/
theorem affineOrderTwoMap_coeff_natDegree (β K η s : ℝ) {p : ℝ[X]} (hpm : p.Monic)
    (hp : 0 < p.natDegree) : (affineOrderTwoMap β K η s p).coeff p.natDegree = η := by
  obtain ⟨hVm, hVd⟩ := affineOrderTwoV_monic β K hpm hp
  have hF : (affineOrderTwoF β K p).coeff p.natDegree = 1 :=
    coeff_basisTransform_natDegree_eq_one_of_monic
      (fun n => (affineOrderTwoDiv_isMonicOfDegree β K n).natDegree_eq)
      (fun n => (affineOrderTwoDiv_isMonicOfDegree β K n).monic) hpm
  obtain ⟨m, hm⟩ : ∃ m, p.natDegree = m + 1 := ⟨p.natDegree - 1, by lia⟩
  rw [hm] at hVd hF ⊢
  rw [affineOrderTwoMap_eq, coeff_add, hF, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by lia : _ < m + 1)]
  rw [show m + 1 - 1 = m by lia] at hVd
  rw [← hVd, hVm.coeff_natDegree]
  ring

/-! ### Real-rootedness of the basis map -/

/-- **Common interlacer (issue #2187).** For a monic input of degree `n ≥ 1` with roots in the
open disk `|u + β| < √K` and `η > 0`, the divided difference `V_p` strictly interlaces `U(p)`,
`U(p)` is real-rooted, and both have simple roots. -/
theorem affineOrderTwoMap_strictInterl {β K η : ℝ} (s : ℝ) (hK : 0 < K) (hη : 0 < η)
    {p : ℝ[X]} (hpm : p.Monic) (hp : 0 < p.natDegree)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K) :
    StrictInterl (affineOrderTwoV β K p) (affineOrderTwoMap β K η s p) ∧
      (affineOrderTwoMap β K η s p).Splits ∧ HasSimpleRoots (affineOrderTwoV β K p) ∧
      HasSimpleRoots (affineOrderTwoMap β K η s p) := by
  obtain ⟨hVm, hVd⟩ := affineOrderTwoV_monic β K hpm hp
  have hcoeff := affineOrderTwoMap_coeff_natDegree β K η s hpm hp
  have hUdeg : (affineOrderTwoMap β K η s p).natDegree = p.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (affineOrderTwoMap_natDegree_le β K η s p)
      (by rw [hcoeff]; exact hη.ne')
  have hUpos : HasPosLeadingCoeff (affineOrderTwoMap β K η s p) := by
    rw [HasPosLeadingCoeff, leadingCoeff, hUdeg, hcoeff]
    exact hη
  obtain ⟨h1, -, h3, h4, h5, -⟩ := strictInterl_package_of_eval_mul_derivative_neg_succ
    (affineOrderTwoV_splits hK fun z hz => (hroots z hz).le)
    (hasPosLeadingCoeff_of_monic hVm) hUpos hVd (by rw [hUdeg]; lia) fun r hr => by
      rw [affineOrderTwoMap_eq, eval_add, eval_mul, hr.eq_zero, mul_zero, add_zero]
      exact affineOrderTwoF_eval_mul_derivative_neg hK hp hroots hr
  exact ⟨h1, h3, h4, h5⟩

/-- The coefficients of `U(p)` depend affinely on `η`. -/
private theorem affineOrderTwoMap_coeff (β K η s : ℝ) (p : ℝ[X]) (k : ℕ) :
    (affineOrderTwoMap β K η s p).coeff k = (affineOrderTwoF β K p).coeff k +
      (η - 1) * (X * affineOrderTwoV β K p).coeff k + s * (affineOrderTwoV β K p).coeff k := by
  rw [affineOrderTwoMap_eq, coeff_add, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
  ring

/-- Normalizing a nonconstant input to be monic. -/
private theorem exists_monic_normalization {β : ℝ} {p : ℝ[X]} (hp : 0 < p.natDegree)
    {S : ℝ → Prop} (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, S ‖z + β‖) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = p.natDegree ∧ C p.leadingCoeff * q = p ∧
      ∀ z ∈ (q.map (algebraMap ℝ ℂ)).roots, S ‖z + β‖ := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  refine ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp0,
    natDegree_mul_C (inv_ne_zero hlc), ?_, fun z hz => hroots z ?_⟩
  · rw [mul_comm, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
  · rwa [Polynomial.map_mul, map_C, mul_comm, roots_C_mul _ (by simpa using inv_ne_zero hlc)]
      at hz

/-- **Source sufficiency, open disk.** For `η ≥ 0` and every `s`, the basis map sends every
real input with roots in the open disk `|u + β| < √K` to a real-rooted polynomial (or zero). -/
theorem affineOrderTwoMap_splits_of_openDisk {β K η : ℝ} (s : ℝ) (hK : 0 < K) (hη : 0 ≤ η)
    {p : ℝ[X]} (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K) :
    (affineOrderTwoMap β K η s p).Splits := by
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
  · exact Splits.of_natDegree_le_one ((affineOrderTwoMap_natDegree_le β K η s p).trans (by lia))
  obtain ⟨q, hqm, hqd, hqp, hqroots⟩ :=
    exists_monic_normalization (S := fun x => x < √K) hp hroots
  have hq : 0 < q.natDegree := hqd ▸ hp
  rw [← hqp, affineOrderTwoMap, ← smul_eq_C_mul, basisTransform_smul]
  refine Splits.C_mul ?_ _
  change (affineOrderTwoMap β K η s q).Splits
  rcases hη.lt_or_eq with hη | rfl
  · exact (affineOrderTwoMap_strictInterl s hK hη hqm hq hqroots).2.1
  refine RealRooted.BalancedArrays.splits_of_tendsto_coeff (l := Filter.atTop)
    (p := fun m : ℕ => affineOrderTwoMap β K (1 / ((m : ℝ) + 1)) s q) (N := q.natDegree)
    (fun m => affineOrderTwoMap_natDegree_le β K _ s q) (fun k => ?_)
    (Filter.Eventually.of_forall fun m =>
      (affineOrderTwoMap_strictInterl s hK (by positivity) hqm hq hqroots).2.1)
  simp only [affineOrderTwoMap_coeff]
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sub_const 1
  exact ((ht.mul_const _).const_add _).add_const _

private theorem tendsto_coeff_linear_pow {r b : ℕ → ℝ} {r₀ b₀ : ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds r₀))
    (hb : Filter.Tendsto b Filter.atTop (nhds b₀)) (n k : ℕ) :
    Filter.Tendsto (fun m => ((C (r m) * X + C (b m)) ^ n).coeff k) Filter.atTop
      (nhds (((C r₀ * X + C b₀) ^ n).coeff k)) := by
  have hcoeff (r b : ℝ) (f : ℝ[X]) (k : ℕ) :
      (f * (C r * X + C b)).coeff k = r * (f * X).coeff k + b * f.coeff k := by
    rw [mul_add, coeff_add, ← mul_assoc, mul_comm f (C r), mul_assoc, coeff_C_mul, coeff_mul_C]
    ring
  induction n generalizing k with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
      simp only [pow_succ, hcoeff]
      rcases k with _ | k
      · simp only [coeff_mul_X_zero, mul_zero, zero_add]
        exact hb.mul (ih 0)
      · simp only [coeff_mul_X]
        exact (hr.mul (ih k)).add (hb.mul (ih (k + 1)))

private theorem tendsto_coeff_comp_linear {r b : ℕ → ℝ} {r₀ b₀ : ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds r₀))
    (hb : Filter.Tendsto b Filter.atTop (nhds b₀)) (p : ℝ[X]) (k : ℕ) :
    Filter.Tendsto (fun m => (p.comp (C (r m) * X + C (b m))).coeff k) Filter.atTop
      (nhds ((p.comp (C r₀ * X + C b₀)).coeff k)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [add_comp, coeff_add] using hp.add hq
  | monomial n a =>
      simpa only [monomial_comp, coeff_C_mul] using
        (tendsto_coeff_linear_pow hr hb n k).const_mul a

private theorem tendsto_coeff_affineOrderTwoMap (β K η s : ℝ) {q : ℕ → ℝ[X]} {p : ℝ[X]}
    {N : ℕ} (hdeg : ∀ m, (q m).natDegree ≤ N) (hp : p.natDegree ≤ N)
    (hq : ∀ k, Filter.Tendsto (fun m => (q m).coeff k) Filter.atTop (nhds (p.coeff k)))
    (j : ℕ) :
    Filter.Tendsto (fun m => (affineOrderTwoMap β K η s (q m)).coeff j) Filter.atTop
      (nhds ((affineOrderTwoMap β K η s p).coeff j)) := by
  have hsum (f : ℝ[X]) (hf : f.natDegree ≤ N) : (affineOrderTwoMap β K η s f).coeff j =
      ∑ n ∈ Finset.range (N + 1), f.coeff n * (affineOrderTwoBasis β K η s n).coeff j := by
    rw [affineOrderTwoMap, coeff_basisTransform,
      sum_over_range' _ (fun n => zero_mul _) (N + 1) (by lia)]
  simp only [hsum _ (hdeg _), hsum p hp]
  exact tendsto_finsetSum _ fun n _ => (hq n).mul_const _

/-- **Source sufficiency, closed disk (issue #2187, item 2).** For `η ≥ 0` and every `s`, the
basis map sends every real input whose complex roots lie in the closed disk `|u + β| ≤ √K` to a
real-rooted polynomial (or zero). -/
theorem affineOrderTwoMap_splits_of_closedDisk {β K η : ℝ} (s : ℝ) (hK : 0 < K) (hη : 0 ≤ η)
    {p : ℝ[X]} (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) :
    (affineOrderTwoMap β K η s p).Splits := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [affineOrderTwoMap, basisTransform_zero]
    exact Splits.zero
  set t : ℕ → ℝ := fun m => 1 + 1 / ((m : ℝ) + 1) with htdef
  have ht : Filter.Tendsto t Filter.atTop (nhds 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rwa [add_zero] at h
  have htb : Filter.Tendsto (fun m => (t m - 1) * β) Filter.atTop (nhds 0) := by
    simpa using (ht.sub_const 1).mul_const β
  set q : ℕ → ℝ[X] := fun m => p.comp (C (t m) * X + C ((t m - 1) * β)) with hqdef
  have hlim (k : ℕ) : Filter.Tendsto (fun m => (q m).coeff k) Filter.atTop (nhds (p.coeff k)) := by
    have h := tendsto_coeff_comp_linear ht htb p k
    rwa [map_one, one_mul, map_zero, add_zero, comp_X] at h
  have hdeg (m : ℕ) : (q m).natDegree ≤ p.natDegree :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ natDegree_linear_le).trans (by simp))
  have hqroots (m : ℕ) : ∀ z ∈ ((q m).map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K := by
    intro z hz
    have ht1 : 1 < t m := by simp only [htdef]; linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]
    set w := aeval z (C (t m) * X + C ((t m - 1) * β)) with hwdef
    have hw_eq : w + β = (t m : ℂ) * (z + β) := by
      simp only [hwdef, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      push_cast
      ring
    have hw : w ∈ (p.map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp0),
        IsRoot.def, eval_map_algebraMap, hwdef, ← aeval_comp]
      have := isRoot_of_mem_roots hz
      rwa [IsRoot.def, eval_map_algebraMap] at this
    have h := hroots w hw
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    by_contra hge
    push Not at hge
    nlinarith [Real.sqrt_pos.2 hK]
  exact RealRooted.BalancedArrays.splits_of_tendsto_coeff (l := Filter.atTop)
    (p := fun m => affineOrderTwoMap β K η s (q m)) (N := p.natDegree)
    (fun m => (affineOrderTwoMap_natDegree_le β K η s _).trans (hdeg m))
    (tendsto_coeff_affineOrderTwoMap β K η s hdeg le_rfl hlim)
    (Filter.Eventually.of_forall fun m => affineOrderTwoMap_splits_of_openDisk s hK hη (hqroots m))

/-- A real-rooted polynomial with roots in `[-β - √K, -β + √K]` has its complex roots in the
closed disk `|u + β| ≤ √K`. -/
theorem norm_add_le_of_roots_mem_Icc {β K : ℝ} {p : ℝ[X]} (hp : p.Splits)
    (hroots : ∀ r ∈ p.roots, r ∈ Set.Icc (-β - √K) (-β + √K)) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K := by
  intro z hz
  rw [hp.roots_map] at hz
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨h1, h2⟩ := hroots r hr
  rw [show algebraMap ℝ ℂ r + β = ((r + β : ℝ) : ℂ) by simp, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Source sufficiency (issue #2187, item 1, `⇐`).** For `η ≥ 0` and every `s`, the basis map
sends every real-rooted input with roots in `E = [-β - √K, -β + √K]` to a real-rooted
polynomial (or zero). -/
theorem affineOrderTwoMap_splits_of_roots_mem_Icc {β K η : ℝ} (s : ℝ) (hK : 0 < K)
    (hη : 0 ≤ η) {p : ℝ[X]} (hp : p.Splits)
    (hroots : ∀ r ∈ p.roots, r ∈ Set.Icc (-β - √K) (-β + √K)) :
    (affineOrderTwoMap β K η s p).Splits :=
  affineOrderTwoMap_splits_of_closedDisk s hK hη (norm_add_le_of_roots_mem_Icc hp hroots)

end RealRooted
