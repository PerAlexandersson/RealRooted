module

public import RealRooted.Transforms.BrandenE.OrderedBell
public import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.DerivativeProduct.OrderedBellComparison
import RealRooted.RootLocation.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# Exact root moments of the ordered Bell polynomials

This file proves the combinatorial half of Melotti's proof of the limiting root distribution
of the Eulerian polynomials (P. Melotti, *Distribution of the roots of Eulerian polynomials*,
arXiv:2507.15908, Theorem 2), in the ordered Bell form needed for RealRooted issue #2367.
Melotti's variables `u = 1 / (1 - x)`, for the roots `x` of the Eulerian polynomial `A_N`, are
exactly the shifted roots `1 + r` of the ordered Bell polynomial `B_N`.

* `orderedBellMoment p` is the `p`-th coefficient of `((1 - X) K)⁻¹`, where
  `K = ∑ X ^ n / (n + 1)`, so that `((1 - X) K)⁻¹ = X / ((1 - X) (-log (1 - X)))`.
* `sum_roots_one_add_pow_orderedBell`: for `1 ≤ p ≤ N`,
  `∑_(B_N(r) = 0) (1 + r) ^ p = (N + 1) m_p`.

We replace Melotti's Stirling-number computation by a differential equation. The reversed
polynomial `T_N(w) = w ^ N B_N(1 / w - 1) = N! ∏ (1 - (1 + r) w)` satisfies
`T_(N+1) = (1 - w) ((N + 1) T_N - w T_N')`. The power series `N! h ^ (N + 1)`, with
`h = K⁻¹ = X / (-log (1 - X))`, satisfies the same recurrence because
`(1 - X) (h - X h') = h ^ 2`. The recurrence preserves congruences modulo `X ^ (N + 1)`,
so `T_N ≡ N! h ^ (N + 1)`. Taking logarithmic derivatives gives the power sums of the
shifted roots.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The reversed shifted ordered Bell polynomials `T_n(w) = w ^ n B_n(1 / w - 1)`, defined by
their recurrence `T_(n+1) = (1 - w) ((n + 1) T_n - w T_n')`. -/
def orderedBellReversal : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (1 - X) * (C ((n : ℝ) + 1) * orderedBellReversal n -
      X * derivative (orderedBellReversal n))

private theorem pow_pred_mul_self (n : ℕ) (w : ℝ) :
    (n : ℝ) * w ^ (n - 1) * w = n * w ^ n := by
  cases n with
  | zero => simp
  | succ n => simp [pow_succ, mul_assoc]

private theorem eval_orderedBellReversal (n : ℕ) {w : ℝ} (hw : w ≠ 0) :
    (orderedBellReversal n).eval w =
      w ^ n * (orderedBellPolynomial (R := ℝ) n).eval (w⁻¹ - 1) := by
  induction n generalizing w with
  | zero => simp [orderedBellReversal]
  | succ n ih =>
    set g := orderedBellPolynomial (R := ℝ) n
    have hf : HasDerivAt (fun y => y ^ n * g.eval (y⁻¹ - 1))
        ((n : ℝ) * w ^ (n - 1) * g.eval (w⁻¹ - 1) +
          w ^ n * (g.derivative.eval (w⁻¹ - 1) * (-(w ^ 2)⁻¹))) w := by
      have h1 := ((hasDerivAt_inv hw).sub_const 1)
      exact (hasDerivAt_pow n w).mul ((g.hasDerivAt _).comp w h1)
    have hT : HasDerivAt (fun y => (orderedBellReversal n).eval y)
        ((n : ℝ) * w ^ (n - 1) * g.eval (w⁻¹ - 1) +
          w ^ n * (g.derivative.eval (w⁻¹ - 1) * (-(w ^ 2)⁻¹))) w := by
      refine hf.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy
      exact ih hy
    have hd := (Polynomial.hasDerivAt _ w).unique hT
    simp only [orderedBellReversal, eval_mul, eval_sub, eval_one, eval_X, eval_C, hd, ih hw,
      orderedBellPolynomial_succ, eval_add, eval_mul]
    have hp : (n : ℝ) * w ^ (n - 1) = n * w ^ n / w := by
      rw [eq_div_iff hw, pow_pred_mul_self]
    rw [hp]
    generalize g.eval (w⁻¹ - 1) = b
    generalize g.derivative.eval (w⁻¹ - 1) = b'
    field_simp
    ring

private theorem pow_card_mul_prod (w : ℝ) (hw : w ≠ 0) (s : Multiset ℝ) :
    w ^ Multiset.card s * (s.map fun r => w⁻¹ - 1 - r).prod =
      (s.map fun r => 1 - (1 + r) * w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    rw [← ih]
    field_simp
    ring

/-- The reversal is `n!` times the product of `1 - (1 + r) X` over the roots `r` of `B_n`. -/
theorem orderedBellReversal_eq_prod (n : ℕ) :
    orderedBellReversal n = C (n.factorial : ℝ) *
      ((orderedBellPolynomial (R := ℝ) n).roots.map fun r => 1 - C (1 + r) * X).prod := by
  have hB := (isRealRootedIn_orderedBellPolynomial n).splits
  have hcard : Multiset.card (orderedBellPolynomial (R := ℝ) n).roots = n := by
    rw [← hB.natDegree_eq_card_roots, orderedBellPolynomial_natDegree]
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono ?_)
  intro w hw
  have hw : w ≠ 0 := hw
  simp only [Set.mem_ofPred_eq]
  rw [eval_orderedBellReversal n hw, hB.eval_eq_prod_roots, leadingCoeff,
    orderedBellPolynomial_natDegree, coeff_orderedBellPolynomial_self, eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map, mul_left_comm]
  have h := pow_card_mul_prod w hw (orderedBellPolynomial (R := ℝ) n).roots
  rw [hcard] at h
  rw [h]
  simp

open scoped PowerSeries

/-- The power series `K = ∑ X ^ n / (n + 1)`, so that `X K = -log (1 - X)`. -/
def orderedBellLogKernel : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => ((n : ℝ) + 1)⁻¹

/-- The limiting root moments of the ordered Bell polynomials in the shifted variable `1 + x`:
the coefficients of `((1 - X) K)⁻¹ = X / ((1 - X) (-log (1 - X)))`. They are Melotti's
normalized Cauchy numbers of the second kind `C_p / p!`: `1, 1/2, 5/12, 3/8, 251/720, ...`. -/
def orderedBellMoment (p : ℕ) : ℝ :=
  PowerSeries.coeff p ((1 - PowerSeries.X) * orderedBellLogKernel)⁻¹

/-- The constant coefficient of `(1 - X) K` is `1`, so `(1 - X) K` is invertible. -/
theorem constantCoeff_one_sub_X_mul_orderedBellLogKernel :
    PowerSeries.constantCoeff ((1 - PowerSeries.X) * orderedBellLogKernel) = 1 := by
  simp [orderedBellLogKernel]

/-- A sequence whose generating function inverts `(1 - X) K` is the moment sequence. -/
theorem orderedBellMoment_eq_of_mul_eq_one {c : ℕ → ℝ}
    (h : PowerSeries.mk c * ((1 - PowerSeries.X) * orderedBellLogKernel) = 1) (p : ℕ) :
    c p = orderedBellMoment p := by
  rw [orderedBellMoment, ← (PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [constantCoeff_one_sub_X_mul_orderedBellLogKernel]; exact one_ne_zero)).2 h,
    PowerSeries.coeff_mk]

private theorem one_sub_X_mul_kernel_add :
    (1 - PowerSeries.X) * (orderedBellLogKernel +
      PowerSeries.X * d⁄dX orderedBellLogKernel) = 1 := by
  have h : orderedBellLogKernel + PowerSeries.X * d⁄dX orderedBellLogKernel =
      PowerSeries.mk 1 := by
    ext n
    rcases n with _ | n
    · simp [orderedBellLogKernel]
    · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [orderedBellLogKernel, PowerSeries.coeff_mk, Pi.one_apply]
      push_cast
      field_simp
      ring
  rw [h, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]

private theorem one_sub_C_mul_X_mul_geom (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k => a ^ k) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp [pow_succ', PowerSeries.coeff_one]

private theorem prod_mul_sum_geom (s : Multiset ℝ) :
    (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod *
        (s.map fun a => PowerSeries.C a * PowerSeries.mk (fun k => a ^ k)).sum =
      -d⁄dX (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, map_sub,
      PowerSeries.derivative_C_mul_X, Derivation.map_one_eq_zero, Multiset.map_cons,
      Multiset.sum_cons, smul_eq_mul, smul_eq_mul]
    linear_combination PowerSeries.C a * (s.map fun a => 1 - PowerSeries.C a *
      PowerSeries.X).prod * one_sub_C_mul_X_mul_geom a +
      (1 - PowerSeries.C a * PowerSeries.X) * ih

private theorem kernel_ne_zero : PowerSeries.constantCoeff orderedBellLogKernel ≠ 0 := by
  simp [orderedBellLogKernel]

private theorem inv_kernel_mul : orderedBellLogKernel⁻¹ * orderedBellLogKernel = 1 :=
  PowerSeries.inv_mul_cancel _ kernel_ne_zero

private theorem derivative_inv_kernel :
    orderedBellLogKernel⁻¹ * d⁄dX orderedBellLogKernel +
      orderedBellLogKernel * d⁄dX orderedBellLogKernel⁻¹ = 0 := by
  have h := congrArg (d⁄dX) inv_kernel_mul
  rwa [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h

/-- The differential equation `(1 - X) (h - X h') = h ^ 2` of `h = K⁻¹ = X / (-log (1 - X))`. -/
private theorem one_sub_X_mul_inv_kernel :
    (1 - PowerSeries.X) * (orderedBellLogKernel⁻¹ -
      PowerSeries.X * d⁄dX orderedBellLogKernel⁻¹) = orderedBellLogKernel⁻¹ ^ 2 := by
  linear_combination orderedBellLogKernel⁻¹ ^ 2 * one_sub_X_mul_kernel_add -
    (1 - PowerSeries.X) * (orderedBellLogKernel⁻¹ -
      PowerSeries.X * d⁄dX orderedBellLogKernel⁻¹) * inv_kernel_mul -
    (1 - PowerSeries.X) * PowerSeries.X * orderedBellLogKernel⁻¹ * derivative_inv_kernel

private theorem inv_kernel_sub_X_mul :
    orderedBellLogKernel⁻¹ - PowerSeries.X * d⁄dX orderedBellLogKernel⁻¹ =
      orderedBellLogKernel⁻¹ * ((1 - PowerSeries.X) * orderedBellLogKernel)⁻¹ := by
  have eG : ((1 - PowerSeries.X) * orderedBellLogKernel)⁻¹ *
      ((1 - PowerSeries.X) * orderedBellLogKernel) = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_one_sub_X_mul_orderedBellLogKernel]; exact one_ne_zero)
  linear_combination PowerSeries.mk 1 * one_sub_X_mul_inv_kernel +
    PowerSeries.mk 1 * orderedBellLogKernel⁻¹ * (((1 - PowerSeries.X) *
      orderedBellLogKernel)⁻¹ * (1 - PowerSeries.X) * inv_kernel_mul -
      orderedBellLogKernel⁻¹ * eG) -
    (orderedBellLogKernel⁻¹ - PowerSeries.X * d⁄dX orderedBellLogKernel⁻¹ -
      orderedBellLogKernel⁻¹ * ((1 - PowerSeries.X) * orderedBellLogKernel)⁻¹) *
      (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℝ))

/-- The model power series `n! h ^ (n + 1)` of the reversal. -/
private def reversalModel (n : ℕ) : ℝ⟦X⟧ :=
  (n.factorial : ℝ⟦X⟧) * orderedBellLogKernel⁻¹ ^ (n + 1)

private theorem derivative_reversalModel (n : ℕ) :
    d⁄dX (reversalModel n) = (n.factorial : ℝ⟦X⟧) * (((n : ℝ⟦X⟧) + 1) *
      orderedBellLogKernel⁻¹ ^ n * d⁄dX orderedBellLogKernel⁻¹) := by
  rw [reversalModel, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
    smul_eq_mul, PowerSeries.derivative_pow]
  push_cast
  simp

private theorem reversalModel_succ (n : ℕ) :
    reversalModel (n + 1) = (1 - PowerSeries.X) * (((n : ℝ⟦X⟧) + 1) * reversalModel n -
      PowerSeries.X * d⁄dX (reversalModel n)) := by
  rw [derivative_reversalModel]
  simp only [reversalModel, Nat.factorial_succ]
  push_cast
  linear_combination -(n.factorial : ℝ⟦X⟧) * ((n : ℝ⟦X⟧) + 1) * orderedBellLogKernel⁻¹ ^ n *
    one_sub_X_mul_inv_kernel

private theorem coe_orderedBellReversal_succ (n : ℕ) :
    (orderedBellReversal (n + 1) : ℝ⟦X⟧) = (1 - PowerSeries.X) *
      (((n : ℝ⟦X⟧) + 1) * (orderedBellReversal n : ℝ⟦X⟧) -
        PowerSeries.X * d⁄dX (orderedBellReversal n : ℝ⟦X⟧)) := by
  rw [orderedBellReversal]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_add, PowerSeries.derivative_coe, map_add, map_natCast, map_one]
  rw [show ((n : ℝ[X]) : ℝ⟦X⟧) = n from map_natCast Polynomial.coeToPowerSeries.ringHom n]

private theorem X_pow_dvd_reversal_sub_model (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣ (orderedBellReversal n : ℝ⟦X⟧) - reversalModel n := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, PowerSeries.X_dvd_iff]
    simp [orderedBellReversal, reversalModel, PowerSeries.constantCoeff_inv,
      orderedBellLogKernel]
  | succ n ih =>
    obtain ⟨E, hE⟩ := ih
    have hT : (orderedBellReversal n : ℝ⟦X⟧) = reversalModel n + PowerSeries.X ^ (n + 1) * E :=
      by rw [← hE]; ring
    have hdT : d⁄dX (orderedBellReversal n : ℝ⟦X⟧) = d⁄dX (reversalModel n) +
        (PowerSeries.X ^ (n + 1) * d⁄dX E + E * (((n : ℝ⟦X⟧) + 1) * PowerSeries.X ^ n)) := by
      rw [hT, map_add, Derivation.leibniz, PowerSeries.derivative_X_pow, smul_eq_mul,
        smul_eq_mul, map_natCast]
      push_cast
      ring
    refine ⟨-(1 - PowerSeries.X) * d⁄dX E, ?_⟩
    rw [coe_orderedBellReversal_succ, reversalModel_succ, hdT, hT]
    ring

private theorem coe_prod_one_sub (s : Multiset ℝ) :
    (((s.map fun a => 1 - C a * X).prod : ℝ[X]) : ℝ⟦X⟧) =
      (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, ih]

private theorem coe_orderedBellReversal_eq_prod (n : ℕ) :
    (orderedBellReversal n : ℝ⟦X⟧) = (n.factorial : ℝ⟦X⟧) *
      (((orderedBellPolynomial (R := ℝ) n).roots.map fun r => 1 + r).map
        fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  rw [orderedBellReversal_eq_prod, Polynomial.coe_mul, Polynomial.coe_C, ← coe_prod_one_sub,
    Multiset.map_map, map_natCast]
  rfl

/-- **Melotti's exact moment identity for the ordered Bell polynomials.** For `1 ≤ p ≤ n`, the
`p`-th power sum of the shifted roots `1 + r` of `B_n` is exactly `(n + 1) m_p`, where
`m_p = orderedBellMoment p` does not depend on `n` (Melotti, arXiv:2507.15908, Theorem 2, in
the variable `u = 1 + r`). -/
theorem sum_roots_one_add_pow_orderedBell {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    ((orderedBellPolynomial (R := ℝ) n).roots.map fun r => (1 + r) ^ p).sum =
      (n + 1) * orderedBellMoment p := by
  set s := (orderedBellPolynomial (R := ℝ) n).roots.map fun r => 1 + r with hs
  set Q := (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod
  set S := (s.map fun a => PowerSeries.C a * PowerSeries.mk (fun k => a ^ k)).sum
  set T : ℝ⟦X⟧ := (orderedBellReversal n : ℝ⟦X⟧)
  set h := orderedBellLogKernel⁻¹
  set G := ((1 - PowerSeries.X) * orderedBellLogKernel)⁻¹
  have hTQ : T = (n.factorial : ℝ⟦X⟧) * Q := coe_orderedBellReversal_eq_prod n
  have hTS : T * S = -d⁄dX T := by
    rw [hTQ, mul_assoc, prod_mul_sum_geom s, Derivation.leibniz, Derivation.map_natCast,
      smul_zero, add_zero, smul_eq_mul, mul_neg]
  obtain ⟨E, hE⟩ := X_pow_dvd_reversal_sub_model n
  have hT : T = (n.factorial : ℝ⟦X⟧) * h ^ (n + 1) + PowerSeries.X ^ (n + 1) * E := by
    rw [← reversalModel, ← hE]
    ring
  have hdT : d⁄dX T = (n.factorial : ℝ⟦X⟧) * (((n : ℝ⟦X⟧) + 1) * h ^ n * d⁄dX h) +
      (PowerSeries.X ^ (n + 1) * d⁄dX E + E * (((n : ℝ⟦X⟧) + 1) * PowerSeries.X ^ n)) := by
    rw [← derivative_reversalModel, show T = reversalModel n + PowerSeries.X ^ (n + 1) * E by
      rw [← hE]; ring, map_add, Derivation.leibniz, PowerSeries.derivative_X_pow, smul_eq_mul,
      smul_eq_mul, map_natCast]
    push_cast
    ring
  have hG : h - PowerSeries.X * d⁄dX h = h * G := inv_kernel_sub_X_mul
  have key : T * (PowerSeries.X * S - ((n : ℝ⟦X⟧) + 1) * (G - 1)) =
      PowerSeries.X ^ (n + 1) * (-(PowerSeries.X * d⁄dX E) - ((n : ℝ⟦X⟧) + 1) * E * G) := by
    linear_combination PowerSeries.X * hTS - PowerSeries.X * hdT -
      ((n : ℝ⟦X⟧) + 1) * (G - 1) * hT + (n.factorial : ℝ⟦X⟧) * ((n : ℝ⟦X⟧) + 1) * h ^ n * hG
  have hconst : PowerSeries.constantCoeff T ≠ 0 := by
    have hQ : PowerSeries.constantCoeff Q = 1 := by
      simp only [Q, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one,
        map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero, Multiset.map_const',
        Multiset.prod_replicate, one_pow]
    rw [hTQ, map_mul, hQ, mul_one, map_natCast]
    exact_mod_cast Nat.factorial_ne_zero n
  have hdvd : PowerSeries.X ^ (n + 1) ∣
      PowerSeries.X * S - ((n : ℝ⟦X⟧) + 1) * (G - 1) := by
    refine ⟨T⁻¹ * (-(PowerSeries.X * d⁄dX E) - ((n : ℝ⟦X⟧) + 1) * E * G), ?_⟩
    rw [mul_left_comm, ← key, ← mul_assoc, PowerSeries.inv_mul_cancel _ hconst, one_mul]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  have hc := PowerSeries.X_pow_dvd_iff.mp hdvd (q + 1) (by lia)
  have hn : ((n : ℝ⟦X⟧) + 1) = PowerSeries.C ((n : ℝ) + 1) := by simp
  rw [hn, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero q), sub_zero, sub_eq_zero] at hc
  rw [orderedBellMoment, ← hc, map_multiset_sum, Multiset.map_map, hs, Multiset.map_map]
  simp [Function.comp_def, PowerSeries.coeff_C_mul, pow_succ']

end RealRooted
