module

public import RealRooted.Recurrence.CubicNewtonSums
public import RealRooted.PFPolynomial
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.Recurrence.Uniqueness
import RealRooted.CriticalValueContinuation
import RealRooted.ObreschkoffConverse.DegreeGap
import RealRooted.RootLocation.Derivative
import RealRooted.Derivative.Algebra
import Mathlib.Tactic

/-!
# Convolution powers of a cubic Newton-sum numerator

Let `D(x, t) = 1 - a t - (b + c x) t ^ 2 - d x t ^ 3` with Newton sums `C_n`
(`RealRooted.Recurrence.CubicNewtonSums`).  Since `-∂_x D = t ^ 2 (c + d t)`, differentiating
`-log D = ∑ C_n t ^ n / n` in `x` gives the derivative identity (RealRooted issue #2314, (6))
`∂_x ^ r C_{m+2r} = (m + 2 r) (r - 1)! [t ^ m] ((c + d t) / D) ^ r` for `r ≥ 1`
(`iterate_derivative_cubicNewtonSum`).  We avoid formal logarithms: the case `r = 1` follows
from a recurrence-uniqueness certificate, and higher powers from the coefficientwise
`x`-derivative of the power series `G = (c + d t) / D`, which satisfies `∂_x G = t ^ 2 G ^ 2`.

Together with `cubicNewtonSum_roots` and Rolle's theorem, every coefficient
`[t ^ m] G ^ r` with `r ≥ 1` is nonzero, has degree `⌊m / 2⌋`, nonnegative coefficients and
simple negative real roots whenever `a > 0`, `b ≥ 0`, `c, d > 0` and
`b d ≤ a ^ 2 d + a ^ 3 c` (`cubicNewtonQuotient_pow_coeff_roots`).  The case
`(a, b, c, d) = (1, 1, 1, 2)` is the family of A060923/A060924 (issue #2310).
-/

@[expose] public section

noncomputable section

open Polynomial Set
open scoped Nat

namespace RealRooted

/-! ### The numerator series `(c + d t) / D(x, t)` -/

/-- The coefficients `H_m` of `(c + d t) / D(x, t)`, given by the recurrence of `D`. -/
def cubicNewtonKernel (a b c d : ℝ) : ℕ → ℝ[X]
  | 0 => C c
  | 1 => C (a * c + d)
  | 2 => C a * C (a * c + d) + (C b + C c * X) * C c
  | n + 3 => C a * cubicNewtonKernel a b c d (n + 2) +
      (C b + C c * X) * cubicNewtonKernel a b c d (n + 1) +
        C d * X * cubicNewtonKernel a b c d n

/-- The defining three-term recurrence of `H_m`. -/
theorem cubicNewtonKernel_succ_succ_succ (a b c d : ℝ) (n : ℕ) :
    cubicNewtonKernel a b c d (n + 3) = C a * cubicNewtonKernel a b c d (n + 2) +
      (C b + C c * X) * cubicNewtonKernel a b c d (n + 1) +
        C d * X * cubicNewtonKernel a b c d n := by
  rw [cubicNewtonKernel]

/-- The denominator `D(x, t) = 1 - a t - (b + c x) t ^ 2 - d x t ^ 3` as a power series in `t`
with coefficients in `ℝ[x]`. -/
def cubicNewtonDenom (a b c d : ℝ) : PowerSeries ℝ[X] :=
  1 - PowerSeries.C (C a) * PowerSeries.X -
    PowerSeries.C (C b + C c * X) * PowerSeries.X ^ 2 -
      PowerSeries.C (C d * X) * PowerSeries.X ^ 3

/-- The power series `(c + d t) / D(x, t)` in `t`, with coefficients `H_m`. -/
def cubicNewtonQuotient (a b c d : ℝ) : PowerSeries ℝ[X] :=
  PowerSeries.mk (cubicNewtonKernel a b c d)

/-- `cubicNewtonQuotient` is the quotient `(c + d t) / D(x, t)`. -/
theorem cubicNewtonDenom_mul_quotient (a b c d : ℝ) :
    cubicNewtonDenom a b c d * cubicNewtonQuotient a b c d =
      PowerSeries.C (C c) + PowerSeries.C (C d) * PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | _ | n <;>
    simp [cubicNewtonDenom, cubicNewtonQuotient, sub_mul, add_mul, mul_assoc,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, cubicNewtonKernel]
  ring

/-! ### Coefficientwise differentiation in `x` -/

/-- Coefficientwise derivative in `x` of a power series in `t` over `ℝ[x]`. -/
private def coeffDeriv (f : PowerSeries ℝ[X]) : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n => derivative (PowerSeries.coeff n f)

private lemma coeff_coeffDeriv (f : PowerSeries ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n (coeffDeriv f) = derivative (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk _ _

private lemma coeffDeriv_add (f g : PowerSeries ℝ[X]) :
    coeffDeriv (f + g) = coeffDeriv f + coeffDeriv g := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_coeffDeriv]

private lemma coeffDeriv_sub (f g : PowerSeries ℝ[X]) :
    coeffDeriv (f - g) = coeffDeriv f - coeffDeriv g := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_coeffDeriv]

private lemma coeffDeriv_mul (f g : PowerSeries ℝ[X]) :
    coeffDeriv (f * g) = coeffDeriv f * g + f * coeffDeriv g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDeriv, map_add, PowerSeries.coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private lemma coeffDeriv_C (p : ℝ[X]) :
    coeffDeriv (PowerSeries.C p) = PowerSeries.C (derivative p) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDeriv, PowerSeries.coeff_C]
  split_ifs <;> simp

private lemma coeffDeriv_X_pow (k : ℕ) : coeffDeriv (PowerSeries.X ^ k) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDeriv, PowerSeries.coeff_X_pow, map_zero]
  split_ifs <;> simp

private lemma coeffDeriv_X : coeffDeriv PowerSeries.X = 0 := by
  simpa using coeffDeriv_X_pow 1

private lemma coeffDeriv_pow (f : PowerSeries ℝ[X]) (k : ℕ) :
    coeffDeriv (f ^ (k + 1)) = PowerSeries.C (C ((k : ℝ) + 1)) * f ^ k * coeffDeriv f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeffDeriv_mul, ih]
    push_cast
    simp only [map_add, map_one]
    ring

private lemma coeff_iterate_coeffDeriv (f : PowerSeries ℝ[X]) (k n : ℕ) :
    PowerSeries.coeff n (coeffDeriv^[k] f) = derivative^[k] (PowerSeries.coeff n f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_coeffDeriv, ih]

private lemma isUnit_cubicNewtonDenom (a b c d : ℝ) : IsUnit (cubicNewtonDenom a b c d) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [cubicNewtonDenom]

/-- The `x`-derivative of `(c + d t) / D` is `t ^ 2 ((c + d t) / D) ^ 2`. -/
private lemma coeffDeriv_quotient (a b c d : ℝ) :
    coeffDeriv (cubicNewtonQuotient a b c d) =
      PowerSeries.X ^ 2 * cubicNewtonQuotient a b c d ^ 2 := by
  have hDG := cubicNewtonDenom_mul_quotient a b c d
  have hδD : coeffDeriv (cubicNewtonDenom a b c d) =
      -(PowerSeries.C (C c) * PowerSeries.X ^ 2 + PowerSeries.C (C d) * PowerSeries.X ^ 3) := by
    simp only [cubicNewtonDenom, coeffDeriv_sub, coeffDeriv_mul, coeffDeriv_C,
      coeffDeriv_X_pow, coeffDeriv_X, derivative_C, derivative_add, derivative_mul,
      derivative_X]
    rw [← map_one PowerSeries.C, coeffDeriv_C]
    simp only [derivative_one, map_zero, zero_mul, mul_zero, zero_add, add_zero,
      zero_sub, mul_one]
    ring
  have hδN : coeffDeriv (PowerSeries.C (C c) + PowerSeries.C (C d) * PowerSeries.X) = 0 := by
    simp [coeffDeriv_add, coeffDeriv_mul, coeffDeriv_C, coeffDeriv_X]
  have h := congrArg coeffDeriv hDG
  rw [coeffDeriv_mul, hδN, hδD] at h
  apply (isUnit_cubicNewtonDenom a b c d).mul_left_cancel
  linear_combination h - PowerSeries.X ^ 2 * cubicNewtonQuotient a b c d * hDG

/-- Iterated `x`-derivatives of `(c + d t) / D`. -/
private lemma iterate_coeffDeriv_quotient (a b c d : ℝ) (k : ℕ) :
    coeffDeriv^[k] (cubicNewtonQuotient a b c d) =
      PowerSeries.C (C (k ! : ℝ)) *
        (PowerSeries.X ^ (2 * k) * cubicNewtonQuotient a b c d ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, coeffDeriv_mul, coeffDeriv_C, derivative_C,
      map_zero, zero_mul, zero_add, coeffDeriv_mul, coeffDeriv_X_pow, zero_mul, zero_add,
      coeffDeriv_pow, coeffDeriv_quotient]
    push_cast [Nat.factorial_succ]
    simp only [map_mul, map_add, map_one, map_natCast]
    ring

/-! ### Newton sums and the numerator -/

private lemma cubicNewtonSum_kernel_aux (a b c d : ℝ) (k : ℕ) :
    C c * cubicNewtonSum a b c d (k + 3) + C d * cubicNewtonSum a b c d (k + 2) =
      C a * cubicNewtonKernel a b c d (k + 2) +
        2 * (C b + C c * X) * cubicNewtonKernel a b c d (k + 1) +
          3 * C d * X * cubicNewtonKernel a b c d k := by
  refine sequence_eq_of_same_lag_three_recurrence
    (P := fun k => C c * cubicNewtonSum a b c d (k + 3) + C d * cubicNewtonSum a b c d (k + 2))
    (Q := fun k => C a * cubicNewtonKernel a b c d (k + 2) +
        2 * (C b + C c * X) * cubicNewtonKernel a b c d (k + 1) +
          3 * C d * X * cubicNewtonKernel a b c d k)
    (fun _ p q r => C a * p + (C b + C c * X) * q + C d * X * r) ?_ ?_ ?_ ?_ ?_ k
  · simp only [cubicNewtonSum, cubicNewtonKernel, map_add, map_mul, map_pow, C_ofNat]
    ring
  · simp only [cubicNewtonSum, cubicNewtonKernel, map_add, map_mul, map_pow, C_ofNat]
    ring
  · simp only [cubicNewtonSum, cubicNewtonKernel, map_add, map_mul, map_pow, C_ofNat]
    ring
  · intro n
    have e1 := cubicNewtonSum_succ_succ_succ a b c d (n + 3)
    have e2 := cubicNewtonSum_succ_succ_succ a b c d (n + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e2 ⊢
    linear_combination C c * e1 + C d * e2
  · intro n
    have e1 := cubicNewtonKernel_succ_succ_succ a b c d (n + 2)
    have e2 := cubicNewtonKernel_succ_succ_succ a b c d (n + 1)
    have e3 := cubicNewtonKernel_succ_succ_succ a b c d n
    simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e2 e3 ⊢
    linear_combination C a * e1 + 2 * (C b + C c * X) * e2 + 3 * C d * X * e3

/-- **Derivative identity** (issue #2310, (2)): `C'_{m+2} = (m + 2) H_m`. -/
theorem derivative_cubicNewtonSum (a b c d : ℝ) (m : ℕ) :
    derivative (cubicNewtonSum a b c d (m + 2)) =
      C ((m : ℝ) + 2) * cubicNewtonKernel a b c d m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [cubicNewtonSum, cubicNewtonKernel]
    | 1 =>
      simp [cubicNewtonSum, cubicNewtonKernel, derivative_pow, C_ofNat]
      ring
    | 2 =>
      simp [cubicNewtonSum, cubicNewtonKernel, derivative_pow, C_ofNat]
      ring
    | m + 3 =>
      have e0 := ih m (by lia)
      have e1 := ih (m + 1) (by lia)
      have e2 := ih (m + 2) (by lia)
      have haux := cubicNewtonSum_kernel_aux a b c d m
      have hrec := cubicNewtonSum_succ_succ_succ a b c d (m + 2)
      have hker := cubicNewtonKernel_succ_succ_succ a b c d m
      simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e2 haux hrec hker ⊢
      rw [hrec]
      simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul,
        zero_add, mul_one]
      rw [e0, e1, e2, hker]
      push_cast
      simp only [map_add, map_natCast, C_ofNat, map_one]
      linear_combination haux

/-- **Higher-derivative identity** (issue #2314, (6)): for `r ≥ 1`,
`∂_x ^ r C_{m+2r} = (m + 2 r) (r - 1)! [t ^ m] ((c + d t) / D) ^ r`. -/
theorem iterate_derivative_cubicNewtonSum (a b c d : ℝ) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    derivative^[r] (cubicNewtonSum a b c d (m + 2 * r)) =
      C (((m + 2 * r : ℕ) : ℝ) * ((r - 1) ! : ℝ)) *
        PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by lia⟩
  rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by ring, Function.iterate_succ_apply,
    derivative_cubicNewtonSum, iterate_derivative_C_mul]
  have h := coeff_iterate_coeffDeriv (cubicNewtonQuotient a b c d) k (m + 2 * k)
  rw [iterate_coeffDeriv_quotient, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel] at h
  rw [show cubicNewtonKernel a b c d (m + 2 * k) =
      PowerSeries.coeff (m + 2 * k) (cubicNewtonQuotient a b c d) from
    (PowerSeries.coeff_mk _ _).symm, ← h, ← mul_assoc, ← map_mul]
  congr 2
  push_cast
  simp

/-! ### All positive convolution powers -/

private lemma exists_Icc_of_Iio {p : ℝ[X]} (h : IsRealRootedIn (Iio 0) p) :
    ∃ L U : ℝ, U < 0 ∧ IsRealRootedIn (Icc L U) p := by
  classical
  by_cases hS : p.roots.toFinset.Nonempty
  · refine ⟨p.roots.toFinset.min' hS, p.roots.toFinset.max' hS,
      h.mem_of_mem_roots (Multiset.mem_toFinset.mp (Finset.max'_mem _ hS)), h.1, h.2.1,
      fun r hr => ⟨Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hr),
        Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hr)⟩⟩
  · exact ⟨-1, -1, by norm_num, h.1, h.2.1,
      fun r hr => absurd ⟨r, Multiset.mem_toFinset.mpr hr⟩ hS⟩

private lemma iterate_derivative_simple {p : ℝ[X]} {r : ℕ} (hr : r ≤ p.natDegree)
    (hroot : IsRealRootedIn (Iio 0) p) (hs : HasSimpleRoots p) (hnn : HasNonnegCoeffs p) :
    (derivative^[r] p).natDegree = p.natDegree - r ∧
      IsRealRootedIn (Iio 0) (derivative^[r] p) ∧ HasSimpleRoots (derivative^[r] p) ∧
        HasNonnegCoeffs (derivative^[r] p) := by
  obtain ⟨L, U, hU, hIcc⟩ := exists_Icc_of_Iio hroot
  have hrooted (k : ℕ) (hk : k ≤ p.natDegree) : IsRealRootedIn (Icc L U) (derivative^[k] p) :=
    hIcc.iterate_derivative_Icc hk
  refine ⟨natDegree_iterate_derivative_eq_sub hroot.ne_zero hr,
    (hrooted r hr).mono fun x hx => hx.2.trans_lt hU, ?_, ?_⟩
  · induction r with
    | zero => simpa using hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (ih (by lia)).derivative_of_splits (hrooted k (by lia)).splits ?_
      rw [natDegree_iterate_derivative_eq_sub hroot.ne_zero (by lia)]
      lia
  · clear hr
    induction r with
    | zero => simpa using hnn
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.derivative

/-- **All positive convolution powers** (issue #2314, (1)).  Under the parameter conditions of
`cubicNewtonSum_roots`, for every `r ≥ 1` and `m`, the coefficient
`[t ^ m] ((c + d t) / D(x, t)) ^ r` has degree `⌊m / 2⌋`, nonnegative coefficients, and simple
negative real roots; in particular it is nonzero. -/
theorem cubicNewtonQuotient_pow_coeff_roots {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hcond : b * d ≤ a ^ 2 * d + a ^ 3 * c) {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) :
    (PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r)).natDegree = m / 2 ∧
      IsRealRootedIn (Iio 0) (PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r)) ∧
        HasSimpleRoots (PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r)) ∧
          HasNonnegCoeffs (PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r)) := by
  obtain ⟨hdeg, hroot, hs, hnn⟩ := cubicNewtonSum_roots ha hb hc hd hcond (m + 2 * r)
  have hdeg' : (m + 2 * r) / 2 = m / 2 + r := by lia
  obtain ⟨hdeg₁, hroot₁, hs₁, hnn₁⟩ :=
    iterate_derivative_simple (r := r) (by lia) hroot hs hnn
  rw [iterate_derivative_cubicNewtonSum a b c d hr m] at hdeg₁ hroot₁ hs₁ hnn₁
  set κ : ℝ := ((m + 2 * r : ℕ) : ℝ) * ((r - 1) ! : ℝ) with hκ
  have hκ0 : 0 < κ := by
    have : 0 < m + 2 * r := by lia
    positivity
  set q := PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r)
  have hq : q = C κ⁻¹ * (C κ * q) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ0.ne', map_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul hκ0.ne'] at hdeg₁
    lia
  · rw [hq]; exact hroot₁.C_mul (inv_ne_zero hκ0.ne')
  · rw [hq]; exact hs₁.C_mul (inv_ne_zero hκ0.ne')
  · rw [hq]; exact hasNonnegCoeffs_C_mul (inv_nonneg.mpr hκ0.le) hnn₁

/-- Consequently every coefficient `[t ^ m] ((c + d t) / D(x, t)) ^ r`, `r ≥ 1`, is a
Pólya-frequency polynomial (issue #2310, (8)). -/
theorem cubicNewtonQuotient_pow_coeff_isPF {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hcond : b * d ≤ a ^ 2 * d + a ^ 3 * c) {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) : IsPFPolynomial (PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r)) :=
  have h := cubicNewtonQuotient_pow_coeff_roots ha hb hc hd hcond hr m
  IsPFPolynomial.of_realRooted_nonneg h.2.2.2 h.2.1.splits

end RealRooted
