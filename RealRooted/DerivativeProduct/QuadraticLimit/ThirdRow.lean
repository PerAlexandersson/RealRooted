module

public import RealRooted.DerivativeProduct.QuadraticLimit
public import RealRooted.RootLocation.Basic
public import RealRooted.SimpleRoots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic
import RealRooted.Basic.Coefficients
import RealRooted.CriticalValueContinuation
import RealRooted.Derivative.Algebra
import RealRooted.MaWang.CriticalSign
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.RootLocation.Derivative

/-!
# Simple roots of the limiting cubic image

The quartic limit has roots in `[-1,0]`. Its derivative has three simple interior roots;
the strict critical-sign theorem gives four simple roots of the remaining quartic factor
of the sextic limit. Source: unpublished manuscript,
[RealRooted #2376](https://github.com/PerAlexandersson/RealRooted/issues/2376).
-/

public section

open Polynomial Set

namespace RealRooted.QuadraticProduct

/-- The limiting quadratic image is rooted in the diamond interval throughout the sharp range. -/
theorem row_one_isRealRootedIn {c : ℝ} (hc : (2 * c - 1) ^ 2 ≤ 3 / 2) :
    IsRealRootedIn (Icc (-1) 0) (row (2 * c - 1) 1) := by
  refine IsRealRootedIn.iff_isRoot.mpr
    ⟨row_ne_zero _ _, (row_one_splits_iff _).mpr hc, ?_⟩
  intro x hx
  have hq : x * (x + 1) * (3 * x ^ 2 + (4 * c + 1) * x + 2 * c ^ 2) = 0 := by
    have he := hx
    rw [row_one, IsRoot.def] at he
    simp only [eval_mul, eval_X, eval_add, eval_one, eval_pow, eval_C] at he
    nlinarith only [he]
  have hlo : 0 < 4 * c + 1 := by nlinarith
  have hhi : 4 * c - 5 < 0 := by nlinarith
  rcases mul_eq_zero.mp hq with hw | hq
  · rcases mul_eq_zero.mp hw with hx | hx <;> constructor <;> linarith
  · constructor
    · by_contra h
      have hx : x + 1 < 0 := by simp only [not_le] at h; linarith
      have hm := mul_pos_of_neg_of_neg hhi hx
      nlinarith [sq_nonneg (x + 1), sq_nonneg (c - 1)]
    · by_contra h
      have hx : 0 < x := lt_of_not_ge h
      have hm := mul_pos hlo hx
      nlinarith [sq_nonneg x, sq_nonneg c]

/-- The three critical points of the quadratic limit lie strictly inside the diamond interval. -/
theorem derivative_row_one_isRealRootedIn {c : ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h0 : c ≠ 0) (h1 : c ≠ 1) :
    IsRealRootedIn (Ioo (-1) 0) (row (2 * c - 1) 1).derivative := by
  have hd := (row_one_isRealRootedIn hc.le).iterate_derivative_Icc
    (r := 1) (by rw [(row_natDegree_leadingCoeff _ _).1]; norm_num)
  simp only [Function.iterate_one] at hd
  refine ⟨hd.ne_zero, hd.splits, ?_⟩
  intro x hx
  have hr := hd.mem_of_mem_roots hx
  have he : (row (2 * c - 1) 1).derivative.eval x = 0 := isRoot_of_mem_roots hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num [row_one, derivative_mul, derivative_pow] at he
    exact h0 (by nlinarith [sq_nonneg c])
  have hx1 : x ≠ -1 := by
    rintro rfl
    norm_num [row_one, derivative_mul, derivative_pow] at he
    exact h1 (by nlinarith [sq_nonneg (c - 1)])
  exact ⟨lt_of_le_of_ne hr.1 hx1.symm, lt_of_le_of_ne hr.2 hx0⟩

/-- The limiting cubic image has six simple real roots in the strict parameter range,
including the regimes in which one root is exterior to the diamond interval. -/
theorem row_two_hasSimpleRoots {c : ℝ} (hc : (2 * c - 1) ^ 2 < 3 / 2)
    (h0 : c ≠ 0) (h1 : c ≠ 1) : HasSimpleRoots (row (2 * c - 1) 2) := by
  let p := (row (2 * c - 1) 1).derivative
  let R : ℝ[X] := 2 * (X + C c) * p + X * (X + 1) * p.derivative
  have hp := derivative_row_one_isRealRootedIn hc h0 h1
  obtain ⟨hd, hl⟩ := row_natDegree_leadingCoeff (2 * c - 1) 1
  have hs : HasSimpleRoots p :=
    (row_one_hasSimpleRoots hc (by intro h; apply h0; linarith)
      (by intro h; apply h1; linarith)).derivative_of_splits
      (row_one_isRealRootedIn hc.le).splits (by rw [hd]; norm_num)
  have hpd : p.natDegree = 3 := by unfold p; rw [natDegree_derivative, hd]
  have hpp : 0 < p.leadingCoeff := by
    unfold p
    rw [leadingCoeff_derivative, hl, hd]
    norm_num
  have heR : (C 1 * X + C 1 * X ^ 2) * p.derivative +
      (C (2 * c) + C 2 * X) * p + 0 = R := by
    simp only [C_1, one_mul, add_zero, map_mul, C_ofNat, R]
    ring
  have hdeg := natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
    p 0 1 1 (2 * c) 2 (by simp) (by positivity)
  rw [heR, hpd] at hdeg
  have hRp : 0 < R.leadingCoeff := by rw [hdeg.2]; positivity
  have hsign (x : ℝ) (hx : p.IsRoot x) : R.eval x * p.derivative.eval x < 0 := by
    obtain ⟨hl, hr⟩ := hp.mem_of_isRoot hx
    have hw : x * (x + 1) < 0 := mul_neg_of_neg_of_pos hr (by linarith)
    have he : p.eval x = 0 := hx
    simpa [R, he, mul_assoc, sq] using
      mul_neg_of_neg_of_pos hw (sq_pos_of_ne_zero (hs.eval_derivative_ne_zero hx))
  obtain ⟨-, -, -, -, hR, -⟩ := strictInterl_package_of_eval_mul_derivative_neg_succ
    hp.splits hpp hRp hpd hdeg.1 hsign
  have heq : row (2 * c - 1) 2 = X * (X + 1) * R := by
    change differential (2 * c - 1) (row (2 * c - 1) 1) = _
    simp only [differential, R, p, map_add, map_sub, map_mul, C_1, map_ofNat]
    ring
  have hX : (X * (X + 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (by simpa using X_add_C_ne_zero (1 : ℝ))
  have hn := mul_ne_zero hX hR.ne_zero
  rw [heq]
  apply HasSimpleRoots.of_roots_nodup hn
  rw [roots_mul hn, roots_mul hX, roots_X, ← C_1, roots_X_add_C]
  refine Multiset.nodup_add.mpr ⟨by norm_num, hR.roots_nodup, ?_⟩
  rw [Multiset.disjoint_left]
  intro x hx hr
  have he : R.eval x = 0 := isRoot_of_mem_roots hr
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · have hn : p.eval 0 ≠ 0 := fun h => (lt_irrefl _) (hp.mem_of_isRoot h).2
    simp [R, h0, hn] at he
  · have hn : p.eval (-1) ≠ 0 := fun h => (lt_irrefl _) (hp.mem_of_isRoot h).1
    simp [R, hn, show -1 + c ≠ 0 by intro h; apply h1; linarith] at he

end RealRooted.QuadraticProduct
