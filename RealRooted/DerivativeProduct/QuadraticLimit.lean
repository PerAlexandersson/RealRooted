module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import Mathlib.Topology.Order.Real
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.QuadraticRoot
import RealRooted.CriticalValueContinuation
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerSourceBounds
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.IntervalClosure
import Mathlib.Topology.Order.Bornology
import RealRooted.Wronskian.Algebra
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Quadratic kernels and their small-parameter differential limit

We use the normalization of the unpublished manuscript in
[RealRooted #2376](https://github.com/PerAlexandersson/RealRooted/issues/2376).
The row with index `n` below is the manuscript's `Q_{n+1}`.
-/

@[expose] public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted.QuadraticProduct

/-- The quadratic kernel `(x+c)²`. -/
def kernel (c : ℝ) : ℝ[X] := (X + C c) ^ 2

/-- The differential operator `D(D+a)`, where `D = x(x+1)∂x`. -/
def differential (a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (X * (X + 1)) ^ 2 * p.derivative.derivative +
    X * (X + 1) * (2 * X + C (1 + a)) * p.derivative

/-- The orbit starting at `(x+(a+1)/2)²`; index `n` represents `Q_{n+1}`. -/
def row (a : ℝ) : ℕ → ℝ[X]
  | 0 => kernel ((a + 1) / 2)
  | n + 1 => differential a (row a n)

/-- The quadratic kernel is monic of degree two. -/
theorem kernel_monic_natDegree (c : ℝ) : (kernel c).Monic ∧ (kernel c).natDegree = 2 := by
  exact ⟨(monic_X_add_C c).pow 2, by simp [kernel]⟩

/-- Expanding multiplication by a quadratic leaves only its first two derivatives. -/
theorem betaProduct_kernel_sub_C (β c t : ℝ) (p : ℝ[X]) :
    betaProduct β (kernel c - C t) p = (kernel c - C t) * p +
      C (2 / β) * (X * (X + 1)) * (X + C c) * p.derivative +
        C (1 / (β * (β + 1))) * (X * (X + 1)) ^ 2 * p.derivative.derivative := by
  have hd : (kernel c - C t).natDegree < 3 := by
    rw [natDegree_sub_C, (kernel_monic_natDegree c).2]
    norm_num
  rw [betaProduct, derivProduct_eq_sum_range hd]
  apply Polynomial.funext
  intro x
  norm_num [Finset.sum_range_succ, Function.iterate_succ_apply, kernel,
    betaCoeff, ascPochhammer_succ_eval, derivative_pow, derivative_mul,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem firstOrder_degree (a : ℝ) {p : ℝ[X]} (hd : p.natDegree ≠ 0) :
    (X * (X + 1) * p.derivative + C a * p).natDegree = p.natDegree + 1 ∧
      (X * (X + 1) * p.derivative + C a * p).leadingCoeff =
        p.natDegree * p.leadingCoeff := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)
  have h := natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
    p 0 1 1 a 0 (by simp) (by
      simpa only [one_mul, add_zero] using
        mul_ne_zero (Nat.cast_ne_zero.mpr hd) (leadingCoeff_ne_zero.mpr hp))
  have heq : (C (1 : ℝ) * X + C 1 * X ^ 2) * p.derivative +
      (C a + C 0 * X) * p + 0 = X * (X + 1) * p.derivative + C a * p := by
    simp only [C_1, map_zero, zero_mul, add_zero, one_mul]
    ring
  simpa only [heq, one_mul, add_zero] using h

/-- On a nonconstant polynomial, `D(D+a)` raises degree by two with positive top multiplier. -/
theorem differential_natDegree_leadingCoeff (a : ℝ) {p : ℝ[X]} (hd : p.natDegree ≠ 0) :
    (differential a p).natDegree = p.natDegree + 2 ∧
      (differential a p).leadingCoeff =
        p.natDegree * (p.natDegree + 1) * p.leadingCoeff := by
  have h₁ := firstOrder_degree a hd
  have h₂ := firstOrder_degree 0 (p := X * (X + 1) * p.derivative + C a * p)
    (by rw [h₁.1]; lia)
  have heq : X * (X + 1) *
      (X * (X + 1) * p.derivative + C a * p).derivative +
        C 0 * (X * (X + 1) * p.derivative + C a * p) = differential a p := by
    simp only [differential, derivative_mul, derivative_X, derivative_one,
      derivative_C, map_zero, zero_mul, add_zero, one_mul, mul_one, map_add, C_1]
    ring
  rw [heq, h₁.1, h₁.2] at h₂
  constructor
  · simpa only [Nat.add_assoc] using h₂.1
  · push_cast at h₂
    rw [h₂.2]
    ring

/-- The exact degree and factorial leading coefficient of every row. -/
theorem row_natDegree_leadingCoeff (a : ℝ) (n : ℕ) :
    (row a n).natDegree = 2 * (n + 1) ∧
      (row a n).leadingCoeff = ((2 * n + 1).factorial : ℝ) := by
  induction n with
  | zero =>
    simpa only [row, Nat.zero_add, Nat.mul_zero, Nat.factorial_one, Nat.cast_one,
      mul_one] using ⟨(kernel_monic_natDegree ((a + 1) / 2)).2,
        (kernel_monic_natDegree ((a + 1) / 2)).1.leadingCoeff⟩
  | succ n ih =>
    have h := differential_natDegree_leadingCoeff a (by rw [ih.1]; lia)
    change (differential a (row a n)).natDegree = _ ∧
      (differential a (row a n)).leadingCoeff = _
    refine ⟨by rw [h.1, ih.1]; ring, ?_⟩
    have hfac : ((2 * (n + 1) + 1).factorial : ℝ) =
        (2 * (n + 1) + 1) * (2 * (n + 1)) * ((2 * n + 1).factorial : ℝ) := by
      conv_lhs =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by lia,
          Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [h.2, ih.1, ih.2, hfac]
    push_cast
    ring

/-- No row of the orbit vanishes, at any real parameter. -/
theorem row_ne_zero (a : ℝ) (n : ℕ) : row a n ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [(row_natDegree_leadingCoeff a n).1]; lia)

/-- The second row factors into the diamond weight and a quadratic. -/
theorem row_one (a : ℝ) :
    row a 1 = X * (X + 1) *
      (C 6 * X ^ 2 + C (6 + 4 * a) * X + C ((a + 1) ^ 2)) := by
  apply Polynomial.funext
  intro x
  norm_num [row, differential, kernel, derivative_pow, derivative_mul]
  ring

/-- The second row splits exactly on the claimed sharp all-row parameter range. -/
theorem row_one_splits_iff (a : ℝ) : (row a 1).Splits ↔ a ^ 2 ≤ 3 / 2 := by
  have hw : (X * (X + 1) : ℝ[X]).Splits :=
    Splits.X.mul (Splits.of_natDegree_le_one (by compute_degree))
  rw [row_one, splits_mul_iff_right
    (mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)) hw,
    quadraticPoly_splits_iff_le (by norm_num : (0 : ℝ) < 6)]
  constructor <;> intro h <;> nlinarith

/-- All-row real-rootedness forces the sharp parameter inequality already at row two. -/
theorem sq_le_of_forall_row_splits {a : ℝ} (h : ∀ n, (row a n).Splits) :
    a ^ 2 ≤ 3 / 2 :=
  (row_one_splits_iff a).mp (h 1)

/-- The second row has simple roots in the strict parameter range, except at `a = ±1`. -/
theorem row_one_hasSimpleRoots {a : ℝ} (ha : a ^ 2 < 3 / 2)
    (hm : a ≠ -1) (hp : a ≠ 1) : HasSimpleRoots (row a 1) := by
  have hne := row_ne_zero a 1
  intro x hx
  have hder : (row a 1).derivative.eval x ≠ 0 := by
    intro hd
    have hx' : x * (x + 1) * (6 * x ^ 2 + (6 + 4 * a) * x + (a + 1) ^ 2) = 0 := by
      simpa only [row_one, IsRoot.def, eval_mul, eval_add, eval_pow, eval_X, eval_C,
        eval_one] using hx
    have hd' : (2 * x + 1) * (6 * x ^ 2 + (6 + 4 * a) * x + (a + 1) ^ 2) +
        x * (x + 1) * (12 * x + 6 + 4 * a) = 0 := by
      have heq : (row a 1).derivative.eval x =
          (2 * x + 1) * (6 * x ^ 2 + (6 + 4 * a) * x + (a + 1) ^ 2) +
            x * (x + 1) * (12 * x + 6 + 4 * a) := by
        rw [row_one]
        norm_num [derivative_mul, derivative_pow]
        ring
      rwa [heq] at hd
    rcases mul_eq_zero.mp hx' with h | hq
    · rcases mul_eq_zero.mp h with h | h
      · subst x
        exact hm (by nlinarith [sq_nonneg (a + 1)])
      · have : x = -1 := by linarith
        subst x
        exact hp (by nlinarith [sq_nonneg (a - 1)])
    · have hxx : x * (x + 1) ≠ 0 := by
        intro h
        rcases mul_eq_zero.mp h with h | h
        · subst x
          exact hm (by nlinarith [sq_nonneg (a + 1)])
        · have : x = -1 := by linarith
          subst x
          exact hp (by nlinarith [sq_nonneg (a - 1)])
      have hlin : 12 * x + 6 + 4 * a = 0 := by
        rw [hq, mul_zero, zero_add] at hd'
        exact (mul_eq_zero.mp hd').resolve_left hxx
      nlinarith [sq_nonneg (6 * x + 3 + 2 * a)]
  have hpos := (rootMultiplicity_pos hne).mpr hx
  have hle : (row a 1).rootMultiplicity x ≤ 1 := by
    by_contra h
    have hmult : 1 < (row a 1).rootMultiplicity x := by lia
    exact hder ((one_lt_rootMultiplicity_iff_isRoot hne).mp hmult).2
  lia

/-- A nonsingular continuation of the scaled square at `β = 0`. -/
def scaledSquare (β a : ℝ) : ℝ[X] :=
  C β * kernel ((a + 1) / 2) ^ 2 +
    4 * (X * (X + 1)) * kernel ((a + 1) / 2) +
      C (2 / (β + 1)) * (X * (X + 1)) ^ 2

/-- At parameter zero the scaled square is exactly the second differential row. -/
theorem scaledSquare_zero (a : ℝ) : scaledSquare 0 a = row a 1 := by
  rw [row_one]
  apply Polynomial.funext
  intro x
  norm_num [scaledSquare, kernel]
  ring

/-- At a positive parameter the continuation equals `β` times the product square. -/
theorem scaledSquare_eq {β : ℝ} (hβ : β ≠ 0) (a : ℝ) :
    scaledSquare β a = C β *
      betaProduct β (kernel ((a + 1) / 2)) (kernel ((a + 1) / 2)) := by
  have heq := betaProduct_kernel_sub_C β ((a + 1) / 2) 0 (kernel ((a + 1) / 2))
  simp only [map_zero, sub_zero] at heq
  rw [heq]
  apply Polynomial.funext
  intro x
  norm_num [scaledSquare, kernel, derivative_pow, derivative_mul]
  field_simp
  ring

/-- All sufficiently small positive parameters pass the quadratic square test throughout
the strict discriminant range, excluding the two endpoint-degenerate kernels. -/
theorem eventually_scaledSquare_splits {a : ℝ} (ha : a ^ 2 < 3 / 2)
    (hm : a ≠ -1) (hp : a ≠ 1) :
    ∀ᶠ β : ℝ in 𝓝 0, (scaledSquare β a).Splits := by
  have hbound (β : ℝ) : (scaledSquare β a).natDegree ≤ 4 := by
    unfold scaledSquare kernel
    compute_degree
  have hcoeff : ContinuousAt (fun β : ℝ => (scaledSquare β a).coeff 4) 0 := by
    simp only [scaledSquare, coeff_add, coeff_C_mul]
    fun_prop (disch := norm_num)
  have htop : (scaledSquare 0 a).coeff 4 ≠ 0 := by
    rw [scaledSquare_zero, show 4 = 2 * (1 + 1) by norm_num,
      ← (row_natDegree_leadingCoeff a 1).1, coeff_natDegree,
      (row_natDegree_leadingCoeff a 1).2]
    norm_num
  have hdeg : ∀ᶠ β : ℝ in 𝓝 0, (scaledSquare β a).natDegree = 4 := by
    filter_upwards [hcoeff.eventually_ne htop] with β hβ
    exact natDegree_eq_of_le_of_coeff_ne_zero (hbound β) hβ
  obtain ⟨_, _, h⟩ := exists_eventually_polynomial_root_branches
    (fun β => scaledSquare β a) (by norm_num : 4 ≠ 0) hdeg
    (by rw [scaledSquare_zero]; exact (row_one_splits_iff a).mpr ha.le)
    (by rw [scaledSquare_zero]; exact row_one_hasSimpleRoots ha hm hp) (by
      intro x _
      simp only [scaledSquare, kernel, eval_add, eval_mul, eval_C, eval_pow, eval_X,
        eval_ofNat, eval_one]
      fun_prop (disch := norm_num))
  exact h.mono fun _ hβ => hβ.1

/-- Scaled multiplication by the seed, continued to parameter zero. -/
def scaledStep (β a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C β * (kernel ((a + 1) / 2) * p) +
    2 * (X * (X + 1)) * (X + C ((a + 1) / 2)) * p.derivative +
      C (1 / (β + 1)) * ((X * (X + 1)) ^ 2 * p.derivative.derivative)

/-- The continued scaled product-power orbit. -/
def scaledRow (β a : ℝ) : ℕ → ℝ[X]
  | 0 => kernel ((a + 1) / 2)
  | n + 1 => scaledStep β a (scaledRow β a n)

/-- The continued step agrees with scaled generalized-diamond multiplication. -/
theorem scaledStep_eq {β : ℝ} (hβ : β ≠ 0) (a : ℝ) (p : ℝ[X]) :
    scaledStep β a p = C β * betaProduct β (kernel ((a + 1) / 2)) p := by
  have heq := betaProduct_kernel_sub_C β ((a + 1) / 2) 0 p
  simp only [map_zero, sub_zero] at heq
  rw [heq]
  apply Polynomial.funext
  intro x
  norm_num [scaledStep]
  field_simp

/-- At parameter zero the continued step is `D(D+a)`. -/
theorem scaledStep_zero (a : ℝ) (p : ℝ[X]) : scaledStep 0 a p = differential a p := by
  apply Polynomial.funext
  intro x
  norm_num [scaledStep, differential]
  ring

/-- The continued orbit specializes to the differential orbit. -/
theorem scaledRow_zero (a : ℝ) (n : ℕ) : scaledRow 0 a n = row a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scaledRow, ih, scaledStep_zero]; rfl

/-- Positive-parameter continued rows are scalar multiples of genuine product powers. -/
theorem scaledRow_eq {β : ℝ} (hβ : β ≠ 0) (a : ℝ) (n : ℕ) :
    scaledRow β a n = C (β ^ n) * derivProductPow (X * (X + 1)) (betaCoeff β)
      (kernel ((a + 1) / 2)) (n + 1) := by
  induction n with
  | zero => simp [scaledRow]
  | succ n ih =>
    rw [scaledRow, scaledStep_eq hβ, ih, betaProduct_C_mul_right,
      derivProductPow_succ (n + 1)]
    change C β * (C (β ^ n) * betaProduct β _ _) = C (β ^ (n + 1)) * betaProduct β _ _
    rw [pow_succ, map_mul]
    ring

/-- The scaled positive-parameter rows have the same degree as their differential limits. -/
theorem scaledRow_natDegree {β : ℝ} (hβ : 0 < β) (a : ℝ) (n : ℕ) :
    (scaledRow β a n).natDegree = 2 * (n + 1) := by
  rw [scaledRow_eq hβ.ne', natDegree_C_mul (pow_ne_zero n hβ.ne'),
    natDegree_derivProductPow natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero β)
      (betaCoeff_nonneg hβ) (kernel_monic_natDegree _).1.ne_zero,
    (kernel_monic_natDegree _).2, mul_comm]

private theorem continuousAt_coeff_mul {f g : ℝ → ℝ[X]} {t : ℝ}
    (hf : ∀ k, ContinuousAt (fun u => (f u).coeff k) t)
    (hg : ∀ k, ContinuousAt (fun u => (g u).coeff k) t) (k : ℕ) :
    ContinuousAt (fun u => (f u * g u).coeff k) t := by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun i _ => (hf i.1).mul (hg i.2)

/-- Each coefficient of a continued row is continuous at parameter zero. -/
theorem continuousAt_coeff_scaledRow (a : ℝ) (n k : ℕ) :
    ContinuousAt (fun β => (scaledRow β a n).coeff k) 0 := by
  induction n generalizing k with
  | zero => exact continuousAt_const
  | succ n ih =>
    have hd (j : ℕ) : ContinuousAt (fun β => (scaledRow β a n).derivative.coeff j) 0 := by
      simp only [coeff_derivative]
      exact (ih (j + 1)).mul_const _
    have hdd (j : ℕ) :
        ContinuousAt (fun β => (scaledRow β a n).derivative.derivative.coeff j) 0 := by
      simp only [coeff_derivative]
      exact ((ih (j + 1 + 1)).mul_const _).mul_const _
    change ContinuousAt (fun β => (scaledStep β a (scaledRow β a n)).coeff k) 0
    simp only [scaledStep, coeff_add, coeff_C_mul]
    exact ((continuousAt_id.mul
      (continuousAt_coeff_mul (fun _ => continuousAt_const) ih k)).add
      (continuousAt_coeff_mul (fun _ => continuousAt_const) hd k)).add
      ((continuousAt_const.div (continuousAt_id.add_const 1) (by norm_num)).mul
        (continuousAt_coeff_mul (fun _ => continuousAt_const) hdd k))

private theorem splits_of_coeff_tendsto {p : ℕ → ℝ[X]} {q : ℝ[X]} {N : ℕ}
    (hq : q ≠ 0) (hdeg : ∀ n, (p n).natDegree ≤ N) (hs : ∀ n, (p n).Splits)
    (hcoeff : ∀ k, Tendsto (fun n => (p n).coeff k) atTop (𝓝 (q.coeff k)))
    (hqdeg : q.natDegree ≤ N) : q.Splits := by
  apply (Polynomial.eq_zero_or_splits_of_tendsto_eval_of_natDegree_le hdeg
    (fun n => Or.inr (hs n)) ?_).resolve_left hq
  intro z
  have heval (r : ℝ[X]) (hr : r.natDegree ≤ N) :
      (r.map Complex.ofRealHom).eval z =
        ∑ k ∈ Finset.range (N + 1), (r.coeff k : ℂ) * z ^ k := by
    rw [eval_eq_sum_range' (n := N + 1) (by
      rw [natDegree_map_eq_of_injective Complex.ofRealHom.injective]
      exact Nat.lt_succ_of_le hr)]
    simp only [coeff_map, Complex.ofRealHom_eq_coe]
  simp only [heval _ (hdeg _), heval _ hqdeg]
  exact tendsto_finsetSum _ fun k _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hcoeff k)).mul_const _

/-- Every differential row splits in the strict parameter range away from `a = ±1`. -/
theorem row_splits_of_sq_lt {a : ℝ} (ha : a ^ 2 < 3 / 2) (hm : a ≠ -1) (hp : a ≠ 1)
    (n : ℕ) : (row a n).Splits := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_scaledSquare_splits ha hm hp)
  let ε : ℕ → ℝ := fun m => min δ 1 / (m + 2)
  have hepos (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hsmall (m : ℕ) : ε m < δ := by
    have hmin : min δ 1 ≤ δ := min_le_left _ _
    have hm : (1 : ℝ) < m + 2 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    exact (div_lt_self (lt_min hδ zero_lt_one) hm).trans_le hmin
  have helim : Tendsto ε atTop (𝓝 0) := by
    have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)
    simpa only [ε, Nat.cast_add, Nat.cast_ofNat, mul_zero, mul_one_div, Function.comp_def] using
      ht.const_mul (min δ 1)
  have hsplit (m : ℕ) : (scaledRow (ε m) a n).Splits := by
    have hsq := hball (show ε m ∈ Metric.ball (0 : ℝ) δ by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hepos m)] using hsmall m)
    change (scaledSquare (ε m) a).Splits at hsq
    rw [scaledSquare_eq (hepos m).ne'] at hsq
    have hsq' : (betaProduct (ε m) (kernel ((a + 1) / 2))
        (kernel ((a + 1) / 2))).Splits := hsq.of_dvd (mul_ne_zero (C_ne_zero.mpr (hepos m).ne')
          (derivProduct_ne_zero natDegree_X_mul_X_add_one_le
            (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
            (betaCoeff_zero _) (betaCoeff_nonneg (hepos m))
            (kernel_monic_natDegree _).1.ne_zero (kernel_monic_natDegree _).1.ne_zero))
          (dvd_mul_left _ _)
    have hc : assocCoeff (ε m)⁻¹ 1 = betaCoeff (ε m) := by
      funext k
      rw [assocCoeff_one_eq_betaCoeff (inv_pos.mpr (hepos m)), inv_inv]
    have hall := (forall_isRealRootedIn_derivProductPow_iff (inv_pos.mpr (hepos m))
      natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (kernel_monic_natDegree _).1.ne_zero).mpr
      ⟨(Splits.of_natDegree_le_one (by simp)).pow 2, by
        simpa only [assocProduct, coeff_two_X_mul_X_add_one, hc, betaProduct] using hsq'⟩
    rw [scaledRow_eq (hepos m).ne']
    have hpow : (derivProductPow (X * (X + 1)) (betaCoeff (ε m))
        (kernel ((a + 1) / 2)) (n + 1)).Splits := by
      simpa only [coeff_two_X_mul_X_add_one, hc] using (hall (n + 1)).splits
    exact hpow.C_mul _
  apply splits_of_coeff_tendsto (row_ne_zero a n)
    (fun m => (scaledRow_natDegree (hepos m) a n).le) hsplit
    (fun k => ?_) (row_natDegree_leadingCoeff a n).1.le
  simpa only [scaledRow_zero, Function.comp_def] using
    (continuousAt_coeff_scaledRow a n k).tendsto.comp helim

/-- Every coefficient of a differential row depends continuously on the parameter. -/
theorem continuous_coeff_row (n k : ℕ) : Continuous (fun a => (row a n).coeff k) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  induction n generalizing k with
  | zero =>
    have hseed (j : ℕ) :
        ContinuousAt (fun a : ℝ => (X + C ((a + 1) / 2)).coeff j) t := by
      simp only [coeff_add, coeff_C]
      split_ifs <;> fun_prop
    simpa only [row, kernel, pow_two] using continuousAt_coeff_mul hseed hseed k
  | succ n ih =>
    have hd (j : ℕ) : ContinuousAt (fun a => (row a n).derivative.coeff j) t := by
      simp only [coeff_derivative]
      exact (ih (j + 1)).mul_const _
    have hdd (j : ℕ) : ContinuousAt (fun a => (row a n).derivative.derivative.coeff j) t := by
      simp only [coeff_derivative]
      exact ((ih (j + 1 + 1)).mul_const _).mul_const _
    have hlin (j : ℕ) : ContinuousAt (fun a : ℝ => (2 * X + C (1 + a)).coeff j) t := by
      simp only [coeff_add, coeff_C]
      split_ifs <;> fun_prop
    exact (continuousAt_coeff_mul (fun _ => continuousAt_const) hdd k).add
      (continuousAt_coeff_mul
        (continuousAt_coeff_mul (fun _ => continuousAt_const) hlin) hd k)

private theorem row_splits_of_parameter_limit {a : ℝ} (n : ℕ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 a)) (hs : ∀ m, (row (b m) n).Splits) :
    (row a n).Splits := by
  apply splits_of_coeff_tendsto (row_ne_zero a n)
    (fun m => (row_natDegree_leadingCoeff (b m) n).1.le) hs
    (fun k => (continuous_coeff_row n k).continuousAt.tendsto.comp hb)
    (row_natDegree_leadingCoeff a n).1.le

/-- The two endpoint-degenerate kernels also have split differential rows. -/
theorem row_splits_of_sq_eq_one {a : ℝ} (ha : a ^ 2 = 1) (n : ℕ) :
    (row a n).Splits := by
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have he (m : ℕ) : 0 < ε m ∧ ε m < 1 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    exact ⟨by dsimp [ε]; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have helim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hb : Tendsto (fun m => a * (1 - ε m)) atTop (𝓝 a) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub helim)
  apply row_splits_of_parameter_limit n hb
  intro m
  have hsq : (a * (1 - ε m)) ^ 2 < 1 := by
    rw [mul_pow, ha, one_mul]
    nlinarith [(he m).1, (he m).2]
  exact row_splits_of_sq_lt (by linarith) (by intro h; rw [h] at hsq; norm_num at hsq)
    (by intro h; rw [h] at hsq; norm_num at hsq) n

/-- Every row splits on both discriminant boundaries, including repeated roots. -/
theorem row_splits_of_sq_eq_three_halves {a : ℝ} (ha : a ^ 2 = 3 / 2) (n : ℕ) :
    (row a n).Splits := by
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 10)
  have he (m : ℕ) : 0 < ε m ∧ ε m ≤ 1 / 10 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    exact ⟨by dsimp [ε]; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have helim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 10)
  have hb : Tendsto (fun m => a * (1 - ε m)) atTop (𝓝 a) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub helim)
  apply row_splits_of_parameter_limit n hb
  intro m
  have hsq : (a * (1 - ε m)) ^ 2 < 3 / 2 := by
    rw [mul_pow, ha]
    nlinarith [(he m).1, (he m).2]
  have hsqgt : 1 < (a * (1 - ε m)) ^ 2 := by
    rw [mul_pow, ha]
    nlinarith [(he m).1, (he m).2, sq_nonneg (ε m)]
  exact row_splits_of_sq_lt hsq (by intro h; rw [h] at hsqgt; norm_num at hsqgt)
    (by intro h; rw [h] at hsqgt; norm_num at hsqgt) n

/-- The sharp all-row classification, with no restriction excluding repeated-root parameters. -/
theorem forall_row_splits_iff (a : ℝ) :
    (∀ n, (row a n).Splits) ↔ a ^ 2 ≤ 3 / 2 := by
  refine ⟨sq_le_of_forall_row_splits, fun ha n => ?_⟩
  rcases ha.lt_or_eq with hlt | heq
  · by_cases hm : a = -1
    · exact row_splits_of_sq_eq_one (by rw [hm]; norm_num) n
    · by_cases hp : a = 1
      · exact row_splits_of_sq_eq_one (by rw [hp]; norm_num) n
      · exact row_splits_of_sq_lt hlt hm hp n
  · exact row_splits_of_sq_eq_three_halves heq n

/-- The all-row classification in the absolute-value formulation of the manuscript. -/
theorem forall_row_splits_iff_abs_le (a : ℝ) :
    (∀ n, (row a n).Splits) ↔ |a| ≤ Real.sqrt (3 / 2) := by
  rw [forall_row_splits_iff]
  refine ⟨Real.abs_le_sqrt, fun h => ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
    Real.sqrt_nonneg (3 / 2), abs_nonneg a, sq_abs a]

/-- The nonsingular scaled mixed square, with arbitrary source levels. -/
def scaledPair (β c r s : ℝ) : ℝ[X] :=
  C β * ((kernel c - C r) * (kernel c - C s)) +
    4 * (X * (X + 1)) * kernel c + C (2 / (β + 1)) * (X * (X + 1)) ^ 2

/-- The exact mixed quadratic identity used in the small-parameter classification. -/
theorem scaledPair_eq {β : ℝ} (hβ : β ≠ 0) (c r s : ℝ) :
    scaledPair β c r s = C β * betaProduct β (kernel c - C r) (kernel c - C s) := by
  rw [betaProduct_kernel_sub_C]
  apply Polynomial.funext
  intro x
  norm_num [scaledPair, kernel, derivative_pow, derivative_mul]
  field_simp
  ring

/-- The mixed quadratic limit is independent of both source levels. -/
theorem scaledPair_zero (c r s : ℝ) : scaledPair 0 c r s = row (2 * c - 1) 1 := by
  rw [row_one]
  apply Polynomial.funext
  intro x
  norm_num [scaledPair, kernel]
  ring

/-- The continued mixed square has degree at most four, even at parameter zero. -/
theorem scaledPair_natDegree_le (β c r s : ℝ) : (scaledPair β c r s).natDegree ≤ 4 := by
  unfold scaledPair kernel
  compute_degree

/-- Each coefficient of the mixed square is continuous at parameter zero. -/
theorem continuousAt_coeff_scaledPair (c r s : ℝ) (k : ℕ) :
    ContinuousAt (fun β => (scaledPair β c r s).coeff k) 0 := by
  simp only [scaledPair, coeff_add, coeff_C_mul]
  fun_prop (disch := norm_num)

/-- Preservation on all source degrees for one common sufficiently small positive parameter
range. No interval or closedness assumption on the source set is built into this predicate. -/
def SmallParameterPreserving (c : ℝ) (J : Set ℝ) : Prop :=
  ∃ δ > 0, ∀ β, 0 < β → β < δ → ∀ p : ℝ[X], IsRealRootedIn J p →
    (derivProductPowMap (X * (X + 1)) (betaCoeff β) (kernel c) p).Splits

/-- A passing linear source test forces the source level to be nonnegative. -/
theorem kernel_sub_C_splits_iff (c r : ℝ) : (kernel c - C r).Splits ↔ 0 ≤ r := by
  have heq : kernel c - C r = X ^ 2 + C (2 * c) * X + C (c ^ 2 - r) := by
    simp only [kernel, map_mul, map_ofNat, map_sub, map_pow]
    ring
  rw [heq, monicQuadraticPoly_splits_iff_discrim_nonneg]
  constructor <;> intro h <;> nlinarith

/-- Small-parameter preservation implies that every source value is nonnegative. -/
theorem SmallParameterPreserving.subset_nonneg {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) : J ⊆ Set.Ici 0 := by
  obtain ⟨δ, hδ, ht⟩ := h
  intro r hr
  have hs := ht (δ / 2) (by positivity) (half_lt_self hδ) (X - C r)
    (IsRealRootedIn.X_sub_C hr)
  rw [derivProductPowMap_X_sub_C (betaCoeff_zero _)] at hs
  exact (kernel_sub_C_splits_iff c r).mp hs

/-- A single positive parameter passing the square tests bounds the whole source set. -/
theorem SmallParameterPreserving.isBounded {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) : Bornology.IsBounded J := by
  obtain ⟨δ, hδ, ht⟩ := h
  have htests (r : ℝ) (hr : r ∈ J) :
      (betaProduct (δ / 2) (kernel c - C r) (kernel c - C r)).Splits := by
    have hs := ht (δ / 2) (by positivity) (half_lt_self hδ) ((X - C r) ^ 2)
      ((IsRealRootedIn.X_sub_C hr).pow 2)
    rw [pow_two, derivProductPowMap_X_sub_C_mul (betaCoeff_zero _),
      derivProductPowMap_X_sub_C (betaCoeff_zero _)] at hs
    exact hs
  have hb := source_subset_Icc_of_betaProduct_self_tests (by positivity : 0 < δ / 2)
    (by rw [(kernel_monic_natDegree c).2]; norm_num) htests
  exact (Metric.isBounded_Icc _ _).subset hb

/-- Small-parameter preservation on a nonempty source set forces the sharp quadratic
kernel discriminant condition. In particular no nonempty source set works outside it. -/
theorem SmallParameterPreserving.sq_le {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) (hJ : J.Nonempty) : (2 * c - 1) ^ 2 ≤ 3 / 2 := by
  obtain ⟨r, hr⟩ := hJ
  obtain ⟨δ, hδ, ht⟩ := h
  let ε : ℕ → ℝ := fun m => min δ 1 / (m + 2)
  have hepos (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hsmall (m : ℕ) : ε m < δ := by
    exact (div_lt_self (lt_min hδ zero_lt_one)
      (by have := Nat.cast_nonneg (α := ℝ) m; linarith)).trans_le (min_le_left _ _)
  have helim : Tendsto ε atTop (𝓝 0) := by
    have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa only [ε, Nat.cast_add, Nat.cast_ofNat, mul_zero, mul_one_div, Function.comp_def] using
      ht.const_mul (min δ 1)
  have hs (m : ℕ) : (scaledPair (ε m) c r r).Splits := by
    rw [scaledPair_eq (hepos m).ne']
    have hp := ht (ε m) (hepos m) (hsmall m) ((X - C r) ^ 2)
      ((IsRealRootedIn.X_sub_C hr).pow 2)
    rw [pow_two, derivProductPowMap_X_sub_C_mul (betaCoeff_zero _),
      derivProductPowMap_X_sub_C (betaCoeff_zero _)] at hp
    exact hp.C_mul _
  apply (row_one_splits_iff (2 * c - 1)).mp
  apply splits_of_coeff_tendsto (row_ne_zero (2 * c - 1) 1)
    (fun m => scaledPair_natDegree_le (ε m) c r r) hs (fun k => ?_)
    (by rw [(row_natDegree_leadingCoeff _ _).1])
  simpa only [scaledPair_zero, Function.comp_def] using
    (continuousAt_coeff_scaledPair c r r k).tendsto.comp helim

/-- The necessary kernel range in the exact endpoint notation of the classification table. -/
theorem SmallParameterPreserving.mem_parameter_interval {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) (hJ : J.Nonempty) :
    c ∈ Set.Icc ((2 - Real.sqrt 6) / 4) ((2 + Real.sqrt 6) / 4) := by
  have hc := h.sq_le hJ
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hspos := Real.sqrt_nonneg (6 : ℝ)
  constructor <;> nlinarith [sq_nonneg (4 * c - 2 + Real.sqrt 6),
    sq_nonneg (4 * c - 2 - Real.sqrt 6)]

/-- Square tests extracted from preservation, on a right neighborhood of parameter zero. -/
theorem SmallParameterPreserving.eventually_scaledPair_splits {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), (scaledPair β c r s).Splits := by
  obtain ⟨δ, hδ, ht⟩ := h
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with β hβ hsmall
  rw [scaledPair_eq (ne_of_gt hβ)]
  have hp := ht β hβ hsmall ((X - C r) * (X - C s))
    ((IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hs))
  rw [derivProductPowMap_X_sub_C_mul (betaCoeff_zero _),
    derivProductPowMap_X_sub_C (betaCoeff_zero _)] at hp
  exact hp.C_mul _

/-- The first correction term of a scaled square. -/
private def squareCorrection (β c r : ℝ) : ℝ[X] :=
  (kernel c - C r) ^ 2 - C (2 / (β + 1)) * (X * (X + 1)) ^ 2

private theorem scaledPair_eq_add_correction {β : ℝ} (hβ : β + 1 ≠ 0) (c r : ℝ) :
    scaledPair β c r r = scaledPair 0 c r r + C β * squareCorrection β c r := by
  apply Polynomial.funext
  intro x
  norm_num [scaledPair, squareCorrection]
  field_simp
  ring

/-- Laguerre's inequality at any double root of the limiting square imposes an exact
first-order sign condition on the source level. -/
theorem SmallParameterPreserving.double_root_inequality {c x : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) {r : ℝ} (hr : r ∈ J)
    (hx : (scaledPair 0 c r r).eval x = 0)
    (hd : (scaledPair 0 c r r).derivative.eval x = 0) :
    0 ≤ -(((kernel c).eval x - r) ^ 2 - 2 * (x * (x + 1)) ^ 2) *
      (scaledPair 0 c r r).derivative.derivative.eval x := by
  let F : ℝ → ℝ := fun β =>
    β * (squareCorrection β c r).derivative.eval x ^ 2 -
      (squareCorrection β c r).eval x *
        ((scaledPair 0 c r r).derivative.derivative.eval x +
          β * (squareCorrection β c r).derivative.derivative.eval x)
  have hcont : ContinuousAt F 0 := by
    dsimp [F, squareCorrection]
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_sub, eval_mul, eval_C, eval_pow]
    fun_prop (disch := norm_num)
  have hnn : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ F β := by
    filter_upwards [h.eventually_scaledPair_splits hr hr, self_mem_nhdsWithin]
      with β hs hβ
    have hb : 0 < β := hβ
    have hlag := laguerre_form_nonneg hs x
    rw [scaledPair_eq_add_correction (by linarith : β + 1 ≠ 0)] at hlag
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_add, eval_mul, eval_C, hx, hd, zero_add] at hlag
    change 0 ≤ F β
    dsimp [F]
    nlinarith [hlag]
  have hlim : 0 ≤ F 0 := ge_of_tendsto
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) hnn
  simpa only [F, squareCorrection, mul_zero, zero_mul, zero_sub, zero_add, eval_sub,
    eval_pow, eval_mul, eval_C, eval_X, eval_add, eval_one, div_one, add_zero, neg_mul] using hlim

/-- At the two degenerate kernels, every preserved source level must be zero. -/
theorem SmallParameterPreserving.subset_zero {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) (hc : c = 0 ∨ c = 1) : J ⊆ {0} := by
  intro r hr
  rcases hc with rfl | rfl
  · have hb := h.double_root_inequality (x := 0) hr (by norm_num [scaledPair, kernel])
      (by norm_num [scaledPair, kernel, derivative_mul, derivative_pow])
    norm_num [scaledPair, kernel, derivative_mul, derivative_pow] at hb
    simp only [Set.mem_singleton_iff]
    nlinarith [sq_nonneg r]
  · have hb := h.double_root_inequality (x := -1) hr (by norm_num [scaledPair, kernel])
      (by norm_num [scaledPair, kernel, derivative_mul, derivative_pow])
    norm_num [scaledPair, kernel, derivative_mul, derivative_pow] at hb
    simp only [Set.mem_singleton_iff]
    nlinarith [sq_nonneg r]

/-- The limiting mixed square at either discriminant boundary has an explicit double factor. -/
theorem scaledPair_zero_factor {c : ℝ} (hc : (2 * c - 1) ^ 2 = 3 / 2) (r s : ℝ) :
    scaledPair 0 c r s =
      6 * (X * (X + 1)) * (X - C (-(4 * c + 1) / 6)) ^ 2 := by
  have hconst : 2 * c ^ 2 = 3 * (-(4 * c + 1) / 6) ^ 2 := by nlinarith
  have hlin : 4 * c + 1 = -6 * (-(4 * c + 1) / 6) := by ring
  have hform : scaledPair 0 c r s = 2 * (X * (X + 1)) *
      (3 * X ^ 2 + C (4 * c + 1) * X + C (2 * c ^ 2)) := by
    apply Polynomial.funext
    intro x
    norm_num [scaledPair, kernel]
    ring
  rw [hform, hconst, hlin]
  simp only [map_mul, map_pow, map_neg, C_ofNat]
  ring

/-- Boundary source levels must lie above the exact threshold `(1+2√2)/24`. -/
theorem SmallParameterPreserving.subset_boundary_ray {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) (hc : (2 * c - 1) ^ 2 = 3 / 2) :
    J ⊆ Set.Ici ((1 + 2 * Real.sqrt 2) / 24) := by
  intro r hr
  let z : ℝ := -(4 * c + 1) / 6
  have hw : z * (z + 1) = -1 / 12 := by dsimp [z]; nlinarith [hc]
  have hg : (kernel c).eval z = 1 / 24 := by
    norm_num [kernel, z]
    nlinarith [hc]
  have hzero : (scaledPair 0 c r r).eval z = 0 := by
    rw [scaledPair_zero_factor hc]
    simp only [eval_mul, eval_ofNat, eval_X, eval_add, eval_one, eval_pow, eval_sub, eval_C,
      z, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
  have hder : (scaledPair 0 c r r).derivative.eval z = 0 := by
    rw [scaledPair_zero_factor hc]
    norm_num [derivative_mul, derivative_pow, z]
  have hder2 : (scaledPair 0 c r r).derivative.derivative.eval z = -1 := by
    rw [scaledPair_zero_factor hc]
    have heq : (6 * (X * (X + 1)) * (X - C z) ^ 2 : ℝ[X]).derivative.derivative.eval z =
        12 * z * (z + 1) := by
      norm_num [derivative_mul, derivative_pow]
      ring
    change (6 * (X * (X + 1)) * (X - C z) ^ 2 : ℝ[X]).derivative.derivative.eval z = -1
    rw [heq, show 12 * z * (z + 1) = 12 * (z * (z + 1)) by ring, hw]
    norm_num
  have hb := h.double_root_inequality hr hzero hder
  rw [hg, hw, hder2] at hb
  have hr0 : 0 ≤ r := h.subset_nonneg hr
  have hpos : 0 ≤ 24 * r - 1 := by nlinarith
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (24 * r - 1) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hle := (sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt 2) hpos).mp hsq
  change (1 + 2 * Real.sqrt 2) / 24 ≤ r
  linarith

/-- For either endpoint-degenerate kernel, the singleton zero source is preserved for every
positive parameter, in every source degree. -/
theorem smallParameterPreserving_singleton_zero {c : ℝ} (hc : c = 0 ∨ c = 1) :
    SmallParameterPreserving c {0} := by
  refine ⟨1, zero_lt_one, fun β hβ _ p hp => ?_⟩
  have hkernel : IsRealRootedIn (Set.Icc (-1) 0) (kernel c) := by
    rcases hc with rfl | rfl
    · simpa only [kernel, map_zero, add_zero] using
        (IsRealRootedIn.X (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 0)).pow 2
    · have hlin := IsRealRootedIn.X_sub_C
        (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 0)
      simpa only [kernel, map_one, map_neg, sub_neg_eq_add] using hlin.pow 2
  have ht := (forall_isRealRootedIn_derivProductPowMap_iff (betaCoeff_zero β)
    (J := ({0} : Set ℝ)) (g := kernel c)
    (fun f q hf hq => betaProduct_isRealRootedIn_Icc hβ hf hq)).mpr (by
      intro r hr
      have : r = 0 := Set.mem_singleton_iff.mp hr
      simpa only [this, map_zero, sub_zero] using hkernel)
  exact (ht p hp).splits

/-- The two degenerate rows of the source-set classification hold exactly, for arbitrary
nonempty source sets. -/
theorem smallParameterPreserving_iff_singleton_zero {c : ℝ} {J : Set ℝ}
    (hc : c = 0 ∨ c = 1) (hJ : J.Nonempty) :
    SmallParameterPreserving c J ↔ J = {0} := by
  refine ⟨fun h => ?_, fun h => h ▸ smallParameterPreserving_singleton_zero hc⟩
  have hsub := h.subset_zero hc
  obtain ⟨r, hr⟩ := hJ
  have hr0 : r = 0 := hsub hr
  exact Set.Subset.antisymm hsub (by simpa only [Set.singleton_subset_iff, ← hr0] using hr)

/-- The complete necessity direction of the small-parameter source-set table. -/
theorem SmallParameterPreserving.parameters {c : ℝ} {J : Set ℝ}
    (h : SmallParameterPreserving c J) (hJ : J.Nonempty) :
    Bornology.IsBounded J ∧ J ⊆ Set.Ici 0 ∧
      c ∈ Set.Icc ((2 - Real.sqrt 6) / 4) ((2 + Real.sqrt 6) / 4) ∧
      ((c = (2 - Real.sqrt 6) / 4 ∨ c = (2 + Real.sqrt 6) / 4) →
        J ⊆ Set.Ici ((1 + 2 * Real.sqrt 2) / 24)) ∧
      ((c = 0 ∨ c = 1) → J = {0}) := by
  refine ⟨h.isBounded, h.subset_nonneg, h.mem_parameter_interval hJ, ?_, ?_⟩
  · intro hc
    apply h.subset_boundary_ray
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    rcases hc with rfl | rfl <;> nlinarith
  · intro hc
    exact (smallParameterPreserving_iff_singleton_zero hc hJ).mp h

end RealRooted.QuadraticProduct
