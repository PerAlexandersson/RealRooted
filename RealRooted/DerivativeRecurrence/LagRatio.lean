module

public import RealRooted.Basic.ProperPosition
public import RealRooted.RootPolynomial
import RealRooted.MaWang.Weak.DerivativeSign
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Lag ratios for recurrences with derivatives of both earlier rows

Write `G`, `F` for two consecutive rows and `w = X (b₁ - b₂ X)` for the derivative weight. At a
zero `s` of `G` put `F(s) = r(s) w(s) G'(s)`, so that `r(s) - 1` is the lag divided by the
derivative term. If all `r(s)` are positive, then `F` interlaces `G` (`Rows.interlaces`).
Partial fractions of `F / G` (`eval_next`, `eval_derivative_next`) express the same number for
the next row at a zero `x` of `F` through sums over the zeros of `G`. A lower bound
`d + κ / (b₁ - b₂ s)` for `r(s)` is therefore preserved if an inequality holds for one zero at
a time (`flux_nonneg_sq`, `row_step_second`). The second term is natural here: with `y = -x`,
`v = y / (x - s)` and `g = (b₁ + b₂ y) v + b₂ y` one has `(b₁ - b₂ s) v = g`, so the
inequality stays polynomial.

The lag may contain a quadratic coefficient `u` and a second derivative with the weight
`-X² (f₀ - f X)`, where `f₀, f ≥ 0` (`second`). At `x` the second derivative gives the square of
a sum `V` over the zeros, which has the right sign, and one term for each zero
(`eval_derivative_derivative_rootPoly_of_notMem`). With a constant `τ` the square is at least
`2 τ V - τ ^ 2`, which is again a sum over the zeros. This only shifts the coefficients of the
lag in the inequality for one zero. The older row may also have no derivative at all.

The weight may depend on the row. The degree may stall, which happens when the coefficient of
the next power vanishes exactly. Then the leading coefficient of `F` is a sum over the zeros of
`G` (`coeff_next`), and this gives a lower bound for the following quotient of leading
coefficients (`lead_of_stall`). After a stall the degree may grow again (`GrowsSecond`).

## Main results

* `RealRooted.LagRatio.strictInterl_of_recurrence_second`: the lag-ratio theorem for
  `P (n + 2) = (a₀ + a₁ X) P (n + 1) + X (b₁ - b₂ X) P' (n + 1) - (c + q X + u X²) P n
  + X (w₀ + w X) P' n - X² (f₀ - f X) P'' n` with row-dependent coefficients and stalling
  degree.
* `RealRooted.LagRatio.strictInterl_of_flux_second`: the same with constants `θ`, `η`, `τ` for
  the free parameters, so that all conditions are polynomial inequalities in at most two
  nonnegative variables (`fluxSecond`).
* `RealRooted.LagRatio.strictInterl_of_recurrence`, `RealRooted.LagRatio.strictInterl_of_flux`:
  the special case `u = f₀ = f = 0` with the simpler growth data `Grows` and `flux`.
* `RealRooted.LagRatio.strictInterl_of_clearing`: positive denominators of a recurrence may be
  cleared without changing the interlacing.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowLagRatio.lean`), including the
later extensions by the quadratic coefficient, the second derivative and re-growth after a
stall.
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted.LagRatio

noncomputable section

/-- `C c * ∏ s ∈ S, (X - C s)`: the polynomial with leading coefficient `c` and simple roots
`S`, written through `RealRooted.rootPolynomial`. -/
def rootPoly (c : ℝ) (S : Finset ℝ) : ℝ[X] := C c * rootPolynomial S.val

/-- `rootPoly` as a finite product. -/
theorem rootPoly_def (c : ℝ) (S : Finset ℝ) : rootPoly c S = C c * ∏ s ∈ S, (X - C s) := rfl

/-- The value of `rootPoly` at a point. -/
theorem eval_rootPoly (c : ℝ) (S : Finset ℝ) (t : ℝ) :
    (rootPoly c S).eval t = c * ∏ s ∈ S, (t - s) := by
  simp [rootPoly_def, eval_prod]

/-- The degree of `rootPoly c S` is at most `#S`. -/
theorem natDegree_rootPoly_le (c : ℝ) (S : Finset ℝ) :
    (rootPoly c S).natDegree ≤ #S := by
  refine (natDegree_C_mul_le _ _).trans ?_
  simp

/-- The coefficient of `X ^ #S` in `rootPoly c S` is `c`. -/
theorem coeff_rootPoly (c : ℝ) (S : Finset ℝ) : (rootPoly c S).coeff #S = c := by
  have hm := rootPolynomial_monic S.val
  have hd : (rootPolynomial S.val).natDegree = #S := natDegree_rootPolynomial _
  rw [rootPoly, coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one]

/-- Removing one root divides the value by the corresponding linear factor. -/
theorem eval_rootPoly_erase {S : Finset ℝ} (c : ℝ) {s t : ℝ} (hs : s ∈ S) (ht : t ≠ s) :
    (rootPoly c (S.erase s)).eval t = (rootPoly c S).eval t / (t - s) := by
  have h : t - s ≠ 0 := sub_ne_zero.mpr ht
  rw [eval_rootPoly, eval_rootPoly, ← mul_prod_erase S _ hs]
  field_simp

/-- The derivative of `rootPoly c S` at a root `s` is the value of the product over the other
roots. -/
theorem eval_derivative_rootPoly (c : ℝ) {S : Finset ℝ} {s : ℝ} (hs : s ∈ S) :
    (rootPoly c S).derivative.eval s = (rootPoly c (S.erase s)).eval s := by
  have h : rootPoly c S = (X - C s) * rootPoly c (S.erase s) := by
    rw [rootPoly_def, rootPoly_def, ← mul_prod_erase S _ hs]; ring
  rw [h, derivative_mul]
  simp

/-- The next row as a combination of the current one and its quotients by one factor. -/
theorem next_eq {F : ℝ[X]} {S : Finset ℝ} {c E l : ℝ} (a : ℝ → ℝ) (h0 : (0 : ℝ) ∉ S)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = l * c)
    (hzero : F.eval 0 = E * (rootPoly c S).eval 0)
    (hroot : ∀ s ∈ S, F.eval s = a s * s * (rootPoly c S).derivative.eval s) :
    F - (C E + C l * X) * rootPoly c S - X * ∑ s ∈ S, C (a s) * rootPoly c (S.erase s) = 0 := by
  let R : ℝ[X] := ∑ s ∈ S, C (a s) * rootPoly c (S.erase s)
  let D : ℝ[X] := F - (C E + C l * X) * rootPoly c S - X * R
  have hR : R.natDegree ≤ #S - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_rootPoly_le _ _).trans ?_)
    rw [card_erase_of_mem hs]
  have hRtop : R.coeff #S = 0 := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [R]
    · exact coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by have := hne.card_pos; lia))
  change D = 0
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D (insert 0 S) ?_ ?_
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp [D, hzero]
    · have hG : (rootPoly c S).eval u = 0 := by
        rw [eval_rootPoly, prod_eq_zero hu (sub_self u), mul_zero]
      have hRu : R.eval u = a u * (rootPoly c (S.erase u)).eval u := by
        simp only [R, eval_finsetSum, eval_mul, eval_C]
        refine sum_eq_single u (fun s hs hsu => ?_) (fun h => (h hu).elim)
        rw [eval_rootPoly, prod_eq_zero (mem_erase.mpr ⟨hsu.symm, hu⟩) (sub_self u),
          mul_zero, mul_zero]
      simp only [D, eval_sub, eval_mul, eval_X, hG, hRu, hroot u hu,
        eval_derivative_rootPoly c hu]
      ring
  · rw [card_insert_of_notMem h0]
    have hle : D.natDegree ≤ #S + 1 := by
      have hsub : ∀ {p q : ℝ[X]} {k : ℕ}, p.natDegree ≤ k → q.natDegree ≤ k →
          (p - q).natDegree ≤ k := fun hp hq =>
        (natDegree_sub_le _ _).trans (max_le hp hq)
      refine hsub (hsub hdeg ?_) ?_
      · refine natDegree_mul_le.trans ?_
        have h1 : (C E + C l * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
        have h2 := natDegree_rootPoly_le c S
        lia
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X]; lia
    have htop : D.coeff (#S + 1) = 0 := by
      have hG : (rootPoly c S).coeff (#S + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt ((natDegree_rootPoly_le c S).trans_lt (by lia))
      simp only [D, coeff_sub, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul,
        hlead, hG, hRtop, coeff_rootPoly]
      ring
    rcases hle.lt_or_eq with h | h
    · exact h
    · have : D = 0 := by
        rw [← leadingCoeff_eq_zero, leadingCoeff, h, htop]
      rw [this]; simp

/-- Partial fractions of the next row over the current one, normalized at zero. -/
theorem eval_next {F : ℝ[X]} {S : Finset ℝ} {c E l : ℝ} (a : ℝ → ℝ) (h0 : (0 : ℝ) ∉ S)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = l * c)
    (hzero : F.eval 0 = E * (rootPoly c S).eval 0)
    (hroot : ∀ s ∈ S, F.eval s = a s * s * (rootPoly c S).derivative.eval s)
    {t : ℝ} (ht : t ∉ S) :
    F.eval t = (rootPoly c S).eval t * (E + l * t + ∑ s ∈ S, a s * (t / (t - s))) := by
  let R : ℝ[X] := ∑ s ∈ S, C (a s) * rootPoly c (S.erase s)
  have h := congrArg (eval t) (next_eq a h0 hdeg hlead hzero hroot)
  change eval t (F - (C E + C l * X) * rootPoly c S - X * R) = _ at h
  have hRt : R.eval t = (rootPoly c S).eval t * ∑ s ∈ S, a s / (t - s) := by
    simp only [R, eval_finsetSum, eval_mul, eval_C, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [eval_rootPoly_erase c hs (ne_of_mem_of_not_mem hs ht).symm]
    ring
  simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hRt, eval_zero] at h
  have hs : ∑ s ∈ S, a s * (t / (t - s)) = t * ∑ s ∈ S, a s / (t - s) := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [hs]
  linear_combination h

/-- If the degree does not grow, the leading coefficient is a sum over the zeros. -/
theorem coeff_next {F : ℝ[X]} {S : Finset ℝ} {c E : ℝ} (a : ℝ → ℝ) (h0 : (0 : ℝ) ∉ S)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = 0)
    (hzero : F.eval 0 = E * (rootPoly c S).eval 0)
    (hroot : ∀ s ∈ S, F.eval s = a s * s * (rootPoly c S).derivative.eval s) :
    F.coeff #S = (E + ∑ s ∈ S, a s) * c := by
  have h := congrArg (fun p : ℝ[X] => p.coeff #S)
    (next_eq (l := 0) a h0 hdeg (by rw [hlead, zero_mul]) hzero hroot)
  have hR : (X * ∑ s ∈ S, C (a s) * rootPoly c (S.erase s)).coeff #S =
      (∑ s ∈ S, a s) * c := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
      rw [hj, Nat.succ_eq_add_one, coeff_X_mul, finsetSum_coeff, sum_mul]
      refine sum_congr rfl fun s hs => ?_
      have he : #(S.erase s) = j := by rw [card_erase_of_mem hs]; lia
      rw [coeff_C_mul, ← he, coeff_rootPoly]
  simp only [map_zero, zero_mul, add_zero, coeff_sub, coeff_C_mul, coeff_rootPoly, hR,
    coeff_zero] at h
  linear_combination h

/-- At a zero of the next row, its derivative in terms of the current row. -/
theorem eval_derivative_next {F : ℝ[X]} {S : Finset ℝ} {c E l : ℝ} (a : ℝ → ℝ)
    (h0 : (0 : ℝ) ∉ S)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = l * c)
    (hzero : F.eval 0 = E * (rootPoly c S).eval 0)
    (hroot : ∀ s ∈ S, F.eval s = a s * s * (rootPoly c S).derivative.eval s)
    {x : ℝ} (hx : x ∉ S) (hG : (rootPoly c S).eval x ≠ 0) (hF : F.eval x = 0) :
    F.derivative.eval x =
      (rootPoly c S).eval x * (l - ∑ s ∈ S, a s * (s / (x - s) ^ 2)) := by
  let H : ℝ → ℝ := fun t => E + l * t + ∑ s ∈ S, a s * (t / (t - s))
  have hrep : ∀ t, t ∉ S → F.eval t = (rootPoly c S).eval t * H t := fun t ht =>
    eval_next a h0 hdeg hlead hzero hroot ht
  have hHx : H x = 0 := by
    have := hrep x hx
    rw [hF] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hG
  have hterm : ∀ s ∈ S,
      HasDerivAt (fun t => a s * (t / (t - s))) (a s * (-s / (x - s) ^ 2)) x := by
    intro s hs
    have hne : x - s ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hs)
    have := ((hasDerivAt_id x).div ((hasDerivAt_id x).sub_const s) hne).const_mul (a s)
    refine this.congr_deriv ?_
    simp only [id_eq]; congr 2; ring
  have hH : HasDerivAt H (l + ∑ s ∈ S, a s * (-s / (x - s) ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ => E + l * t) l x := by
      simpa using ((hasDerivAt_id x).const_mul l).const_add E
    exact h1.add (HasDerivAt.fun_sum hterm)
  have hprod := ((rootPoly c S).hasDerivAt x).mul hH
  have hev : (fun t => F.eval t) =ᶠ[nhds x] fun t => (rootPoly c S).eval t * H t := by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hx)] with t ht
    exact hrep t (by simpa using ht)
  have hu := (F.hasDerivAt x).unique (hprod.congr_of_eventuallyEq hev)
  rw [hu, hHx, mul_zero, zero_add]
  congr 1
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun s _ => by ring)

/-- Away from the roots, the derivative of `rootPoly c S` is its value times the sum of
`1 / (t - s)` over the roots. -/
theorem eval_derivative_rootPoly_of_notMem {S : Finset ℝ} {c t : ℝ} (ht : t ∉ S) :
    (rootPoly c S).derivative.eval t = (rootPoly c S).eval t * ∑ s ∈ S, 1 / (t - s) := by
  have h1 : (rootPoly c S).derivative = ∑ s ∈ S, rootPoly c (S.erase s) := by
    rw [rootPoly_def, derivative_C_mul, derivative_prod_finset, mul_sum]
    exact sum_congr rfl fun s _ => by simp [rootPoly_def]
  rw [h1, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [eval_rootPoly_erase c hs (ne_of_mem_of_not_mem hs ht).symm, mul_one_div]

/-- Away from the roots, the second derivative of `rootPoly c S` is its value times
`(∑ 1 / (x - s)) ^ 2 - ∑ 1 / (x - s) ^ 2`. -/
theorem eval_derivative_derivative_rootPoly_of_notMem {S : Finset ℝ} {c x : ℝ} (hx : x ∉ S) :
    (rootPoly c S).derivative.derivative.eval x = (rootPoly c S).eval x *
      ((∑ s ∈ S, 1 / (x - s)) ^ 2 - ∑ s ∈ S, 1 / (x - s) ^ 2) := by
  have hterm : ∀ s ∈ S, HasDerivAt (fun t => 1 / (t - s)) (-1 / (x - s) ^ 2) x := by
    intro s hs
    have hne : x - s ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hs)
    have := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).sub_const s) hne
    refine this.congr_deriv ?_
    simp only [id_eq]; congr 1; ring
  have hprod := ((rootPoly c S).hasDerivAt x).mul (HasDerivAt.fun_sum hterm)
  have hev : (fun t => (rootPoly c S).derivative.eval t) =ᶠ[nhds x]
      fun t => (rootPoly c S).eval t * ∑ s ∈ S, 1 / (t - s) := by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hx)] with t ht
    exact eval_derivative_rootPoly_of_notMem (by simpa using ht)
  have hu := ((rootPoly c S).derivative.hasDerivAt x).unique (hprod.congr_of_eventuallyEq hev)
  have hneg : ∑ s ∈ S, -1 / (x - s) ^ 2 = -∑ s ∈ S, 1 / (x - s) ^ 2 := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
  rw [hu, eval_derivative_rootPoly_of_notMem hx, hneg]
  ring

/-- The second derivative with its weight. -/
def second (f₀ f : ℝ) (G : ℝ[X]) : ℝ[X] := X ^ 2 * (C f₀ - C f * X) * G.derivative.derivative

private theorem derivative_derivative_eq_zero {G : ℝ[X]} (hG : G.natDegree ≤ 1) :
    G.derivative.derivative = 0 := by
  have h : G.derivative.natDegree = 0 := by
    have := natDegree_derivative_le G; lia
  rw [eq_C_of_natDegree_eq_zero h, derivative_C]

/-- The weighted second derivative raises the degree by at most one. -/
theorem natDegree_second_le {G : ℝ[X]} {n : ℕ} (f₀ f : ℝ) (hG : G.natDegree ≤ n) :
    (second f₀ f G).natDegree ≤ n + 1 := by
  rcases le_or_gt G.natDegree 1 with h | h
  · rw [second, derivative_derivative_eq_zero h, mul_zero, natDegree_zero]; lia
  · have h1 := natDegree_derivative_le G
    have h2 := natDegree_derivative_le G.derivative
    have h3 : (X ^ 2 * (C f₀ - C f * X) : ℝ[X]).natDegree ≤ 3 := by compute_degree
    refine natDegree_mul_le.trans ?_
    lia

/-- The coefficient of `X ^ (n + 1)` in the weighted second derivative of a polynomial of
degree at most `n`. -/
theorem coeff_second {G : ℝ[X]} {n : ℕ} (f₀ f : ℝ) (hG : G.natDegree ≤ n) :
    (second f₀ f G).coeff (n + 1) = -(f * (n * (n - 1)) * G.coeff n) := by
  rcases le_or_gt n 1 with h | h
  · rw [second, derivative_derivative_eq_zero (hG.trans h), mul_zero, coeff_zero]
    interval_cases n <;> simp
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by lia⟩
    have hG1 : G.coeff (j + 1 + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    have hexp : second f₀ f G = X * (X * (C f₀ * G.derivative.derivative)) -
        X * (X * (X * (C f * G.derivative.derivative))) := by rw [second]; ring
    rw [hexp, show j + 2 + 1 = j + 1 + 1 + 1 by ring]
    simp only [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, hG1]
    push_cast
    ring

/-- The one-root estimate. `g` is the root's contribution to the row equation. -/
theorem weighted_square {r d m g p q : ℝ} (hr : d ≤ r) (hm₁ : -p ≤ m) (hm₂ : m ≤ q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hg : g ≤ -p ∨ q ≤ g) :
    d * g ^ 2 + m * (r - d) * g ≤ r * g ^ 2 := by
  have h : 0 ≤ g * (g - m) := by
    rcases hg with hg | hg
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) h]

/-- The logarithmic slope of the next row at one of its zeros is negative after
multiplication by the derivative weight; the square terms are kept. -/
theorem slope_eq {S : Finset ℝ} {b₁ b₂ E l x : ℝ} (r : ℝ → ℝ) (hxS : x ∉ S)
    (hroot : E + l * x + ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) = 0) :
    -(x * (b₁ - b₂ * x) * (l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2))) =
      b₁ * E + b₂ * l * x ^ 2 +
        ∑ s ∈ S, r s * ((b₁ - b₂ * x) * (-x / (x - s)) - b₂ * x) ^ 2 := by
  have hne : ∀ s ∈ S, x - s ≠ 0 := fun s hs => sub_ne_zero.mpr fun h => hxS (h ▸ hs)
  have hterm : ∑ s ∈ S, r s * ((b₁ - b₂ * x) * (-x / (x - s)) - b₂ * x) ^ 2 =
      x * (b₁ - b₂ * x) * ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2) +
        b₁ * ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have := hne s hs
    field_simp
    ring
  rw [hterm]
  linear_combination -b₁ * hroot

/-- The scalar core: an inequality for one root at a time controls the whole
sum. `y = -x`; `v s = y / (x - s)`; `g s = (b₁ + b₂ y) v s + b₂ y`. -/
theorem flux_nonneg_sq {S : Finset ℝ} {b₁ b₂ E l d κ e m x A M U : ℝ} (r : ℝ → ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (he : 0 ≤ e) (hx : x < 0) (hS : ∀ s ∈ S, s < 0)
    (hxS : x ∉ S) (hw : ∀ s ∈ S, 0 < b₁ - b₂ * s) (hr : ∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s)
    (hm₁ : -b₁ ≤ m) (hm₂ : m ≤ b₂ * -x)
    (hroot : E + l * x + ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) = 0)
    (hone : ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
      0 ≤ A + e * (b₁ * E + b₂ * l * x ^ 2) + e * m * (E + l * x) + #S *
        (e * (((b₁ - b₂ * x) * v - b₂ * x - m) *
          (d * ((b₁ - b₂ * x) * v - b₂ * x) + κ * v)) - M * v - U * v ^ 2)) :
    0 ≤ A - M * ∑ s ∈ S, -x / (x - s) - U * ∑ s ∈ S, (-x / (x - s)) ^ 2 -
      e * (x * (b₁ - b₂ * x) * (l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2))) := by
  let v : ℝ → ℝ := fun s => -x / (x - s)
  let g : ℝ → ℝ := fun s => (b₁ - b₂ * x) * v s - b₂ * x
  have hne : ∀ s ∈ S, x - s ≠ 0 := fun s hs => sub_ne_zero.mpr fun h => hxS (h ▸ hs)
  have hv : ∀ s ∈ S, 0 ≤ v s ∨ v s ≤ -1 := by
    intro s hs
    rcases lt_or_gt_of_ne (hne s hs) with h | h
    · right
      rw [div_le_iff_of_neg h]
      linarith [hS s hs]
    · exact Or.inl (div_nonneg (by linarith) h.le)
  have hg : ∀ s ∈ S, g s ≤ -b₁ ∨ b₂ * -x ≤ g s := by
    intro s hs
    have hB : 0 ≤ b₁ - b₂ * x := by nlinarith
    rcases hv s hs with h | h
    · right; dsimp only [g]; nlinarith [mul_nonneg hB h]
    · left; dsimp only [g]; nlinarith [mul_le_mul_of_nonneg_left h hB]
  have hgs : ∀ s ∈ S, (b₁ - b₂ * s) * (x / (x - s)) = -g s := by
    intro s hs; have := hne s hs; dsimp only [g, v]; field_simp; ring
  have hsum : ∑ s ∈ S, r s * g s = E + l * x := by
    have : ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) = -∑ s ∈ S, r s * g s := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun s hs => by rw [mul_assoc, hgs s hs]; ring
    linarith
  have hderiv := slope_eq r hxS hroot
  change _ = _ + ∑ s ∈ S, r s * g s ^ 2 at hderiv
  have hsv : ∀ s ∈ S, (d + κ / (b₁ - b₂ * s)) * g s = d * g s + κ * v s := by
    intro s hs
    have h1 := hne s hs
    have h2 : g s = (b₁ - b₂ * s) * v s := by dsimp only [g, v]; field_simp; ring
    rw [add_mul, div_mul_eq_mul_div, h2, mul_left_comm κ, mul_div_cancel_left₀ _ (hw s hs).ne']
  have hsq : ∑ s ∈ S, ((g s - m) * (d * g s + κ * v s) + m * (r s * g s)) ≤
      ∑ s ∈ S, r s * g s ^ 2 := by
    refine sum_le_sum fun s hs => ?_
    have h := weighted_square (hr s hs) hm₁ hm₂ hb₁ (mul_nonneg hb₂ (by linarith)) (hg s hs)
    have h' := hsv s hs
    calc _ = (d + κ / (b₁ - b₂ * s)) * g s ^ 2 +
          m * (r s - (d + κ / (b₁ - b₂ * s))) * g s := by
            linear_combination -(g s - m) * h'
      _ ≤ _ := h
  have hK : 0 ≤ A + e * (b₁ * E + b₂ * l * x ^ 2) + e * m * (E + l * x) +
      ∑ s ∈ S, (e * ((g s - m) * (d * g s + κ * v s)) - M * v s - U * v s ^ 2) := by
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · simpa using hone 0 (Or.inl le_rfl)
    · have h := sum_nonneg fun s hs => hone (v s) (hv s hs)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_add] at h
      exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hne'.card_pos)).mp h
  have hsplit : ∑ s ∈ S, (e * ((g s - m) * (d * g s + κ * v s)) - M * v s - U * v s ^ 2) =
      e * ∑ s ∈ S, ((g s - m) * (d * g s + κ * v s) + m * (r s * g s)) -
        e * m * (E + l * x) - M * ∑ s ∈ S, v s - U * ∑ s ∈ S, v s ^ 2 := by
    rw [← hsum]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hmul := mul_le_mul_of_nonneg_left hsq he
  have hfinal : -(e * (x * (b₁ - b₂ * x) *
      (l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2)))) =
      e * (b₁ * E + b₂ * l * x ^ 2 + ∑ s ∈ S, r s * g s ^ 2) := by
    rw [← hderiv]; ring
  change 0 ≤ A - M * ∑ s ∈ S, v s - U * ∑ s ∈ S, v s ^ 2 - _
  linarith

/-- The scalar core: an inequality for one root at a time controls the whole
sum. `y = -x`; `v s = y / (x - s)`; `g s = (b₁ + b₂ y) v s + b₂ y`. -/
theorem flux_nonneg {S : Finset ℝ} {b₁ b₂ E l d κ e m x A M : ℝ} (r : ℝ → ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (he : 0 ≤ e) (hx : x < 0) (hS : ∀ s ∈ S, s < 0)
    (hxS : x ∉ S) (hw : ∀ s ∈ S, 0 < b₁ - b₂ * s) (hr : ∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s)
    (hm₁ : -b₁ ≤ m) (hm₂ : m ≤ b₂ * -x)
    (hroot : E + l * x + ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) = 0)
    (hone : ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
      0 ≤ A + e * (b₁ * E + b₂ * l * x ^ 2) + e * m * (E + l * x) + #S *
        (e * (((b₁ - b₂ * x) * v - b₂ * x - m) *
          (d * ((b₁ - b₂ * x) * v - b₂ * x) + κ * v)) - M * v)) :
    0 ≤ A - M * ∑ s ∈ S, -x / (x - s) -
      e * (x * (b₁ - b₂ * x) * (l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2))) := by
  simpa only [zero_mul, sub_zero] using flux_nonneg_sq (U := 0) r hb₁ hb₂ he hx hS hxS hw hr
    hm₁ hm₂ hroot fun v hv => by simpa only [zero_mul, sub_zero] using hone v hv

/-- The next row is positive at nonnegative points. -/
theorem next_pos {F : ℝ[X]} {S : Finset ℝ} {k b₁ b₂ E l : ℝ} (r : ℝ → ℝ)
    (hk : 0 < k) (hEpos : 0 < E) (hl : 0 ≤ l) (hS : ∀ s ∈ S, s < 0)
    (hweight : ∀ s ∈ S, 0 < b₁ - b₂ * s) (hrpos : ∀ s ∈ S, 0 ≤ r s)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = l * k)
    (hzero : F.eval 0 = E * (rootPoly k S).eval 0)
    (hroot' : ∀ s ∈ S, F.eval s =
      r s * (b₁ - b₂ * s) * s * (rootPoly k S).derivative.eval s) (x : ℝ) (hx : 0 ≤ x) :
    0 < F.eval x := by
  have h0 : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS 0 h)
  have hxS : x ∉ S := fun h => absurd (hS x h) (not_lt.mpr hx)
  rw [eval_next (fun s => r s * (b₁ - b₂ * s)) h0 hdeg hlead hzero hroot' hxS]
  refine mul_pos ?_ ?_
  · rw [eval_rootPoly]
    exact mul_pos hk (prod_pos fun s hs => by linarith [hS s hs])
  · have : 0 ≤ ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) := sum_nonneg fun s hs =>
      mul_nonneg (mul_nonneg (hrpos s hs) (hweight s hs).le)
        (div_nonneg hx (by linarith [hS s hs]))
    have := mul_nonneg hl hx
    linarith

/-- The bound for the next ratio from the estimate of its numerator. -/
private theorem ratio_bound {W e c T T₂ U M x : ℝ} (hW : W < 0)
    (h : 0 ≤ c - -M * (-x * T) + U * (x * T) ^ 2 - U * (x ^ 2 * T₂) - e * W) :
    1 - e ≤ 1 + (-c + x * M * T - x ^ 2 * U * (T ^ 2 - T₂)) / W := by
  have : -e ≤ (-c + x * M * T - x ^ 2 * U * (T ^ 2 - T₂)) / W := by
    rw [le_div_iff_of_neg hW]
    linarith only [h]
  linarith

/-- The estimate at a zero `x` of the next row, relative to the weight of that row. -/
theorem flux_next {S : Finset ℝ} {b₁ b₂ b₁' b₂' E E₀ l d κ d' κ' c q u w₀ w f₀ f m x : ℝ}
    (r : ℝ → ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hb₁' : 0 < b₁') (hb₂' : 0 ≤ b₂')
    (hκ' : 0 ≤ κ') (hle : κ' ≤ (1 - d') * b₁') (hE : E₀ ≤ E) (hS : ∀ s ∈ S, s < 0)
    (hr : ∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s) (hweight : ∀ s ∈ S, 0 < b₁ - b₂ * s)
    (hxneg : x < 0) (hxS : x ∉ S) (hm₁ : -b₁ ≤ m) (hm₂ : m ≤ b₂ * -x)
    (hsum : E + l * x + ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) = 0)
    (hone : ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
      0 ≤ (b₁ + b₂ * -x) * (c - q * -x + u * (-x) ^ 2 -
        #S * ((w * -x - w₀) * v + (f₀ + f * -x) * v ^ 2)) +
        ((1 - d') * (b₁' + b₂' * -x) - κ') *
          (b₁ * E₀ + b₂ * l * (-x) ^ 2 + m * (E₀ - l * -x) +
            #S * (((b₁ + b₂ * -x) * v + b₂ * -x - m) *
              (d * ((b₁ + b₂ * -x) * v + b₂ * -x) + κ * v)))) :
    0 ≤ c + q * x + u * x ^ 2 - -(w₀ + w * x) * ∑ s ∈ S, -x / (x - s) -
      (f₀ - f * x) * ∑ s ∈ S, (-x / (x - s)) ^ 2 -
      (1 - (d' + κ' / (b₁' - b₂' * x))) *
        (x * (b₁' - b₂' * x) * (l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2))) := by
  have hB : 0 < b₁ - b₂ * x := by nlinarith
  have hB' : 0 < b₁' - b₂' * x := by nlinarith
  obtain ⟨e', he⟩ : ∃ e', e' = 1 - (d' + κ' / (b₁' - b₂' * x)) := ⟨_, rfl⟩
  obtain ⟨e, hee⟩ : ∃ e, e = e' * (b₁' - b₂' * x) / (b₁ - b₂ * x) := ⟨_, rfl⟩
  have heB' : (1 - d') * (b₁' - b₂' * x) - κ' = (b₁' - b₂' * x) * e' := by
    have h := div_mul_cancel₀ κ' hB'.ne'
    rw [he]
    linear_combination h
  have heB : (1 - d') * (b₁' - b₂' * x) - κ' = (b₁ - b₂ * x) * e := by
    have h := div_mul_cancel₀ (e' * (b₁' - b₂' * x)) hB.ne'
    rw [heB', hee]
    linear_combination -h
  have he₀ : 0 ≤ e := by
    refine nonneg_of_mul_nonneg_right (a := b₁ - b₂ * x) ?_ hB
    rw [← heB]
    have h1 : 0 ≤ 1 - d' := nonneg_of_mul_nonneg_left (hκ'.trans hle) hb₁'
    nlinarith [mul_nonneg h1 (mul_nonneg hb₂' (neg_nonneg.mpr hxneg.le))]
  have hflux := flux_nonneg_sq (E := E) (l := l) (d := d) (κ := κ) (e := e) (m := m)
    (A := c + q * x + u * x ^ 2) (M := -(w₀ + w * x)) (U := f₀ - f * x) r hb₁.le hb₂ he₀
    hxneg hS hxS hweight hr hm₁ hm₂ hsum
    (fun v hv => by
      have h1 := mul_nonneg (mul_nonneg he₀ (by linarith : 0 ≤ b₁ + m)) (sub_nonneg.mpr hE)
      have h2 := hone v hv
      have h3 : b₁ + b₂ * -x = b₁ - b₂ * x := by ring
      have h5 : b₁' + b₂' * -x = b₁' - b₂' * x := by ring
      rw [h3, h5, heB] at h2
      have h4 := nonneg_of_mul_nonneg_right (a := b₁ - b₂ * x)
        (b := c + q * x + u * x ^ 2 - #S * ((w * -x - w₀) * v + (f₀ - f * x) * v ^ 2) +
          e * (b₁ * E₀ + b₂ * l * (-x) ^ 2 + m * (E₀ - l * -x) +
            #S * (((b₁ - b₂ * x) * v + b₂ * -x - m) *
            (d * ((b₁ - b₂ * x) * v + b₂ * -x) + κ * v)))) (by linear_combination h2) hB
      linear_combination h1 + h4)
  have heW : (1 - (d' + κ' / (b₁' - b₂' * x))) * (b₁' - b₂' * x) = e * (b₁ - b₂ * x) := by
    rw [← he, hee, div_mul_cancel₀ _ hB.ne']
  linear_combination hflux + x * (l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2)) * heW

/-- One row step. `r` records the next row at the zeros of the current row, relative
to the derivative term alone; the conclusion is the same statement one row later. -/
theorem row_step_second {F H : ℝ[X]} {S : Finset ℝ} {k b₁ b₂ b₁' b₂' : ℝ}
    {E E₀ l d κ d' κ' a₀ a₁ c q u w₀ w f₀ f : ℝ}
    (r : ℝ → ℝ) (hf₀ : 0 ≤ f₀) (hf : 0 ≤ f)
    (hk : 0 < k) (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hb₁' : 0 < b₁') (hb₂' : 0 ≤ b₂')
    (hd : 0 ≤ d) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hle : κ' ≤ (1 - d') * b₁')
    (hE₀ : 0 < E₀) (hE : E₀ ≤ E) (hl : 0 ≤ l)
    (hS : ∀ s ∈ S, s < 0) (hr : ∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = l * k)
    (hzero : F.eval 0 = E * (rootPoly k S).eval 0)
    (hroot : ∀ s ∈ S, F.eval s =
      r s * (s * (b₁ - b₂ * s)) * (rootPoly k S).derivative.eval s)
    (hFS : ∀ s ∈ S, F.eval s ≠ 0)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁' - C b₂' * X) * F.derivative -
      (C c + C q * X + C u * X ^ 2) * rootPoly k S +
        X * (C w₀ + C w * X) * (rootPoly k S).derivative -
      second f₀ f (rootPoly k S))
    (hkey : ∀ y : ℝ, 0 < y → ∃ m τ : ℝ, -b₁ ≤ m ∧ m ≤ b₂ * y ∧
      ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
        0 ≤ (b₁ + b₂ * y) * (c - τ ^ 2 * f₀ - (q + τ ^ 2 * f) * y + u * y ^ 2 -
          #S * (((w - 2 * τ * f) * y - (w₀ + 2 * τ * f₀)) * v + (f₀ + f * y) * v ^ 2)) +
          ((1 - d') * (b₁' + b₂' * y) - κ') *
            (b₁ * E₀ + b₂ * l * y ^ 2 + m * (E₀ - l * y) +
              #S * (((b₁ + b₂ * y) * v + b₂ * y - m) *
                (d * ((b₁ + b₂ * y) * v + b₂ * y) + κ * v)))) :
    (∀ x, 0 ≤ x → 0 < F.eval x) ∧
    ∀ x, F.eval x = 0 → F.derivative.eval x ≠ 0 ∧
      ∃ r' : ℝ, d' + κ' / (b₁' - b₂' * x) ≤ r' ∧
        H.eval x = r' * (x * (b₁' - b₂' * x)) * F.derivative.eval x := by
  have h0 : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS 0 h)
  have hEpos : 0 < E := hE₀.trans_le hE
  have hweight : ∀ s ∈ S, 0 < b₁ - b₂ * s := fun s hs => by nlinarith [hS s hs]
  have hrpos : ∀ s ∈ S, 0 ≤ r s := fun s hs =>
    (add_nonneg hd (div_nonneg hκ (hweight s hs).le)).trans (hr s hs)
  have hroot' : ∀ s ∈ S, F.eval s =
      r s * (b₁ - b₂ * s) * s * (rootPoly k S).derivative.eval s := fun s hs => by
    rw [hroot s hs]; ring
  have hpos := next_pos r hk hEpos hl hS hweight hrpos hdeg hlead hzero hroot'
  refine ⟨hpos, fun x hx => ?_⟩
  have hxneg : x < 0 := by
    by_contra h
    exact (hpos x (not_lt.mp h)).ne' hx
  have hxS : x ∉ S := fun h => hFS x h hx
  have hG : (rootPoly k S).eval x ≠ 0 := by
    rw [eval_rootPoly]
    exact mul_ne_zero hk.ne' (prod_ne_zero_iff.mpr fun s hs =>
      sub_ne_zero.mpr fun h => hxS (h ▸ hs))
  have hsum : E + l * x + ∑ s ∈ S, r s * (b₁ - b₂ * s) * (x / (x - s)) = 0 := by
    have h := eval_next (fun s => r s * (b₁ - b₂ * s)) h0 hdeg hlead hzero hroot' hxS
    rw [hx] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hG
  have hder := eval_derivative_next (fun s => r s * (b₁ - b₂ * s)) h0 hdeg hlead hzero hroot'
    hxS hG hx
  set J := l - ∑ s ∈ S, r s * (b₁ - b₂ * s) * (s / (x - s) ^ 2) with hJdef
  have hslope : x * (b₁ - b₂ * x) * J < 0 := by
    have h := slope_eq r hxS hsum
    have h1 : 0 ≤ ∑ s ∈ S, r s * ((b₁ - b₂ * x) * (-x / (x - s)) - b₂ * x) ^ 2 :=
      sum_nonneg fun s hs => mul_nonneg (hrpos s hs) (sq_nonneg _)
    have h2 := mul_pos hb₁ hEpos
    have h3 : 0 ≤ b₂ * l * x ^ 2 := by positivity
    rw [← hJdef] at h
    linarith
  have hGd := eval_derivative_rootPoly_of_notMem (c := k) hxS
  have hGdd := eval_derivative_derivative_rootPoly_of_notMem (c := k) hxS
  obtain ⟨m, τ, hm₁, hm₂, hone⟩ := hkey (-x) (by linarith)
  have hB : 0 < b₁ - b₂ * x := by nlinarith
  have hB' : 0 < b₁' - b₂' * x := by nlinarith
  have hflux := flux_next r hb₁ hb₂ hb₁' hb₂' hκ' hle hE hS hr hweight hxneg hxS hm₁ hm₂ hsum hone
  rw [← hJdef] at hflux
  have hv : ∑ s ∈ S, -x / (x - s) = -x * ∑ s ∈ S, 1 / (x - s) := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hv2 : ∑ s ∈ S, (-x / (x - s)) ^ 2 = x ^ 2 * ∑ s ∈ S, 1 / (x - s) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [div_pow]; ring
  rw [hv, hv2] at hflux
  set T := ∑ s ∈ S, 1 / (x - s)
  set T₂ := ∑ s ∈ S, 1 / (x - s) ^ 2
  have hU : 0 ≤ (f₀ - f * x) * (x * T + τ) ^ 2 :=
    mul_nonneg (by nlinarith [mul_nonneg hf (neg_nonneg.mpr hxneg.le)]) (sq_nonneg _)
  have hJ : J ≠ 0 := fun h => by rw [h, mul_zero] at hslope; exact lt_irrefl _ hslope
  have hslope' : x * (b₁' - b₂' * x) * J < 0 := by
    have h1 : 0 < J := by
      by_contra h
      exact absurd hslope (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hxneg.le hB.le) (not_lt.mp h)))
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hxneg hB') h1
  set W := x * (b₁' - b₂' * x) * J with hW
  refine ⟨by rw [hder]; exact mul_ne_zero hG hJ,
    1 + (-(c + q * x + u * x ^ 2) + x * (w₀ + w * x) * T -
      x ^ 2 * (f₀ - f * x) * (T ^ 2 - T₂)) / W, ?_, ?_⟩
  · exact (sub_sub_cancel 1 _).symm.trans_le
      (ratio_bound hslope' (by linear_combination hflux + hU))
  · have hWne := hslope'.ne
    have hval : H.eval x = (rootPoly k S).eval x * (W +
      (-(c + q * x + u * x ^ 2) + x * (w₀ + w * x) * T -
      x ^ 2 * (f₀ - f * x) * (T ^ 2 - T₂))) := by
      rw [hrec]
      simp only [second, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, hx, hder, hGd,
        hGdd,
        hW]
      ring
    have hWG : x * (b₁' - b₂' * x) * F.derivative.eval x = (rootPoly k S).eval x * W := by
      rw [hder, hW]; ring
    rw [hval, mul_assoc (1 + _) (x * (b₁' - b₂' * x)), hWG]
    field_simp

/-- The recurrence without quadratic coefficient and second derivative, in the general form. -/
private theorem rec_second {H F G : ℝ[X]} {a₀ a₁ b₁ b₂ c q w₀ w : ℝ}
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁ - C b₂ * X) * F.derivative -
      (C c + C q * X) * G + X * (C w₀ + C w * X) * G.derivative) :
    H = (C a₀ + C a₁ * X) * F + X * (C b₁ - C b₂ * X) * F.derivative -
      (C c + C q * X + C 0 * X ^ 2) * G + X * (C w₀ + C w * X) * G.derivative -
      second 0 0 G := by
  rw [hrec]
  simp only [second, map_zero, zero_mul, add_zero, mul_zero, sub_zero, sub_self]

/-- One row step. `r` records the next row at the zeros of the current row, relative
to the derivative term alone; the conclusion is the same statement one row later. -/
theorem row_step {F H : ℝ[X]} {S : Finset ℝ} {k b₁ b₂ b₁' b₂' : ℝ}
    {E E₀ l d κ d' κ' a₀ a₁ c q w₀ w : ℝ}
    (r : ℝ → ℝ)
    (hk : 0 < k) (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hb₁' : 0 < b₁') (hb₂' : 0 ≤ b₂')
    (hd : 0 ≤ d) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hle : κ' ≤ (1 - d') * b₁')
    (hE₀ : 0 < E₀) (hE : E₀ ≤ E) (hl : 0 ≤ l)
    (hS : ∀ s ∈ S, s < 0) (hr : ∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s)
    (hdeg : F.natDegree ≤ #S + 1) (hlead : F.coeff (#S + 1) = l * k)
    (hzero : F.eval 0 = E * (rootPoly k S).eval 0)
    (hroot : ∀ s ∈ S, F.eval s =
      r s * (s * (b₁ - b₂ * s)) * (rootPoly k S).derivative.eval s)
    (hFS : ∀ s ∈ S, F.eval s ≠ 0)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁' - C b₂' * X) * F.derivative -
      (C c + C q * X) * rootPoly k S + X * (C w₀ + C w * X) * (rootPoly k S).derivative)
    (hkey : ∀ y : ℝ, 0 < y → ∃ m : ℝ, -b₁ ≤ m ∧ m ≤ b₂ * y ∧
      ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
        0 ≤ (b₁ + b₂ * y) * (c - q * y - #S * ((w * y - w₀) * v)) +
          ((1 - d') * (b₁' + b₂' * y) - κ') *
            (b₁ * E₀ + b₂ * l * y ^ 2 + m * (E₀ - l * y) +
              #S * (((b₁ + b₂ * y) * v + b₂ * y - m) *
                (d * ((b₁ + b₂ * y) * v + b₂ * y) + κ * v)))) :
    (∀ x, 0 ≤ x → 0 < F.eval x) ∧
    ∀ x, F.eval x = 0 → F.derivative.eval x ≠ 0 ∧
      ∃ r' : ℝ, d' + κ' / (b₁' - b₂' * x) ≤ r' ∧
        H.eval x = r' * (x * (b₁' - b₂' * x)) * F.derivative.eval x := by
  refine row_step_second r le_rfl le_rfl hk hb₁ hb₂ hb₁' hb₂' hd hκ hκ' hle hE₀ hE hl hS hr hdeg
    hlead hzero hroot hFS (rec_second hrec) fun y hy => ?_
  obtain ⟨m, hm₁, hm₂, hm⟩ := hkey y hy
  exact ⟨m, 0, hm₁, hm₂, fun v hv => by linear_combination hm v hv⟩

/-- A split polynomial with nonvanishing derivative at its zeros is a product of
distinct linear factors. -/
theorem eq_rootPoly {F : ℝ[X]} (hF : F ≠ 0) (hs : F.Splits)
    (hd : ∀ x, F.eval x = 0 → F.derivative.eval x ≠ 0) :
    F = rootPoly F.leadingCoeff F.roots.toFinset ∧ #F.roots.toFinset = F.natDegree := by
  have hnodup : F.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra h
    have hx := (one_lt_rootMultiplicity_iff_isRoot hF).mp (not_le.mp h)
    exact hd x hx.1 hx.2
  constructor
  · conv_lhs => rw [hs.eq_prod_roots]
    rw [rootPoly_def, prod_multiset_map_count]
    congr 1
    refine prod_congr rfl fun s hs' => ?_
    rw [Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp hs'), pow_one]
  · rw [Multiset.toFinset_card_of_nodup hnodup, ← hs.natDegree_eq_card_roots]

/-- What is known about two consecutive rows. The first one has `n` zeros. The number `l₀` is a
lower bound for the quotient of the coefficients of degree `n + 1` and `n`. -/
structure Rows (G F : ℝ[X]) (n : ℕ) (b₁ b₂ E₀ l₀ d κ : ℝ) : Prop where
  /-- The zeros `S` of `G`, its leading coefficient `k`, the normalized constant term `E`, the
  normalized next coefficient `l` and the lag ratios `r` at the zeros. -/
  data : ∃ (S : Finset ℝ) (k E l : ℝ) (r : ℝ → ℝ), #S = n ∧ 0 < k ∧ G = rootPoly k S ∧
    (∀ s ∈ S, s < 0) ∧ (∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s) ∧ E₀ ≤ E ∧ l₀ ≤ l ∧
    F.eval 0 = E * G.eval 0 ∧ F.natDegree ≤ n + 1 ∧ F.coeff (n + 1) = l * k ∧
    ∀ s ∈ S, F.eval s = r s * (s * (b₁ - b₂ * s)) * G.derivative.eval s

/-- If the degree does not grow, the quotient of the leading coefficients is bounded below. -/
theorem lead_of_stall {F : ℝ[X]} {S : Finset ℝ} {k b₁ b₂ E₀ E d κ : ℝ} {r : ℝ → ℝ}
    (hk : 0 < k) (hb₂ : 0 ≤ b₂) (hb₁ : 0 < b₁) (hd : 0 ≤ d) (hS : ∀ s ∈ S, s < 0)
    (hr : ∀ s ∈ S, d + κ / (b₁ - b₂ * s) ≤ r s) (hE : E₀ ≤ E)
    (hzero : F.eval 0 = E * (rootPoly k S).eval 0) (hdeg : F.natDegree ≤ #S + 1)
    (hlead : F.coeff (#S + 1) = 0)
    (hroot : ∀ s ∈ S, F.eval s =
      r s * (s * (b₁ - b₂ * s)) * (rootPoly k S).derivative.eval s) :
    (E₀ + #S * (d * b₁ + κ)) * k ≤ F.coeff #S := by
  rw [coeff_next (E := E) (fun s => r s * (b₁ - b₂ * s)) (fun h => lt_irrefl _ (hS 0 h)) hdeg
    hlead hzero fun s hs => by rw [hroot s hs]; ring]
  refine mul_le_mul_of_nonneg_right (add_le_add hE ?_) hk.le
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun s hs => ?_
  have h1 := mul_nonneg hb₂ (neg_nonneg.mpr (hS s hs).le)
  have h2 : 0 < b₁ - b₂ * s := by linarith
  have h3 := mul_le_mul_of_nonneg_right (hr s hs) h2.le
  rw [add_mul, div_mul_cancel₀ _ h2.ne'] at h3
  nlinarith [mul_nonneg hd h1]

/-- Two consecutive rows with positive lag ratios interlace strictly. -/
theorem Rows.interlaces {G F : ℝ[X]} {n : ℕ} {b₁ b₂ E₀ l₀ d κ : ℝ}
    (h : Rows G F n b₁ b₂ E₀ l₀ d κ) (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hE₀ : 0 < E₀) (hl₀ : 0 ≤ l₀) :
    StrictInterl G F := by
  obtain ⟨S, k, E, l, r, hcard, hk, rfl, hS, hr, hE, hl, hzero, hdeg, hlead, hroot⟩ := h
  subst hcard
  have hGne : (rootPoly k S) ≠ 0 := by
    intro h0
    have := coeff_rootPoly k S
    rw [h0, coeff_zero] at this
    exact hk.ne this
  have hGdeg : (rootPoly k S).natDegree = #S := by
    refine le_antisymm (natDegree_rootPoly_le k S) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_rootPoly]; exact hk.ne'
  have hGlead : (rootPoly k S).leadingCoeff = k := by
    rw [leadingCoeff, hGdeg, coeff_rootPoly]
  have hF : #S ≤ F.natDegree ∧ 0 < F.leadingCoeff := by
    rcases (hl₀.trans hl).eq_or_lt with h0 | h0
    · have hlead0 : F.coeff (#S + 1) = 0 := by rw [hlead, ← h0, zero_mul]
      have h1 : 0 < F.coeff #S := lt_of_lt_of_le (by positivity)
        (lead_of_stall hk hb₂ hb₁ hd hS hr hE hzero hdeg hlead0 hroot)
      have h2 : #S ≤ F.natDegree := le_natDegree_of_ne_zero h1.ne'
      have h3 : F.natDegree ≠ #S + 1 := fun h => by
        have : F.leadingCoeff = 0 := by rw [leadingCoeff, h, hlead0]
        rw [leadingCoeff_eq_zero.mp this, coeff_zero] at h1
        exact lt_irrefl _ h1
      have h4 : F.natDegree = #S := by lia
      exact ⟨h2, by rw [leadingCoeff, h4]; exact h1⟩
    · have h1 : 0 < F.coeff (#S + 1) := by rw [hlead]; positivity
      have h2 : F.natDegree = #S + 1 := le_antisymm hdeg (le_natDegree_of_ne_zero h1.ne')
      exact ⟨by lia, by rw [leadingCoeff, h2]; exact h1⟩
  have hsplits : (rootPoly k S).Splits := (Splits.C k).mul (rootPolynomial_splits _)
  have hroots : (rootPoly k S).roots = S.val := by
    rw [rootPoly, roots_C_mul _ hk.ne', roots_rootPolynomial]
  refine strictInterl_of_eval_mul_derivative_nonpos
    (by rw [HasPosLeadingCoeff, hGlead]; exact hk) hsplits
    (by rw [hroots]; exact S.nodup) hF.2 (hGdeg.trans_le hF.1) (hGdeg.symm ▸ hdeg)
    fun s hs => ?_
  have hsS : s ∈ S := by
    have := (mem_roots hGne).mpr hs
    rwa [hroots] at this
  rw [hroot s hsS]
  have hw : 0 < b₁ - b₂ * s := by nlinarith [hS s hsS]
  have h1 : 0 ≤ r s * (b₁ - b₂ * s) :=
    mul_nonneg ((add_nonneg hd (div_nonneg hκ hw.le)).trans (hr s hsS)) hw.le
  nlinarith [mul_nonneg h1 (sq_nonneg ((rootPoly k S).derivative.eval s)), hS s hsS,
    mul_nonneg (mul_nonneg h1 (sq_nonneg ((rootPoly k S).derivative.eval s)))
      (neg_nonneg.mpr (hS s hsS).le)]

/-- The first row has a positive coefficient of `X ^ n`. -/
theorem Rows.coeff_pos {G F : ℝ[X]} {n : ℕ} {b₁ b₂ E₀ l₀ d κ : ℝ}
    (h : Rows G F n b₁ b₂ E₀ l₀ d κ) : 0 < G.coeff n := by
  obtain ⟨S, k, -, -, -, rfl, hk, rfl, -⟩ := h
  rwa [coeff_rootPoly]

/-- If the bound `l₀` is positive, then the second row has a positive coefficient of
`X ^ (n + 1)`. -/
theorem Rows.next_coeff_pos {G F : ℝ[X]} {n : ℕ} {b₁ b₂ E₀ l₀ d κ : ℝ}
    (h : Rows G F n b₁ b₂ E₀ l₀ d κ) (hl : 0 < l₀) : 0 < F.coeff (n + 1) := by
  obtain ⟨S, k, -, l, -, rfl, hk, -, -, -, -, hl', -, -, htop, -⟩ := h
  rw [htop]
  exact mul_pos (hl.trans_le hl') hk

/-- The degree bounds of the two rows. -/
theorem Rows.natDegree_le {G F : ℝ[X]} {n : ℕ} {b₁ b₂ E₀ l₀ d κ : ℝ}
    (h : Rows G F n b₁ b₂ E₀ l₀ d κ) : G.natDegree ≤ n ∧ F.natDegree ≤ n + 1 := by
  obtain ⟨S, k, -, -, -, rfl, -, rfl, -, -, -, -, -, hdeg, -⟩ := h
  exact ⟨natDegree_rootPoly_le k S, hdeg⟩

/-- How the number of zeros changes from one row to the next. Either the degree grows, and the
next quotient of the leading coefficients is known up to the quadratic part `u` of the lag. Or the
coefficient of the next power is exactly zero, and the lag enters the following leading
coefficient. -/
inductive GrowthSecond (F : ℝ[X]) (n : ℕ) (b₁ b₂' E₀ l₀ d κ a₁ q u w f : ℝ) : ℕ → ℝ → Prop
  /-- The degree grows by one. -/
  | grow {l₁ : ℝ} (htop : 0 < F.coeff (n + 1)) (hl : 0 ≤ l₀) (hl₁ : l₁ ≤ a₁ - b₂' * (n + 1))
      (hu : l₁ * l₀ ≤ (a₁ - b₂' * (n + 1)) * l₀ - u) :
      GrowthSecond F n b₁ b₂' E₀ l₀ d κ a₁ q u w f (n + 1) l₁
  /-- The degree stalls because the coefficient of the next power vanishes. -/
  | stall {l₁ : ℝ} (hu : u = 0) (htop : F.coeff (n + 1) = 0) (hl : 0 ≤ l₀)
      (hl₁ : q - w * n - f * (n * (n - 1)) ≤ (a₁ - b₂' * n - l₁) * (E₀ + n * (d * b₁ + κ)))
      (hl₁' : l₁ ≤ a₁ - b₂' * n) :
      GrowthSecond F n b₁ b₂' E₀ l₀ d κ a₁ q u w f n l₁

/-- The induction step for consecutive rows. -/
theorem Rows.step_second {G F H : ℝ[X]} {n n' : ℕ}
    {b₁ b₂ b₁' b₂' : ℝ}
    {E₀ E₁ l₀ l₁ d κ d' κ' a₀ a₁ c q u w₀ w f₀ f : ℝ}
    (hf₀ : 0 ≤ f₀) (hf : 0 ≤ f) (h : Rows G F n b₁ b₂ E₀ l₀ d κ)
    (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hb₁' : 0 < b₁') (hb₂' : 0 ≤ b₂') (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hdκ : 0 < d + κ) (hκ' : 0 ≤ κ') (hle : κ' ≤ (1 - d') * b₁')
    (hE₀ : 0 < E₀) (hE₁ : E₁ ≤ a₀) (hE₁' : E₁ * E₀ ≤ a₀ * E₀ - c)
    (hgrowth : GrowthSecond F n b₁ b₂' E₀ l₀ d κ a₁ q u w f n' l₁)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁' - C b₂' * X) * F.derivative -
      (C c + C q * X + C u * X ^ 2) * G + X * (C w₀ + C w * X) * G.derivative - second f₀ f G)
    (hkey : ∀ y : ℝ, 0 < y → ∃ m τ : ℝ, -b₁ ≤ m ∧ m ≤ b₂ * y ∧
      ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
        0 ≤ (b₁ + b₂ * y) * (c - τ ^ 2 * f₀ - (q + τ ^ 2 * f) * y + u * y ^ 2 -
          n * (((w - 2 * τ * f) * y - (w₀ + 2 * τ * f₀)) * v + (f₀ + f * y) * v ^ 2)) +
          ((1 - d') * (b₁' + b₂' * y) - κ') *
            (b₁ * E₀ + b₂ * l₀ * y ^ 2 + m * (E₀ - l₀ * y) +
              n * (((b₁ + b₂ * y) * v + b₂ * y - m) *
                (d * ((b₁ + b₂ * y) * v + b₂ * y) + κ * v)))) :
    Rows F H n' b₁' b₂' E₁ l₁ d' κ' := by
  have hl₀ : 0 ≤ l₀ := by cases hgrowth with
    | grow _ hl => exact hl
    | stall _ _ hl => exact hl
  have hsplit := (h.interlaces hb₁ hb₂ hd hκ hE₀ hl₀).2.1.2
  obtain ⟨S, k, E, l, r, rfl, hk, rfl, hS, hr, hE, hl, hzero, hdeg, hlead, hroot⟩ := h
  have hFS : ∀ s ∈ S, F.eval s ≠ 0 := by
    intro s hs
    rw [hroot s hs, eval_derivative_rootPoly k hs, eval_rootPoly]
    have h2 : 0 < b₁ - b₂ * s := by nlinarith [hS s hs]
    have h1 : 0 < r s := by
      refine lt_of_lt_of_le ?_ (hr s hs)
      rcases hd.eq_or_lt with h | h
      · rw [← h] at hdκ ⊢
        exact add_pos_of_nonneg_of_pos le_rfl (div_pos (by linarith) h2)
      · exact add_pos_of_pos_of_nonneg h (div_nonneg hκ h2.le)
    refine mul_ne_zero (mul_ne_zero h1.ne' (mul_ne_zero (hS s hs).ne h2.ne')) ?_
    exact mul_ne_zero hk.ne' (prod_ne_zero_iff.mpr fun u hu =>
      sub_ne_zero.mpr (ne_of_mem_erase hu).symm)
  have h1d : 0 ≤ 1 - d' := nonneg_of_mul_nonneg_left (hκ'.trans hle) hb₁'
  obtain ⟨hpos, hnext⟩ := row_step_second r hf₀ hf hk hb₁ hb₂ hb₁' hb₂' hd hκ hκ' hle hE₀ hE
    (hl₀.trans hl) hS hr hdeg hlead hzero hroot hFS hrec fun y hy => by
      obtain ⟨m, τ, hm₁, hm₂, hm⟩ := hkey y hy
      refine ⟨m, τ, hm₁, hm₂, fun v hv => (hm v hv).trans ?_⟩
      have h1 : 0 ≤ (1 - d') * (b₁' + b₂' * y) - κ' := by
        nlinarith [mul_nonneg h1d (mul_nonneg hb₂' hy.le)]
      have h2 : 0 ≤ (l - l₀) * (y * (b₂ * y - m)) :=
        mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hy.le (sub_nonneg.mpr hm₂))
      linear_combination mul_nonneg h1 h2
  have hEpos : 0 < E := hE₀.trans_le hE
  have hGdeg := natDegree_rootPoly_le k S
  have hG1 : (rootPoly k S).coeff (#S + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hG2 : (rootPoly k S).coeff (#S + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hF2 : F.coeff (#S + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hZ1 := coeff_second f₀ f hGdeg
  have hZ2 : (second f₀ f (rootPoly k S)).coeff (#S + 1 + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_second_le f₀ f hGdeg).trans_lt (by lia))
  rw [coeff_rootPoly] at hZ1
  have hexp : H = C a₀ * F + X * (C a₁ * F) + X * (C b₁' * F.derivative) -
      X * (X * (C b₂' * F.derivative)) - C c * rootPoly k S - X * (C q * rootPoly k S) -
      X * (X * (C u * rootPoly k S)) + X * (C w₀ * (rootPoly k S).derivative) +
      X * (X * (C w * (rootPoly k S).derivative)) - second f₀ f (rootPoly k S) := by
    rw [hrec]; ring
  -- The new number of zeros, the leading coefficient and the next quotient.
  obtain ⟨l', hdeg', hlc, hl', htop⟩ : ∃ l', F.natDegree = n' ∧ 0 < F.leadingCoeff ∧ l₁ ≤ l' ∧
      H.coeff (n' + 1) = l' * F.leadingCoeff := by
    cases hgrowth with
    | grow hc hl₀ hl₁ hu =>
        have hFdeg := le_antisymm hdeg (le_natDegree_of_ne_zero hc.ne')
        have hFlead : F.leadingCoeff = F.coeff (#S + 1) := by rw [leadingCoeff, hFdeg]
        have hF3 : F.coeff (#S + 1 + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
        have hkS : (rootPoly k S).coeff #S = k := coeff_rootPoly k S
        refine ⟨a₁ - b₂' * (#S + 1) - u * k / F.coeff (#S + 1), hFdeg, hFlead ▸ hc, ?_, ?_⟩
        · rw [le_sub_comm, div_le_iff₀ hc, hlead, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hk.le
          have := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hl₁)
          linarith
        rw [hexp, hFlead, sub_mul, div_mul_cancel₀ _ hc.ne']
        simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, hF2, hG1,
          hG2, hZ2, hkS]
        push_cast
        ring
    | stall hu hzero' _ hl₁ hl₁' =>
        rw [hu, C_0, zero_mul, mul_zero, mul_zero, sub_zero] at hexp
        have hρ := lead_of_stall hk hb₂ hb₁ hd hS hr hE hzero hdeg hzero' hroot
        set ρ := E₀ + #S * (d * b₁ + κ) with hρdef
        have hρ0 : 0 < ρ := by positivity
        have hc : 0 < F.coeff #S := (mul_pos hρ0 hk).trans_le hρ
        have hFdeg : F.natDegree = #S := by
          have h2 : #S ≤ F.natDegree := le_natDegree_of_ne_zero hc.ne'
          have h3 : F.natDegree ≠ #S + 1 := fun h => by
            have : F.leadingCoeff = 0 := by rw [leadingCoeff, h, hzero']
            rw [leadingCoeff_eq_zero.mp this, coeff_zero] at hc
            exact lt_irrefl _ hc
          lia
        have hFlead : F.leadingCoeff = F.coeff #S := by rw [leadingCoeff, hFdeg]
        refine ⟨a₁ - b₂' * #S - (q - w * #S - f * (#S * (#S - 1))) * k / F.coeff #S,
          hFdeg, hFlead ▸ hc, ?_, ?_⟩
        · rw [le_sub_comm, div_le_iff₀ hc]
          have h1 := mul_le_mul_of_nonneg_right hl₁ hk.le
          have h2 := mul_le_mul_of_nonneg_left hρ (sub_nonneg.mpr hl₁')
          linarith
        · rw [hexp, hFlead, sub_mul, div_mul_cancel₀ _ hc.ne']
          rcases hj : #S with _ | j
          · have hd0 : F.derivative.coeff 0 = 0 := by rw [coeff_derivative, ← hj]; simp [hzero']
            have hd1 : (rootPoly k S).derivative.coeff 0 = 0 := by
              rw [coeff_derivative, ← hj]; simp [hG1]
            have hk0 : (rootPoly k S).coeff 0 = k := by rw [← hj, coeff_rootPoly]
            rw [hj] at hzero' hG1 hZ1
            simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, hd0, hd1, hk0, hzero', hG1,
              hZ1,
              mul_coeff_zero, coeff_X_zero, coeff_C_zero]
            push_cast
            ring
          · have hk0 : (rootPoly k S).coeff (j + 1) = k := by rw [← hj, coeff_rootPoly]
            rw [hj] at hzero' hG1 hZ1
            simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, hk0,
              hzero', hG1, hZ1]
            push_cast
            ring
  have hFne : F ≠ 0 := fun h => hlc.ne' (by rw [h, leadingCoeff_zero])
  obtain ⟨hFeq, hFcard⟩ := eq_rootPoly hFne hsplit fun x hx => (hnext x hx).1
  have hmem : ∀ x ∈ F.roots.toFinset, F.eval x = 0 := fun x hx =>
    (mem_roots hFne).mp (Multiset.mem_toFinset.mp hx)
  classical
  let r' : ℝ → ℝ := fun x => if hx : F.eval x = 0 then ((hnext x hx).2).choose else 0
  have hr' : ∀ x (hx : F.eval x = 0), d' + κ' / (b₁' - b₂' * x) ≤ r' x ∧
      H.eval x = r' x * (x * (b₁' - b₂' * x)) * F.derivative.eval x := fun x hx => by
    simp only [r', hx, dite_true]
    exact ((hnext x hx).2).choose_spec
  refine ⟨F.roots.toFinset, F.leadingCoeff, a₀ - c / E, l', r', by rw [hFcard, hdeg'],
    hlc, hFeq, fun s hs => ?_, fun s hs => (hr' s (hmem s hs)).1, ?_, hl', ?_,
    ?_, htop, fun s hs => (hr' s (hmem s hs)).2⟩
  · by_contra hs0
    exact (hpos s (not_lt.mp hs0)).ne' (hmem s hs)
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hEpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hE₁) (sub_nonneg.mpr hE)]
  · rw [hrec]
    simp only [second, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, hzero]
    field_simp
    ring
  · have hZ := natDegree_second_le (n := n') f₀ f (hGdeg.trans (by cases hgrowth <;> lia))
    rw [hrec]
    refine (natDegree_sub_le _ _).trans (max_le ?_ hZ)
    by_cases hn : n' = 0
    · -- Both rows are constants.
      have hFc : F = C (F.coeff 0) := eq_C_of_natDegree_eq_zero (hdeg'.trans hn)
      have hG0 : (rootPoly k S).natDegree = 0 := by
        have : #S ≤ n' := by cases hgrowth <;> lia
        lia
      have hd1 : F.derivative = 0 := by rw [hFc, derivative_C]
      have hd2 : (rootPoly k S).derivative = 0 := by
        rw [eq_C_of_natDegree_eq_zero hG0, derivative_C]
      rw [hd1, hd2, hn, mul_zero, mul_zero, add_zero, add_zero]
      have h1 : (C a₀ + C a₁ * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have hu : u = 0 := by cases hgrowth <;> [lia; assumption]
      have h3 : (C c + C q * X + C u * X ^ 2 : ℝ[X]).natDegree ≤ 1 := by
        rw [hu, C_0, zero_mul, add_zero]; compute_degree
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      · refine natDegree_mul_le.trans ?_
        lia
    have hF' : F.derivative.natDegree ≤ n' - 1 := (natDegree_derivative_le F).trans (by lia)
    have hS' : #S ≤ n' := by cases hgrowth <;> lia
    have hG' : (rootPoly k S).derivative.natDegree ≤ n' - 1 :=
      (natDegree_derivative_le _).trans (by lia)
    have h1 : (C a₀ + C a₁ * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have h2 : (X * (C b₁' - C b₂' * X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
    have h3 : (C c + C q * X + C u * X ^ 2 : ℝ[X]).natDegree + #S ≤ n' + 1 := by
      cases hgrowth with
      | grow =>
          have : (C c + C q * X + C u * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
          lia
      | stall hu =>
          have : (C c + C q * X + C u * X ^ 2 : ℝ[X]).natDegree ≤ 1 := by
            rw [hu, C_0, zero_mul, add_zero]; compute_degree
          lia
    have h4 : (X * (C w₀ + C w * X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_) <;>
    · refine natDegree_mul_le.trans ?_
      lia

/-- How the number of zeros changes from one row to the next. Either the degree grows, and the
quotient of the leading coefficients is known exactly. Or the coefficient of the next power is
exactly zero, and the lag enters the following leading coefficient. -/
inductive Growth (F : ℝ[X]) (n : ℕ) (b₁ b₂' E₀ l₀ d κ a₁ q w : ℝ) : ℕ → ℝ → Prop
  /-- The degree grows by one. -/
  | grow {l₁ : ℝ} (hl : 0 < l₀) (hl₁ : l₁ ≤ a₁ - b₂' * (n + 1)) :
      Growth F n b₁ b₂' E₀ l₀ d κ a₁ q w (n + 1) l₁
  /-- The degree stalls because the coefficient of the next power vanishes. -/
  | stall {l₁ : ℝ} (htop : F.coeff (n + 1) = 0) (hl : 0 ≤ l₀)
      (hl₁ : q - w * n ≤ (a₁ - b₂' * n - l₁) * (E₀ + n * (d * b₁ + κ)))
      (hl₁' : l₁ ≤ a₁ - b₂' * n) :
      Growth F n b₁ b₂' E₀ l₀ d κ a₁ q w n l₁

/-- The induction step for consecutive rows. -/
theorem Rows.step {G F H : ℝ[X]} {n n' : ℕ}
    {b₁ b₂ b₁' b₂' : ℝ}
    {E₀ E₁ l₀ l₁ d κ d' κ' a₀ a₁ c q w₀ w : ℝ}
    (h : Rows G F n b₁ b₂ E₀ l₀ d κ)
    (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hb₁' : 0 < b₁') (hb₂' : 0 ≤ b₂') (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hdκ : 0 < d + κ) (hκ' : 0 ≤ κ') (hle : κ' ≤ (1 - d') * b₁')
    (hE₀ : 0 < E₀) (hE₁ : E₁ ≤ a₀) (hE₁' : E₁ * E₀ ≤ a₀ * E₀ - c)
    (hgrowth : Growth F n b₁ b₂' E₀ l₀ d κ a₁ q w n' l₁)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁' - C b₂' * X) * F.derivative -
      (C c + C q * X) * G + X * (C w₀ + C w * X) * G.derivative)
    (hkey : ∀ y : ℝ, 0 < y → ∃ m : ℝ, -b₁ ≤ m ∧ m ≤ b₂ * y ∧
      ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
        0 ≤ (b₁ + b₂ * y) * (c - q * y - n * ((w * y - w₀) * v)) +
          ((1 - d') * (b₁' + b₂' * y) - κ') *
            (b₁ * E₀ + b₂ * l₀ * y ^ 2 + m * (E₀ - l₀ * y) +
              n * (((b₁ + b₂ * y) * v + b₂ * y - m) *
                (d * ((b₁ + b₂ * y) * v + b₂ * y) + κ * v)))) :
    Rows F H n' b₁' b₂' E₁ l₁ d' κ' := by
  refine h.step_second le_rfl le_rfl hb₁ hb₂ hb₁' hb₂' hd hκ hdκ hκ' hle hE₀ hE₁ hE₁' ?_
    (rec_second hrec) fun y hy => ?_
  · cases hgrowth with
    | grow hl hl₁ =>
        exact .grow (h.next_coeff_pos hl) hl.le hl₁
          (by linarith [mul_le_mul_of_nonneg_right hl₁ hl.le])
    | stall htop hl hl₁ hl₁' => exact .stall rfl htop hl (by linear_combination hl₁) hl₁'
  · obtain ⟨m, hm₁, hm₂, hm⟩ := hkey y hy
    exact ⟨m, 0, hm₁, hm₂, fun v hv => by linear_combination hm v hv⟩

/-- The coefficient above the degree after growth. -/
theorem coeff_of_growth {G F H : ℝ[X]} {n : ℕ} {a₀ a₁ b₁ b₂ c q u w₀ w f₀ f : ℝ}
    (hG : G.natDegree ≤ n) (hF : F.natDegree ≤ n + 1)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁ - C b₂ * X) * F.derivative -
      (C c + C q * X + C u * X ^ 2) * G + X * (C w₀ + C w * X) * G.derivative - second f₀ f G) :
    H.coeff (n + 1 + 1) = (a₁ - b₂ * (n + 1)) * F.coeff (n + 1) - u * G.coeff n := by
  have hexp : H = C a₀ * F + X * (C a₁ * F) + X * (C b₁ * F.derivative) -
      X * (X * (C b₂ * F.derivative)) - C c * G - X * (C q * G) -
      X * (X * (C u * G)) + X * (C w₀ * G.derivative) + X * (X * (C w * G.derivative)) -
        second f₀ f G := by
    rw [hrec]; ring
  have hF2 : F.coeff (n + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hG1 : G.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hG2 : G.coeff (n + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hZ : (second f₀ f G).coeff (n + 1 + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_second_le f₀ f hG).trans_lt (by lia))
  rw [hexp]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, hF2, hG1, hG2, hZ]
  push_cast
  ring

/-- The coefficient above the degree after a stall. Both terms can raise the degree. -/
theorem coeff_of_stall {G F H : ℝ[X]} {n : ℕ} {a₀ a₁ b₁ b₂ c q u w₀ w f₀ f : ℝ}
    (hG : G.natDegree ≤ n) (hF : F.coeff (n + 1) = 0) (hu : u = 0)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁ - C b₂ * X) * F.derivative -
      (C c + C q * X + C u * X ^ 2) * G + X * (C w₀ + C w * X) * G.derivative - second f₀ f G) :
    H.coeff (n + 1) =
      (a₁ - b₂ * n) * F.coeff n - (q - w * n - f * (n * (n - 1))) * G.coeff n := by
  have hexp : H = C a₀ * F + X * (C a₁ * F) + X * (C b₁ * F.derivative) -
      X * (C b₂ * (X * F.derivative)) - C c * G - X * (C q * G) +
      X * (C w₀ * G.derivative) + X * (C w * (X * G.derivative)) -
        second f₀ f G := by
    rw [hrec, hu, C_0]; ring
  have hG1 : G.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have hX : ∀ p : ℝ[X], (X * p.derivative).coeff n = n * p.coeff n := by
    intro p
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [hexp]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, hX,
    coeff_second f₀ f hG, hF, hG1]
  ring

/-- The coefficient above the degree is exactly zero after growth with quotient zero. -/
theorem coeff_eq_zero_of_growth {G F H : ℝ[X]} {n : ℕ} {a₀ a₁ b₁ b₂ c q w₀ w : ℝ}
    (hG : G.natDegree ≤ n) (hF : F.natDegree ≤ n + 1) (h : a₁ - b₂ * (n + 1) = 0)
    (hrec : H = (C a₀ + C a₁ * X) * F + X * (C b₁ - C b₂ * X) * F.derivative -
      (C c + C q * X) * G + X * (C w₀ + C w * X) * G.derivative) :
    H.coeff (n + 1 + 1) = 0 := by
  rw [coeff_of_growth hG hF (rec_second hrec), h]
  ring

/-- One step of the number of zeros `N`, which grows by `g`, and of the lower bound `l` for the
quotient of leading coefficients. After growth the bound is exact if the lag has no quadratic part
`u`, and with one the degree grows in every row. After a stall the degree grows
again if the bound is positive or the lag raises it, and stalls again if both terms vanish. -/
def GrowsSecond (N g : ℕ → ℕ) (l b₁ b₂ a₁ q u w f E : ℕ → ℝ) (d k : ℝ) (n : ℕ) : Prop :=
  N (n + 1) = N n + g n ∧
  ((g n = 1 ∧ l (n + 1) ≤ a₁ n - b₂ (n + 1) * (N n + 1) ∧
      l (n + 1) * l n ≤ (a₁ n - b₂ (n + 1) * (N n + 1)) * l n - u n ∧
      (0 < l (n + 1) ∧ g (n + 1) = 1 ∨
        l (n + 1) = 0 ∧ g (n + 1) = 0 ∧ a₁ n - b₂ (n + 1) * (N n + 1) = 0 ∧ u n = 0)) ∨
    (g n = 0 ∧ u n = 0 ∧ g (n + 1) = 1 ∧ 0 ≤ l (n + 1) ∧ l (n + 1) ≤ a₁ n - b₂ (n + 1) * N n ∧
      q n - w n * N n - f n * (N n * (N n - 1)) ≤
        (a₁ n - b₂ (n + 1) * N n - l (n + 1)) * (E n + N n * ((d + k) * b₁ n)) ∧
      (0 < l (n + 1) ∨ q n - w n * N n - f n * (N n * (N n - 1)) < 0)) ∨
    (g n = 0 ∧ u n = 0 ∧ g (n + 1) = 0 ∧ l (n + 1) = 0 ∧ a₁ n - b₂ (n + 1) * N n = 0 ∧
      q n - w n * N n - f n * (N n * (N n - 1)) = 0))

/-- **Lag-ratio theorem.** The lag of a two-step recurrence may contain derivatives as well.
The rows interlace if an inequality for a single zero holds in every row. The numbers `d`, `k`
bound the part of the derivative term that the lag leaves at a zero `s`: at least
`d + k b₁ / (b₁ - b₂ s)` of it. The derivative weight may depend on the row; the weight of the
step to row `n + 2` has index `n + 1`. The degree may stall: `N n` is the number of zeros of
row `n`. -/
theorem strictInterl_of_recurrence_second (P : ℕ → ℝ[X]) (N g : ℕ → ℕ)
    (b₁ b₂ a₀ a₁ c q u w₀ w f₀ f E l : ℕ → ℝ) {d k : ℝ}
    (hrec : ∀ n, P (n + 2) = (C (a₀ n) + C (a₁ n) * X) * P (n + 1) +
      X * (C (b₁ (n + 1)) - C (b₂ (n + 1)) * X) * (P (n + 1)).derivative -
      (C (c n) + C (q n) * X + C (u n) * X ^ 2) * P n +
        X * (C (w₀ n) + C (w n) * X) * (P n).derivative -
      second (f₀ n) (f n) (P n))
    (hf₀ : ∀ n, 0 ≤ f₀ n) (hf : ∀ n, 0 ≤ f n)
    (hb₁ : ∀ n, 0 < b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n)
    {p s₀ s₁ : ℝ} (hP₀ : P 0 = C p) (hP₁ : P 1 = C s₀ + C s₁ * X) (hp : 0 < p)
    (hE₀ : E 0 * p ≤ s₀) (hN₀ : N 0 = 0) (hl₀ : l 0 * p = s₁)
    (hg₀ : 0 < l 0 ∧ g 0 = 1 ∨ l 0 = 0 ∧ g 0 = 0)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hdk : 0 < d + k) (hle : d + k ≤ 1) (hE : ∀ n, 0 < E n)
    (hEa : ∀ n, E (n + 1) ≤ a₀ n) (hEstep : ∀ n, E (n + 1) * E n ≤ a₀ n * E n - c n)
    (hgrows : ∀ n, GrowsSecond N g l b₁ b₂ a₁ q u w f E d k n)
    (hkey : ∀ n : ℕ, ∀ y : ℝ, 0 < y → ∃ m τ : ℝ, -b₁ n ≤ m ∧ m ≤ b₂ n * y ∧
      ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
        0 ≤ (b₁ n + b₂ n * y) * (c n - τ ^ 2 * f₀ n - (q n + τ ^ 2 * f n) * y + u n * y ^ 2 -
            N n * (((w n - 2 * τ * f n) * y - (w₀ n + 2 * τ * f₀ n)) * v +
              (f₀ n + f n * y) * v ^ 2)) +
          ((1 - d) * (b₁ (n + 1) + b₂ (n + 1) * y) - k * b₁ (n + 1)) *
            (b₁ n * E n + b₂ n * l n * y ^ 2 + m * (E n - l n * y) +
              N n * (((b₁ n + b₂ n * y) * v + b₂ n * y - m) *
                (d * ((b₁ n + b₂ n * y) * v + b₂ n * y) + k * b₁ n * v)))) (n : ℕ) :
    StrictInterl (P n) (P (n + 1)) := by
  have hκ : ∀ n, 0 ≤ k * b₁ n := fun n => mul_nonneg hk (hb₁ n).le
  have hdκ : ∀ n, 0 < d + k * b₁ n := fun n => by
    rcases hk.eq_or_lt with h | h
    · rw [← h] at hdk ⊢
      linarith
    · exact add_pos_of_nonneg_of_pos hd (mul_pos h (hb₁ n))
  have hrows : ∀ n, Rows (P n) (P (n + 1)) (N n) (b₁ n) (b₂ n) (E n) (l n) d (k * b₁ n) ∧
      0 ≤ l n ∧ (g n = 1 → 0 < (P (n + 1)).coeff (N n + 1)) ∧
      (g n = 0 → (P (n + 1)).coeff (N n + 1) = 0) := by
    intro n
    induction n with
    | zero =>
        rw [hN₀]
        have htop : (P (0 + 1)).coeff (0 + 1) = l 0 * p := by
          rw [zero_add, hP₁, hl₀]; simp [coeff_C]
        have hl : 0 ≤ l 0 := hg₀.elim (fun h => h.1.le) fun h => h.1.ge
        refine ⟨⟨∅, p, s₀ / p, l 0, fun _ => 1, rfl, hp, by simp [rootPoly_def, hP₀], by simp,
          by simp, (le_div_iff₀ hp).mpr hE₀, le_rfl, ?_, ?_, htop, by simp⟩, hl,
          fun h => ?_, fun h => ?_⟩
        · rw [zero_add, hP₀, hP₁]; simp [hp.ne']
        · rw [zero_add, hP₁]; compute_degree
        · rw [htop]
          exact mul_pos (hg₀.elim (fun h => h.1) fun h' => by lia) hp
        · rw [htop, hg₀.elim (fun h' => by lia) fun h => h.1, zero_mul]
    | succ n ih =>
        obtain ⟨ih, hl, hup, hflat⟩ := ih
        have hstep : ∀ {n'}, GrowthSecond (P (n + 1)) (N n) (b₁ n) (b₂ (n + 1)) (E n) (l n) d
            (k * b₁ n) (a₁ n) (q n) (u n) (w n) (f n) n' (l (n + 1)) →
            Rows (P (n + 1)) (P (n + 2)) n' (b₁ (n + 1)) (b₂ (n + 1)) (E (n + 1)) (l (n + 1)) d
              (k * b₁ (n + 1)) :=
          fun h => ih.step_second (hf₀ n) (hf n) (hb₁ n) (hb₂ n) (hb₁ (n + 1)) (hb₂ (n + 1)) hd
            (hκ n) (hdκ n)
            (hκ (n + 1)) (mul_le_mul_of_nonneg_right (by linarith) (hb₁ (n + 1)).le) (hE n)
            (hEa n) (hEstep n) h (hrec n) (hkey n)
        obtain ⟨hG, hF⟩ := ih.natDegree_le
        obtain ⟨hN, ⟨hg, hl₁, hlu, hnext⟩ | ⟨hg, hu, hg₁, hl₁, hle₁, hlag, hpos⟩ |
          ⟨hg, hu, hg₁, hl₁, hlead, hlag⟩⟩ := hgrows n <;> rw [hN, hg]
        · have hc := coeff_of_growth hG hF (hrec n)
          have hrow := hstep (.grow (hup hg) hl hl₁ hlu)
          rcases hnext with ⟨h, hg₁⟩ | ⟨h, hg₁, hA, hu⟩
          · exact ⟨hrow, h.le, fun _ => hrow.next_coeff_pos h, fun h' => by lia⟩
          · refine ⟨hrow, h.ge, fun h' => by lia, fun _ => ?_⟩
            rw [hc, hA, hu, zero_mul, zero_mul, sub_zero]
        · have hc := coeff_of_stall hG (hflat hg) hu (hrec n)
          have hrow := hstep (.stall hu (hflat hg) hl (by rwa [← add_mul]) hle₁)
          refine ⟨hrow, hl₁, fun _ => ?_, fun h' => by lia⟩
          have hF₀ := hrow.coeff_pos
          have hG₀ := ih.coeff_pos
          rcases hpos with h | h
          · exact hrow.next_coeff_pos h
          · rw [add_zero, hc]
            nlinarith [mul_nonneg (hl₁.trans hle₁) hF₀.le, mul_pos (neg_pos.mpr h) hG₀]
        · have hc := coeff_of_stall hG (hflat hg) hu (hrec n)
          refine ⟨hstep (.stall hu (hflat hg) hl ?_ (by rw [hl₁, hlead])), hl₁.ge,
            fun h' => by lia, fun _ => ?_⟩
          · rw [hl₁, hlead, hlag, sub_zero, zero_mul]
          · rw [add_zero, hc, hlead, hlag, zero_mul, zero_mul, sub_zero]
  exact (hrows n).1.interlaces (hb₁ n) (hb₂ n) hd (hκ n) (hE n) (hrows n).2.1

/-- Products of earlier values, which clear the denominators of a recurrence. -/
def clearing (D : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => D n * clearing D n

/-- Clearing the denominators does not change the zeros. -/
theorem strictInterl_of_clearing {P : ℕ → ℝ[X]} {D : ℕ → ℝ} {n : ℕ} (hD : ∀ n, 0 < D n)
    (h : StrictInterl (C (clearing D n) * P n) (C (clearing D (n + 1)) * P (n + 1))) :
    StrictInterl (P n) (P (n + 1)) := by
  have hpos : ∀ n, clearing D n ≠ 0 := by
    intro n
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => exact mul_ne_zero (hD n).ne' ih
  have h' := (h.C_mul_left (inv_ne_zero (hpos n))).C_mul_right (inv_ne_zero (hpos (n + 1)))
  simpa only [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hpos _), C_1, one_mul] using h'

/-- One step of the number of zeros `N` and of the lower bound `l` for the quotient of leading
coefficients. While the degree grows, a zero bound must be exact, and then the degree stalls. -/
def Grows (N : ℕ → ℕ) (l b₁ b₂ a₁ q w E : ℕ → ℝ) (d k : ℝ) (n : ℕ) : Prop :=
  (0 < l n ∧ N (n + 1) = N n + 1 ∧ l (n + 1) = a₁ n - b₂ (n + 1) * (N n + 1)) ∨
  (l n = 0 ∧ N (n + 1) = N n ∧ 0 < l (n + 1) ∧ l (n + 1) ≤ a₁ n - b₂ (n + 1) * N n ∧
    q n - w n * N n ≤ (a₁ n - b₂ (n + 1) * N n - l (n + 1)) * (E n + N n * ((d + k) * b₁ n)))

/-- The growth data of `Grows` as growth data of `GrowsSecond`, with `g n = N (n + 1) - N n`. -/
private theorem growsSecond_of_grows {N : ℕ → ℕ} {l b₁ b₂ a₁ q w E : ℕ → ℝ} {d k : ℝ}
    (h : ∀ n, Grows N l b₁ b₂ a₁ q w E d k n) (n : ℕ) :
    GrowsSecond N (fun n => N (n + 1) - N n) l b₁ b₂ a₁ q (fun _ => 0) w (fun _ => 0) E d k n := by
  unfold GrowsSecond
  rcases h n with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ <;>
    rcases h (n + 1) with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3', h4', h5'⟩
  · exact ⟨by lia, Or.inl ⟨by lia, h3.le, by rw [h3]; linarith, Or.inl ⟨h1', by lia⟩⟩⟩
  · exact ⟨by lia, Or.inl ⟨by lia, h3.le, by rw [h3]; linarith,
      Or.inr ⟨h1', by lia, by rw [← h3, h1'], rfl⟩⟩⟩
  · exact ⟨by lia, Or.inr (Or.inl ⟨by lia, rfl, by lia, h3.le, h4, by linear_combination h5,
      Or.inl h3⟩)⟩
  · exact absurd h1' h3.ne'

/-- **Lag-ratio theorem.** The lag of a two-step recurrence may contain a derivative as well.
The rows interlace if an inequality for a single zero holds in every row. The numbers `d`, `k`
bound the part of the derivative term that the lag leaves at a zero `s`: at least
`d + k b₁ / (b₁ - b₂ s)` of it. The derivative weight may depend on the row; the weight of the
step to row `n + 2` has index `n + 1`. The degree may stall: `N n` is the number of zeros of
row `n`. -/
theorem strictInterl_of_recurrence (P : ℕ → ℝ[X]) (N : ℕ → ℕ)
    (b₁ b₂ a₀ a₁ c q w₀ w E l : ℕ → ℝ) {d k : ℝ}
    (hrec : ∀ n, P (n + 2) = (C (a₀ n) + C (a₁ n) * X) * P (n + 1) +
      X * (C (b₁ (n + 1)) - C (b₂ (n + 1)) * X) * (P (n + 1)).derivative -
      (C (c n) + C (q n) * X) * P n + X * (C (w₀ n) + C (w n) * X) * (P n).derivative)
    (hb₁ : ∀ n, 0 < b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n)
    {p s₀ s₁ : ℝ} (hP₀ : P 0 = C p) (hP₁ : P 1 = C s₀ + C s₁ * X) (hp : 0 < p)
    (hE₀ : E 0 * p ≤ s₀) (hN₀ : N 0 = 0) (hl₀ : l 0 * p = s₁)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hdk : 0 < d + k) (hle : d + k ≤ 1) (hE : ∀ n, 0 < E n)
    (hEa : ∀ n, E (n + 1) ≤ a₀ n) (hEstep : ∀ n, E (n + 1) * E n ≤ a₀ n * E n - c n)
    (hgrows : ∀ n, Grows N l b₁ b₂ a₁ q w E d k n)
    (hkey : ∀ n : ℕ, ∀ y : ℝ, 0 < y → ∃ m : ℝ, -b₁ n ≤ m ∧ m ≤ b₂ n * y ∧
      ∀ v : ℝ, 0 ≤ v ∨ v ≤ -1 →
        0 ≤ (b₁ n + b₂ n * y) * (c n - q n * y - N n * ((w n * y - w₀ n) * v)) +
          ((1 - d) * (b₁ (n + 1) + b₂ (n + 1) * y) - k * b₁ (n + 1)) *
            (b₁ n * E n + b₂ n * l n * y ^ 2 + m * (E n - l n * y) +
              N n * (((b₁ n + b₂ n * y) * v + b₂ n * y - m) *
                (d * ((b₁ n + b₂ n * y) * v + b₂ n * y) + k * b₁ n * v)))) (n : ℕ) :
    StrictInterl (P n) (P (n + 1)) := by
  refine strictInterl_of_recurrence_second P N (fun n => N (n + 1) - N n) b₁ b₂ a₀ a₁ c q
    (fun _ => 0) w₀ w (fun _ => 0) (fun _ => 0) E l (fun n => rec_second (hrec n))
    (fun _ => le_rfl) (fun _ => le_rfl) hb₁ hb₂ hP₀ hP₁ hp hE₀ hN₀ hl₀ ?_ hd hk hdk hle hE hEa
    hEstep (growsSecond_of_grows hgrows) (fun n y hy => ?_) n
  · rcases hgrows 0 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, by lia⟩
    · exact Or.inr ⟨h1, by lia⟩
  · obtain ⟨m, hm₁, hm₂, hm⟩ := hkey n y hy
    exact ⟨m, 0, hm₁, hm₂, fun v hv => by linear_combination hm v hv⟩

/-- The left side of the condition for one zero, with `m = θ * b₂ * y`. The weights `b₁`, `b₂`
belong to the current row and `b₁'`, `b₂'` to the next one. -/
def flux (d k θ b₁ b₂ b₁' b₂' : ℝ) (c q w₀ w E l N y v : ℝ) : ℝ :=
  (b₁ + b₂ * y) * (c - q * y - N * ((w * y - w₀) * v)) +
    ((1 - d) * (b₁' + b₂' * y) - k * b₁') *
      (b₁ * E + b₂ * l * y ^ 2 + θ * (b₂ * y) * (E - l * y) +
        N * (((b₁ + b₂ * y) * v + b₂ * y - θ * (b₂ * y)) *
          (d * ((b₁ + b₂ * y) * v + b₂ * y) + k * b₁ * v)))

/-- The lag-ratio theorem with one constant `θ` for the free parameter `m`. All conditions are
polynomial inequalities in the row and at most two nonnegative variables. -/
theorem strictInterl_of_flux (P : ℕ → ℝ[X]) (N : ℕ → ℕ)
    (b₁ b₂ a₀ a₁ c q w₀ w E l : ℕ → ℝ) (d k θ : ℝ)
    (hrec : ∀ n, P (n + 2) = (C (a₀ n) + C (a₁ n) * X) * P (n + 1) +
      X * (C (b₁ (n + 1)) - C (b₂ (n + 1)) * X) * (P (n + 1)).derivative -
      (C (c n) + C (q n) * X) * P n + X * (C (w₀ n) + C (w n) * X) * (P n).derivative)
    (hb₁ : ∀ n, 0 < b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hdk : 0 < d + k) (hle : d + k ≤ 1) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {p s₀ s₁ : ℝ} (hP₀ : P 0 = C p) (hP₁ : P 1 = C s₀ + C s₁ * X) (hp : 0 < p)
    (hE₀ : E 0 * p ≤ s₀) (hN₀ : N 0 = 0) (hl₀ : l 0 * p = s₁)
    (hE : ∀ n, 0 < E n) (hEa : ∀ n, E (n + 1) ≤ a₀ n)
    (hEstep : ∀ n, E (n + 1) * E n ≤ a₀ n * E n - c n)
    (hgrows : ∀ n, Grows N l b₁ b₂ a₁ q w E d k n)
    (hright : ∀ n : ℕ, ∀ y t : ℝ, 0 ≤ y → 0 ≤ t → 0 ≤ flux d k θ (b₁ n) (b₂ n) (b₁ (n + 1))
      (b₂ (n + 1)) (c n) (q n) (w₀ n) (w n) (E n) (l n) (N n) y t)
    (hleft : ∀ n : ℕ, ∀ y t : ℝ, 0 ≤ y → 0 ≤ t → 0 ≤ flux d k θ (b₁ n) (b₂ n) (b₁ (n + 1))
      (b₂ (n + 1)) (c n) (q n) (w₀ n) (w n) (E n) (l n) (N n) y (-1 - t)) (n : ℕ) :
    StrictInterl (P n) (P (n + 1)) := by
  refine strictInterl_of_recurrence P N b₁ b₂ a₀ a₁ c q w₀ w E l hrec hb₁ hb₂
    hP₀ hP₁ hp hE₀ hN₀ hl₀ hd hk hdk hle hE hEa hEstep hgrows ?_ n
  intro n y hy
  have h := mul_nonneg (hb₂ n) hy.le
  refine ⟨θ * (b₂ n * y), by nlinarith [mul_nonneg hθ h, hb₁ n], by nlinarith, fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact hright n y v hy.le hv
  · have := hleft n y (-1 - v) hy.le (by linarith)
    rwa [show -1 - (-1 - v) = v by ring] at this

/-- The left side of the condition for one zero, with
`m = θ * b₂ * y - η * b₁`. The weights `b₁`, `b₂`
belong to the current row and `b₁'`, `b₂'` to the next one. -/
def fluxSecond (d k θ η b₁ b₂ b₁' b₂' : ℝ) (c q u w₀ w f₀ f E l N y v : ℝ) : ℝ :=
  (b₁ + b₂ * y) * (c - q * y + u * y ^ 2 - N * ((w * y - w₀) * v + (f₀ + f * y) * v ^ 2)) +
    ((1 - d) * (b₁' + b₂' * y) - k * b₁') *
      (b₁ * E + b₂ * l * y ^ 2 + (θ * (b₂ * y) - η * b₁) * (E - l * y) +
        N * (((b₁ + b₂ * y) * v + b₂ * y - (θ * (b₂ * y) - η * b₁)) *
          (d * ((b₁ + b₂ * y) * v + b₂ * y) + k * b₁ * v)))

/-- The theorem with constants `θ`, `η` for the free parameter `m`. All conditions are polynomial
inequalities in the row and at most two nonnegative variables. -/
theorem strictInterl_of_flux_second (P : ℕ → ℝ[X]) (N g : ℕ → ℕ)
    (b₁ b₂ a₀ a₁ c q u w₀ w f₀ f E l : ℕ → ℝ) (d k θ η τ : ℝ)
    (hrec : ∀ n, P (n + 2) = (C (a₀ n) + C (a₁ n) * X) * P (n + 1) +
      X * (C (b₁ (n + 1)) - C (b₂ (n + 1)) * X) * (P (n + 1)).derivative -
      (C (c n) + C (q n) * X + C (u n) * X ^ 2) * P n +
        X * (C (w₀ n) + C (w n) * X) * (P n).derivative -
      second (f₀ n) (f n) (P n))
    (hf₀ : ∀ n, 0 ≤ f₀ n) (hf : ∀ n, 0 ≤ f n)
    (hb₁ : ∀ n, 0 < b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hdk : 0 < d + k) (hle : d + k ≤ 1) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    {p s₀ s₁ : ℝ} (hP₀ : P 0 = C p) (hP₁ : P 1 = C s₀ + C s₁ * X) (hp : 0 < p)
    (hE₀ : E 0 * p ≤ s₀) (hN₀ : N 0 = 0) (hl₀ : l 0 * p = s₁)
    (hg₀ : 0 < l 0 ∧ g 0 = 1 ∨ l 0 = 0 ∧ g 0 = 0)
    (hE : ∀ n, 0 < E n) (hEa : ∀ n, E (n + 1) ≤ a₀ n)
    (hEstep : ∀ n, E (n + 1) * E n ≤ a₀ n * E n - c n)
    (hgrows : ∀ n, GrowsSecond N g l b₁ b₂ a₁ q u w f E d k n)
    (hright : ∀ n : ℕ, ∀ y t : ℝ, 0 ≤ y → 0 ≤ t → 0 ≤ fluxSecond d k θ η (b₁ n) (b₂ n) (b₁ (n + 1))
      (b₂ (n + 1)) (c n - τ ^ 2 * f₀ n) (q n + τ ^ 2 * f n) (u n) (w₀ n + 2 * τ * f₀ n)
      (w n - 2 * τ * f n) (f₀ n) (f n) (E n) (l n) (N n) y t)
    (hleft : ∀ n : ℕ, ∀ y t : ℝ, 0 ≤ y → 0 ≤ t → 0 ≤ fluxSecond d k θ η (b₁ n) (b₂ n) (b₁ (n + 1))
      (b₂ (n + 1)) (c n - τ ^ 2 * f₀ n) (q n + τ ^ 2 * f n) (u n) (w₀ n + 2 * τ * f₀ n)
      (w n - 2 * τ * f n) (f₀ n) (f n) (E n) (l n) (N n) y (-1 -
      t)) (n : ℕ) :
    StrictInterl (P n) (P (n + 1)) := by
  refine strictInterl_of_recurrence_second P N g b₁ b₂ a₀ a₁ c q u w₀ w f₀ f E l hrec hf₀ hf hb₁ hb₂
    hP₀ hP₁ hp hE₀ hN₀ hl₀ hg₀ hd hk hdk hle hE hEa hEstep hgrows ?_ n
  intro n y hy
  have h := mul_nonneg (hb₂ n) hy.le
  refine ⟨θ * (b₂ n * y) - η * b₁ n, τ,
    by nlinarith [mul_nonneg hθ h, mul_le_mul_of_nonneg_right hη₁ (hb₁ n).le],
    by nlinarith [mul_nonneg hη (hb₁ n).le], fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact hright n y v hy.le hv
  · have := hleft n y (-1 - v) hy.le (by linarith)
    rwa [show -1 - (-1 - v) = v by ring] at this

end

end RealRooted.LagRatio
