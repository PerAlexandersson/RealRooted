module

public import RealRooted.DerivativeRecurrence.HalfStepLag
import RealRooted.CommonInterleaver.RootDesc
import RealRooted.Interlacing.WindowInduction
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Euler-transformed lag recurrences

We treat seeded recurrences
`A (q + k) = thetaPlusOne (A (q + k - 1)) + c q * X * thetaPlusOne (A q)`.
For `k ≥ 2` and positive weights, interleaving each row with its Euler image
gives pairwise interlacing windows of `2 k - 1` states. The proof uses Wagner's
cones and the endpoint-controlled chain lemma, rather than transitivity.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Sliding a half-step window when the lag term is an odd (Euler) state. -/
theorem HalfStepWindow.succ_of_euler_lag {H : ℕ → ℝ[X]} {k : ℕ} {c : ℕ → ℝ}
    (hk : 2 ≤ k)
    (hodd : ∀ m, H (2 * m + 1) = thetaPlusOne (H (2 * m)))
    (heven : ∀ q, H (2 * (q + k)) =
      H (2 * (q + k) - 1) + C (c q) * X * H (2 * q + 1))
    (hc : ∀ q, 0 < c q) (hnn : ∀ n, HasNonnegCoeffs (H n)) {n : ℕ}
    (h : HalfStepWindow H (k - 1) n) : HalfStepWindow H (k - 1) (n + 1) := by
  have key : StrictInterl (H (n + 2 * (k - 1))) (H (n + 2 * (k - 1) + 1)) ∧
      StrictInterl (H (n + 1)) (H (n + 2 * (k - 1) + 1)) := by
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hs := h (2 * (t + k - 1)) (2 * (t + k - 1)) (by lia) le_rfl (by lia)
      rw [show 2 * t + 2 * (k - 1) = 2 * (t + k - 1) by lia, hodd, hodd]
      exact ⟨strictInterl_self_thetaPlusOne_of_nonneg hs.1.1 hs.1.2 (hnn _),
        (h _ _ (by lia) (by lia) (by lia)).thetaPlusOne⟩
    · have heq := heven t
      rw [show 2 * (t + k) = 2 * t + 1 + 2 * (k - 1) + 1 by lia, Nat.add_sub_cancel] at heq
      have hvv := h (2 * t + 1) (2 * t + 1) (by lia) le_rfl (by lia)
      have huu := h (2 * t + 1 + 2 * (k - 1)) (2 * t + 1 + 2 * (k - 1)) (by lia) le_rfl le_rfl
      have step {p : ℝ[X]} (hu : StrictInterl p (H (2 * t + 1 + 2 * (k - 1))))
          (hv : StrictInterl p (X * H (2 * t + 1))) :
          StrictInterl p (H (2 * t + 1 + 2 * (k - 1) + 1)) := by
        rw [heq]
        exact StrictInterl.add_mul_X_of_common_left (hc _) hu hv
          ((hnn _).pos_leadingCoeff huu.1.1) ((hnn _).pos_leadingCoeff hvv.1.1).X_mul
      exact ⟨step huu (strictInterl_mul_X_of_strictInterl_of_nonneg
          (h _ _ (by lia) (by lia) (by lia)) (hnn _) (hnn _)),
        step (h _ _ (by lia) (by lia) (by lia))
          (strictInterl_mul_X_of_strictInterl_of_nonneg
            (h _ _ (by lia) (by lia) (by lia)) (hnn _) (hnn _))⟩
  refine strictInterl_chain_of_consecutive_of_endpoint H (n + 1) (n + 1 + 2 * (k - 1))
    (fun i h1 h2 => (Nat.lt_or_eq_of_le (show i ≤ n + 2 * (k - 1) by lia)).elim
      (h i (i + 1) (by lia) (by lia)) fun e => e ▸ key.1)
    (add_right_comm n 1 (2 * (k - 1)) ▸ key.2)

/-- A seeded positive recurrence whose delayed summand is an Euler image. -/
structure EulerLagRows (A : ℕ → ℝ[X]) (k : ℕ) (c : ℕ → ℝ) : Prop where
  /-- The lag is at least two. -/
  two_le : 2 ≤ k
  /-- Below the lag, every row is the constant one. -/
  seed : ∀ m, m < k → A m = 1
  /-- The Euler-transformed lag recurrence. -/
  step : ∀ q, A (q + k) = thetaPlusOne (A (q + k - 1)) +
    C (c q) * X * thetaPlusOne (A q)
  /-- Every lag weight is positive. -/
  pos : ∀ q, 0 < c q

namespace EulerLagRows

variable {A : ℕ → ℝ[X]} {k : ℕ} {c : ℕ → ℝ}

/-- Every row of an Euler-lag recurrence has nonnegative coefficients. -/
theorem hasNonnegCoeffs (h : EulerLagRows A k c) (m : ℕ) : HasNonnegCoeffs (A m) := by
  have hk := h.two_le
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < k
    · rw [h.seed m hm]
      exact hasNonnegCoeffs_one
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + k := ⟨m - k, by lia⟩
      rw [h.step q, mul_assoc]
      exact (ih (q + k - 1) (by lia)).thetaPlusOne.add
        (hasNonnegCoeffs_C_mul (h.pos q).le
          (hasNonnegCoeffs_X.mul (ih q (by lia)).thetaPlusOne))

/-- Every state in the interleaved Euler-lag family has nonnegative coefficients. -/
theorem hasNonnegCoeffs_halfStepSeq (h : EulerLagRows A k c) (n : ℕ) :
    HasNonnegCoeffs (halfStepSeq A n) :=
  hasNonnegCoeffs_halfStepSeq_of_forall h.hasNonnegCoeffs n

/-- Every half-step window of `2 k - 1` states is pairwise interlacing. -/
theorem halfStepWindow (h : EulerLagRows A k c) (n : ℕ) :
    HalfStepWindow (halfStepSeq A) (k - 1) n := by
  have hk := h.two_le
  induction n with
  | zero =>
    have hseed (i : ℕ) (hi : i ≤ 2 * (k - 1)) : halfStepSeq A i = 1 := by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [halfStepSeq_two_mul, h.seed m (by lia)]
      · rw [halfStepSeq_two_mul_add_one, h.seed m (by lia), thetaPlusOne_one]
    intro i j _ hij hj
    rw [hseed i (by lia), hseed j (by lia)]
    exact StrictInterl.refl one_ne_zero Polynomial.Splits.one
  | succ n ih =>
    refine ih.succ_of_euler_lag hk
      (fun m ↦ by rw [halfStepSeq_two_mul_add_one, halfStepSeq_two_mul]) ?_
      h.pos h.hasNonnegCoeffs_halfStepSeq
    intro q
    rw [halfStepSeq_two_mul, show 2 * (q + k) - 1 = 2 * (q + k - 1) + 1 by lia,
      halfStepSeq_two_mul_add_one, halfStepSeq_two_mul_add_one, h.step q]

/-- Rows at distance at most `k - 1` strictly interlace in an Euler-lag recurrence. -/
theorem strictInterl_add_of_lt (h : EulerLagRows A k c) (m : ℕ) {r : ℕ} (hr : r < k) :
    StrictInterl (A m) (A (m + r)) := by
  have := h.halfStepWindow (2 * m) (2 * m) (2 * (m + r)) le_rfl (by lia) (by lia)
  rwa [halfStepSeq_two_mul, halfStepSeq_two_mul] at this

/-- Every row of an Euler-lag recurrence is nonzero and splits over the reals. -/
theorem ne_zero_and_splits (h : EulerLagRows A k c) (m : ℕ) : A m ≠ 0 ∧ (A m).Splits :=
  (h.strictInterl_add_of_lt m (by have := h.two_le; lia : 0 < k)).1

/-- Every row of an Euler-lag recurrence is a PF polynomial. -/
theorem isPFPolynomial (h : EulerLagRows A k c) (m : ℕ) : IsPFPolynomial (A m) :=
  IsPFPolynomial.of_realRooted_nonneg (h.hasNonnegCoeffs m) (h.ne_zero_and_splits m).2

end EulerLagRows

/-!
## Triangularizing two-lag Euler recurrences

The first difference relative to a sequence of operators can satisfy a scalar
recurrence even when the operators do not commute with multiplication. The
product formula below is an equivalence and needs no nonvanishing hypotheses.

For a theta recurrence the lag coefficients give a direct test for this form.
The cycle-partition family illustrates the constant operator case. We start
at row one so that the exceptional empty row plays no role.

See [RealRooted #2515](https://github.com/PerAlexandersson/RealRooted/issues/2515).
-/

/-- Triangularization of a two-lag recurrence. Each step multiplies the residual
`q (n + 1) - L n (q n)` by the next factor. This works for arbitrary maps `L n`,
including when a zero factor makes all later residuals vanish. -/
theorem lagTwo_iff_sub_eq_prod_mul {R : Type*} [CommRing R] (q h : ℕ → R) (L : ℕ → R → R) :
    (∀ n, q (n + 2) = L (n + 1) (q (n + 1)) + h (n + 1) * q (n + 1) -
      h (n + 1) * L n (q n)) ↔
    ∀ n, q (n + 1) - L n (q n) =
      (∏ i ∈ Finset.range n, h (i + 1)) * (q 1 - L 0 (q 0)) := by
  constructor
  · intro hq n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      linear_combination hq n + h (n + 1) * ih
  · intro hr n
    have hs := hr (n + 1)
    rw [Finset.prod_range_succ] at hs
    linear_combination hs - h (n + 1) * hr n

/-- Recognize a factored Euler recurrence from its polynomial coefficients.
Here `a n` and `b n` act on row `n` in the leading operator, and `c n` and
`d n` act on row `n` in the lag. The factor `h` stays outside `theta`. -/
theorem theta_lagTwo_iff_sub_eq_prod_mul (q a b c d h : ℕ → ℝ[X])
    (hc : ∀ n, c n = -h (n + 1) * (a n - h n))
    (hd : ∀ n, d n = -h (n + 1) * b n) :
    (∀ n, q (n + 2) = a (n + 1) * q (n + 1) + b (n + 1) * theta (q (n + 1)) +
      c n * q n + d n * theta (q n)) ↔
    ∀ n, q (n + 1) - ((a n - h n) * q n + b n * theta (q n)) =
      (∏ i ∈ Finset.range n, h (i + 1)) *
        (q 1 - ((a 0 - h 0) * q 0 + b 0 * theta (q 0))) := by
  rw [← lagTwo_iff_sub_eq_prod_mul q h (fun n p ↦ (a n - h n) * p + b n * theta p)]
  apply forall_congr'
  intro n
  rw [hc, hd]
  apply iff_of_eq
  apply congrArg (q (n + 2) = ·)
  ring

/-- Closed form for the cycle-partition recurrence with arbitrary real
Euler coefficient `r`. The recurrence starts at row three. The first two
positive rows select the orbit of `1` and an alternating correction. -/
theorem eq_iterate_add_of_cycle_recurrence (q : ℕ → ℝ[X]) (r : ℝ)
    (h₁ : q 1 = 0) (h₂ : q 2 = X * (X + C r - 1))
    (hq : ∀ n, q (n + 3) =
      ((X - 2) * q (n + 2) + C r * theta (q (n + 2))) +
        ((X - 1) * q (n + 1) + C r * theta (q (n + 1)))) (n : ℕ) :
    q (n + 1) = (fun p : ℝ[X] ↦ (X - 1) * p + C r * theta p)^[n + 1] 1 +
      (-1) ^ (n + 1) * (X - 1) := by
  let L (p : ℝ[X]) := (X - 1) * p + C r * theta p
  have hstep := (lagTwo_iff_sub_eq_prod_mul (fun i ↦ q (i + 1)) (fun _ ↦ -1)
    (fun _ ↦ L)).mp (by
      intro i
      change q (i + 3) = L (q (i + 2)) + -1 * q (i + 2) - -1 * L (q (i + 1))
      rw [hq i]
      dsimp [L]
      ring)
  have hsign (k : ℕ) (p : ℝ[X]) : L ((-1) ^ k * p) = (-1) ^ k * L p := by
    induction k with
    | zero => rw [pow_zero, one_mul, one_mul]
    | succ k ih =>
      have hneg (s : ℝ[X]) : L (-s) = -L s := by
        simp only [L, theta, map_neg, mul_neg]
        ring
      rw [pow_succ, mul_neg_one, neg_mul, neg_mul, hneg, ih]
  have hL : L 1 = X - 1 := by simp [L, theta]
  have hseed : X * (X + C r - 1) = L (X - 1) + (X - 1) := by
    simp only [L, theta, map_sub, derivative_X, derivative_one, sub_zero, mul_one]
    ring
  change q (n + 1) = L^[n + 1] 1 + (-1) ^ (n + 1) * (X - 1)
  induction n with
  | zero => simp [h₁, hL]
  | succ n ih =>
    have hs : q (n + 2) - L (q (n + 1)) = (-1) ^ n * (L (X - 1) + (X - 1)) := by
      simpa [h₁, h₂, hseed, L, theta] using hstep n
    have hadd (p s : ℝ[X]) : L (p + s) = L p + L s := by
      simp only [L, theta, map_add]
      ring
    rw [sub_eq_iff_eq_add.mp hs, ih, hadd, hsign, Function.iterate_succ_apply' L (n + 1)]
    ring

end RealRooted
