/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Lie–Trotter product formula

For bounded operators `A` and `B` on a real Banach space,
`(exp ((t / n) • A) * exp ((t / n) • B)) ^ n` tends to `exp (t • (A + B))`.
No commutativity hypothesis is needed. The proof bounds the one-step defect by `C s²` from the
exponential power series and telescopes the difference of `n`-th powers. The same argument,
`tendsto_pow_exp_of_norm_sub_exp_le`, gives Euler's limit `(1 + (t / n) • A) ^ n → exp (t • A)`
and any other product formula with a quadratic one-step defect.

The proof was found by Aristotle (Harmonic).
-/

public section

open Filter Topology

noncomputable section

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private lemma norm_pow_le_of_one (h1 : ‖(1 : 𝔸)‖ ≤ 1) (X : 𝔸) (n : ℕ) :
    ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  rcases n with _ | n
  · simpa using h1
  · exact norm_pow_le' X n.succ_pos

private lemma real_exp_eq_tsum (r : ℝ) : Real.exp r = ∑' n : ℕ, r ^ n / n.factorial := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

omit [CompleteSpace 𝔸] in
private lemma norm_exp_le' (h1 : ‖(1 : 𝔸)‖ ≤ 1) (X : 𝔸) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, real_exp_eq_tsum]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' X)).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.norm_expSeries_summable' X)
    (Real.summable_pow_div_factorial _)
  rw [norm_smul, div_eq_inv_mul, norm_inv, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_of_one h1 X n) (by positivity)

private theorem norm_exp_sub_one_sub_le (X : 𝔸) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  have key : NormedSpace.exp X - 1 - X =
      ∑' n : ℕ, ((n + 2).factorial⁻¹ : ℝ) • X ^ (n + 2) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    beta_reduce
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add]
    simp
  have hn : Summable fun n : ℕ => ‖((n + 2).factorial⁻¹ : ℝ) • X ^ (n + 2)‖ :=
    (summable_nat_add_iff 2).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
  rw [key, real_exp_eq_tsum, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum (fun n => ?_) hn
    ((Real.summable_pow_div_factorial _).mul_left _))
  rw [norm_smul, norm_inv, Real.norm_natCast,
    show ‖X‖ ^ 2 * (‖X‖ ^ n / n.factorial) = (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 2) by ring]
  gcongr
  · lia
  · exact norm_pow_le' X (by lia)

private lemma exp_pow_eq (X : 𝔸) (k : ℕ) :
    NormedSpace.exp X ^ k = NormedSpace.exp ((k : ℝ) • X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.refl X).smul_left _)
      ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)]
    congr 1; push_cast; rw [add_smul, one_smul]

/-- The second-order remainder of `exp (s • X)` is `O(s²)`, uniformly for `|s| ≤ T`. -/
theorem NormedSpace.norm_exp_smul_sub_one_sub_le (X : 𝔸) {s T : ℝ} (hs : |s| ≤ T) :
    ‖NormedSpace.exp (s • X) - 1 - s • X‖ ≤ ‖X‖ ^ 2 * Real.exp (T * ‖X‖) * s ^ 2 := by
  refine (norm_exp_sub_one_sub_le _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs (norm_nonneg X))
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖X‖)]

omit [CompleteSpace 𝔸] in
private lemma norm_one_add_smul_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (s : ℝ) (X : 𝔸) :
    ‖1 + s • X‖ ≤ 1 + |s| * ‖X‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]; linarith

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private lemma trotter_identity (a b c x y : 𝔸) :
    a * b - c = (a - 1 - x) * b + (1 + x) * (b - 1 - y) + x * y - (c - 1 - (x + y)) := by
  noncomm_ring

private theorem local_estimate (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) (T s : ℝ) (hs : |s| ≤ T) :
    ‖NormedSpace.exp (s • A) * NormedSpace.exp (s • B) -
        NormedSpace.exp (s • (A + B))‖ ≤
      (‖A‖ ^ 2 * Real.exp (T * ‖A‖) * Real.exp (T * ‖B‖)
        + (1 + T * ‖A‖) * (‖B‖ ^ 2 * Real.exp (T * ‖B‖)) + ‖A‖ * ‖B‖
        + ‖A + B‖ ^ 2 * Real.exp (T * ‖A + B‖)) * s ^ 2 := by
  have hT : ∀ X : 𝔸, |s| * ‖X‖ ≤ T * ‖X‖ := fun X => mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have e (X : 𝔸) := NormedSpace.norm_exp_smul_sub_one_sub_le X hs
  have eB : ‖NormedSpace.exp (s • B)‖ ≤ Real.exp (T * ‖B‖) := by
    refine (norm_exp_le' h1 _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact hT B
  have o : ‖1 + s • A‖ ≤ 1 + T * ‖A‖ := (norm_one_add_smul_le h1 s A).trans
    (by linarith [hT A])
  rw [trotter_identity _ _ _ (s • A) (s • B), smul_mul_smul, ← smul_add]
  have hAB : ‖(s * s) • (A * B)‖ ≤ ‖A‖ * ‖B‖ * s ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul_self, ← sq]
    nlinarith [norm_mul_le A B, sq_nonneg s]
  have p1 := (norm_mul_le _ _).trans
    (mul_le_mul (e A) eB (norm_nonneg _) (by positivity))
  have p2 := (norm_mul_le _ _).trans (mul_le_mul o (e B) (norm_nonneg _) (by
    have := abs_nonneg s; nlinarith [norm_nonneg A]))
  refine (norm_sub_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
  linarith [e (A + B)]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem telescope (P Q : 𝔸) (M K : ℝ) (hP : ‖P‖ ≤ M) (hM : 1 ≤ M) :
    ∀ n : ℕ, (∀ k < n, ‖Q ^ k‖ ≤ K) →
      ‖P ^ n - Q ^ n‖ ≤ n * ‖P - Q‖ * K * M ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hQ
    have hK : 0 ≤ K := (norm_nonneg _).trans (hQ 0 (by lia))
    have ih' := ih (fun k hk => hQ k (by lia))
    have hMn : 1 ≤ M ^ n := one_le_pow₀ hM
    have hδ := mul_nonneg (norm_nonneg (P - Q)) hK
    have eq : P ^ (n + 1) - Q ^ (n + 1) = P * (P ^ n - Q ^ n) + (P - Q) * Q ^ n := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [eq]
    grw [norm_add_le, norm_mul_le, norm_mul_le, hP, ih', hQ n (by lia)]
    push_cast
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hMn hM) hδ]



/-- **Product formulas with a quadratic defect.** If `‖P s‖ ≤ exp (|s| c)` for all `s` and
`P s` agrees with `exp (s • A)` up to `C s²` for `|s| ≤ |t|`, then
`P (t / n) ^ n → exp (t • A)`. The proof telescopes the difference of `n`-th powers. -/
theorem tendsto_pow_exp_of_norm_sub_exp_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (P : ℝ → 𝔸) (A : 𝔸)
    {t c C : ℝ} (hc : 0 ≤ c) (hP : ∀ s, ‖P s‖ ≤ Real.exp (|s| * c))
    (hPA : ∀ s, |s| ≤ |t| → ‖P s - NormedSpace.exp (s • A)‖ ≤ C * s ^ 2) :
    Tendsto (fun n : ℕ => P (t / (n + 1 : ℕ)) ^ (n + 1)) atTop
      (𝓝 (NormedSpace.exp (t • A))) := by
  set K := Real.exp (|t| * ‖A‖)
  set L := Real.exp (|t| * c)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (C * t ^ 2 * K * L)).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_apply]
  set N : ℕ := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set s : ℝ := t / N with hs
  have hsN : (N : ℝ) * |s| = |t| := by rw [hs, abs_div, Nat.abs_cast]; field_simp
  set Q := NormedSpace.exp (s • A)
  have hQN : Q ^ N = NormedSpace.exp (t • A) := by
    rw [exp_pow_eq, smul_smul, hs, mul_div_cancel₀ _ hNpos.ne']
  set M := Real.exp (|s| * c)
  have hQ : ‖Q‖ ≤ Real.exp (|s| * ‖A‖) := by simpa [norm_smul] using norm_exp_le' h1 (s • A)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hMN : M ^ N = L := by rw [← Real.exp_nat_mul, ← mul_assoc, hsN]
  have hQk : ∀ k < N, ‖Q ^ k‖ ≤ K := fun k hk ↦
    (norm_pow_le_of_one h1 _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hQ k).trans
      (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by rw [← mul_assoc, ← hsN]; gcongr)))
  calc ‖P s ^ N - NormedSpace.exp (t • A)‖ ≤ N * ‖P s - Q‖ * K * L :=
      hMN ▸ hQN ▸ telescope (P s) Q M K (hP s) hM N hQk
    _ ≤ N * (C * s ^ 2) * K * L := by
        gcongr
        exact hPA s (hsN ▸ le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 (by lia)))
    _ = _ := by rw [hs]; field_simp

/-- The Lie--Trotter product formula for two bounded real linear operators on a Banach
space. No commutativity hypothesis is imposed. -/
theorem ContinuousLinearMap.tendsto_exp_add_trotter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (A B : E →L[ℝ] E) (t : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (NormedSpace.exp ((t / (n + 1 : ℕ)) • A) *
          NormedSpace.exp ((t / (n + 1 : ℕ)) • B)) ^ (n + 1))
      atTop
      (nhds (NormedSpace.exp (t • (A + B)))) := by
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ha (s : ℝ) (X : E →L[ℝ] E) : ‖NormedSpace.exp (s • X)‖ ≤ Real.exp (|s| * ‖X‖) := by
    simpa [norm_smul] using norm_exp_le' h1 (s • X)
  refine tendsto_pow_exp_of_norm_sub_exp_le h1 _ (A + B) (c := ‖A‖ + ‖B‖) (by positivity)
    (fun s => ?_) fun s hs => local_estimate h1 A B |t| s hs
  refine (norm_mul_le _ _).trans ((mul_le_mul (ha s A) (ha s B) (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [← Real.exp_add, ← mul_add]

/-- Pointwise form of the Lie--Trotter product formula. -/
theorem ContinuousLinearMap.tendsto_exp_add_trotter_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    Tendsto
      (fun n : ℕ =>
        ((NormedSpace.exp ((t / (n + 1 : ℕ)) • A) *
          NormedSpace.exp ((t / (n + 1 : ℕ)) • B)) ^ (n + 1)) x)
      atTop
      (nhds (NormedSpace.exp (t • (A + B)) x)) := by
  exact (((ContinuousLinearMap.apply ℝ E) x).continuous.tendsto _).comp
    (ContinuousLinearMap.tendsto_exp_add_trotter A B t)

