module

public import RealRooted.DerivativeRecurrence.InverseDerivativeRoots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The boundary certificate for inverse-derivative recurrences

This module completes the exact root location of the inverse-derivative numerators of
RealRooted issue #2736 (Sections 2 and 3).  `RealRooted.DerivativeRecurrence.InverseDerivativeRoots`
reduces the root count, simplicity and strict interlacing of `T_m = num θ a lam (m - 1)` to the
boundary certificate `BoundaryCert`:

`(-1)^m Im (T_m(ir) / h(ir)^{m+1}) > 0` for all `r > 0`.

Here the certificate is proved for every `m ≥ 1` under the issue's window
`1 - θ/2 ≤ λⱼ² ≤ 2/θ` (closed endpoints and repeated `λⱼ` allowed), which makes the target
theorem of the issue unconditional.

## Proof

Write `a(r) = A(ir) = θ - (2 - θ) r²` and `q_m(r) = Im (T_m(ir) / h(ir)^{m+1})`.

* Since `A(ir)` and `v A'(v) = -2 (2 - θ) r²` are real on the imaginary axis, the rational
  recurrence `R_{m+1} = ((2m - 1) v A' - (mθ + 1) A) R_m - v A R_m'` for `R_m = T_m / h^{m+1}`
  restricts to a real recurrence for `q_m` (`certIm_rec`), with
  `q_1 = -∑ⱼ 2 aⱼ λⱼ² r / (1 + λⱼ² r²)²`.
* On each branch of `X(r) = (1 + r²) r^{-θ}` (the modulus of `S_θ(ir)`), the issue's inverse
  series appears through the function `γ(r) = g_c(X^{-p})`:
  - for `θ < (2 - θ) r²`: `γ = 1 / (r² + λ⁻²)`, `p = 2 / (2 - θ)`, `c = λ⁻²`;
  - for `(2 - θ) r² < θ`: `γ = r² / (1 + λ² r²)`, `p = 2 / θ`, `c = λ²`.

  In both cases `r (1 + r²) γ' = p a eulerE p c γ`, where `eulerE p c` is the Euler operator
  `z d/dz` of `g_c` written in terms of `g_c`.  The condition `c ≤ p` is exactly the window.
* Iterating, `q_m r (1 + r²)^m = (-1)^m ε a^{2m-1} ∑ⱼ bⱼ M_m(γⱼ)` with `M_1 = p eulerE` and
  `M_{m+1} = m M_m + p eulerE M_m'`.  These are generated from nonnegative constants, `x` and
  `(1 - (p + c - 1) x)⁻¹` by sums and products, so they are positive on the relevant range.
  This is the complete monotonicity of `X ↦ g_c(X^{-p})` along `X(r)`, expressed without real
  powers; `neg_one_pow_mul_pos_of_eulerE_branch` states it for an abstract branch.
* At the turning point `θ = (2 - θ) r²` the recurrence degenerates to
  `q_{m+1} = -2 (2m - 1) θ q_m`.

The issue derives the positivity of the `M_m` from Lagrange inversion and the nonnegativity of
the Taylor coefficients of `g_c = w / (1 + c w)` for `w = z (1 + w)^p`.  We use instead that
`eulerE p c g = g + (p - c) g² + p (p - 1) g³ / (1 - (p + c - 1) g)` has nonnegative coefficients
when `c ≤ p`.  The same argument gives the issue's complete monotonicity statement in the
variable `X` (`neg_one_pow_mul_iteratedDeriv_inverseBranch_pos`).

## Main results

* `eulerE`, `eulerE_div_one_add_mul`: the Euler operator of the inverse series and its closed
  form.
* `neg_one_pow_mul_iteratedDeriv_inverseBranch_pos`: for `p > 1` and `0 < c ≤ p`,
  `X ↦ g_c(X^{-p})` is strictly completely monotone on any open set carrying a continuous
  inverse branch `ω` of `w ↦ (1 + w) w^{-1/p}` with values in `(0, 1/(p - 1))`.
* `neg_one_pow_mul_pos_of_eulerE_branch`: the abstract sign criterion along a branch.
* `boundaryCert_of_window`: the boundary certificate for all `m ≥ 1`.
* `card_aroots_num_re_pos_of_window`, `exists_pos_roots_num_of_window`,
  `num_pos_roots_strictInterlace_of_window`: `T_m` has exactly `m - 1` zeros in the open right
  half-plane, all positive and simple; every other zero lies in the open left half-plane; the
  positive zeros of `T_m` and `T_{m+1}` strictly interlace.

As in `InverseDerivative`, the Lean index is shifted by one: `num θ a lam n = T_{n+1}`.
-/

@[expose] public section

open Polynomial Complex Filter Topology

noncomputable section

namespace RealRooted.InverseDerivative

variable {k : ℕ}

/-- The Euler operator of the positive inverse series (issue #2736, Section 3):
`eulerE p c g = g + (p - c) g ^ 2 + p (p - 1) g ^ 3 / (1 - (p + c - 1) g)`.

If `w = z (1 + w)^p` and `g = w / (1 + c w)`, then `z g'(z) = eulerE p c (g z)` (see
`eulerE_div_one_add_mul`).  For `p ≥ 1` its Taylor coefficients `1`, `p - c` and
`p (p - 1) (p + c - 1)^j` are all nonnegative exactly when `c ≤ p`. -/
def eulerE (p c x : ℝ) : ℝ := x + (p - c) * x ^ 2 + p * (p - 1) * x ^ 3 / (1 - (p + c - 1) * x)

/-- The Euler operator in the series variable: for `g = w / (1 + c w)`,
`eulerE p c g = w (1 + w) / ((1 + c w)² (1 - (p - 1) w))`.  The right side is
`z (dg/dw) / (dz/dw)` for `z = w / (1 + w)^p`, so `z g'(z) = eulerE p c (g z)`. -/
theorem eulerE_div_one_add_mul {p c w : ℝ} (hc : 1 + c * w ≠ 0) (hp : 1 - (p - 1) * w ≠ 0) :
    eulerE p c (w / (1 + c * w)) = w * (1 + w) / ((1 + c * w) ^ 2 * (1 - (p - 1) * w)) := by
  generalize hU : 1 + c * w = U at hc ⊢
  generalize hD : 1 - (p - 1) * w = D at hp ⊢
  have h : 1 - (p + c - 1) * (w / U) = D / U := by
    rw [eq_div_iff hc, sub_mul, mul_assoc, div_mul_cancel₀ _ hc]
    subst hU hD
    ring
  rw [eulerE, h]
  field_simp
  subst hU hD
  ring

/-- On `[0, 1 / (p + c - 1))` the Euler operator dominates the identity when `1 ≤ p` and
`c ≤ p`. -/
theorem le_eulerE {p c x : ℝ} (hp : 1 ≤ p) (hc : c ≤ p) (hx : 0 ≤ x)
    (hβx : (p + c - 1) * x < 1) : x ≤ eulerE p c x := by
  have h1 : 0 ≤ (p - c) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have hpp : 0 ≤ p * (p - 1) := by nlinarith
  have h2 : 0 ≤ p * (p - 1) * x ^ 3 / (1 - (p + c - 1) * x) :=
    div_nonneg (mul_nonneg hpp (pow_nonneg hx 3)) (by linarith)
  rw [eulerE]
  linarith

/-- Functions generated from nonnegative constants, the identity and `x ↦ (1 - β x)⁻¹` by
sums and products.  For `β ≥ 0` they are nonnegative on `[0, 1 / β)` and the class is closed
under differentiation there, so all their derivatives are nonnegative. -/
private inductive PosGen (β : ℝ) : (ℝ → ℝ) → Prop
  | const (c : ℝ) (hc : 0 ≤ c) : PosGen β fun _ ↦ c
  | id : PosGen β fun x ↦ x
  | inv : PosGen β fun x ↦ (1 - β * x)⁻¹
  | add {f g : ℝ → ℝ} : PosGen β f → PosGen β g → PosGen β fun x ↦ f x + g x
  | mul {f g : ℝ → ℝ} : PosGen β f → PosGen β g → PosGen β fun x ↦ f x * g x

private lemma PosGen.nonneg {β : ℝ} {f : ℝ → ℝ} (hf : PosGen β f) {x : ℝ} (hx : 0 ≤ x)
    (hβx : β * x < 1) : 0 ≤ f x := by
  induction hf with
  | const c hc => exact hc
  | id => exact hx
  | inv => exact inv_nonneg.mpr (by linarith)
  | add _ _ ihf ihg => exact add_nonneg ihf ihg
  | mul _ _ ihf ihg => exact mul_nonneg ihf ihg

private lemma PosGen.exists_hasDerivAt {β : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ} (hf : PosGen β f) :
    ∃ f' : ℝ → ℝ, PosGen β f' ∧ ∀ x, β * x < 1 → HasDerivAt f (f' x) x := by
  induction hf with
  | const c hc => exact ⟨fun _ ↦ 0, .const 0 le_rfl, fun x _ ↦ hasDerivAt_const x c⟩
  | id => exact ⟨fun _ ↦ 1, .const 1 zero_le_one, fun x _ ↦ hasDerivAt_id' x⟩
  | inv =>
    refine ⟨fun x ↦ β * (1 - β * x)⁻¹ * (1 - β * x)⁻¹, .mul (.mul (.const β hβ) .inv) .inv,
      fun x hx ↦ ?_⟩
    have hne : 1 - β * x ≠ 0 := by linarith
    convert (((hasDerivAt_id' x).const_mul β).const_sub 1).inv hne using 1
    field_simp
  | @add f g _ _ ihf ihg =>
    obtain ⟨f', hf', hdf⟩ := ihf
    obtain ⟨g', hg', hdg⟩ := ihg
    exact ⟨fun x ↦ f' x + g' x, .add hf' hg', fun x hx ↦ (hdf x hx).add (hdg x hx)⟩
  | @mul f g hf hg ihf ihg =>
    obtain ⟨f', hf', hdf⟩ := ihf
    obtain ⟨g', hg', hdg⟩ := ihg
    exact ⟨fun x ↦ f' x * g x + f x * g' x, .add (.mul hf' hg) (.mul hf hg'),
      fun x hx ↦ (hdf x hx).mul (hdg x hx)⟩

private lemma posGen_eulerE {p c : ℝ} (hp : 1 ≤ p) (hc : c ≤ p) :
    PosGen (p + c - 1) fun x ↦ eulerE p c x := by
  have h : (fun x ↦ eulerE p c x) = fun x ↦ (x + (p - c) * (x * x)) +
      p * (p - 1) * (x * x * x) * (1 - (p + c - 1) * x)⁻¹ := by
    funext x
    rw [eulerE, div_eq_mul_inv]
    ring
  rw [h]
  exact .add (.add .id (.mul (.const _ (by linarith)) (.mul .id .id)))
    (.mul (.mul (.const _ (by nlinarith)) (.mul (.mul .id .id) .id)) .inv)

/-- The derivative of an inverse branch: if `ω` is a continuous inverse of
`w ↦ (1 + w) w^{-1/p}` on an open set `U`, with values in `(0, 1/(p - 1))`, then
`g = ω / (1 + c ω)` satisfies `g'(X) = -(p / X) eulerE p c (g X)`. -/
private lemma hasDerivAt_inverseBranch {p c : ℝ} (hp : 1 < p) (hc0 : 0 < c) {U : Set ℝ}
    (hU : IsOpen U) {ω : ℝ → ℝ} (hωc : ContinuousOn ω U)
    (hω : ∀ X ∈ U, 0 < ω X ∧ (p - 1) * ω X < 1 ∧ (1 + ω X) * ω X ^ (-p⁻¹) = X) {X : ℝ}
    (hX : X ∈ U) :
    HasDerivAt (fun Y ↦ ω Y / (1 + c * ω Y)) (-(p / X) * eulerE p c (ω X / (1 + c * ω X))) X := by
  obtain ⟨hw0, hw1, hwX⟩ := hω X hX
  have ht : 0 < ω X ^ (-p⁻¹) := Real.rpow_pos_of_pos hw0 _
  have hF := ((hasDerivAt_id' (ω X)).const_add 1).fun_mul
    (Real.hasDerivAt_rpow_const (p := -p⁻¹) (Or.inl hw0.ne'))
  have hF' : 1 * ω X ^ (-p⁻¹) + (1 + ω X) * (-p⁻¹ * ω X ^ (-p⁻¹ - 1)) =
      -(ω X ^ (-p⁻¹) * (1 - (p - 1) * ω X) / (p * ω X)) := by
    rw [Real.rpow_sub_one hw0.ne']
    field_simp
    ring
  have hne : 1 * ω X ^ (-p⁻¹) + (1 + ω X) * (-p⁻¹ * ω X ^ (-p⁻¹ - 1)) ≠ 0 := by
    rw [hF', neg_ne_zero]
    exact (div_pos (mul_pos ht (by linarith)) (by positivity)).ne'
  have hωd := HasDerivAt.of_local_left_inverse (hωc.continuousAt (hU.mem_nhds hX)) hF hne
    (by filter_upwards [hU.mem_nhds hX] with Y hY using (hω Y hY).2.2)
  have hden : 1 + c * ω X ≠ 0 := by positivity
  convert hωd.fun_div ((hωd.const_mul c).const_add 1) hden using 1
  rw [eulerE_div_one_add_mul hden (by linarith), hF']
  nth_rewrite 1 [← hwX]
  field_simp
  ring

/-- Closed form of the derivatives of an inverse branch:
`(d/dX)^{n+1} g = (-1)^{n+1} M(g) / X^{n+1}` with `M` generated as in `PosGen` and positive. -/
private lemma iteratedDeriv_inverseBranch_eq {p c : ℝ} (hp : 1 < p) (hc0 : 0 < c) (hcp : c ≤ p)
    {U : Set ℝ} (hU : IsOpen U) {ω : ℝ → ℝ} (hωc : ContinuousOn ω U)
    (hω : ∀ X ∈ U, 0 < ω X ∧ (p - 1) * ω X < 1 ∧ (1 + ω X) * ω X ^ (-p⁻¹) = X) (n : ℕ) :
    ∃ M : ℝ → ℝ, PosGen (p + c - 1) M ∧ (∀ x, 0 < x → (p + c - 1) * x < 1 → 0 < M x) ∧
      ∀ Y ∈ U, iteratedDeriv (n + 1) (fun Y ↦ ω Y / (1 + c * ω Y)) Y =
        (-1) ^ (n + 1) * M (ω Y / (1 + c * ω Y)) / Y ^ (n + 1) := by
  have hβ : 0 ≤ p + c - 1 := by linarith
  have hY : ∀ Y ∈ U, 0 < Y := fun Y hY ↦ by
    obtain ⟨hw0, -, hwY⟩ := hω Y hY
    rw [← hwY]
    have := Real.rpow_pos_of_pos hw0 (-p⁻¹)
    positivity
  have hg : ∀ Y ∈ U, 0 < ω Y / (1 + c * ω Y) ∧ (p + c - 1) * (ω Y / (1 + c * ω Y)) < 1 :=
    fun Y hY ↦ by
      obtain ⟨hw0, hw1, -⟩ := hω Y hY
      have hden : 0 < 1 + c * ω Y := by positivity
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc', div_lt_one hden]
      linarith
  induction n with
  | zero =>
    refine ⟨fun x ↦ p * eulerE p c x, .mul (.const p (by linarith)) (posGen_eulerE hp.le hcp),
      fun x hx hβx ↦ mul_pos (by linarith) (hx.trans_le (le_eulerE hp.le hcp hx.le hβx)),
      fun Y hYU ↦ ?_⟩
    rw [iteratedDeriv_one, (hasDerivAt_inverseBranch hp hc0 hU hωc hω hYU).deriv]
    have := (hY Y hYU).ne'
    field_simp
    ring
  | succ n ih =>
    obtain ⟨M, hMg, hMpos, hid⟩ := ih
    obtain ⟨M', hM'g, hM'd⟩ := hMg.exists_hasDerivAt hβ
    refine ⟨fun x ↦ (n + 1) * M x + p * eulerE p c x * M' x,
      .add (.mul (.const _ (by positivity)) hMg)
        (.mul (.mul (.const p (by linarith)) (posGen_eulerE hp.le hcp)) hM'g),
      fun x hx hβx ↦ ?_, fun Y hYU ↦ ?_⟩
    · have h1 : 0 < ((n : ℝ) + 1) * M x := mul_pos (by positivity) (hMpos x hx hβx)
      have h2 : 0 ≤ p * eulerE p c x * M' x :=
        mul_nonneg (mul_nonneg (by linarith) ((posGen_eulerE hp.le hcp).nonneg hx.le hβx))
          (hM'g.nonneg hx.le hβx)
      linarith
    · have hY0 := hY Y hYU
      have heq : iteratedDeriv (n + 1) (fun Y ↦ ω Y / (1 + c * ω Y)) =ᶠ[𝓝 Y]
          fun Z ↦ (-1) ^ (n + 1) * M (ω Z / (1 + c * ω Z)) / Z ^ (n + 1) := by
        filter_upwards [hU.mem_nhds hYU] with Z hZ using hid Z hZ
      have hd : HasDerivAt (fun Z ↦ (-1) ^ (n + 1) * M (ω Z / (1 + c * ω Z)) / Z ^ (n + 1)) _
          Y := (((hM'd _ (hg Y hYU).2).comp Y
        (hasDerivAt_inverseBranch hp hc0 hU hωc hω hYU)).const_mul ((-1 : ℝ) ^ (n + 1))).fun_div
          (hasDerivAt_pow (n + 1) Y) (by positivity)
      rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]
      have hY0' := hY0.ne'
      simp only [Nat.add_sub_cancel, Function.comp_apply]
      generalize ω Y / (1 + c * ω Y) = G
      field_simp
      push_cast
      ring

/-- **Positive inverse series, complete monotonicity** (issue #2736, Section 3).  Let `p > 1`
and `0 < c ≤ p`.  Let `ω` be a continuous inverse of `w ↦ (1 + w) w^{-1/p}` on an open set `U`,
with values in `(0, 1 / (p - 1))`; equivalently `ω(X) = w(X^{-p})` for the small solution `w(z)`
of `w = z (1 + w)^p`.  Then `X ↦ g_c(X^{-p}) = ω(X) / (1 + c ω(X))` is strictly completely
monotone on `U`: `(-1)^m (d/dX)^m g_c(X^{-p}) > 0` for every `m ≥ 0`.

The issue derives this from the nonnegativity of the Taylor coefficients of `g_c`.  Here the
Euler-operator identity `z g_c'(z) = eulerE p c (g_c(z))` is used instead: `eulerE p c` has
nonnegative Taylor coefficients `1, p - c, p (p - 1) (p + c - 1)^j` exactly when `c ≤ p`. -/
theorem neg_one_pow_mul_iteratedDeriv_inverseBranch_pos {p c : ℝ} (hp : 1 < p) (hc0 : 0 < c)
    (hcp : c ≤ p) {U : Set ℝ} (hU : IsOpen U) {ω : ℝ → ℝ} (hωc : ContinuousOn ω U)
    (hω : ∀ X ∈ U, 0 < ω X ∧ (p - 1) * ω X < 1 ∧ (1 + ω X) * ω X ^ (-p⁻¹) = X) (m : ℕ)
    {X : ℝ} (hX : X ∈ U) :
    0 < (-1) ^ m * iteratedDeriv m (fun Y ↦ ω Y / (1 + c * ω Y)) X := by
  obtain ⟨hw0, hw1, hwX⟩ := hω X hX
  cases m with
  | zero =>
    rw [pow_zero, one_mul, iteratedDeriv_zero]
    positivity
  | succ n =>
    obtain ⟨M, -, hMpos, hid⟩ := iteratedDeriv_inverseBranch_eq hp hc0 hcp hU hωc hω n
    have hX0 : 0 < X := by
      rw [← hwX]
      have := Real.rpow_pos_of_pos hw0 (-p⁻¹)
      positivity
    have hden : 0 < 1 + c * ω X := by positivity
    have hgβ : (p + c - 1) * (ω X / (1 + c * ω X)) < 1 := by
      rw [mul_div_assoc', div_lt_one hden]
      linarith
    rw [hid X hX, ← mul_div_assoc, ← mul_assoc, ← mul_pow]
    norm_num
    exact div_pos (hMpos _ (by positivity) hgβ) (pow_pos hX0 _)

/-- The algebraic step of `branch_closed_form`: the recurrence of the imaginary parts maps the
closed form for `n` to the closed form for `n + 1`, with `M ↦ (n + 1) M + p eulerE M'`. -/
private lemma step_identity (n : ℕ) {θ ε r a s S S' K q : ℝ} (hr : 0 < r)
    (ha : a = θ - (2 - θ) * r ^ 2)
    (hq : q * (r * (1 + r ^ 2) ^ (n + 1)) = s * (ε * a ^ (2 * n + 1) * S))
    (hK : r * (1 + r ^ 2) * S' = a * K) :
    (-(2 * (2 * n + 1) * (2 - θ) * r ^ 2 + ((n + 1) * θ + 1) * a) * q - r * a *
      (s * (ε * (((2 * n + 1) * a ^ (2 * n) * (-(2 * (2 - θ) * r)) * S + a ^ (2 * n + 1) * S') *
        (r * (1 + r ^ 2) ^ (n + 1)) - a ^ (2 * n + 1) * S *
          ((1 + r ^ 2) ^ (n + 1) + r * ((n + 1) * (1 + r ^ 2) ^ n * (2 * r)))) /
        (r * (1 + r ^ 2) ^ (n + 1)) ^ 2))) * (r * (1 + r ^ 2) ^ (n + 2)) =
      -s * (ε * a ^ (2 * n + 3) * ((n + 1) * S + K)) := by
  have h1 : 0 < 1 + r ^ 2 := by positivity
  have hθ : θ = (a + 2 * r ^ 2) / (1 + r ^ 2) := by
    field_simp
    linarith
  have hq' : q = s * (ε * a ^ (2 * n + 1) * S) / (r * (1 + r ^ 2) ^ (n + 1)) :=
    eq_div_of_mul_eq (by positivity) hq
  have hS' : S' = a * K / (r * (1 + r ^ 2)) := by
    field_simp
    linarith
  clear ha hq hK
  subst hq' hS' hθ
  field_simp
  ring

/-- Closed form on a branch: `q n r · r (1 + r²)^{n+1} = (-1)^{n+1} ε a^{2n+1} ∑ⱼ bⱼ Mⱼ(γⱼ r)`
with each `Mⱼ` generated as in `PosGen` and positive on `(0, 1 / (p + cⱼ - 1))`. -/
private lemma branch_closed_form {θ ε p : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hJpos : ∀ r ∈ J, 0 < r) (hp : 1 ≤ p) {b c : Fin k → ℝ} (hc : ∀ j, 0 < c j ∧ c j ≤ p)
    {γ γ' : Fin k → ℝ → ℝ}
    (hγ : ∀ j, ∀ r ∈ J, 0 < γ j r ∧ (p + c j - 1) * γ j r < 1 ∧ HasDerivAt (γ j) (γ' j r) r ∧
      r * (1 + r ^ 2) * γ' j r = p * (θ - (2 - θ) * r ^ 2) * eulerE p (c j) (γ j r))
    {q : ℕ → ℝ → ℝ} (hq0 : ∀ r ∈ J, q 0 r = -ε * ∑ j, b j * γ' j r)
    (hrec : ∀ n : ℕ, ∀ r ∈ J, ∃ q', HasDerivAt (q n) q' r ∧ q (n + 1) r =
      -(2 * (2 * n + 1) * (2 - θ) * r ^ 2 + ((n + 1) * θ + 1) * (θ - (2 - θ) * r ^ 2)) * q n r -
        r * (θ - (2 - θ) * r ^ 2) * q') (n : ℕ) :
    ∃ M : Fin k → ℝ → ℝ, (∀ j, PosGen (p + c j - 1) (M j) ∧
        ∀ x, 0 < x → (p + c j - 1) * x < 1 → 0 < M j x) ∧
      ∀ r ∈ J, q n r * (r * (1 + r ^ 2) ^ (n + 1)) =
        (-1) ^ (n + 1) * (ε * (θ - (2 - θ) * r ^ 2) ^ (2 * n + 1) * ∑ j, b j * M j (γ j r)) := by
  have hβ : ∀ j, 0 ≤ p + c j - 1 := fun j ↦ by linarith [(hc j).1]
  induction n with
  | zero =>
    refine ⟨fun j x ↦ p * eulerE p (c j) x, fun j ↦ ⟨.mul (.const p (by linarith))
      (posGen_eulerE hp (hc j).2), fun x hx hβx ↦ mul_pos (by linarith)
        (hx.trans_le (le_eulerE hp (hc j).2 hx.le hβx))⟩, fun r hr ↦ ?_⟩
    have hsum : r * (1 + r ^ 2) * ∑ j, b j * γ' j r =
        (θ - (2 - θ) * r ^ 2) * ∑ j, b j * (p * eulerE p (c j) (γ j r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination b j * (hγ j r hr).2.2.2
    rw [hq0 r hr]
    linear_combination -ε * hsum
  | succ n ih =>
    obtain ⟨M, hM, hid⟩ := ih
    choose M' hM'gen hM'd using fun j ↦ (hM j).1.exists_hasDerivAt (hβ j)
    refine ⟨fun j x ↦ (n + 1) * M j x + p * eulerE p (c j) x * M' j x, fun j ↦ ⟨?_, ?_⟩,
      fun r hr ↦ ?_⟩
    · exact .add (.mul (.const _ (by positivity)) (hM j).1)
        (.mul (.mul (.const p (by linarith)) (posGen_eulerE hp (hc j).2)) (hM'gen j))
    · intro x hx hβx
      have h1 : 0 < ((n : ℝ) + 1) * M j x := mul_pos (by positivity) ((hM j).2 x hx hβx)
      have h2 : 0 ≤ p * eulerE p (c j) x * M' j x :=
        mul_nonneg (mul_nonneg (by linarith) ((posGen_eulerE hp (hc j).2).nonneg hx.le hβx))
          ((hM'gen j).nonneg hx.le hβx)
      linarith
    · have hr0 := hJpos r hr
      have hS : HasDerivAt (fun x ↦ ∑ j, b j * M j (γ j x))
          (∑ j, b j * (M' j (γ j r) * γ' j r)) r :=
        HasDerivAt.fun_sum fun j _ ↦
          ((hM'd j _ (hγ j r hr).2.1).comp r (hγ j r hr).2.2.1).const_mul (b j)
      have hK : r * (1 + r ^ 2) * ∑ j, b j * (M' j (γ j r) * γ' j r) =
          (θ - (2 - θ) * r ^ 2) * ∑ j, b j * (p * eulerE p (c j) (γ j r) * M' j (γ j r)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        linear_combination b j * M' j (γ j r) * (hγ j r hr).2.2.2
      have ha : HasDerivAt (fun x ↦ θ - (2 - θ) * x ^ 2) (-(2 * (2 - θ) * r)) r := by
        convert ((hasDerivAt_pow 2 r).const_mul (2 - θ)).const_sub θ using 1
        ring
      have hD : HasDerivAt (fun x ↦ x * (1 + x ^ 2) ^ (n + 1))
          ((1 + r ^ 2) ^ (n + 1) + r * ((n + 1) * (1 + r ^ 2) ^ n * (2 * r))) r := by
        convert (hasDerivAt_id' r).fun_mul
          (((hasDerivAt_pow 2 r).const_add 1).fun_pow (n + 1)) using 1
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      have hF := ((((ha.fun_pow (2 * n + 1)).const_mul ε).fun_mul hS).const_mul
        ((-1 : ℝ) ^ (n + 1))).fun_div hD (by positivity)
      have heq : q n =ᶠ[𝓝 r] fun x ↦ (-1) ^ (n + 1) * (ε * (θ - (2 - θ) * x ^ 2) ^ (2 * n + 1) *
          ∑ j, b j * M j (γ j x)) / (x * (1 + x ^ 2) ^ (n + 1)) := by
        filter_upwards [hJ.mem_nhds hr] with x hx
        rw [eq_div_iff (by have := hJpos x hx; positivity)]
        exact hid x hx
      obtain ⟨q', hq'd, hqrec⟩ := hrec n r hr
      have hq' := hq'd.unique (hF.congr_of_eventuallyEq heq)
      have hstep := step_identity n hr0 rfl (hid r hr) hK
      have hsumM : ∑ j, b j * ((n + 1) * M j (γ j r) + p * eulerE p (c j) (γ j r) *
          M' j (γ j r)) = (n + 1) * ∑ j, b j * M j (γ j r) +
            ∑ j, b j * (p * eulerE p (c j) (γ j r) * M' j (γ j r)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [Nat.add_sub_cancel] at hq'
      beta_reduce
      rw [hsumM, hqrec, hq']
      push_cast
      linear_combination hstep


/-- `Im (T_{n+1}(ir) / h(ir)^{n+2})`, the quantity in `BoundaryCert`. -/
private def certIm (θ : ℝ) (a lam : Fin k → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (aeval (I * r) (num θ a lam n) / aeval (I * r) (poleProd lam ^ (n + 2))).im

private lemma aeval_poleProd_ne_zero (lam : Fin k → ℝ) (r : ℝ) :
    aeval (I * r) (poleProd lam) ≠ 0 := by
  simp only [poleProd, map_prod, map_add, map_one, map_mul, aeval_C, aeval_X,
    Complex.coe_algebraMap]
  refine Finset.prod_ne_zero_iff.mpr fun j _ h ↦ ?_
  have := congrArg Complex.re h
  simp at this

/-- The rational recurrence `R_{m+1} = ((2m - 1) v A' - (mθ + 1) A) R_m - v A R_m'` for
`R_m = T_m / h^{m+1}`, at a complex point `v` with `h(v) ≠ 0`. -/
private lemma aeval_num_succ_div {θ : ℝ} {a lam : Fin k → ℝ} (n : ℕ) {v : ℂ}
    (hv : aeval v (poleProd lam) ≠ 0) :
    aeval v (num θ a lam (n + 1)) / aeval v (poleProd lam ^ (n + 3)) =
      ((2 * n + 1) * v * (2 * (2 - θ) * v) - ((n + 1) * θ + 1) * (θ + (2 - θ) * v ^ 2)) *
          (aeval v (num θ a lam n) / aeval v (poleProd lam ^ (n + 2))) -
        v * (θ + (2 - θ) * v ^ 2) *
          ((aeval v (derivative (num θ a lam n)) * aeval v (poleProd lam ^ (n + 2)) -
              aeval v (num θ a lam n) * aeval v (derivative (poleProd lam ^ (n + 2)))) /
            aeval v (poleProd lam ^ (n + 2)) ^ 2) := by
  rw [num, derivative_pow]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, quadA, derivative_C,
    derivative_mul, derivative_X_pow, zero_add, Complex.coe_algebraMap, map_natCast]
  push_cast
  field_simp
  ring

/-- The imaginary parts `q n r = Im (T_{n+1}(ir) / h(ir)^{n+2})` are differentiable and satisfy
the real recurrence `q (n + 1) = -(2 (2n + 1) (2 - θ) r² + ((n + 1) θ + 1) a) q n - r a (q n)'`,
`a = θ - (2 - θ) r²`, because `A(ir) = a` and `v A'(v) = -2 (2 - θ) r²` are real. -/
private lemma certIm_rec (θ : ℝ) (a lam : Fin k → ℝ) (n : ℕ) (r : ℝ) :
    ∃ q', HasDerivAt (certIm θ a lam n) q' r ∧ certIm θ a lam (n + 1) r =
      -(2 * (2 * n + 1) * (2 - θ) * r ^ 2 + ((n + 1) * θ + 1) * (θ - (2 - θ) * r ^ 2)) *
        certIm θ a lam n r - r * (θ - (2 - θ) * r ^ 2) * q' := by
  set P := num θ a lam n with hP
  set H := poleProd lam ^ (n + 2) with hH
  have hne : ∀ y : ℝ, aeval (I * y) H ≠ 0 := fun y ↦ by
    rw [hH, map_pow]
    exact pow_ne_zero _ (aeval_poleProd_ne_zero lam y)
  set F := (aeval (I * r) (derivative P) * aeval (I * r) H - aeval (I * r) P *
    aeval (I * r) (derivative H)) / aeval (I * r) H ^ 2 with hF
  have hρ : HasDerivAt (fun y : ℝ ↦ aeval (I * y) P / aeval (I * y) H) (F * I) r := by
    have h1 := (HasDerivAt.div (P.hasDerivAt_aeval (I * r)) (H.hasDerivAt_aeval (I * r))
      (hne r)).comp
      (r : ℂ) ((hasDerivAt_id (r : ℂ)).const_mul I)
    simpa using h1.comp_ofReal
  refine ⟨(F * I).im, Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hρ, ?_⟩
  have hc : aeval (I * r) (num θ a lam (n + 1)) / aeval (I * r) (poleProd lam ^ (n + 3)) =
      ((-(2 * (2 * n + 1) * (2 - θ) * r ^ 2 + ((n + 1) * θ + 1) * (θ - (2 - θ) * r ^ 2)) : ℝ) :
          ℂ) * (aeval (I * r) P / aeval (I * r) H) -
        ((r * (θ - (2 - θ) * r ^ 2) : ℝ) : ℂ) * (F * I) := by
    rw [aeval_num_succ_div n (aeval_poleProd_ne_zero lam r)]
    push_cast
    linear_combination ((2 * (2 * n + 1) * (2 - θ) * r ^ 2 - ((n + 1) * θ + 1) * (2 - θ) * r ^ 2) *
      (aeval (I * r) P / aeval (I * r) H) - I * r ^ 3 * (2 - θ) * F) * I_sq
  simp only [certIm, show n + 1 + 2 = n + 3 from rfl, hc, sub_im, im_ofReal_mul]
  rfl



/-- **Euler-operator sign criterion** (issue #2736, Section 3).  Let `J` be an open set of
positive reals on which `ε a(r) > 0`, where `a(r) = θ - (2 - θ) r ^ 2`.  Suppose
`q 0 = -ε ∑ⱼ bⱼ γⱼ'` with positive weights `bⱼ`, where each `γⱼ` takes values in
`(0, 1 / (p + cⱼ - 1))` with `1 ≤ p`, `0 < cⱼ ≤ p`, and satisfies the Euler-operator equation
`r (1 + r ^ 2) γⱼ' = p a(r) eulerE p cⱼ γⱼ`.  If `q` satisfies the recurrence
`q (n + 1) = -(2 (2n + 1) (2 - θ) r ^ 2 + ((n + 1) θ + 1) a) q n - r a (q n)'` of the imaginary
parts `Im (T_{n+1}(ir) / h(ir)^{n+2})`, then `(-1)^(n+1) q n r > 0` on `J` for every `n`.

This is the complete monotonicity of `X ↦ g_c(X^{-p})` in disguise: each `q n` is
`ε a^{2n+1} / (r (1 + r ^ 2)^{n+1})` times a positive combination of `Mₙ(γⱼ)`, where
`M₀ = p eulerE` and `M_{n+1} = (n + 1) Mₙ + p eulerE Mₙ'` are generated from nonnegative
constants, `x` and `(1 - (p + c - 1) x)⁻¹`. -/
theorem neg_one_pow_mul_pos_of_eulerE_branch {θ ε p : ℝ} {J : Set ℝ} (hk : 0 < k)
    (hJ : IsOpen J) (hJpos : ∀ r ∈ J, 0 < r) (hεa : ∀ r ∈ J, 0 < ε * (θ - (2 - θ) * r ^ 2))
    (hp : 1 ≤ p) {b c : Fin k → ℝ} (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j ∧ c j ≤ p)
    {γ γ' : Fin k → ℝ → ℝ}
    (hγ : ∀ j, ∀ r ∈ J, 0 < γ j r ∧ (p + c j - 1) * γ j r < 1 ∧ HasDerivAt (γ j) (γ' j r) r ∧
      r * (1 + r ^ 2) * γ' j r = p * (θ - (2 - θ) * r ^ 2) * eulerE p (c j) (γ j r))
    {q : ℕ → ℝ → ℝ} (hq0 : ∀ r ∈ J, q 0 r = -ε * ∑ j, b j * γ' j r)
    (hrec : ∀ n : ℕ, ∀ r ∈ J, ∃ q', HasDerivAt (q n) q' r ∧ q (n + 1) r =
      -(2 * (2 * n + 1) * (2 - θ) * r ^ 2 + ((n + 1) * θ + 1) * (θ - (2 - θ) * r ^ 2)) * q n r -
        r * (θ - (2 - θ) * r ^ 2) * q') (n : ℕ) {r : ℝ} (hr : r ∈ J) :
    0 < (-1) ^ (n + 1) * q n r := by
  obtain ⟨M, hM, hid⟩ := branch_closed_form hJ hJpos hp hc hγ hq0 hrec n
  have hr0 := hJpos r hr
  have hS : 0 < ∑ j, b j * M j (γ j r) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hb j) ((hM j).2 _ (hγ j r hr).1 (hγ j r hr).2.1))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hea := hεa r hr
  have ha0 : θ - (2 - θ) * r ^ 2 ≠ 0 := fun h ↦ by simp [h] at hea
  have hpos : 0 < ε * (θ - (2 - θ) * r ^ 2) ^ (2 * n + 1) * ∑ j, b j * M j (γ j r) := by
    generalize θ - (2 - θ) * r ^ 2 = A at hea ha0 ⊢
    have h : ε * A ^ (2 * n + 1) = (A ^ 2) ^ n * (ε * A) := by ring
    rw [h]
    exact mul_pos (mul_pos (pow_pos (lt_of_le_of_ne (sq_nonneg A) (pow_ne_zero 2 ha0).symm) n)
      hea) hS
  have key : (-1) ^ (n + 1) * q n r * (r * (1 + r ^ 2) ^ (n + 1)) =
      ε * (θ - (2 - θ) * r ^ 2) ^ (2 * n + 1) * ∑ j, b j * M j (γ j r) := by
    rw [mul_assoc, hid r hr, ← mul_assoc, ← mul_pow]
    norm_num
  rw [← key] at hpos
  exact (mul_pos_iff_of_pos_right (by positivity)).mp hpos

private lemma im_div_one_add_mul_sq (c b r : ℝ) :
    ((c : ℂ) / (1 + (b : ℂ) * (I * r)) ^ 2).im = -(2 * c * b * r / (1 + b ^ 2 * r ^ 2) ^ 2) := by
  have hsq : (1 + (b : ℂ) * (I * r)) ^ 2 =
      ((1 - (b * r) ^ 2 : ℝ) : ℂ) + ((2 * b * r : ℝ) : ℂ) * I := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hden : (1 - (b * r) ^ 2) * (1 - (b * r) ^ 2) + 2 * b * r * (2 * b * r) =
      (1 + b ^ 2 * r ^ 2) ^ 2 := by ring
  rw [hsq, Complex.div_im]
  simp only [ofReal_im, zero_mul, ofReal_re, add_im, mul_im, I_re, mul_zero, I_im, mul_one,
    zero_add, add_re, mul_re, sub_zero, normSq_apply, add_zero, zero_div, zero_sub, hden]
  ring

/-- The seed on the imaginary axis:
`Im (T₁(ir) / h(ir)²) = -∑ⱼ 2 aⱼ λⱼ² r / (1 + λⱼ² r²)²`. -/
private lemma certIm_zero (θ : ℝ) (a lam : Fin k → ℝ) (r : ℝ) :
    certIm θ a lam 0 r = -∑ j, 2 * (a j * lam j) * lam j * r / (1 + lam j ^ 2 * r ^ 2) ^ 2 := by
  have hu : ∀ j, 1 + (lam j : ℂ) * (I * r) ≠ 0 := fun j h ↦ by
    have := congrArg Complex.re h
    simp at this
  -- Copied from the proof of `boundaryCert_zero` in `InverseDerivativeRoots`.
  have hsum : aeval (I * r) (num θ a lam 0) / aeval (I * r) (poleProd lam ^ (0 + 2)) =
      ∑ j, ((a j * lam j : ℝ) : ℂ) / (1 + (lam j : ℂ) * (I * r)) ^ 2 := by
    simp only [num, seed, poleProd, map_sum, map_mul, map_pow, map_prod, map_add, map_one,
      aeval_C, aeval_X, Complex.coe_algebraMap, zero_add]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hP : ∏ l ∈ Finset.univ.erase j, (1 + (lam l : ℂ) * (I * r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ hu l
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 hP), Complex.ofReal_mul]
  rw [certIm, hsum, Complex.im_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ im_div_one_add_mul_sq _ _ _

private lemma certIm_zero_neg {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (ha : ∀ j, 0 < a j)
    (hlam : ∀ j, 0 < lam j) {r : ℝ} (hr : 0 < r) : certIm θ a lam 0 r < 0 := by
  rw [certIm_zero, neg_neg_iff_pos]
  exact Finset.sum_pos (fun j _ ↦ by have := ha j; have := hlam j; positivity)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)

/-- The certificate at the turning point `θ = (2 - θ) r ^ 2`, where `A(ir) = 0` and the
recurrence reduces to `q (n + 1) = -2 (2n + 1) θ q n`. -/
private lemma cert_turning {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ2 : θ < 2)
    (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) {r : ℝ} (hr : 0 < r)
    (h0 : θ - (2 - θ) * r ^ 2 = 0) (n : ℕ) : 0 < (-1) ^ (n + 1) * certIm θ a lam n r := by
  induction n with
  | zero => simpa using certIm_zero_neg (θ := θ) hk ha hlam hr
  | succ n ih =>
    obtain ⟨q', -, hq⟩ := certIm_rec θ a lam n r
    rw [hq, h0]
    have hc : 0 < 2 * (2 * (n : ℝ) + 1) * (2 - θ) * r ^ 2 := by
      have : 0 < 2 - θ := by linarith
      positivity
    rw [pow_succ]
    nlinarith

/-- The large branch `θ < (2 - θ) r ^ 2`: here `γⱼ = 1 / (r ^ 2 + λⱼ⁻²)` and
`p = 2 / (2 - θ)`; the condition `cⱼ ≤ p` is `1 - θ / 2 ≤ λⱼ²`. -/
private lemma cert_large {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ) (hθ2 : θ < 2)
    (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (hlo : ∀ j, 1 - θ / 2 ≤ lam j ^ 2) (n : ℕ)
    {r : ℝ} (hr : 0 < r) (hbr : θ < (2 - θ) * r ^ 2) :
    0 < (-1) ^ (n + 1) * certIm θ a lam n r := by
  have h2θ : 0 < 2 - θ := by linarith
  set p := 2 / (2 - θ) with hp_def
  have hp2 : p * (2 - θ) = 2 := div_mul_cancel₀ _ h2θ.ne'
  have hp1 : 1 ≤ p := by rw [hp_def, le_div_iff₀ h2θ]; linarith
  have hl2 : ∀ j, 0 < lam j ^ 2 := fun j ↦ by have := hlam j; positivity
  have hc : ∀ j, 0 < (lam j ^ 2)⁻¹ ∧ (lam j ^ 2)⁻¹ ≤ p := fun j ↦ by
    refine ⟨inv_pos.mpr (hl2 j), ?_⟩
    rw [inv_le_comm₀ (hl2 j) (by positivity), hp_def, inv_div]
    linarith [hlo j]
  refine neg_one_pow_mul_pos_of_eulerE_branch (ε := -1) (p := p)
    (J := {r | 0 < r} ∩ {r | θ < (2 - θ) * r ^ 2}) (b := fun j ↦ a j / lam j ^ 2)
    (c := fun j ↦ (lam j ^ 2)⁻¹) (γ := fun j r ↦ (r ^ 2 + (lam j ^ 2)⁻¹)⁻¹)
    (γ' := fun j r ↦ -(2 * r) / (r ^ 2 + (lam j ^ 2)⁻¹) ^ 2) hk
    ((isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (by fun_prop)))
    (fun r hr ↦ hr.1) (fun r hr ↦ by have h : θ < (2 - θ) * r ^ 2 := hr.2; linarith) hp1
    (fun j ↦ div_pos (ha j) (hl2 j)) hc (fun j r hr ↦ ?_) (fun r hr ↦ ?_)
    (fun n r _ ↦ certIm_rec θ a lam n r) n ⟨hr, hbr⟩
  · have hc0 := (hc j).1
    generalize (lam j ^ 2)⁻¹ = cj at hc0 ⊢
    have hr2 : θ < (2 - θ) * r ^ 2 := hr.2
    have hden : 0 < r ^ 2 + cj := by positivity
    have hD : 0 < r ^ 2 + 1 - p := by
      have : p < r ^ 2 + 1 := by rw [hp_def, div_lt_iff₀ h2θ]; linarith
      linarith
    have hβ : 1 - (p + cj - 1) * (r ^ 2 + cj)⁻¹ = (r ^ 2 + 1 - p) / (r ^ 2 + cj) := by
      field_simp
      ring
    refine ⟨inv_pos.mpr hden, ?_, ?_, ?_⟩
    · have : 0 < 1 - (p + cj - 1) * (r ^ 2 + cj)⁻¹ := by
        rw [hβ]
        positivity
      linarith
    · convert ((hasDerivAt_pow 2 r).add_const cj).inv hden.ne' using 1
      push_cast
      ring
    · have hpa : p * (θ - (2 - θ) * r ^ 2) = -2 * (r ^ 2 + 1 - p) := by
        linear_combination (-(1 + r ^ 2)) * hp2
      rw [hpa, eulerE, hβ]
      generalize hDd : r ^ 2 + 1 - p = D at hD ⊢
      field_simp
      subst hDd
      ring
  · rw [certIm_zero, neg_neg, one_mul, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := (hlam j).ne'
    field_simp
    ring

/-- The small branch `(2 - θ) r ^ 2 < θ`: here `γⱼ = r ^ 2 / (1 + λⱼ² r ^ 2)` and
`p = 2 / θ`; the condition `cⱼ ≤ p` is `λⱼ² ≤ 2 / θ`. -/
private lemma cert_small {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j)
    (hhi : ∀ j, lam j ^ 2 ≤ 2 / θ) (n : ℕ) {r : ℝ} (hr : 0 < r) (hbr : (2 - θ) * r ^ 2 < θ) :
    0 < (-1) ^ (n + 1) * certIm θ a lam n r := by
  set p := 2 / θ with hp_def
  have hp2 : p * θ = 2 := div_mul_cancel₀ _ hθ.ne'
  have hp1 : 1 ≤ p := by rw [hp_def, le_div_iff₀ hθ]; linarith
  have hl2 : ∀ j, 0 < lam j ^ 2 := fun j ↦ by have := hlam j; positivity
  refine neg_one_pow_mul_pos_of_eulerE_branch (ε := 1) (p := p)
    (J := {r | 0 < r} ∩ {r | (2 - θ) * r ^ 2 < θ}) (b := fun j ↦ a j * lam j ^ 2)
    (c := fun j ↦ lam j ^ 2) (γ := fun j r ↦ r ^ 2 / (1 + lam j ^ 2 * r ^ 2))
    (γ' := fun j r ↦ 2 * r / (1 + lam j ^ 2 * r ^ 2) ^ 2) hk
    ((isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (by fun_prop) continuous_const))
    (fun r hr ↦ hr.1) (fun r hr ↦ by have h : (2 - θ) * r ^ 2 < θ := hr.2; linarith) hp1
    (fun j ↦ mul_pos (ha j) (hl2 j)) (fun j ↦ ⟨hl2 j, hhi j⟩) (fun j r hr ↦ ?_)
    (fun r hr ↦ ?_) (fun n r _ ↦ certIm_rec θ a lam n r) n ⟨hr, hbr⟩
  · have hc0 := hl2 j
    generalize lam j ^ 2 = cj at hc0 ⊢
    have hr0 : 0 < r := hr.1
    have hr2 : (2 - θ) * r ^ 2 < θ := hr.2
    have hden : 0 < 1 + cj * r ^ 2 := by positivity
    have hD : 0 < 1 - (p - 1) * r ^ 2 := by
      have h1 : (p - 1) * r ^ 2 * θ < 1 * θ := by linear_combination (r ^ 2) * hp2 + hr2
      linarith [lt_of_mul_lt_mul_right h1 hθ.le]
    have hβ : 1 - (p + cj - 1) * (r ^ 2 / (1 + cj * r ^ 2)) =
        (1 - (p - 1) * r ^ 2) / (1 + cj * r ^ 2) := by
      field_simp
      ring
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have : 0 < 1 - (p + cj - 1) * (r ^ 2 / (1 + cj * r ^ 2)) := by
        rw [hβ]
        positivity
      linarith
    · convert (hasDerivAt_pow 2 r).div ((hasDerivAt_pow 2 r).const_mul cj |>.const_add 1)
        hden.ne' using 1
      push_cast
      field_simp
      ring
    · have hpa : p * (θ - (2 - θ) * r ^ 2) = 2 * (1 - (p - 1) * r ^ 2) := by
        linear_combination (1 + r ^ 2) * hp2
      rw [hpa, eulerE, hβ]
      generalize hDd : 1 - (p - 1) * r ^ 2 = D at hD ⊢
      field_simp
      subst hDd
      ring
  · rw [certIm_zero, neg_one_mul, neg_inj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp

/-- **Boundary certificate** (issue #2736, Section 3): for `0 < θ < 2`, `k ≥ 1`, positive
weights `aⱼ` and positive `λⱼ` in the window `1 - θ/2 ≤ λⱼ² ≤ 2/θ` (closed endpoints and
repeated values allowed), `(-1)^m Im (T_m(ir) / h(ir)^{m+1}) > 0` for all `r > 0` and all
`m = n + 1 ≥ 1`. -/
theorem boundaryCert_of_window {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j)
    (hlo : ∀ j, 1 - θ / 2 ≤ lam j ^ 2) (hhi : ∀ j, lam j ^ 2 ≤ 2 / θ) (n : ℕ) :
    BoundaryCert θ a lam n := by
  intro r hr
  change 0 < (-1) ^ (n + 1) * certIm θ a lam n r
  rcases lt_trichotomy (θ - (2 - θ) * r ^ 2) 0 with h | h | h
  · exact cert_large hk hθ hθ2 ha hlam hlo n hr (by linarith)
  · exact cert_turning hk hθ2 ha hlam hr h n
  · exact cert_small hk hθ hθ2 ha hlam hhi n hr (by linarith)

/-- **Right half-plane root count for admissible parameters** (issue #2736, Section 2, target
theorem): for `0 < θ < 2`, `k ≥ 1`, positive `aⱼ` and positive `λⱼ` with
`1 - θ/2 ≤ λⱼ² ≤ 2/θ`, the polynomial `T_{n+1} = num θ a lam n` has exactly `n` complex zeros
with positive real part, counted with multiplicity, and no zero on the imaginary axis. -/
theorem card_aroots_num_re_pos_of_window {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k)
    (hθ : 0 < θ) (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j)
    (hlo : ∀ j, 1 - θ / 2 ≤ lam j ^ 2) (hhi : ∀ j, lam j ^ 2 ≤ 2 / θ) (n : ℕ) :
    Multiset.card (((num θ a lam n).aroots ℂ).filter fun z ↦ 0 < z.re) = n ∧
      ∀ z ∈ (num θ a lam n).aroots ℂ, z.re ≠ 0 :=
  card_aroots_num_re_pos_of_cert hk hθ hθ2 ha hlam
    (boundaryCert_of_window hk hθ hθ2 ha hlam hlo hhi n)

/-- **Exact root location for admissible parameters** (issue #2736, Section 2, target
theorem): under the window `1 - θ/2 ≤ λⱼ² ≤ 2/θ`, `T_{n+1} = num θ a lam n` has `n` positive
zeros `z 0 < ⋯ < z (n - 1)`, all simple, and every other complex zero has negative real
part. -/
theorem exists_pos_roots_num_of_window {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j)
    (hlo : ∀ j, 1 - θ / 2 ≤ lam j ^ 2) (hhi : ∀ j, lam j ^ 2 ≤ 2 / θ) (n : ℕ) :
    ∃ z : Fin n → ℝ, StrictMono z ∧
      (∀ i, 0 < z i ∧ (num θ a lam n).rootMultiplicity (z i) = 1) ∧
      ∀ w ∈ (num θ a lam n).aroots ℂ, w.re < 0 ∨ ∃ i, w = z i :=
  exists_pos_roots_num_of_cert hk hθ hθ2 ha hlam
    (boundaryCert_of_window hk hθ hθ2 ha hlam hlo hhi n)

/-- **Strict interlacing for admissible parameters** (issue #2736, Section 2, target theorem):
under the window `1 - θ/2 ≤ λⱼ² ≤ 2/θ`, the positive zeros `z : Fin n → ℝ` of `T_{n+1}` and
`w : Fin (n + 1) → ℝ` of `T_{n+2}` are complete lists of simple zeros, and they strictly
interlace: `w i < z i < w (i + 1)`. -/
theorem num_pos_roots_strictInterlace_of_window {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k)
    (hθ : 0 < θ) (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j)
    (hlo : ∀ j, 1 - θ / 2 ≤ lam j ^ 2) (hhi : ∀ j, lam j ^ 2 ≤ 2 / θ) (n : ℕ) :
    ∃ z : Fin n → ℝ, ∃ w : Fin (n + 1) → ℝ, StrictMono z ∧ StrictMono w ∧
      (∀ i, 0 < z i ∧ (num θ a lam n).rootMultiplicity (z i) = 1) ∧
      (∀ j, 0 < w j ∧ (num θ a lam (n + 1)).rootMultiplicity (w j) = 1) ∧
      (∀ x, 0 < x → ((num θ a lam n).IsRoot x ↔ ∃ i, z i = x)) ∧
      (∀ x, 0 < x → ((num θ a lam (n + 1)).IsRoot x ↔ ∃ j, w j = x)) ∧
      ∀ i, w i.castSucc < z i ∧ z i < w i.succ :=
  num_pos_roots_strictInterlace_of_cert hk hθ hθ2 ha hlam
    (boundaryCert_of_window hk hθ hθ2 ha hlam hlo hhi n)
    (boundaryCert_of_window hk hθ hθ2 ha hlam hlo hhi (n + 1))

end RealRooted.InverseDerivative
