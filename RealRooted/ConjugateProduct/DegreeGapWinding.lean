/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.Analysis.Complex.ContinuousLog.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Complex.ContinuousLog.AddCircle
import Mathlib.Tactic.Linarith

/-!
# The winding obstruction for a degree gap

A zero-free continuous loop `g` has an integer winding number `n`. Its `k`-th
power has winding number `k n`, so it cannot differ from a once-traversed circle
by a factor with a continuous logarithm when `k ≥ 2`. This is the obstruction
`1 = k wind(g)` in the degree-gap proof in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.

We use Tau Ceti's continuous-logarithm formulation, which needs no smoothness.
Constructing a continuous dominant-root loop and proving the required logarithm
for its rational quotient remain separate steps.
-/

public section

namespace Polynomial

private theorem fourier_pow {P : ℝ} (n : ℤ) (x : AddCircle P) (k : ℕ) :
    fourier n x ^ k = fourier ((k : ℤ) * n) x := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, fourier_zero]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, fourier_add]

/-- A nonzero continuous loop raised to a power at least two cannot have
winding number one. The quotient by the unit-frequency Fourier loop therefore
has no continuous logarithm. -/
theorem not_hasContinuousLogOn_pow_div_fourier {P : ℝ} (hP : P ≠ 0)
    {g : AddCircle P → ℂ} (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬TauCeti.HasContinuousLogOn (fun x => g x ^ k / fourier 1 x) Set.univ := by
  intro hlog
  obtain ⟨n, hn⟩ := TauCeti.exists_hasContinuousLogOn_div_fourier hg hg₀
  have hpow : TauCeti.HasContinuousLogOn
      (fun x => g x ^ k / fourier ((k : ℤ) * n) x) Set.univ := by
    apply (hn.pow k).congr
    intro x _
    dsimp only
    rw [div_pow, fourier_pow]
  have he := TauCeti.eq_of_hasContinuousLogOn_div_fourier hP hlog hpow
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by lia)
  have hnpos : 0 < n := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hkpos.le hle
    linarith
  have hn₁ : 1 ≤ n := by lia
  have hkn := mul_le_mul_of_nonneg_left hn₁ hkpos.le
  have hk₂ : (2 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

end Polynomial
