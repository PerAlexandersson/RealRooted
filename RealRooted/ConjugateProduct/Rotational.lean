/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Multiplicity
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith

/-!
# Rotational obstruction to unique simple dominance

The `trinomial::rotational_order` prepass in Polytool, requested in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
Divisibility of every supported characteristic exponent by `g > 1` is the
code's gcd condition. No assumption on the constant coefficient is needed:
the zero root, when dominant, is repeated.
-/

public section

namespace Polynomial

/-- A supported-exponent divisibility condition gives the full rotational root symmetry. -/
theorem eval_mul_eq_of_support_dvd {p : ℂ[X]} {g : ℕ}
    (hp : ∀ n ∈ p.support, g ∣ n) {ζ : ℂ} (hζ : ζ ^ g = 1) (z : ℂ) :
    p.eval (ζ * z) = p.eval z := by
  simp only [eval_eq_sum, sum_def]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨k, rfl⟩ := hp n hn
  rw [mul_pow, pow_mul, hζ, one_pow, one_mul]

/-- Exponents with gcd greater than one prevent a unique simple dominant root,
including specializations where every root vanishes. -/
theorem not_hasUniqueSimpleDominantRoot_of_support_dvd {p : ℂ[X]} {g : ℕ}
    (hg : 1 < g) (hp : ∀ n ∈ p.support, g ∣ n) :
    ¬p.HasUniqueSimpleDominantRoot := by
  rintro ⟨z, hz, hm, hu⟩
  have hp0 : p ≠ 0 := ne_zero_of_mem_roots hz
  by_cases hz0 : z = 0
  · subst z
    have hc : p.coeff 1 = 0 := by
      by_contra hc
      have := hp 1 (mem_support_iff.mpr hc)
      have := Nat.le_of_dvd Nat.one_pos this
      lia
    have hd : p.derivative.IsRoot 0 := by
      simpa only [IsRoot, ← coeff_zero_eq_eval_zero, coeff_derivative, zero_add,
        Nat.cast_zero, mul_one] using hc
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨isRoot_of_mem_roots hz, hd⟩
    lia
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / g)
    have hζ := Complex.isPrimitiveRoot_exp g (by lia)
    have hrot : ζ * z ∈ p.roots := by
      apply (mem_roots hp0).mpr
      change p.eval (ζ * z) = 0
      rw [eval_mul_eq_of_support_dvd hp hζ.pow_eq_one, (isRoot_of_mem_roots hz).eq_zero]
    have hne : ζ * z ≠ z := by
      intro h
      apply hζ.ne_one hg
      exact mul_right_cancel₀ hz0 (h.trans (one_mul z).symm)
    have hlt := hu (ζ * z) hrot hne
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by lia), one_mul] at hlt
    exact (lt_irrefl _ hlt)

/-- Every composition `G(t^g)` with `g > 1` fails unique simple dominance.
This applies separately at every parameter of a polynomial family. -/
theorem not_hasUniqueSimpleDominantRoot_comp_X_pow (p : ℂ[X]) {g : ℕ}
    (hg : 1 < g) : ¬(p.comp (X ^ g)).HasUniqueSimpleDominantRoot := by
  apply not_hasUniqueSimpleDominantRoot_of_support_dvd hg
  intro n hn
  by_contra h
  have hc : (p.comp (X ^ g)).coeff n = 0 := by
    rw [← expand_eq_comp_X_pow, coeff_expand (by lia), ite_eq_right h]
  exact (mem_support_iff.mp hn) hc

/-- The generic exponent-gcd obstruction survives every coefficient specialization,
even when specialization removes some supported terms. In the compiler, the
coefficient homomorphism evaluates the parameter at an arbitrary complex value. -/
theorem not_hasUniqueSimpleDominantRoot_map_of_support_dvd
    {R : Type*} [Semiring R] (p : R[X]) (f : R →+* ℂ) {g : ℕ}
    (hg : 1 < g) (hp : ∀ n ∈ p.support, g ∣ n) :
    ¬(p.map f).HasUniqueSimpleDominantRoot := by
  apply not_hasUniqueSimpleDominantRoot_of_support_dvd hg
  intro n hn
  exact hp n (support_map_subset f p hn)

end Polynomial
