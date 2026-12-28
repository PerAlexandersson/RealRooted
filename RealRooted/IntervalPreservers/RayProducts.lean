module

public import RealRooted.IntervalPreservers.RayRootLocation
import Mathlib.Tactic.FieldSimp

/-!
# Products under the input involution

The endpoint `1` becomes a constant. Each interior value becomes one
nonzero negative root, with the exact scalar retained (`eq:compactify`).
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- A pure linear power under compactification (`eq:compactify`). -/
theorem rayCompactification_linear_pow (m : ℕ) (u : ℂ) :
    rayCompactification m ((X - C u) ^ m) = (C (1 - u) * X + C u) ^ m := by
  have h := mobiusTransform_linear_pow_mul m (1 : ℂ) 0 1 (-1) 1 (-u) 0 1 (le_refl m)
  simp only [Nat.sub_self, pow_zero, mul_one, C_1, C_0, one_mul, add_zero,
    C_neg, zero_mul, zero_add] at h
  have he : (X + -C u : ℂ[X]) = X - C u := by ring
  have hf : (X + -C u * (X + -1) : ℂ[X]) = C (1 - u) * X + C u := by
    simp only [map_sub, C_1]
    ring
  change mobiusTransform m 1 0 1 (-1) _ = _
  simpa only [he, hf] using h

/-- The three-factor compact test becomes a two-factor ray test before
removing its scalar (`eq:compactify`). -/
theorem rayCompactification_test (i j m : ℕ) (u : ℂ) :
    rayCompactification (i + j + m) (X ^ i * (X - 1) ^ j * (X - C u) ^ m) =
      X ^ i * (C (1 - u) * X + C u) ^ m := by
  have hX : (X ^ i : ℂ[X]).natDegree ≤ i := by simp
  have h1 : ((X - 1 : ℂ[X]) ^ j).natDegree ≤ j := by
    have hd : (X - 1 : ℂ[X]).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : ℂ)
    rw [natDegree_pow, hd, mul_one]
  have hu : ((X - C u) ^ m).natDegree ≤ m := by simp
  change mobiusTransform (i + j + m) 1 0 1 (-1) _ = _
  rw [mobiusTransform_mul _ _ _ _ (natDegree_mul_le.trans (Nat.add_le_add hX h1)) hu,
    mobiusTransform_mul _ _ _ _ hX h1]
  change rayCompactification i _ * rayCompactification j _ *
    rayCompactification m _ = _
  have h0 := rayCompactification_linear_pow i 0
  have ho := rayCompactification_linear_pow j 1
  simp only [C_0, sub_zero, C_1, one_mul, add_zero] at h0
  simp only [C_1] at ho
  rw [h0, ho, rayCompactification_linear_pow]
  simp

/-- Factoring an interior linear image gives the ray parameter
`u/(1-u)` and a nonzero scalar (`eq:compactify`). -/
theorem rayCompactification_test_scalar (i j m : ℕ) (u : ℝ) (hu : u ≠ 1) :
    rayCompactification (i + j + m) (X ^ i * (X - 1) ^ j * (X - C (u : ℂ)) ^ m) =
      (((1 - u : ℝ) : ℂ) ^ m) • (X ^ i * (X + C ((u / (1 - u) : ℝ) : ℂ)) ^ m) := by
  rw [rayCompactification_test]
  have hc : ((1 - u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hu.symm
  have he : C (1 - (u : ℂ)) * X + C (u : ℂ) =
      C ((1 - u : ℝ) : ℂ) * (X + C ((u / (1 - u) : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div] at hc ⊢
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ hc]
  rw [he]
  simp only [mul_pow, smul_eq_C_mul, map_pow]
  ring

/-- The inverse ray parameter lies in the compact source, strictly
below its exceptional endpoint (`eq:compactify`). -/
theorem rayParameter (t : ℝ) (ht : 0 ≤ t) :
    t / (1 + t) ∈ Icc (0 : ℝ) 1 ∧ t / (1 + t) ≠ 1 ∧
      (t / (1 + t)) / (1 - t / (1 + t)) = t := by
  have hd : 0 < 1 + t := by linarith
  have hlt : t / (1 + t) < 1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨⟨div_nonneg ht hd.le, hlt.le⟩, hlt.ne, ?_⟩
  have he : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  rw [he]
  field_simp

end

end

end RealRooted.IntervalPreservers
