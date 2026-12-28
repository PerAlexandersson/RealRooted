module

public import RealRooted.IntervalPreservers.ProperSegments
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree

/-!
# Compactifying the negative half-line

We use the degree-box involution in `eq:compactify`. Evaluation at `1`
records the original top coefficient; the new top coefficient records
the original evaluation at `1`.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The input involution `A_N` from `eq:compactify`. -/
@[expose] def rayCompactification (N : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  mobiusTransformLinearMap N 1 0 1 (-1)

/-- The transform remains in its degree box (`eq:compactify`). -/
theorem rayCompactification_degree (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N) :
    (rayCompactification N p).natDegree ≤ N :=
  natDegree_mobiusTransform_le N 1 0 1 (-1) hp

/-- The input transform is an involution, including lower-degree inputs
(`eq:compactify`). -/
theorem rayCompactification_involutive (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N) :
    rayCompactification N (rayCompactification N p) = p := by
  change mobiusTransform N 1 0 1 (-1) (mobiusTransform N 1 0 1 (-1) p) = p
  rw [mobiusTransform_mobiusTransform N 1 0 1 (-1) 1 0 1 (-1) hp]
  simpa using mobiusTransform_one_zero_zero_one N hp

/-- No nonzero bounded input is killed (`eq:compactify`). -/
theorem rayCompactification_ne_zero (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N)
    (hp0 : p ≠ 0) : rayCompactification N p ≠ 0 := by
  intro h
  have he := rayCompactification_involutive N p hp
  rw [h, map_zero] at he
  exact hp0 he.symm

/-- Rational evaluation away from the pole (`eq:compactify`). -/
theorem rayCompactification_eval (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N)
    (z : ℂ) (hz : z ≠ 1) :
    (rayCompactification N p).eval z = (z - 1) ^ N * p.eval (z / (z - 1)) := by
  simpa [rayCompactification, sub_eq_add_neg] using
    eval_mobiusTransform N (1 : ℂ) 0 1 (-1) hp
      (by simpa only [one_mul, sub_eq_add_neg] using sub_ne_zero.mpr hz)

/-- The value at `1` is the coefficient at the degree-box boundary
(`eq:compactify`), even for lower-degree inputs. -/
theorem rayCompactification_eval_one (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N) :
    (rayCompactification N p).eval 1 = p.coeff N := by
  change (mobiusTransform N 1 0 1 (-1) p).eval 1 = _
  rw [mobiusTransform_eq_sum N 1 0 1 (-1) hp, eval_finsetSum]
  rw [sum_eq_single N]
  · simp
  · intro k hk hkN
    have hklt : k < N := by have := mem_range.mp hk; lia
    simp [ne_of_gt (Nat.sub_pos_of_lt hklt)]
  · simp

/-- The transformed top coefficient is evaluation at `1`
(`eq:compactify`). -/
theorem rayCompactification_coeff_top (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N) :
    (rayCompactification N p).coeff N = p.eval 1 := by
  have hi := rayCompactification_involutive N p hp
  have he := rayCompactification_eval_one N (rayCompactification N p)
    (rayCompactification_degree N p hp)
  rw [hi] at he
  exact he.symm

/-- The rational map underlying the compactification is itself an
involution away from `1` (`eq:compactify`). -/
theorem rayFraction_involutive (z : ℂ) (hz : z ≠ 1) :
    z / (z - 1) ≠ 1 ∧ (z / (z - 1)) / (z / (z - 1) - 1) = z := by
  have hd : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hn : z / (z - 1) - 1 = 1 / (z - 1) := by field_simp; ring
  refine ⟨?_, ?_⟩
  · intro h
    have : (1 : ℂ) / (z - 1) = 0 := by rw [← hn, h]; ring
    exact (one_div_ne_zero hd) this
  · rw [hn]
    field_simp

/-- Root correspondence away from the exceptional input endpoint
(`eq:compactify`). -/
theorem rayCompactification_root_iff (N : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ N)
    (z : ℂ) (hz : z ≠ 1) :
    (rayCompactification N p).IsRoot z ↔ p.IsRoot (z / (z - 1)) := by
  simp only [IsRoot.def, rayCompactification_eval N p hp z hz, mul_eq_zero,
    pow_ne_zero N (sub_ne_zero.mpr hz), false_or]

end

end

end RealRooted.IntervalPreservers
