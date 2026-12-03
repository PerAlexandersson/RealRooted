module

public import RealRooted.BasisTransform.GeneratorClassificationTriangular
public import RealRooted.BasisTransform.SemigroupClassification
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic

/-!
# Finite powers of arbitrary monic triangular polynomial maps

We identify the project's truncated exponential of the finite logarithm with
the nilpotent exponential on the finite degree space. This proves reconstruction,
the additive time law, and invertibility for every monic triangular map, without
restricting it to the explicit two-parameter ray family.
Source: the finite-logarithm argument in RealRooted issue #2173,
unpublished manuscript. Root preservation requires the separate classification
of generators and is not asserted by these algebraic identities.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.GeneratorClassification

/-- Powers of the restricted logarithm agree with powers of the project's finite logarithm. -/
theorem coe_log_monicTriangularRestriction_pow_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (j : ℕ) (p : degreeLT ℝ (N + 1)) :
    ((IsNilpotent.log (monicTriangularRestriction N T hT) ^ j) p : ℝ[X]) =
      (finiteEndomorphismLog N T ^ j) p := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, coe_log_monicTriangularRestriction_apply, ih,
        pow_succ', mul_apply_eq_comp]

/-- The finite logarithm of any monic triangular map is nilpotent on its finite degree space. -/
theorem finiteEndomorphismLog_pow_apply_eq_zero
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    (finiteEndomorphismLog N T ^ (N + 1)) p = 0 := by
  rw [← coe_log_monicTriangularRestriction_pow_apply N T hT (N + 1) ⟨p, hp⟩,
    log_monicTriangularRestriction_pow_eq_zero, LinearMap.zero_apply, Submodule.coe_zero]

/-- The finite real power is the exponential of the scaled nilpotent logarithm after restriction. -/
theorem coe_exp_smul_log_monicTriangularRestriction_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) (p : degreeLT ℝ (N + 1)) :
    (IsNilpotent.exp (t • IsNilpotent.log (monicTriangularRestriction N T hT)) p : ℝ[X]) =
      finiteEndomorphismPower N t T p := by
  have hpow : (t • IsNilpotent.log (monicTriangularRestriction N T hT)) ^ (N + 1) = 0 := by
    rw [_root_.smul_pow, log_monicTriangularRestriction_pow_eq_zero, smul_zero]
  rw [IsNilpotent.exp_eq_sum hpow, finiteEndomorphismPower_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, _root_.smul_pow,
    ← Rat.cast_smul_eq_qsmul ℝ, Submodule.coe_sum, Submodule.coe_smul,
    coe_log_monicTriangularRestriction_pow_apply, Rat.cast_inv, Rat.cast_natCast,
    smul_smul, smul_eq_C_mul, div_eq_mul_inv, mul_comm]

/-- Every finite real power of a monic triangular map preserves the finite degree space. -/
theorem finiteEndomorphismPower_mem_degreeLT
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismPower N t T p ∈ degreeLT ℝ (N + 1) := by
  rw [← coe_exp_smul_log_monicTriangularRestriction_apply N T hT t ⟨p, hp⟩]
  exact Subtype.property _

/-- At time one, the finite logarithm/exponential construction recovers any monic triangular map. -/
theorem finiteEndomorphismPower_one_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismPower N 1 T p = T p := by
  rw [← coe_exp_smul_log_monicTriangularRestriction_apply N T hT 1 ⟨p, hp⟩,
    one_smul, exp_log_monicTriangularRestriction]
  rfl

/-- The finite real powers of any monic triangular map satisfy the additive time law. -/
theorem finiteEndomorphismPower_add_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (s t : ℝ) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismPower N (s + t) T p =
      finiteEndomorphismPower N s T (finiteEndomorphismPower N t T p) := by
  let B := IsNilpotent.log (monicTriangularRestriction N T hT)
  have hB : IsNilpotent B := ⟨N + 1, log_monicTriangularRestriction_pow_eq_zero N T hT⟩
  have hcomm : Commute (s • B) (t • B) := ((Commute.refl B).smul_left s).smul_right t
  have heq := IsNilpotent.exp_add_of_commute hcomm (hB.smul s) (hB.smul t)
  have h := congrArg (fun L : Module.End ℝ (degreeLT ℝ (N + 1)) =>
    (L ⟨p, hp⟩ : ℝ[X])) heq
  rw [← add_smul] at h
  simp only [mul_apply_eq_comp] at h
  simpa only [B, coe_exp_smul_log_monicTriangularRestriction_apply] using h

/-- Time zero is the identity for the finite powers of a monic triangular map. -/
theorem finiteEndomorphismPower_zero_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismPower N 0 T p = p := by
  rw [← coe_exp_smul_log_monicTriangularRestriction_apply N T hT 0 ⟨p, hp⟩,
    zero_smul, IsNilpotent.exp_zero, one_apply_eq_self]

/-- Negating time gives the inverse on the finite degree space. -/
theorem finiteEndomorphismPower_neg_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismPower N (-t) T (finiteEndomorphismPower N t T p) = p := by
  rw [← finiteEndomorphismPower_add_apply N T hT (-t) t hp, neg_add_cancel,
    finiteEndomorphismPower_zero_apply N T hT hp]

/-- If the time-one map is the identity on the finite degree space, every finite power is. -/
theorem finiteEndomorphismPower_eq_self_of_eq_self
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (hfix : ∀ p : ℝ[X], p.natDegree ≤ N → T p = p)
    (t : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    finiteEndomorphismPower N t T p = p := by
  have hrest : monicTriangularRestriction N T hT = 1 := by
    apply LinearMap.ext
    intro q
    apply Subtype.ext
    change T (q : ℝ[X]) = (q : ℝ[X])
    apply hfix
    by_cases hq : (q : ℝ[X]) = 0
    · simp [hq]
    · exact Nat.le_of_lt_succ
        ((natDegree_lt_iff_degree_lt hq).mpr (mem_degreeLT.mp q.property))
  have hpin : p ∈ degreeLT ℝ (N + 1) :=
    mem_degreeLT.mpr ((degree_le_of_natDegree_le hp).trans_lt
      (by exact_mod_cast Nat.lt_succ_self N))
  rw [← coe_exp_smul_log_monicTriangularRestriction_apply N T hT t ⟨p, hpin⟩,
    hrest, IsNilpotent.log_one, smul_zero, IsNilpotent.exp_zero, one_apply_eq_self]

end RealRooted.GeneratorClassification
