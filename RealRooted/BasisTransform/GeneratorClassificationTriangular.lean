module

public import RealRooted.BasisTransform.SemigroupClassification
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic

/-!
# Nilpotence and logarithms of arbitrary monic triangular maps

For an arbitrary linear map whose first `N + 1` monomial images are monic
of the expected degrees, subtracting the identity strictly lowers degree.
Consequently its restriction to the finite degree space is unipotent, and
Tau Ceti's nilpotent exponential and logarithm apply without analytic assumptions.
Source: the finite-logarithm argument in RealRooted issue #2173,
unpublished manuscript. The general nilpotent identities are imported from
Tau Ceti (Apache 2.0), rather than proved again here.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.GeneratorClassification

private theorem sub_one_X_pow_mem_degreeLT
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {n : ℕ} (hn : n ≤ N) : (T - 1) (X ^ n) ∈ degreeLT ℝ n := by
  obtain ⟨hm, hd⟩ := hT n hn
  rw [LinearMap.sub_apply, one_apply_eq_self, mem_degreeLT]
  have heq : (T (X ^ n)).degree = (X ^ n : ℝ[X]).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd, degree_X_pow]
  simpa only [degree_X_pow] using
    degree_sub_lt_right heq (pow_ne_zero n (X_ne_zero : (X : ℝ[X]) ≠ 0)) (by simp [hm.leadingCoeff])

/-- Subtracting the identity from a monic triangular map lowers every degree filtration. -/
theorem sub_one_mem_degreeLT
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    (T - 1) p ∈ degreeLT ℝ n := by
  have hpdeg : p.natDegree ≤ n := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hdeg := mem_degreeLT.mp hp
      rw [degree_eq_natDegree hp0] at hdeg
      exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg)
  rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, ← smul_eq_C_mul, map_smul]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  have hkdeg : k ≤ n := by have := mem_range.mp hk; lia
  exact (degreeLT_mono hkdeg)
    (sub_one_X_pow_mem_degreeLT T N hT (hkdeg.trans hn))

/-- A monic triangular map preserves its finite degree space. -/
theorem mem_degreeLT_of_monic_triangular
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (N + 1)) :
    T p ∈ degreeLT ℝ (N + 1) := by
  have hsub := sub_one_mem_degreeLT T N hT le_rfl hp
  have hm : (T - 1) p ∈ degreeLT ℝ (N + 1) :=
    degreeLT_mono (Nat.le_succ N) hsub
  simpa only [LinearMap.sub_apply, one_apply_eq_self, sub_add_cancel] using
    (degreeLT ℝ (N + 1)).add_mem hm hp

/-- The `(n + 1)`-st power of the strictly lowering part vanishes through degree `n`. -/
theorem sub_one_pow_apply_eq_zero
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    ((T - 1) ^ (n + 1)) p = 0 := by
  induction n generalizing p with
  | zero =>
      have hz := sub_one_mem_degreeLT T N hT hn hp
      have hdeg := mem_degreeLT.mp hz
      have heq : (T - 1) p = 0 := degree_eq_bot.mp (by simpa using hdeg)
      exact heq
  | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (by lia) (sub_one_mem_degreeLT T N hT hn hp)

/-- Restrict a linear map to an invariant finite degree space. -/
def degreeRestriction (N : ℕ) (L : Module.End ℝ ℝ[X])
    (hL : ∀ p ∈ degreeLT ℝ (N + 1), L p ∈ degreeLT ℝ (N + 1)) :
    Module.End ℝ (degreeLT ℝ (N + 1)) where
  toFun p := ⟨L p, hL p p.property⟩
  map_add' p q := Subtype.ext (L.map_add p q)
  map_smul' c p := Subtype.ext (L.map_smul c p)

/-- The restriction acts on the underlying polynomial by the original map. -/
theorem degreeRestriction_apply (N : ℕ) (L : Module.End ℝ ℝ[X])
    (hL : ∀ p ∈ degreeLT ℝ (N + 1), L p ∈ degreeLT ℝ (N + 1))
    (p : degreeLT ℝ (N + 1)) :
    (degreeRestriction N L hL p : ℝ[X]) = L p := rfl

/-- Powers commute with restriction to an invariant finite degree space. -/
theorem degreeRestriction_pow_apply (N : ℕ) (L : Module.End ℝ ℝ[X])
    (hL : ∀ p ∈ degreeLT ℝ (N + 1), L p ∈ degreeLT ℝ (N + 1))
    (j : ℕ) (p : degreeLT ℝ (N + 1)) :
    ((degreeRestriction N L hL ^ j) p : ℝ[X]) = (L ^ j) p := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, degreeRestriction_apply, ih,
        pow_succ', mul_apply_eq_comp]

/-- Restrict an arbitrary monic triangular map to the degree-`N` space. -/
def monicTriangularRestriction (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) :
    Module.End ℝ (degreeLT ℝ (N + 1)) :=
  degreeRestriction N T fun _ hp => mem_degreeLT_of_monic_triangular T N hT hp

/-- Subtracting the identity and taking powers commute with triangular restriction. -/
theorem monicTriangularRestriction_sub_one_pow_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (j : ℕ) (p : degreeLT ℝ (N + 1)) :
    (((monicTriangularRestriction N T hT - 1) ^ j) p : ℝ[X]) =
      ((T - 1) ^ j) p := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change T ((((monicTriangularRestriction N T hT - 1) ^ j) p) : ℝ[X]) -
        ((((monicTriangularRestriction N T hT - 1) ^ j) p) : ℝ[X]) = _
      rw [ih, pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]

/-- Every monic triangular map on a finite degree space is unipotent with bound `N + 1`. -/
theorem monicTriangularRestriction_sub_one_pow_eq_zero
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) :
    (monicTriangularRestriction N T hT - 1) ^ (N + 1) = 0 := by
  let U := T - 1
  have hU : ∀ p ∈ degreeLT ℝ (N + 1), U p ∈ degreeLT ℝ (N + 1) := by
    intro p hp
    exact (degreeLT ℝ (N + 1)).sub_mem
      (mem_degreeLT_of_monic_triangular T N hT hp) hp
  have heq : monicTriangularRestriction N T hT - 1 = degreeRestriction N U hU := by
    ext p
    rfl
  rw [heq]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [degreeRestriction_pow_apply]
  exact sub_one_pow_apply_eq_zero T N hT le_rfl p.property

/-- The logarithm of an arbitrary monic triangular map has the same nilpotency bound. -/
theorem log_monicTriangularRestriction_pow_eq_zero
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) :
    IsNilpotent.log (monicTriangularRestriction N T hT) ^ (N + 1) = 0 :=
  IsNilpotent.pow_log_eq_zero (monicTriangularRestriction_sub_one_pow_eq_zero N T hT)

/-- Exponentiating the logarithm recovers every monic triangular map on the finite degree space. -/
theorem exp_log_monicTriangularRestriction
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) :
    IsNilpotent.exp (IsNilpotent.log (monicTriangularRestriction N T hT)) =
      monicTriangularRestriction N T hT :=
  IsNilpotent.exp_log ⟨N + 1, monicTriangularRestriction_sub_one_pow_eq_zero N T hT⟩

/-- A monic triangular map has exactly one nilpotent logarithm on its finite degree space. -/
theorem exp_eq_monicTriangularRestriction_iff
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {L : Module.End ℝ (degreeLT ℝ (N + 1))} (hL : IsNilpotent L) :
    IsNilpotent.exp L = monicTriangularRestriction N T hT ↔
      L = IsNilpotent.log (monicTriangularRestriction N T hT) := by
  constructor
  · intro h
    rw [← h, IsNilpotent.log_exp hL]
  · intro h
    rw [h, exp_log_monicTriangularRestriction]

/-- The project finite logarithm agrees with the canonical nilpotent logarithm after restriction. -/
theorem coe_log_monicTriangularRestriction_apply
    (N : ℕ) (T : Module.End ℝ ℝ[X])
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (p : degreeLT ℝ (N + 1)) :
    (IsNilpotent.log (monicTriangularRestriction N T hT) p : ℝ[X]) =
      finiteEndomorphismLog N T p := by
  rw [IsNilpotent.log_eq_sum (monicTriangularRestriction_sub_one_pow_eq_zero N T hT)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    ← Rat.cast_smul_eq_qsmul ℝ, Submodule.coe_sum, Submodule.coe_smul,
    monicTriangularRestriction_sub_one_pow_apply, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, smul_eq_C_mul]
  rw [finiteEndomorphismLog_apply]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    lia
  · intro j hj hjnot
    have hj0 : j = 0 := by
      simp only [mem_Icc, mem_range, not_and_or, not_le] at hj hjnot
      lia
    simp [hj0]

end RealRooted.GeneratorClassification
