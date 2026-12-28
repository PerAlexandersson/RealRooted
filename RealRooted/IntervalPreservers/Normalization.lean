module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalized nonnegative combinations of columns

We prove the algebra in `e:weights` of the interval-preserver manuscript, assuming the
positive coefficient supplied by `l:sign`. This module does not prove `l:sign`.
-/

open Polynomial Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

variable {ι : Type*} [Fintype ι]

/-- The positive coefficient in `e:weights` vanishes exactly at a killed output. -/
theorem sum_smul_eq_zero_iff (v : ι → ℝ[X]) (w : ι → ℝ) (d : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≠ 0 → 0 < (v i).coeff d) :
    (∑ i, w i • v i) = 0 ↔ (∑ i, w i * (v i).coeff d) = 0 := by
  have hnonneg : ∀ i, 0 ≤ w i * (v i).coeff d := by
    intro i
    by_cases h : v i = 0
    · simp [h]
    · exact mul_nonneg (hw i) (hv i h).le
  constructor
  · intro h
    have h' := congrArg (fun p : ℝ[X] => p.coeff d) h
    simpa using h'
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp h
    apply Finset.sum_eq_zero
    intro i hmem
    by_cases hzero : v i = 0
    · simp [hzero]
    · have hwi : w i = 0 := (mul_eq_zero.mp (hi i hmem)).resolve_right (hv i hzero).ne'
      simp [hwi]

/-- The explicit convex weights in `e:weights`, including zero columns. -/
theorem normalized_weights (v : ι → ℝ[X]) (w : ι → ℝ) (d : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≠ 0 → 0 < (v i).coeff d)
    (houtput : (∑ i, w i • v i) ≠ 0) :
    let L := ∑ i, w i * (v i).coeff d
    0 < L ∧ ∃ a : ι → ℝ,
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∀ i, v i = 0 → a i = 0) ∧
      L⁻¹ • (∑ i, w i • v i) = ∑ i, a i • ((v i).coeff d)⁻¹ • v i := by
  dsimp only
  let L := ∑ i, w i * (v i).coeff d
  have hi : ∀ i, 0 ≤ w i * (v i).coeff d := by
    intro i
    by_cases h : v i = 0
    · simp [h]
    · exact mul_nonneg (hw i) (hv i h).le
  have hL : 0 < L := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hi i)
    (Ne.symm (mt (sum_smul_eq_zero_iff v w d hw hv).mpr houtput))
  refine ⟨hL, fun i => w i * (v i).coeff d / L, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (hi i) hL.le
  · rw [← Finset.sum_div]
    exact div_self hL.ne'
  · intro i hzero
    simp [hzero]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hzero : v i = 0
    · simp [hzero]
    · rw [smul_smul, smul_smul]
      congr 1
      change L⁻¹ * w i = (w i * (v i).coeff d / L) * ((v i).coeff d)⁻¹
      field_simp [hL.ne', (hv i hzero).ne']

/-- Normalization at the common degree gives monic columns (`e:weights`). -/
theorem normalized_column_monic (p : ℝ[X]) (d : ℕ) (hp : p ≠ 0)
    (hd : p.natDegree = d) : (((p.coeff d)⁻¹) • p).Monic := by
  rw [← hd, coeff_natDegree, smul_eq_C_mul, mul_comm]
  exact monic_mul_leadingCoeff_inv hp

/-- The bound on a surviving normalized weight used in the shorter kernel proof
of `l:kernel` (AlexanderssonFormalizations issue 283). -/
theorem weight_div_mass_le (v : ι → ℝ[X]) (w : ι → ℝ) (d : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≠ 0 → 0 < (v i).coeff d)
    (houtput : (∑ i, w i • v i) ≠ 0) (i : ι) (hi : v i ≠ 0) :
    w i / (∑ j, w j * (v j).coeff d) ≤ 1 / (v i).coeff d := by
  have hL := (normalized_weights v w d hw hv houtput).1
  have hnonneg : ∀ j, 0 ≤ w j * (v j).coeff d := by
    intro j
    by_cases h : v j = 0
    · simp [h]
    · exact mul_nonneg (hw j) (hv j h).le
  have hle : w i * (v i).coeff d ≤ ∑ j, w j * (v j).coeff d :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  exact (div_le_div_iff₀ hL (hv i hi)).mpr (by simpa using hle)

/-- Nonzero normalized outputs belong to the convex hull of normalized surviving
columns (`e:weights`). The hypothesis is the positive coefficient from `l:sign`. -/
theorem normalized_mem_convexHull (v : ι → ℝ[X]) (w : ι → ℝ) (d : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≠ 0 → 0 < (v i).coeff d)
    (houtput : (∑ i, w i • v i) ≠ 0) :
    (∑ i, w i * (v i).coeff d)⁻¹ • (∑ i, w i • v i) ∈
      convexHull ℝ {p | ∃ i, v i ≠ 0 ∧ p = ((v i).coeff d)⁻¹ • v i} := by
  classical
  obtain ⟨_, a, ha, hsum, hzero, hout⟩ := normalized_weights v w d hw hv houtput
  let s := Finset.univ.filter fun i => v i ≠ 0
  have hsum' : ∑ i ∈ s, a i = 1 := by
    convert hsum using 1
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    apply hzero
    simpa [s] using hi
  have hout' : ∑ i ∈ s, a i • ((v i).coeff d)⁻¹ • v i =
      ∑ i, a i • ((v i).coeff d)⁻¹ • v i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hvi : v i = 0 := by simpa [s] using hi
    simp [hvi]
  rw [hout, ← hout']
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) hsum'
  intro i hi
  apply subset_convexHull
  exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

end

end

end RealRooted.IntervalPreservers
