module

public import RealRooted.IntervalPreservers.Tests
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paths and proportional columns

We implement the two-column paths in the proof of `l:sign` and equation
`e:path` of the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The real Bernstein coefficient in the tested path `e:path`. -/
@[expose] def pathWeight (m h : ℕ) (t : ℝ) : ℝ :=
  (m.choose h : ℝ) * (1 - t) ^ (m - h) * t ^ h

/-- The path between columns `i` and `j` in equation `e:path`. -/
@[expose] def columnPath (C : ℕ → ℂ[X]) (i j : ℕ) (t : ℝ) : ℂ[X] :=
  ∑ h ∈ range (j - i + 1), (pathWeight (j - i) h t : ℂ) • C (i + h)

@[simp] theorem columnPath_zero (C : ℕ → ℂ[X]) (i j : ℕ) :
    columnPath C i j 0 = C i := by
  rw [columnPath, Finset.sum_eq_single 0]
  · simp [pathWeight]
  · intro h _ hne
    simp [pathWeight, zero_pow hne]
  · simp

@[simp] theorem columnPath_one (C : ℕ → ℂ[X]) (i j : ℕ) (hij : i ≤ j) :
    columnPath C i j 1 = C j := by
  rw [columnPath, Finset.sum_eq_single (j - i)]
  · simp [pathWeight, Nat.add_sub_of_le hij]
  · intro h hh hne
    have hlt : h < j - i := by
      have hle : h ≤ j - i := Nat.lt_succ_iff.mp (mem_range.mp hh)
      lia
    simp [pathWeight, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · simp

/-- Each path coefficient is continuous (`e:path`). -/
theorem continuous_pathWeight (m h : ℕ) : Continuous (pathWeight m h) := by
  unfold pathWeight
  fun_prop

/-- The column path is continuous in every coefficient (`e:path`). -/
theorem continuous_columnPath_coeff (C : ℕ → ℂ[X]) (i j k : ℕ) :
    Continuous (fun t => (columnPath C i j t).coeff k) := by
  simp only [columnPath, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  apply continuous_finsetSum
  intro h _
  exact (Complex.continuous_ofReal.comp (continuous_pathWeight _ _)).mul continuous_const

/-- The path degree is bounded by the maximum degree of the columns (`e:path`). -/
theorem columnPath_natDegree_le (C : ℕ → ℂ[X]) (i j D : ℕ)
    (hC : ∀ k, i ≤ k → k ≤ j → (C k).natDegree ≤ D) (hij : i ≤ j) (t : ℝ) :
    (columnPath C i j t).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro h hh
  apply (natDegree_smul_le _ _).trans
  apply hC <;> have := mem_range.mp hh <;> lia

/-- The column path is exactly the image of its prescribed test (`e:path`). -/
theorem columnPath_eq_test (n i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (t : ℝ) :
    columnPath (fun k => T (endpoint n k)) i j t =
      T (X ^ (n - j) * (X - 1) ^ i * (X - C (t : ℂ)) ^ (j - i)) := by
  rw [map_test_expansion]
  have hn : n - j + i + (j - i) = n := by lia
  simp only [columnPath, pathWeight, hn, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]

/-- All the column paths pass when the prescribed exact-degree tests pass
(`e:path`, `l:sign`). -/
theorem PassesTests.columnPath {n : ℕ} {J : Set ℝ} {T : ℂ[X] →ₗ[ℂ] ℂ[X]}
    (hT : PassesTests n J T) (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Admissible J (IntervalPreservers.columnPath
      (fun k => T (IntervalPreservers.endpoint n k)) i j t) := by
  rw [columnPath_eq_test n i j hij hjn]
  exact hT (n - j) i (j - i) (by lia) t ht

end

end

end RealRooted.IntervalPreservers
