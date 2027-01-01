module

public import RealRooted.IntervalPreservers.PairNormalization
public import RealRooted.IntervalPreservers.Paths
public import RealRooted.IntervalPreservers.SegmentProducts
import Mathlib.Tactic.Ring

/-!
# Exact-degree tests and bounded-degree operators

We specify the family in `t:main` and its paths `e:path` from
the interval-preserver manuscript (Alexandersson–Brändén–Shapiro Problem 1.1).
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

variable {K : Type*} [Field K]

private def coeffVector (n : ℕ) : K[X] →ₗ[K] (Fin (n + 1) → K) where
  toFun p i := p.coeff i
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

/-- Coefficient truncation onto the bounded-degree input space (`t:main`). -/
def truncate (n : ℕ) : K[X] →ₗ[K] degreeLT K (n + 1) :=
  (degreeLTEquiv K (n + 1)).symm.toLinearMap.comp (coeffVector n)

/-- Truncation fixes inputs in the bounded-degree space (`t:main`). -/
@[simp] theorem truncate_coe (n : ℕ) (p : degreeLT K (n + 1)) :
    truncate n (p : K[X]) = p := by
  apply (degreeLTEquiv K (n + 1)).injective
  simp only [truncate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Truncation preserves each coefficient in the bounded-degree window (`t:main`). -/
@[simp] theorem truncate_coeff (n : ℕ) (p : K[X]) (i : Fin (n + 1)) :
    (truncate n p : K[X]).coeff i = p.coeff i := by
  change degreeLTEquiv K (n + 1) (truncate n p) i = p.coeff i
  simp only [truncate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

/-- A bounded-degree operator extended by coefficient truncation (`t:main`). -/
@[expose] def extend (n : ℕ) (T : degreeLT K (n + 1) →ₗ[K] K[X]) : K[X] →ₗ[K] K[X] :=
  T.comp (truncate n)

@[simp] theorem extend_coe (n : ℕ) (T : degreeLT K (n + 1) →ₗ[K] K[X])
    (p : degreeLT K (n + 1)) : extend n T (p : K[X]) = T p := by
  simp [extend]

/-- The test inputs in `t:main` are monic; they are the segment tests on `[0,1]`. -/
theorem test_monic (i j m : ℕ) (t : K) :
    (X ^ i * (X - 1) ^ j * (X - C t) ^ m : K[X]).Monic := by
  simpa using segmentTest_monic i j m (0 : K) 1 t

/-- The test inputs have exact degree `i+j+m` (`t:main`). -/
theorem test_natDegree (i j m : ℕ) (t : K) :
    (X ^ i * (X - 1) ^ j * (X - C t) ^ m : K[X]).natDegree = i + j + m := by
  simpa using segmentTest_natDegree i j m (0 : K) 1 t

/-- The prescribed test input is real-rooted in the source interval (`t:main`, `t:sharp`). -/
theorem real_test_rooted (i j m : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRealRootedIn (Icc (0 : ℝ) 1) (X ^ i * (X - 1) ^ j * (X - C t) ^ m) := by
  simpa using real_segmentTest_rooted i j m 0 1 t zero_le_one ht

/-- The exact-degree test hypothesis in Theorem `t:main`. -/
@[expose] def PassesTests (n : ℕ) (J : Set ℝ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
    Admissible J (T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m))

/-- Endpoint columns are among the tests (`e:bern`, `t:main`). -/
theorem PassesTests.endpoint {n : ℕ} {J : Set ℝ} {T : ℂ[X] →ₗ[ℂ] ℂ[X]}
    (hT : PassesTests n J T) (j : ℕ) (hj : j ≤ n) :
    Admissible J (T (endpoint n j)) := by
  simpa [IntervalPreservers.endpoint] using
    hT (n - j) j 0 (by lia) 0 ⟨le_rfl, zero_le_one⟩

end

end

end RealRooted.IntervalPreservers
