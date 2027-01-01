module

public import RealRooted.IntervalPreservers.ProperAllDegrees
public import RealRooted.IntervalPreservers.RealCorollary
import RealRooted.IntervalPreservers.ProperTargetTheorem

/-!
# The real proper-target specialization

We apply `thm:interval` in each degree and remove arbitrary nonzero
complex input scalars. No target closedness or boundedness is required.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The real exact-degree implication follows from the complex theorem
without a real-rank or column-positivity assumption (`thm:interval`). -/
theorem real_exact_degree_of_tests_proper (n : ℕ) (J : Set ℝ) (hJ : J ≠ Set.univ)
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (htest : PassesRealTests n J T)
    (p : ℝ[X]) (hrooted : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hmonic : p.Monic)
    (hdeg : p.natDegree = n) : T p = 0 ∨ IsRealRootedIn J (T p) :=
  real_exact_degree_of_complex n J T (complex_theorem_1_1_proper n J hJ _).mpr htest p hrooted
    hmonic hdeg

/-- The public real-linear criterion in the exact requested
`MapsRealRootedIn` shape (`thm:interval`, Alexandersson–Brändén–Shapiro Problem 1.1). -/
theorem mapsRealRootedIn_iff_tests_proper (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ)
    (J : Set ℝ) (hJ : J ≠ Set.univ) :
    MapsRealRootedIn T n (Icc 0 1) J ↔
      ∀ (i j m : ℕ), i + j + m ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
        let p := X ^ i * (X - 1) ^ j * (X - C t) ^ m
        T p = 0 ∨ IsRealRootedIn J (T p) :=
  mapsRealRootedIn_iff_tests_of_exact T n J fun k => real_exact_degree_of_tests_proper k J hJ T

end

end

end RealRooted.IntervalPreservers
