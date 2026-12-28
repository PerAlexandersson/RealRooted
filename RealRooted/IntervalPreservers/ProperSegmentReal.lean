module

public import RealRooted.IntervalPreservers.ProperSegments
public import RealRooted.IntervalPreservers.ProperRealCorollary
public import RealRooted.IntervalPreservers.SegmentProducts

/-!
# Real-linear proper-target criteria on every compact source

We keep the explicit zero alternative in `MapsRealRootedIn` and combine
all exact degrees through `N`. The source and target are independent
(`thm:interval`, Alexandersson–Brändén–Shapiro Problem 1.1).

## Main results

* `mapsRealRootedIn_segment_iff_tests_proper`: for `a < b` and a proper target
  `J ≠ Set.univ`, a real-linear map sends every polynomial of degree at most `N` rooted
  in `[a, b]` to zero or to a polynomial rooted in `J` if and only if this holds for the
  products `(X - a) ^ i * (X - b) ^ j * (X - t) ^ m` with `i + j + m ≤ N`, `t ∈ [a, b]`.
* `complex_segment_exact_iff_tests_proper` (in `ProperSegments`): the exact-degree
  complex-linear version.

## Source

The labels `thm:interval` and `thm:ray` refer to the manuscript
`docs/IntervalPreservers/IntervalAndHalfLinePreservers.tex` in the
AlexanderssonFormalizations repository, where these files were first proved.
Problem 1.1 is from Alexandersson, Brändén and Shapiro, Rev. Mat. Iberoam.,
<https://doi.org/10.4171/RMI/1563>.
-/

open Polynomial RealRooted Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The real-linear theorem in the requested zero-or-rooted form for
every nondegenerate compact source and every proper real target
(`thm:interval`). -/
theorem mapsRealRootedIn_segment_iff_tests_proper (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (N : ℕ)
    (a b : ℝ) (hab : a < b) (J : Set ℝ) (hJ : J ≠ Set.univ) :
    MapsRealRootedIn T N (Icc a b) J ↔
      ∀ i j m : ℕ, i + j + m ≤ N → ∀ t ∈ Icc a b,
        let p := (X - C a) ^ i * (X - C b) ^ j * (X - C t) ^ m
        T p = 0 ∨ IsRealRootedIn J (T p) := by
  constructor
  · intro h i j m hsum t ht
    exact h _ (by rw [segmentTest_natDegree]; exact hsum)
      (real_segmentTest_rooted i j m a b t hab.le ht)
  · intro h p hpd hp
    let V := extend N (complexOperator N T)
    have htests : ∀ n ≤ N, SegmentTests n a b J V := by
      intro n hn i j m hsum t ht
      have heq : complexify ((X - C a) ^ i * (X - C b) ^ j * (X - C t) ^ m) =
          (X - C (a : ℂ)) ^ i * (X - C (b : ℂ)) ^ j * (X - C (t : ℂ)) ^ m := by
        simp [complexify]
      change Admissible J (extend N (complexOperator N T) _)
      rw [← heq, extend_complexOperator N T _ (by rw [segmentTest_natDegree, hsum]; exact hn)]
      exact (admissible_complexify_iff J _).mpr (h i j m (hsum.symm ▸ hn) t ht)
    have hfull := (complex_segment_through_iff_tests_proper N a b hab J hJ V).mpr htests
    have hcdeg : (complexify p).natDegree ≤ N := by
      change (p.map Complex.ofRealHom).natDegree ≤ N
      rw [natDegree_map]
      exact hpd
    have hcroot := (admissible_complexify_iff (Icc a b) p).mpr (Or.inr hp)
    have hout := hfull (complexify p) hcdeg hcroot
    change Admissible J (extend N (complexOperator N T) (complexify p)) at hout
    rw [extend_complexOperator N T p hpd] at hout
    exact (admissible_complexify_iff J (T p)).mp hout

/-- The full-ring real specialization includes every input degree,
constants, and arbitrary nonzero real input scalars (`thm:interval`). -/
theorem real_segment_all_iff_tests_proper (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (a b : ℝ) (hab : a < b)
    (J : Set ℝ) (hJ : J ≠ Set.univ) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc a b) p → T p = 0 ∨ IsRealRootedIn J (T p)) ↔
      ∀ i j m : ℕ, ∀ t ∈ Icc a b,
        let p := (X - C a) ^ i * (X - C b) ^ j * (X - C t) ^ m
        T p = 0 ∨ IsRealRootedIn J (T p) := by
  constructor
  · intro h i j m t ht
    exact h _ (real_segmentTest_rooted i j m a b t hab.le ht)
  · intro h p hp
    have ht := (mapsRealRootedIn_segment_iff_tests_proper T p.natDegree a b hab J hJ).mpr
      (fun i j m _ t ht => h i j m t ht)
    exact ht p le_rfl hp

end

end

end RealRooted.IntervalPreservers
