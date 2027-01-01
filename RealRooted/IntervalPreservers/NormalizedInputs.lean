module

public import RealRooted.IntervalPreservers.RealNormalization

/-!
# Normalized input outputs and the kernel

We prove `e:weights` using the normalization derived from the tests in
`l:sign` of the interval-preserver manuscript.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The real columns supplied by `l:sign`. -/
@[expose] def NormalizedColumns (n d : ℕ) (S : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ j ≤ n, S (endpoint n j) ≠ 0 →
    (S (endpoint n j)).natDegree = d ∧ 0 < (S (endpoint n j)).leadingCoeff

/-- The exact-degree test hypothesis for the real normalized operator (`t:main`). -/
@[expose] def PassesRealTests (n : ℕ) (J : Set ℝ) (S : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
    let p := X ^ i * (X - 1) ^ j * (X - C t) ^ m
    S p = 0 ∨ IsRealRootedIn J (S p)

/-- The tests themselves supply a normalized real operator and its real test
hypothesis (`l:sign`, `t:main`). -/
theorem exists_normalized_real_operator_with_tests (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ d : ℕ, ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X],
      (∀ p : ℝ[X], complexify (S p) = s • extend n T (complexify p)) ∧
      NormalizedColumns n d S ∧ PassesRealTests n J S := by
  obtain ⟨s, hs, d, S, hcompat, hnorm⟩ := exists_normalized_real_operator n J hJ T hrank htest
  refine ⟨s, hs, d, S, hcompat, hnorm, fun i j m hn t ht => ?_⟩
  refine (admissible_complexify_iff J _).mp ?_
  rw [hcompat]
  simpa [complexify] using (htest i j m hn t ht).smul s

/-- Fixed-degree tests supply one real operator with positive endpoint
columns at the prescribed degree (`lem:normalize`). This version consumes the exact
degree supplied by `eq:pole` and needs no compact target. -/
theorem exists_fixed_degree_real_operator (n D : ℕ) (J : Set ℝ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T))
    (hexact : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) ≠ 0 →
        (extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)).natDegree = D) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X],
      (∀ p : ℝ[X], complexify (S p) = s • extend n T (complexify p)) ∧
      NormalizedColumns n D S := by
  obtain ⟨s, hs, hA⟩ := normalize_endpoint_columns_fixed_degree n D J T hrank htest hexact
  exact ⟨s, hs, exists_real_operator_of_columns n D T s hA⟩

/-- The image of `e:bern` under a real-linear operator. -/
theorem map_input_eq_sum (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (u : List ℝ) :
    S (input u) = ∑ j : Fin (u.length + 1),
      (weights u).coeff j • S (endpoint u.length j) := by
  rw [input_eq_sum]
  simp only [map_sum, map_smul]

/-- The real normalized path is the corresponding test output (`e:path`). -/
theorem realColumnPath_eq_test (n i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n)
    (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (t : ℝ) :
    realColumnPath (fun k => S (endpoint n k)) i j t =
      S (X ^ (n - j) * (X - 1) ^ i * (X - C t) ^ (j - i)) := by
  rw [map_test_expansion]
  have hn : n - j + i + (j - i) = n := by lia
  simp only [realColumnPath, pathWeight, hn]

/-- Every real normalized path is tested (`e:path`). -/
theorem PassesRealTests.realColumnPath {n : ℕ} {J : Set ℝ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : PassesRealTests n J S) (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalPreservers.realColumnPath (fun k => S (endpoint n k)) i j t = 0 ∨
      IsRealRootedIn J (IntervalPreservers.realColumnPath
        (fun k => S (endpoint n k)) i j t) := by
  rw [realColumnPath_eq_test n i j hij hjn]
  exact hS (n - j) i (j - i) (by lia) t ht

/-- Every point of the segment between successive surviving normalized columns
is a normalized test output and is rooted in the target (`e:weights`, `l:kernel`). -/
theorem NormalizedColumns.segment_rooted {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (i j : ℕ) (hij : i < j) (hjn : j ≤ n)
    (hi0 : S (endpoint n i) ≠ 0) (hj0 : S (endpoint n j) ≠ 0)
    (hzero : ∀ k, i < k → k < j → S (endpoint n k) = 0)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsRealRootedIn J ((1 - s) • ((S (endpoint n i)).coeff d)⁻¹ • S (endpoint n i) +
      s • ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)) := by
  have hpos (k : ℕ) (hk : k ≤ n) (h0 : S (endpoint n k) ≠ 0) :
      0 < (S (endpoint n k)).coeff d := by
    obtain ⟨hd, hp⟩ := hS k hk h0
    simpa only [← hd, coeff_natDegree] using hp
  obtain ⟨t, ht, hL, heq⟩ := segment_eq_normalized_path (fun k => S (endpoint n k))
    i j d hij hzero (hpos i (by lia) hi0) (hpos j hjn hj0) s hs
  rw [← heq, smul_eq_C_mul]
  exact ((htest.realColumnPath i j hij.le hjn t ht).resolve_left
    fun h => by simp [h] at hL).C_mul (inv_ne_zero hL.ne')

/-- The coefficient `L` vanishes precisely at a killed input (`e:weights`). -/
theorem NormalizedColumns.input_killed_iff {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : List ℝ) (hn : u.length = n)
    (hu : ∀ a ∈ u, a ∈ Icc (0 : ℝ) 1) :
    (S (input u)).coeff d = 0 ↔ S (input u) = 0 := by
  subst n
  have h := sum_smul_eq_zero_iff (fun j : Fin (u.length + 1) => S (endpoint u.length j))
    (fun j => (weights u).coeff j) d (fun j => weights_nonneg u hu j) fun j hj => by
      simpa only [← (hS j (by lia) hj).1, coeff_natDegree] using (hS j (by lia) hj).2
  rw [map_input_eq_sum]
  simpa only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h.symm

/-- Nonzero normalized input outputs lie in the convex hull of the normalized
surviving columns (`e:weights`). -/
theorem NormalizedColumns.input_mem_convexHull {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : List ℝ) (hn : u.length = n)
    (hu : ∀ a ∈ u, a ∈ Icc (0 : ℝ) 1) (hne : S (input u) ≠ 0) :
    ((S (input u)).coeff d)⁻¹ • S (input u) ∈
      convexHull ℝ {p | ∃ j : Fin (n + 1), S (endpoint n j) ≠ 0 ∧
        p = ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)} := by
  subst n
  rw [map_input_eq_sum] at hne ⊢
  simpa only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using
    normalized_mem_convexHull (fun j : Fin (u.length + 1) => S (endpoint u.length j))
      (fun j => (weights u).coeff j) d (fun j => weights_nonneg u hu j)
      (fun j hj => by
        simpa only [← (hS j (by lia) hj).1, coeff_natDegree] using (hS j (by lia) hj).2) hne

/-- The killed-input and convex-hull conclusions follow from the prescribed
tests, with no supplied column-positivity hypothesis (`l:sign`, `e:weights`). -/
theorem normalize_with_kernel_criterion (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ d : ℕ, ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X],
      (∀ p : ℝ[X], complexify (S p) = s • extend n T (complexify p)) ∧
      NormalizedColumns n d S ∧ PassesRealTests n J S ∧
      ∀ u : List ℝ, u.length = n → (∀ a ∈ u, a ∈ Icc (0 : ℝ) 1) →
        ((S (input u)).coeff d = 0 ↔ extend n T (complexify (input u)) = 0) ∧
        (S (input u) ≠ 0 → ((S (input u)).coeff d)⁻¹ • S (input u) ∈
          convexHull ℝ {p | ∃ j : Fin (n + 1), S (endpoint n j) ≠ 0 ∧
            p = ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)}) := by
  obtain ⟨s, hs, d, S, k, h, r⟩ := exists_normalized_real_operator_with_tests n J hJ T hrank htest
  refine ⟨s, hs, d, S, k, h, r, fun u h1 h2 => ⟨?_, h.input_mem_convexHull u h1 h2⟩⟩
  simpa [h.input_killed_iff u h1 h2, complexify, hs] using congrArg (· = 0) (k (input u))

end

end

end RealRooted.IntervalPreservers
