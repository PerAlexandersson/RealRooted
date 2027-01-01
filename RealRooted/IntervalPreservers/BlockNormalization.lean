module

public import RealRooted.IntervalPreservers.ColumnComparison
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FieldSimp

/-!
# One scalar for all endpoint columns

We prove `l:sign` in the interval-preserver manuscript, with zero columns retained, and
its fixed-degree version in `lem:normalize`, where the pole transformation supplies the
exact degree on each nonvanishing path instead of a compact target.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Once the block comparisons of `sameLeadingRay_of_block_comparisons` are known, one
complex scalar makes every nonzero admissible column a real polynomial of one common degree
with positive leading coefficient (`l:sign`, `lem:normalize`). -/
private theorem normalize_columns_of_comparison (C : ℕ → ℂ[X]) (n : ℕ) (J : Set ℝ)
    (hex : ∃ k ≤ n, C k ≠ 0)
    (hnotone : ∀ k ≤ n, C k ≠ 0 → ∃ l ≤ n, ¬ ∃ c : ℂ, C l = c • C k)
    (hadm : ∀ k ≤ n, Admissible J (C k))
    (hcompare : ∀ i j, i < j → j ≤ n → C i ≠ 0 → C j ≠ 0 →
      (¬ ∃ c : ℂ, C i = c • C j) →
      ((∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C i) ∨
        (∀ k, i < k → k < j → ∃ c : ℂ, C k = c • C j)) →
      SameLeadingRay (C i) (C j)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ d : ℕ, ∀ k ≤ n, ∃ q : ℝ[X],
      q.map Complex.ofRealHom = s • C k ∧
      (C k ≠ 0 → q.natDegree = d ∧ 0 < q.leadingCoeff) := by
  classical
  let a := Nat.find hex
  have ha : a ≤ n := (Nat.find_spec hex).1
  have ha0 : C a ≠ 0 := (Nat.find_spec hex).2
  have hfirst : ∀ k < a, C k = 0 := by
    intro k hk
    by_contra hk0
    exact Nat.find_min hex hk ⟨by lia, hk0⟩
  have hcompare := sameLeadingRay_of_block_comparisons C n hnotone hcompare a ha0 hfirst
  let s := (C a).leadingCoeff⁻¹
  have hs : s ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha0)
  refine ⟨s, hs, (C a).natDegree, fun k hkn => ?_⟩
  by_cases hk0 : C k = 0
  · exact ⟨0, by simp [hk0], fun h => (h hk0).elim⟩
  obtain ⟨hd, c, hc, hlc⟩ := hcompare k hkn hk0
  obtain ⟨q, hqmonic, _, hq⟩ := (hadm k hkn).exists_real_monic hk0
  have hqdeg : q.natDegree = (C k).natDegree := by
    have h := congrArg Polynomial.natDegree hq
    rw [natDegree_smul _ (leadingCoeff_ne_zero.mpr hk0),
      natDegree_map_eq_of_injective Complex.ofRealHom.injective] at h
    exact h.symm
  refine ⟨c • q, ?_, fun _ => ⟨?_, ?_⟩⟩
  · calc
      (c • q).map Complex.ofRealHom = (c : ℂ) • q.map Complex.ofRealHom := by
        simp [smul_eq_C_mul]
      _ = s • C k := by
        have hscalar : s * (C k).leadingCoeff = (c : ℂ) := by
          dsimp only [s]
          rw [hlc]
          field_simp [leadingCoeff_ne_zero.mpr ha0]
        calc
          _ = (s * (C k).leadingCoeff) • q.map Complex.ofRealHom := by rw [hscalar]
          _ = s • C k := by
            rw [← smul_smul]
            exact congrArg (s • ·) hq.symm
  · rw [natDegree_smul _ hc.ne', hqdeg, hd]
  · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hqmonic.leadingCoeff, mul_one]
    exact hc

/-- A family whose tested paths are admissible and whose span has dimension at
least two admits the common scalar normalization of `l:sign`. -/
theorem normalize_columns (C : ℕ → ℂ[X]) (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (hex : ∃ k ≤ n, C k ≠ 0)
    (hnotone : ∀ k ≤ n, C k ≠ 0 → ∃ l ≤ n, ¬ ∃ c : ℂ, C l = c • C k)
    (hadm : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      Admissible J (columnPath C i j t)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ d : ℕ, ∀ k ≤ n, ∃ q : ℝ[X],
      q.map Complex.ofRealHom = s • C k ∧
      (C k ≠ 0 → q.natDegree = d ∧ 0 < q.leadingCoeff) :=
  normalize_columns_of_comparison C n J hex hnotone
    (fun k hk => by simpa using hadm k k le_rfl hk 0 ⟨le_rfl, zero_le_one⟩)
    (column_block_comparison C n J hJ hadm)

/-- A family whose tested paths are admissible and whose span has dimension at
least two admits the common scalar normalization of `lem:normalize`. -/
theorem normalize_columns_fixed_degree (C : ℕ → ℂ[X]) (n D : ℕ) (J : Set ℝ)
    (hexact : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      columnPath C i j t ≠ 0 → (columnPath C i j t).natDegree = D)
    (hex : ∃ k ≤ n, C k ≠ 0)
    (hnotone : ∀ k ≤ n, C k ≠ 0 → ∃ l ≤ n, ¬ ∃ c : ℂ, C l = c • C k)
    (hadm : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      Admissible J (columnPath C i j t)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ k ≤ n, ∃ q : ℝ[X],
      q.map Complex.ofRealHom = s • C k ∧
      (C k ≠ 0 → q.natDegree = D ∧ 0 < q.leadingCoeff) := by
  obtain ⟨s, hs, d, hnorm⟩ := normalize_columns_of_comparison C n J hex hnotone
    (fun k hk => by simpa using hadm k k le_rfl hk 0 ⟨le_rfl, zero_le_one⟩)
    (column_block_comparison_fixed_degree C n D J hexact hadm)
  refine ⟨s, hs, fun k hkn => ?_⟩
  obtain ⟨q, hq, hqd⟩ := hnorm k hkn
  refine ⟨q, hq, fun hk0 => ⟨?_, (hqd hk0).2⟩⟩
  have h := congrArg natDegree hq
  rw [natDegree_map, natDegree_smul _ hs] at h
  simpa [h] using hexact k k le_rfl hkn 0 (by simp) (by simpa using hk0)

/-- The endpoint columns of an operator of rank at least two are not all zero, and
none of them spans all the others (`l:sign`). -/
private theorem endpoint_columns_spanning (n : ℕ) (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1) :
    (∃ k ≤ n, extend n T (endpoint n k) ≠ 0) ∧
      ∀ k ≤ n, extend n T (endpoint n k) ≠ 0 → ∃ l ≤ n,
        ¬ ∃ c : ℂ, extend n T (endpoint n l) = c • extend n T (endpoint n k) := by
  have hC (j : Fin (n + 1)) : extend n T (endpoint n j) = T (endpointBasis n j) := by
    rw [← endpointBasis_val n j, extend_coe]
  refine ⟨?_, fun k _ _ => ?_⟩ <;> by_contra h <;> push Not at h <;> apply hrank
  · have hT : T = 0 := map_eq_zero_of_endpoint n T fun j => by
      rw [← hC]
      exact h j (by lia)
    rw [hT]
    simp
  · apply (rank_submodule_le_one_iff' (LinearMap.range T)).mpr
    refine ⟨extend n T (endpoint n k), ?_⟩
    rintro _ ⟨p, rfl⟩
    have hp : T p = ∑ j, (endpointBasis n).repr p j • T (endpointBasis n j) := by
      conv_lhs => rw [← (endpointBasis n).sum_repr p]
      simp only [map_sum, map_smul]
    rw [hp]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨c, hc⟩ := h j (by lia)
    rw [← hC, hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The higher-rank endpoint normalization in `l:sign`, for the bounded-degree
complex-linear operator in `t:main`. -/
theorem normalize_endpoint_columns (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T)) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ d : ℕ, ∀ j : Fin (n + 1), ∃ q : ℝ[X],
      q.map Complex.ofRealHom = s • T (endpointBasis n j) ∧
      (T (endpointBasis n j) ≠ 0 → q.natDegree = d ∧ 0 < q.leadingCoeff) := by
  obtain ⟨hex, hnotone⟩ := endpoint_columns_spanning n T hrank
  obtain ⟨s, hs, d, hnorm⟩ := normalize_columns (fun k => extend n T (endpoint n k)) n J hJ
    hex hnotone (fun i j hij hjn t ht => htest.columnPath i j hij hjn t ht)
  exact ⟨s, hs, d, fun j => by
    simpa only [← endpointBasis_val n j, extend_coe] using hnorm j (by lia)⟩

/-- The higher-rank endpoint normalization in `lem:normalize`, for the bounded-degree
complex-linear operator in `thm:interval`. -/
theorem normalize_endpoint_columns_fixed_degree (n D : ℕ) (J : Set ℝ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X])
    (hrank : ¬ Module.rank ℂ (LinearMap.range T) ≤ 1)
    (htest : PassesTests n J (extend n T))
    (hexact : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m) ≠ 0 →
        (extend n T (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)).natDegree = D) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ j : Fin (n + 1), ∃ q : ℝ[X],
      q.map Complex.ofRealHom = s • T (endpointBasis n j) ∧
      (T (endpointBasis n j) ≠ 0 → q.natDegree = D ∧ 0 < q.leadingCoeff) := by
  obtain ⟨hex, hnotone⟩ := endpoint_columns_spanning n T hrank
  obtain ⟨s, hs, hnorm⟩ := normalize_columns_fixed_degree (fun k => extend n T (endpoint n k)) n D J
    (fun i j hij hjn t ht hne => by
      rw [columnPath_eq_test n i j hij hjn] at hne ⊢
      exact hexact (n - j) i (j - i) (by lia) t ht hne) hex hnotone
    (fun i j hij hjn t ht => htest.columnPath i j hij hjn t ht)
  exact ⟨s, hs, fun j => by
    simpa only [← endpointBasis_val n j, extend_coe] using hnorm j (by lia)⟩

end

end

end RealRooted.IntervalPreservers
