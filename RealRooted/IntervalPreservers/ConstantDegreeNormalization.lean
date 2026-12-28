module

public import RealRooted.IntervalPreservers.ConstantDegreeColumns
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FieldSimp

/-!
# One common normalization at fixed degree

We keep the prescribed target itself in `lem:normalize`. The pole
transformation supplies the exact degree on each nonvanishing path.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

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
  classical
  let a := Nat.find hex
  have ha : a ≤ n := (Nat.find_spec hex).1
  have ha0 : C a ≠ 0 := (Nat.find_spec hex).2
  have hfirst : ∀ k < a, C k = 0 := by
    intro k hk
    by_contra hk0
    exact Nat.find_min hex hk ⟨by lia, hk0⟩
  have hcompare := sameLeadingRay_of_block_comparisons C n hnotone
    (column_block_comparison_fixed_degree C n D J hexact hadm) a ha0 hfirst
  let s := (C a).leadingCoeff⁻¹
  have hs : s ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha0)
  have haD : (C a).natDegree = D := by
    have h := hexact a a le_rfl ha 0 (by simp) (by simpa using ha0)
    simpa only [columnPath_zero] using h
  refine ⟨s, hs, fun k hkn => ?_⟩
  by_cases hk0 : C k = 0
  · exact ⟨0, by simp [hk0], fun h => (h hk0).elim⟩
  obtain ⟨hd, c, hc, hlc⟩ := hcompare k hkn hk0
  have hkadm : Admissible J (C k) := by
    simpa using hadm k k le_rfl hkn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨q, hqmonic, _, hq⟩ := hkadm.exists_real_monic hk0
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
  · rw [natDegree_smul _ hc.ne', hqdeg, hd, haD]
  · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hqmonic.leadingCoeff, mul_one]
    exact hc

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
  classical
  let C : ℕ → ℂ[X] := fun k => extend n T (endpoint n k)
  have hC (j : Fin (n + 1)) : C j = T (endpointBasis n j) := by
    change extend n T (endpoint n j) = T (endpointBasis n j)
    rw [← endpointBasis_val n j, extend_coe]
  have hex : ∃ k ≤ n, C k ≠ 0 := by
    by_contra h
    push Not at h
    have hT : T = 0 := map_eq_zero_of_endpoint n T fun j => by
      rw [← hC]
      exact h j (by lia)
    apply hrank
    rw [hT]
    simp
  have hnotone : ∀ k ≤ n, C k ≠ 0 → ∃ l ≤ n, ¬ ∃ c : ℂ, C l = c • C k := by
    intro k _ _
    by_contra h
    push Not at h
    apply hrank
    apply (rank_submodule_le_one_iff' (LinearMap.range T)).mpr
    refine ⟨C k, ?_⟩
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
  have hpath : ∀ i j, i ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
      columnPath C i j t ≠ 0 → (columnPath C i j t).natDegree = D := by
    intro i j hij hjn t ht hne
    change columnPath (fun k => extend n T (endpoint n k)) i j t ≠ 0 at hne
    change (columnPath (fun k => extend n T (endpoint n k)) i j t).natDegree = D
    rw [columnPath_eq_test n i j hij hjn] at hne ⊢
    exact hexact (n - j) i (j - i) (by lia) t ht hne
  obtain ⟨s, hs, hnorm⟩ := normalize_columns_fixed_degree C n D J hpath hex hnotone
    (fun i j hij hjn t ht => htest.columnPath i j hij hjn t ht)
  refine ⟨s, hs, fun j => ?_⟩
  simpa only [hC j] using hnorm j (by lia)

end

end

end RealRooted.IntervalPreservers
