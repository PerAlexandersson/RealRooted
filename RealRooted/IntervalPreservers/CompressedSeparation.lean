module

public import RealRooted.IntervalPreservers.QuadraticSeparation
public import RealRooted.IntervalPreservers.CompactRootBound

/-!
# Compressing the separator into the interval

We complete the fixed-degree construction of `t:sharp`, §4, by applying
one affine output substitution to the closed test family and all lower
input degrees. The omitted output keeps its nonreal zeros.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Affine substitution as a linear map on the output (`t:sharp`). -/
@[expose] def affineOutput (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p.comp (C a * X + C b)
  map_add' p q := add_comp
  map_smul' c p := by
    change (c • p).comp (C a * X + C b) = c • p.comp (C a * X + C b)
    exact smul_comp c p _

/-- Affine output substitutions do not increase polynomial degrees
(`t:sharp`, filtration assertion). -/
theorem affineOutput_degree_le (a b : ℝ) (p : ℝ[X]) :
    (affineOutput a b p).natDegree ≤ p.natDegree := by
  change (p.comp (C a * X + C b)).natDegree ≤ _
  apply natDegree_comp_le.trans
  have hd : (C a * X + C b : ℝ[X]).natDegree ≤ 1 := by compute_degree
  simpa using Nat.mul_le_mul_left p.natDegree hd

/-- Every closed coefficient family omitting a degree-`n` test admits a
rank-three separator whose passing outputs lie in `[0,1]`. It also passes
all monic interval inputs in lower degrees and preserves the filtration
(`t:sharp`, fixed-degree construction for `n≥2`). -/
theorem exists_compressed_separator (n i j m : ℕ) (hn : 1 ≤ n)
    (hlen : i + j + m = n) (t : ℝ)
    (K : Set (Fin (n + 1) → ℝ)) (hK : IsClosed K)
    (hmiss : (fun k : Fin (n + 1) =>
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) ∉ K) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], Module.rank ℝ S.range ≤ 3 ∧
      (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (2 ≤ n → ∀ p : ℝ[X], (S p).natDegree ≤ p.natDegree) ∧
      (∀ u : Fin n → ℝ, (∀ k, u k ∈ Icc (0 : ℝ) 1) → tupleCoefficients n u ∈ K →
        IsRealRootedIn (Icc (0 : ℝ) 1) (S (tupleInput u))) ∧
      (∀ p : ℝ[X], p.Monic → p.natDegree < n → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        S p = 0 ∨ IsRealRootedIn (Icc (0 : ℝ) 1) (S p)) ∧
      ¬ (S (X ^ i * (X - 1) ^ j * (X - C t) ^ m)).Splits := by
  obtain ⟨T, _, hTdeg, hTmonic, hTpred, hTfilt, hTsmall, hTpass, hTbad⟩ :=
    exists_quadratic_separator n i j m hn hlen t K hK hmiss
  obtain ⟨R, hR, hRbound⟩ := exists_uniform_monic_root_bound n 2 T
    (fun u _ => (hTmonic _ (tupleInput_monic u) (tupleInput_natDegree u)).1)
    (fun u => hTdeg _)
  obtain ⟨R', hR', hR'bound⟩ := exists_uniform_monic_root_bound (n - 1) 2 T
    (fun u _ => (hTpred _ (tupleInput_monic u) (tupleInput_natDegree u)).1)
    (fun u => hTdeg _)
  let B := max R R'
  have hB : 0 < B := hR.trans_le (le_max_left _ _)
  let S := (affineOutput (2 * B) (-B)).comp T
  have hS (p : ℝ[X]) : S p = (T p).comp (C (2 * B) * X + C (-B)) := rfl
  have hSdeg (p : ℝ[X]) : (S p).natDegree ≤ (T p).natDegree :=
    affineOutput_degree_le _ _ _
  have hrank : Module.rank ℝ S.range ≤ 3 := by
    have hsub : S.range ≤ degreeLT ℝ 3 := by
      rintro q ⟨p, rfl⟩
      rw [mem_degreeLT]
      exact degree_le_natDegree.trans_lt (by
        exact_mod_cast Nat.lt_succ_of_le ((hSdeg p).trans (hTdeg p)))
    calc
      Module.rank ℝ S.range ≤ Module.rank ℝ (degreeLT ℝ 3) := Submodule.rank_mono hsub
      _ = 3 := by
        rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis (degreeLT.basis ℝ 3)]
        simp
  refine ⟨S, hrank, fun p => (hSdeg p).trans (hTdeg p),
    (fun hn2 p => (hSdeg p).trans (hTfilt hn2 p)), ?_, ?_, ?_⟩
  · intro u hu hKu
    rw [hS]
    apply rooted_compressed hB (hTmonic _ (tupleInput_monic u) (tupleInput_natDegree u)).1.ne_zero
      (hTpass u hu hKu).2.2
    intro x hx
    exact (hRbound u hu x hx).trans (le_max_left _ _)
  · intro p hpm hpdeg hpr
    by_cases hpred : p.natDegree = n - 1
    · obtain ⟨u, hu, huI⟩ := exists_tupleInput (n - 1) p hpr hpm hpred
      right
      rw [← hu, hS]
      apply rooted_compressed hB (hTpred _ (tupleInput_monic u) (tupleInput_natDegree u)).1.ne_zero
        (Splits.of_natDegree_le_one (hTpred _ (tupleInput_monic u)
          (tupleInput_natDegree u)).2.le)
      intro x hx
      exact (hR'bound u huI x hx).trans (le_max_right _ _)
    · have hsmall : (T p).natDegree = 0 := hTsmall p (by lia)
      have hconst : (S p).natDegree = 0 :=
        Nat.eq_zero_of_le_zero ((hSdeg p).trans hsmall.le)
      rw [eq_C_of_natDegree_eq_zero hconst]
      by_cases hzero : (S p).coeff 0 = 0
      · left
        simp [hzero]
      · exact Or.inr (IsRealRootedIn.C hzero)
  · rw [hS]
    exact not_splits_comp_affine hTbad (2 * B) (-B) (by positivity)

end

end

end RealRooted.IntervalPreservers
