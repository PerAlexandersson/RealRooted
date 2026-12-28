module

public import RealRooted.IntervalPreservers.GlobalSeparation
import RealRooted.QuadraticRoot

/-!
# The missed constant test

We supply the degree-zero case in `t:sharp`, §4 of
the interval-preserver manuscript. Higher-degree columns still come from the same
three-dimensional output space.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The constant input can be failed while every positive input degree
passes (`t:sharp`, the degree-zero case). -/
theorem exists_zero_degree_separator (J : Set ℝ) (a b : ℝ)
    (hab : a < b) (hJ : Icc a b ⊆ J) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], Module.rank ℝ S.range ≤ 3 ∧
      (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (∀ p : ℝ[X], p.Monic → 0 < p.natDegree → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        IsRealRootedIn J (S p)) ∧ ¬ (S 1).Splits := by
  let T : ℝ[X] →ₗ[ℝ] ℝ[X] := (lcoeff ℝ 0).smulRight (X ^ 2 + 1)
  have hTdeg (p : ℝ[X]) : (T p).natDegree ≤ 2 := by
    change (p.coeff 0 • (X ^ 2 + 1 : ℝ[X])).natDegree ≤ 2
    exact (natDegree_smul_le _ _).trans (by compute_degree)
  obtain ⟨hQm, hQd, hQr, hQs⟩ := extensionQuadratic_data
  obtain ⟨R, hRdeg, hReq, hRpass⟩ :=
    exists_all_degree_extension 0 T hTdeg extensionQuadratic hQm hQd hQr hQs
  let S := (affineOutput (b - a)⁻¹ (-a / (b - a))).comp R
  have hS (p : ℝ[X]) : S p = affineOutput (b - a)⁻¹ (-a / (b - a)) (R p) := rfl
  have hSdeg (p : ℝ[X]) : (S p).natDegree ≤ 2 :=
    (affineOutput_degree_le _ _ _).trans (hRdeg p)
  refine ⟨S, rank_le_three_of_degree_le_two S hSdeg, hSdeg, ?_, ?_⟩
  · intro p hpm hpd hpr
    exact (rooted_target_rescale a b hab
      ((hRpass p hpm hpd hpr).mono (fun _ hx => ⟨hx.1.le, hx.2.le⟩))).mono hJ
  · have hRbad : ¬ (R 1).Splits := by
      rw [hReq 1 (by simp)]
      have hT1 : T 1 = X ^ 2 + 1 := by simp [T]
      rw [hT1]
      simpa using (quadraticPoly_not_splits_of_discrim_neg
        (a := (1 : ℝ)) (b := 0) (c := 1) one_ne_zero (by norm_num [discrim]))
    exact not_splits_comp_affine hRbad (b - a)⁻¹ (-a / (b - a))
      (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hab)))

/-- The real rank-three separation construction covers every missed input
degree, including zero and one (`t:sharp`). Filtration is required only
when the missed degree is at least two. -/
theorem exists_global_separator_all_degrees (n i j m : ℕ) (hlen : i + j + m = n)
    (t : ℝ) (J : Set ℝ) (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J)
    (K : Set (Fin (n + 1) → ℝ)) (hK : IsClosed K)
    (hmiss : (fun k : Fin (n + 1) =>
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) ∉ K) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], Module.rank ℝ S.range ≤ 3 ∧
      (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (2 ≤ n → ∀ p : ℝ[X], (S p).natDegree ≤ p.natDegree) ∧
      (∀ u : Fin n → ℝ, (∀ k, u k ∈ Icc (0 : ℝ) 1) → tupleCoefficients n u ∈ K →
        IsRealRootedIn J (S (tupleInput u))) ∧
      (∀ p : ℝ[X], p.Monic → p.natDegree ≠ n → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        S p = 0 ∨ IsRealRootedIn J (S p)) ∧
      ¬ (S (X ^ i * (X - 1) ^ j * (X - C t) ^ m)).Splits := by
  by_cases hn : n = 0
  · subst n
    have hi : i = 0 := by lia
    have hj : j = 0 := by lia
    have hm : m = 0 := by lia
    subst i
    subst j
    subst m
    obtain ⟨S, hrank, hdeg, hpass, hbad⟩ := exists_zero_degree_separator J a b hab hJ
    refine ⟨S, hrank, hdeg, ?_, ?_, ?_, ?_⟩
    · intro h
      lia
    · intro u _ hKu
      apply False.elim ∘ hmiss
      have hu : tupleInput u = 1 := by simp [tupleInput]
      change (fun k : Fin 1 => (tupleInput u).coeff k) ∈ K at hKu
      rw [hu] at hKu
      simpa only [pow_zero, mul_one, one_mul] using hKu
    · intro p hpm hpd hpr
      exact Or.inr (hpass p hpm (Nat.pos_of_ne_zero hpd) hpr)
    · simpa using hbad
  · exact exists_global_separator_in n i j m (by lia) hlen t J a b hab hJ K hK hmiss

end

end

end RealRooted.IntervalPreservers
