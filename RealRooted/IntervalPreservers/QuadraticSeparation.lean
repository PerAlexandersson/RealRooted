module

public import RealRooted.IntervalPreservers.CompactSeparation
import RealRooted.IntervalPreservers.SeparatorOperator
import RealRooted.QuadraticRoot

/-!
# A rank-three separator before target compression

We construct the separating linear operator in `e:separator` and prove
both root assertions in the proof of `t:sharp`, §4. Output compression
and extension to higher input degrees are separate steps.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Every omitted test of degree at least two can be separated from a
closed coefficient family by a rank-three real operator. Passing outputs
are monic split quadratics; the omitted output does not split (`t:sharp`). -/
theorem exists_quadratic_separator (n i j m : ℕ) (hn : 1 ≤ n)
    (hlen : i + j + m = n) (t : ℝ)
    (K : Set (Fin (n + 1) → ℝ)) (hK : IsClosed K)
    (hmiss : (fun k : Fin (n + 1) =>
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) ∉ K) :
    ∃ T : ℝ[X] →ₗ[ℝ] ℝ[X], Module.rank ℝ T.range ≤ 3 ∧
      (∀ p : ℝ[X], (T p).natDegree ≤ 2) ∧
      (∀ p : ℝ[X], p.Monic → p.natDegree = n → (T p).Monic ∧ (T p).natDegree = 2) ∧
      (∀ p : ℝ[X], p.Monic → p.natDegree = n - 1 → (T p).Monic ∧ (T p).natDegree = 1) ∧
      (2 ≤ n → ∀ p : ℝ[X], (T p).natDegree ≤ p.natDegree) ∧
      (∀ p : ℝ[X], p.natDegree + 2 ≤ n → (T p).natDegree = 0) ∧
      (∀ u : Fin n → ℝ, (∀ k, u k ∈ Icc (0 : ℝ) 1) → tupleCoefficients n u ∈ K →
        (T (tupleInput u)).Monic ∧ (T (tupleInput u)).natDegree = 2 ∧
          (T (tupleInput u)).Splits) ∧
      ¬ (T (X ^ i * (X - 1) ^ j * (X - C t) ^ m)).Splits := by
  obtain ⟨w, _, ε, hε, hmargin⟩ := exists_separation_margin n i j m hlen t K hK hmiss
  let T := quadraticSeparator n j m t w ε (endpointPenalty n j m)
  refine ⟨T, quadraticSeparator_rank_le_three _ _ _ _ _ _ _,
    quadraticSeparator_degree_le_two _ _ _ _ _ _ _,
    quadraticSeparator_monic_degree _ _ _ _ _ _ _,
    quadraticSeparator_monic_pred n j m (by lia) t w ε (endpointPenalty n j m),
    fun hn2 => quadraticSeparator_filtration n j m hn2 t w ε (endpointPenalty n j m), ?_, ?_, ?_⟩
  · intro p hp
    exact quadraticSeparator_degree_eq_zero n j m t w ε (endpointPenalty n j m) p
      (coeff_eq_zero_of_natDegree_lt (by lia)) (coeff_eq_zero_of_natDegree_lt (by lia))
  · intro u hu hKu
    have hdeg := quadraticSeparator_monic_degree n j m t w ε (endpointPenalty n j m)
      (tupleInput u) (tupleInput_monic u) (tupleInput_natDegree u)
    refine ⟨hdeg.1, hdeg.2, ?_⟩
    apply splits_of_natDegree_eq_two_of_discrim_nonneg hdeg.2
    have hdisc := quadraticSeparator_discriminant (List.ofFn u)
      (by simpa using hn) j m t w ε (endpointPenalty n j m)
    have hp := hmargin u hu hKu
    change 0 ≤ discrim ((T (tupleInput u)).coeff 2)
      ((T (tupleInput u)).coeff 1) ((T (tupleInput u)).coeff 0)
    dsimp only at hdisc
    simp only [List.length_ofFn] at hdisc
    change discrim ((T (tupleInput u)).coeff 2) ((T (tupleInput u)).coeff 1)
      ((T (tupleInput u)).coeff 0) = _ at hdisc
    rw [hdisc]
    change ε < separationDefect j m t (List.ofFn u) +
      w * endpointPenalty n j m (input (List.ofFn u)) at hp
    linarith
  · let u := List.replicate i (0 : ℝ) ++ List.replicate j (1 : ℝ) ++ List.replicate m t
    have hinput : input u = X ^ i * (X - 1) ^ j * (X - C t) ^ m := by
      simp [u, input, List.map_append, List.prod_append, mul_assoc]
    have hu : u.length = n := by simpa [u, Nat.add_assoc] using hlen
    have hdisc := quadraticSeparator_discriminant u (by lia) j m t w ε
      (endpointPenalty n j m)
    have hF : separationDefect j m t u = 0 := separationDefect_test i j m t
    have hH : endpointPenalty n j m (input u) = 0 := by
      rw [hinput, ← hlen, endpointPenalty_test]
    dsimp only at hdisc
    rw [hu, hF, hH, mul_zero, zero_add, zero_sub, hinput] at hdisc
    intro hs
    have hnonneg := quadratic_disc_coeff_le_of_splits_natDegree_le_two
      (quadraticSeparator_degree_le_two n j m t w ε (endpointPenalty n j m) _) hs
    dsimp [discrim] at hdisc
    linarith

end

end

end RealRooted.IntervalPreservers
