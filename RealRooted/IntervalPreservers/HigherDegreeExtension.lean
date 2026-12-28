module

public import RealRooted.IntervalPreservers.CompressedSeparation
public import RealRooted.IntervalPreservers.Perturbation
import Mathlib.Topology.Compactness.Compact

/-!
# Extending a quadratic-valued operator to the next degree

We prove the compact perturbation step used to extend the separator in
`t:sharp`, §4 of the interval-preserver manuscript. All output columns remain in
one fixed quadratic space.
-/

open Polynomial Set RealRooted Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Updating one monomial column while fixing all lower degrees (`t:sharp`). -/
@[expose] def updateColumn (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (v : ℝ[X]) :
    ℝ[X] →ₗ[ℝ] ℝ[X] := T + (lcoeff ℝ n).smulRight (v - T (X ^ n))

/-- The updated operator agrees below the changed degree (`t:sharp`). -/
theorem updateColumn_eq (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (v p : ℝ[X])
    (hp : p.natDegree < n) : updateColumn n T v p = T p := by
  have hz : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt hp
  simp [updateColumn, hz]

/-- The updated operator stays in the quadratic space (`t:sharp`). -/
theorem updateColumn_degree_le_two (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (v : ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ 2) (hv : v.natDegree ≤ 2) (p : ℝ[X]) :
    (updateColumn n T v p).natDegree ≤ 2 := by
  change (T p + p.coeff n • (v - T (X ^ n))).natDegree ≤ 2
  apply (natDegree_add_le _ _).trans
  apply max_le (hT p)
  exact (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hv (hT _)))

/-- The compact root cube permits one perturbation size for all monic
inputs in a specified degree (`t:sharp`, extension to higher degrees). -/
theorem exists_uniform_quadratic_perturbation (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ 2) (Q : ℝ[X]) (hQm : Q.Monic)
    (hQd : Q.natDegree = 2) (hQr : IsRealRootedIn (Ioo (0 : ℝ) 1) Q)
    (hQs : HasSimpleRoots Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin n → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) →
      IsRealRootedIn (Ioo (0 : ℝ) 1) (Q + ε • T (tupleInput u - X ^ n)) := by
  let P : ℝ × (Fin n → ℝ) → ℝ[X] := fun v => Q + v.1 • T (tupleInput v.2 - X ^ n)
  have hPdeg (v : ℝ × (Fin n → ℝ)) : (P v).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le hQd.le ((natDegree_smul_le _ _).trans (hT _)))
  have hcoeff (k : ℕ) : Continuous (fun v : ℝ × (Fin n → ℝ) => (P v).coeff k) := by
    change Continuous (fun v : ℝ × (Fin n → ℝ) =>
      (Q + v.1 • T (tupleInput v.2 - X ^ n)).coeff k)
    simp only [smul_eq_C_mul, coeff_add, coeff_C_mul, map_sub, coeff_sub]
    exact continuous_const.add (continuous_fst.mul
      (((continuous_map_tupleInput_coeff n k T).comp continuous_snd).sub continuous_const))
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, ∀ u : Fin n → ℝ,
      (∀ i, u i ∈ Icc (0 : ℝ) 1) →
      IsRealRootedIn (Ioo (0 : ℝ) 1) (P (ε, u)) := by
    apply (isCompact_rootCube n).eventually_forall_of_forall_eventually
    intro u _
    apply eventually_rooted_interior_of_continuous_coeff P (0, u) 2
      (Eventually.of_forall hPdeg)
    · simpa only [P, zero_smul, add_zero] using hQd
    · simpa only [P, zero_smul, add_zero] using hQm
    · simpa only [P, zero_smul, add_zero] using hQr
    · simpa only [P, zero_smul, add_zero] using hQs
    · intro k
      exact (hcoeff k).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ / 2, by linarith, ?_⟩
  apply hball
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
  linarith

/-- One can prescribe the next monomial column so that every interval input
of that degree passes, keeping all lower columns and rank at most three
(`t:sharp`). -/
theorem exists_next_degree_extension (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ 2) (Q : ℝ[X]) (hQm : Q.Monic)
    (hQd : Q.natDegree = 2) (hQr : IsRealRootedIn (Ioo (0 : ℝ) 1) Q)
    (hQs : HasSimpleRoots Q) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (∀ p : ℝ[X], p.natDegree < n → S p = T p) ∧
      ∀ p : ℝ[X], p.Monic → p.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        IsRealRootedIn (Ioo (0 : ℝ) 1) (S p) := by
  obtain ⟨ε, hε, hpass⟩ := exists_uniform_quadratic_perturbation n T hT Q hQm hQd hQr hQs
  let S := updateColumn n T (ε⁻¹ • Q)
  refine ⟨S, updateColumn_degree_le_two n T (ε⁻¹ • Q) hT
    ((natDegree_smul_le _ _).trans hQd.le), updateColumn_eq n T _, ?_⟩
  intro p hpm hpd hpr
  obtain ⟨u, hu, huI⟩ := exists_tupleInput n p hpr hpm hpd
  have hpcoef : p.coeff n = 1 := by rw [← hpd, coeff_natDegree, hpm.leadingCoeff]
  have hform : S p = ε⁻¹ • (Q + ε • T (p - X ^ n)) := by
    change T p + p.coeff n • (ε⁻¹ • Q - T (X ^ n)) = _
    rw [hpcoef, one_smul, smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, map_sub]
    abel
  rw [hform, smul_eq_C_mul]
  apply IsRealRootedIn.C_mul (inv_ne_zero hε.ne')
  simpa only [hu] using hpass u huI

end

end

end RealRooted.IntervalPreservers
