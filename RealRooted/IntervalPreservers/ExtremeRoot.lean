module

public import RealRooted.IntervalPreservers.EvaluationLimits
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Attaining an extreme nonreal output zero

We prove the first compactness step in §3 of the interval-preserver manuscript.
The kernel-limit theorem excludes all positive-imaginary zeros at a killed
limiting input, including when output zeros have multiplicities.
-/

open Polynomial Set Finset Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Among all output zeros there is one of largest imaginary part, as soon as
one output has an upper-half-plane zero (`t:main`). -/
theorem NormalizedColumns.exists_extreme_root {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0)
    (z : ℂ) (hz : (complexify (S (tupleInput u))).IsRoot z) (him : 0 < z.im) :
    ∃ v : Fin n → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ S (tupleInput v) ≠ 0 ∧
      ∃ ζ : ℂ, (complexify (S (tupleInput v))).IsRoot ζ ∧ 0 < ζ.im ∧
        ∀ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) → S (tupleInput w) ≠ 0 →
          ∀ ξ : ℂ, (complexify (S (tupleInput w))).IsRoot ξ → ξ.im ≤ ζ.im := by
  classical
  let G : Set ((Fin n → ℝ) × ℂ) := {v | (∀ i, v.1 i ∈ Icc (0 : ℝ) 1) ∧
    S (tupleInput v.1) ≠ 0 ∧ (complexify (S (tupleInput v.1))).IsRoot v.2}
  have hG : G.Nonempty := ⟨(u, z), hu, hne, hz⟩
  obtain ⟨R, _, hR⟩ := hS.exists_root_bound
  have hsubset : G ⊆ {v : Fin n → ℝ | ∀ i, v i ∈ Icc (0 : ℝ) 1} ×ˢ
      Metric.closedBall (0 : ℂ) R := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hR v.1 hv.1 hv.2.1 v.2 hv.2.2
  have hambient := (isCompact_rootCube n).prod (isCompact_closedBall (0 : ℂ) R)
  have hclosed : IsCompact (closure G) := hambient.of_isClosed_subset isClosed_closure
    (closure_minimal hsubset hambient.isClosed)
  obtain ⟨v, hv, hmax⟩ := hclosed.exists_isMaxOn (hG.mono subset_closure)
    (Complex.continuous_im.comp continuous_snd).continuousOn
  have hvim : 0 < v.2.im := him.trans_le
    (hmax (show (u, z) ∈ closure G from subset_closure ⟨hu, hne, hz⟩))
  have hvrootcube : ∀ i, v.1 i ∈ Icc (0 : ℝ) 1 :=
    (closure_minimal hsubset hambient.isClosed hv).1
  obtain ⟨w, hw, hlimw⟩ := mem_closure_iff_seq_limit.mp hv
  have hulim : Tendsto (fun k => (w k).1) atTop (𝓝 v.1) := hlimw.fst_nhds
  have hzlim : Tendsto (fun k => (w k).2) atTop (𝓝 v.2) := hlimw.snd_nhds
  have hnonzero : S (tupleInput v.1) ≠ 0 := by
    intro hzero
    have hmass : Tendsto (fun k => (S (tupleInput (w k).1)).coeff d) atTop (𝓝 0) := by
      have h := (continuous_map_tupleInput_coeff n d S).continuousAt.tendsto.comp hulim
      simpa only [Function.comp_def, hzero, coeff_zero] using h
    obtain ⟨A, _, φ, hφ, hA⟩ := (isCompact_rootCube (n + 1)).tendsto_subseq
      (fun k => hS.outputWeight_mem_Icc (w k).1 (hw k).1 (hw k).2.1 :
        ∀ k, outputWeight S d (w k).1 ∈
          {a : Fin (n + 1) → ℝ | ∀ i, a i ∈ Icc (0 : ℝ) 1})
    have hAcoord (j : Fin (n + 1)) :
        Tendsto (fun k => outputWeight S d (w (φ k)).1 j) atTop (𝓝 (A j)) := by
      simpa only [Function.comp_def] using (tendsto_pi_nhds.mp hA) j
    let q := ∑ j : Fin (n + 1), A j • ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)
    have hqdeg : q.natDegree ≤ d := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      apply (natDegree_smul_le _ _).trans
      apply (natDegree_smul_le _ _).trans
      by_cases hj : S (endpoint n j) = 0
      · simp [hj]
      · exact (hS j (by lia) hj).1.le
    have hqcoeff (l : ℕ) : Tendsto
        (fun k => ((((S (tupleInput (w (φ k)).1)).coeff d)⁻¹) •
          S (tupleInput (w (φ k)).1)).coeff l) atTop (𝓝 (q.coeff l)) := by
      have hexpand (k : ℕ) := congrArg (fun p : ℝ[X] => p.coeff l)
        (hS.outputWeight_data (w (φ k)).1 (hw (φ k)).1 (hw (φ k)).2.1).2.2.2.2
      have h := tendsto_finsetSum univ (fun j _ => (hAcoord j).mul_const
        (((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff l))
      simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hexpand
      simpa only [q, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        hexpand] using h
    have hqrooted := hS.kernel_limit_rooted J htest (fun k => (w (φ k)).1)
      (fun k => (hw (φ k)).1)
      (fun k => (hS.outputWeight_data (w (φ k)).1 (hw (φ k)).1 (hw (φ k)).2.1).1)
      (hmass.comp hφ.tendsto_atTop) q hqcoeff
    have hqroot : (complexify q).IsRoot v.2 := by
      have heval := tendsto_eval_complexify
        (fun k => (((S (tupleInput (w (φ k)).1)).coeff d)⁻¹) • S (tupleInput (w (φ k)).1))
        q d (fun k => (natDegree_smul_le _ _).trans (hS.tuple_output_degree_le _)) hqdeg
        hqcoeff (fun k => (w (φ k)).2) v.2 (hzlim.comp hφ.tendsto_atTop)
      have hzeroeval (k : ℕ) :
          (complexify ((((S (tupleInput (w (φ k)).1)).coeff d)⁻¹) •
            S (tupleInput (w (φ k)).1))).eval (w (φ k)).2 = 0 :=
        complexify_isRoot_smul _ _ _ (hw (φ k)).2.2
      simp only [hzeroeval] at heval
      exact tendsto_nhds_unique heval tendsto_const_nhds
    have hbadm := (admissible_complexify_iff J q).mpr (Or.inr hqrooted)
    have hqmap0 : complexify q ≠ 0 := by simpa [complexify] using hqrooted.ne_zero
    obtain ⟨r, _, heq⟩ := (hbadm.resolve_left hqmap0) v.2 hqroot
    have himzero : v.2.im = 0 := by rw [← heq]; simp
    linarith
  have hvroot : (complexify (S (tupleInput v.1))).IsRoot v.2 := by
    have hlim := (continuous_map_tupleInput_eval hS).continuousAt.tendsto.comp hlimw
    have hevalzero (k : ℕ) : (complexify (S (tupleInput (w k).1))).eval (w k).2 = 0 :=
      (hw k).2.2
    simp only [Function.comp_def, hevalzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨v.1, hvrootcube, hnonzero, v.2, hvroot, hvim, ?_⟩
  intro w hw hne ξ hξ
  exact hmax (show (w, ξ) ∈ closure G from subset_closure ⟨hw, hne, hξ⟩)

end

end

end RealRooted.IntervalPreservers
