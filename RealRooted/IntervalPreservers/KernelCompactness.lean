module

public import RealRooted.IntervalPreservers.KernelSupport
import Mathlib.Topology.Sequences

/-!
# Compactness at killed inputs

We prove `l:kernel` in the interval-preserver manuscript using the shorter
coefficient-ratio argument from AlexanderssonFormalizations issue 283.
-/

open Polynomial Set Finset Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem limit_eq_sum {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : ℕ → Fin n → ℝ)
    (hu : ∀ k i, u k i ∈ Icc (0 : ℝ) 1) (hne : ∀ k, S (tupleInput (u k)) ≠ 0)
    (A : Fin (n + 1) → ℝ)
    (hA : ∀ j, Tendsto (fun k => outputWeight S d (u k) j) atTop (𝓝 (A j)))
    (q : ℝ[X]) (hq : ∀ l, Tendsto
      (fun k => (((S (tupleInput (u k))).coeff d)⁻¹ • S (tupleInput (u k))).coeff l)
      atTop (𝓝 (q.coeff l))) :
    q = ∑ j : Fin (n + 1), A j • ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j) := by
  ext l
  have hrep (k : ℕ) :
      ((((S (tupleInput (u k))).coeff d)⁻¹ • S (tupleInput (u k))).coeff l) =
        ∑ j : Fin (n + 1), outputWeight S d (u k) j *
          ((((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)).coeff l) := by
    have h := congrArg (fun p : ℝ[X] => p.coeff l)
      (hS.outputWeight_data (u k) (hu k) (hne k)).2.2.2.2
    simpa only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h
  have hlim := tendsto_finsetSum univ (fun j _ => (hA j).mul_const
    ((((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j)).coeff l))
  have hlimq := hq l
  simp only [hrep] at hlimq
  have heq := tendsto_nhds_unique hlimq hlim
  simpa only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using heq

/-- Every coefficient limit of normalized outputs at a killed input is a
normalized nonzero test output. This is `l:kernel`, including one-sided and
single-surviving-column limits. -/
theorem NormalizedColumns.kernel_limit_test_output
    {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS : NormalizedColumns n d S)
    (u : ℕ → Fin n → ℝ) (hu : ∀ k i, u k i ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ k, 0 < (S (tupleInput (u k))).coeff d)
    (hL : Tendsto (fun k => (S (tupleInput (u k))).coeff d) atTop (𝓝 0))
    (q : ℝ[X]) (hq : ∀ l, Tendsto
      (fun k => (((S (tupleInput (u k))).coeff d)⁻¹ • S (tupleInput (u k))).coeff l)
      atTop (𝓝 (q.coeff l))) :
    ∃ i j m : ℕ, i + j + m = n ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      let p := X ^ i * (X - 1) ^ j * (X - C t) ^ m
      0 < (S p).coeff d ∧ q = ((S p).coeff d)⁻¹ • S p := by
  classical
  have hne (k : ℕ) : S (tupleInput (u k)) ≠ 0 := by
    intro h
    have hp := hpos k
    simp [h] at hp
  let z : ℕ → (Fin n → ℝ) × (Fin (n + 1) → ℝ) :=
    fun k => (u k, outputWeight S d (u k))
  have hcompact := (isCompact_rootCube n).prod (isCompact_rootCube (n + 1))
  obtain ⟨⟨u₀, A⟩, hmem, φ, hφ, hjoint⟩ := hcompact.tendsto_subseq
    (fun k => ⟨hu k, fun j => hS.outputWeight_mem_Icc (u k) (hu k) (hne k) j⟩ :
      ∀ k, z k ∈ {v : Fin n → ℝ | ∀ i, v i ∈ Icc (0 : ℝ) 1} ×ˢ
        {a : Fin (n + 1) → ℝ | ∀ i, a i ∈ Icc (0 : ℝ) 1})
  have hu₀ : ∀ i, u₀ i ∈ Icc (0 : ℝ) 1 := hmem.1
  have hlimu : Tendsto (fun k => u (φ k)) atTop (𝓝 u₀) := by
    simpa only [z, Function.comp_def] using hjoint.fst_nhds
  have hlimA : ∀ j, Tendsto (fun k => outputWeight S d (u (φ k)) j) atTop (𝓝 (A j)) := by
    intro j
    simpa only [z, Function.comp_def] using (tendsto_pi_nhds.mp hjoint.snd_nhds) j
  have hmass := hL.comp hφ.tendsto_atTop
  have hq' (l : ℕ) := (hq l).comp hφ.tendsto_atTop
  have hrepr := limit_eq_sum hS (fun k => u (φ k)) (fun k => hu (φ k))
    (fun k => hne (φ k)) A hlimA q hq'
  have hsurvive (i : Fin (n + 1)) (hi : A i ≠ 0) : S (endpoint n i) ≠ 0 := by
    intro hzero
    have hz : Tendsto (fun k => outputWeight S d (u (φ k)) i) atTop (𝓝 0) := by
      simpa only [outputWeight, hzero, coeff_zero, zero_mul, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact hi (tendsto_nhds_unique (hlimA i) hz)
  rcases hS.limit_outputWeight_support (fun k => u (φ k)) u₀ (fun k => hu (φ k)) hu₀
      (fun k => hne (φ k)) hlimu hmass A hlimA with hsingle | htwo
  · obtain ⟨i, hi, hother⟩ := hsingle
    have hi0 := hsurvive i (by rw [hi]; exact one_ne_zero)
    have heq : q = ((S (endpoint n i)).coeff d)⁻¹ • S (endpoint n i) := by
      rw [hrepr, sum_eq_single i]
      · rw [hi, one_smul]
      · intro j _ hji
        rw [hother j hji, zero_smul]
      · simp
    refine ⟨n - i, i, 0, by lia, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [endpoint] using And.intro (hS.coeff_pos i (by lia) hi0) heq
  · obtain ⟨i, j, hij, hi, hj, hsum, hother, hmiddle⟩ := htwo
    have hi0 := hsurvive i hi.ne'
    have hj0 := hsurvive j hj.ne'
    have heq : q = (1 - A j) • ((S (endpoint n i)).coeff d)⁻¹ • S (endpoint n i) +
        A j • ((S (endpoint n j)).coeff d)⁻¹ • S (endpoint n j) := by
      calc
        q = ∑ k : Fin (n + 1), A k • ((S (endpoint n k)).coeff d)⁻¹ •
            S (endpoint n k) := hrepr
        _ = ∑ k ∈ ({i, j} : Finset (Fin (n + 1))),
            A k • ((S (endpoint n k)).coeff d)⁻¹ • S (endpoint n k) := by
          symm
          apply sum_subset (subset_univ _)
          intro k _ hk
          have hki : k ≠ i := by intro h; exact hk (by simp [h])
          have hkj : k ≠ j := by intro h; exact hk (by simp [h])
          simp only [hother k hki hkj, zero_smul]
        _ = _ := by
          simp [hij.ne, show A i = 1 - A j by linarith]
    have hzero : ∀ k : ℕ, (i : ℕ) < k → k < j → S (endpoint n k) = 0 := by
      intro k hik hkj
      exact hmiddle ⟨k, by lia⟩ hik hkj
    obtain ⟨t, ht, hpt, hnormalized⟩ := segment_eq_normalized_path
      (fun k => S (endpoint n k)) i j d hij hzero
      (hS.coeff_pos i (by lia) hi0) (hS.coeff_pos j (by lia) hj0)
      (A j) ⟨hj.le, by linarith⟩
    refine ⟨n - j, i, j - i, by lia, t, ht, ?_⟩
    have hpath := realColumnPath_eq_test n i j hij.le (by lia) S t
    rw [hpath] at hpt hnormalized
    exact ⟨hpt, heq.trans hnormalized.symm⟩

/-- Kernel limits inherit the actual target-root condition of a prescribed
test (`l:kernel`). -/
theorem NormalizedColumns.kernel_limit_rooted
    {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS : NormalizedColumns n d S)
    (J : Set ℝ) (htest : PassesRealTests n J S)
    (u : ℕ → Fin n → ℝ) (hu : ∀ k i, u k i ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ k, 0 < (S (tupleInput (u k))).coeff d)
    (hL : Tendsto (fun k => (S (tupleInput (u k))).coeff d) atTop (𝓝 0))
    (q : ℝ[X]) (hq : ∀ l, Tendsto
      (fun k => (((S (tupleInput (u k))).coeff d)⁻¹ • S (tupleInput (u k))).coeff l)
      atTop (𝓝 (q.coeff l))) : RealRooted.IsRealRootedIn J q := by
  obtain ⟨i, j, m, hn, t, ht, hp, heq⟩ := hS.kernel_limit_test_output u hu hpos hL q hq
  have hne : S (X ^ i * (X - 1) ^ j * (X - C t) ^ m) ≠ 0 := by
    intro h
    simp [h] at hp
  rw [heq, smul_eq_C_mul]
  exact ((htest i j m hn t ht).resolve_left hne).C_mul (inv_ne_zero hp.ne')

end

end

end RealRooted.IntervalPreservers
