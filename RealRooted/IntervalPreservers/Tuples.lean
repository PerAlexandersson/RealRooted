module

public import RealRooted.IntervalPreservers.NormalizedInputs
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FunProp

/-!
# Compact input parameters

We use root tuples in the compact cube to supply the coefficient-space
compactness in `l:kernel` and `t:main` of the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The monic input attached to a root tuple (`e:bern`). -/
@[expose] def tupleInput {n : ℕ} (u : Fin n → ℝ) : ℝ[X] := input (List.ofFn u)

/-- The weight generating polynomial attached to a root tuple (`e:bern`). -/
@[expose] def tupleWeights {n : ℕ} (u : Fin n → ℝ) : ℝ[X] := weights (List.ofFn u)

@[simp] theorem tupleInput_natDegree {n : ℕ} (u : Fin n → ℝ) :
    (tupleInput u).natDegree = n := by simp [tupleInput]

theorem tupleInput_monic {n : ℕ} (u : Fin n → ℝ) : (tupleInput u).Monic := by
  exact input_monic _

/-- Every monic exact-degree interval-rooted input is represented by a root
tuple in the compact parameter cube (`e:bern`, `t:main`). -/
theorem exists_tupleInput (n : ℕ) (p : ℝ[X]) (hp : RealRooted.IsRealRootedIn (Icc 0 1) p)
    (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ u : Fin n → ℝ, tupleInput u = p ∧ ∀ i, u i ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨u, hlen, hu, heq⟩ := exists_input_of_monic (Icc 0 1) p hp hm
  have hlen' : u.length = n := hlen.trans hn
  cases hlen'
  refine ⟨u.get, ?_, ?_⟩
  · simpa only [tupleInput, List.ofFn_get] using heq.symm
  · intro i
    exact hu _ (List.get_mem _ _)

private theorem continuous_prod_coeff {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (p : ι → α → ℝ[X])
    (hcoeff : ∀ i ∈ s, ∀ k, Continuous (fun u => (p i u).coeff k)) :
    ∀ k, Continuous (fun u => (∏ i ∈ s, p i u).coeff k) := by
  intro k
  simpa only [Finset.prod_apply] using Finset.prod_induction p
    (fun f : α → ℝ[X] => ∀ k, Continuous fun u => (f u).coeff k)
    (fun f g hf hg k => by
      simp only [Pi.mul_apply, coeff_mul]
      exact continuous_finsetSum _ fun b _ => (hf _).mul (hg _))
    (fun k => continuous_const) hcoeff k

/-- Every input coefficient is continuous in the root tuple (`l:kernel`). -/
theorem continuous_tupleInput_coeff (n k : ℕ) :
    Continuous (fun u : Fin n → ℝ => (tupleInput u).coeff k) := by
  have h := continuous_prod_coeff univ (fun i (u : Fin n → ℝ) => X - C (u i))
    (fun i _ l => by
      simp only [coeff_sub, coeff_X, coeff_C]
      split_ifs <;> fun_prop) k
  simpa [tupleInput, input, List.map_ofFn, List.prod_ofFn] using h

/-- Every endpoint weight is continuous in the root tuple (`l:kernel`). -/
theorem continuous_tupleWeights_coeff (n k : ℕ) :
    Continuous (fun u : Fin n → ℝ => (tupleWeights u).coeff k) := by
  have h := continuous_prod_coeff univ
    (fun i (u : Fin n → ℝ) => C (1 - u i) + C (u i) * X)
    (fun i _ l => by
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
      split_ifs <;> fun_prop) k
  simpa [tupleWeights, weights, List.map_ofFn, List.prod_ofFn] using h

/-- Bounded input degree makes every real-linear image of the root-tuple input continuous
in the root tuple, for any topological real vector space of outputs (`l:kernel`, `t:main`). -/
theorem continuous_linearMap_tupleInput (n : ℕ) {M : Type*} [AddCommGroup M] [Module ℝ M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul ℝ M] (f : ℝ[X] →ₗ[ℝ] M) :
    Continuous (fun u : Fin n → ℝ => f (tupleInput u)) := by
  have heq (u : Fin n → ℝ) : f (tupleInput u) =
      ∑ j ∈ range (n + 1), (tupleInput u).coeff j • f (X ^ j) := by
    conv_lhs => rw [(tupleInput u).as_sum_range_C_mul_X_pow'
      (by simp : (tupleInput u).natDegree < n + 1)]
    simp only [← smul_eq_C_mul, map_sum, map_smul]
  simp_rw [heq]
  exact continuous_finsetSum _ fun j _ => (continuous_tupleInput_coeff n j).smul continuous_const

/-- Finite-dimensionality makes each output coefficient continuous in the root
tuple for an arbitrary linear operator (`l:kernel`, `t:main`). -/
theorem continuous_map_tupleInput_coeff (n k : ℕ) (S : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    Continuous (fun u : Fin n → ℝ => (S (tupleInput u)).coeff k) :=
  continuous_linearMap_tupleInput n (lcoeff ℝ k ∘ₗ S)

/-- The root parameter cube is compact, including degree zero (`l:kernel`). -/
theorem isCompact_rootCube (n : ℕ) :
    IsCompact {u : Fin n → ℝ | ∀ i, u i ∈ Icc (0 : ℝ) 1} := by
  convert isCompact_univ_pi (fun _ : Fin n => isCompact_Icc
    (a := (0 : ℝ)) (b := 1)) using 1
  ext u
  simp [Pi.le_def, forall_and]

end

end

end RealRooted.IntervalPreservers
