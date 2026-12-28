module

public import RealRooted.IntervalPreservers.Perturbation
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Uniform output degree and root bounds

We supply the fixed degree and root bound needed to maximize an output zero
in the proof of `t:main` in the interval-preserver manuscript.
-/

open Polynomial Set Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Every output has degree at most the normalized column degree (`e:weights`). -/
theorem NormalizedColumns.tuple_output_degree_le {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ) :
    (S (tupleInput u)).natDegree ≤ d := by
  rw [tuple_output_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_smul_le _ _).trans
  by_cases hj : S (endpoint n j) = 0
  · simp [hj]
  · exact (hS j (by lia) hj).1.le

/-- Every surviving output has the common degree and a real monic normalization
(`e:weights`, `t:main`). -/
theorem NormalizedColumns.tuple_output_degree {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0) :
    (S (tupleInput u)).natDegree = d ∧
      ((((S (tupleInput u)).coeff d)⁻¹) • S (tupleInput u)).Monic := by
  have hL := (hS.outputWeight_data u hu hne).1
  have hd := le_antisymm (hS.tuple_output_degree_le u) (le_natDegree_of_ne_zero hL.ne')
  exact ⟨hd, normalized_column_monic _ d hne hd⟩

/-- All coefficients of normalized nonzero outputs are bounded by a fixed
finite sum of the normalized column coefficients (`t:main`). -/
theorem NormalizedColumns.normalized_coeff_bound {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0)
    (k : ℕ) (hk : k ≤ d) :
    ‖((((S (tupleInput u)).coeff d)⁻¹) • S (tupleInput u)).coeff k‖ ≤
      ∑ j : Fin (n + 1), ∑ l : Fin (d + 1),
        ‖((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff l‖ := by
  let M := ∑ j : Fin (n + 1), ∑ l : Fin (d + 1),
    ‖((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff l‖
  obtain ⟨_, ha, hsum, _, hrep⟩ := hS.outputWeight_data u hu hne
  have hbound (j : Fin (n + 1)) :
      ‖((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff k‖ ≤ M := by
    calc
      _ ≤ ∑ l : Fin (d + 1),
          ‖((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff l‖ :=
        Finset.single_le_sum (fun l _ => norm_nonneg _) (mem_univ ⟨k, by lia⟩)
      _ ≤ M := Finset.single_le_sum
        (s := univ) (f := fun j : Fin (n + 1) => ∑ l : Fin (d + 1),
          ‖((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff l‖)
        (fun j _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (mem_univ j)
  rw [hrep]
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ j : Fin (n + 1), ‖outputWeight S d u j *
        (((S (endpoint n j)).coeff d)⁻¹ * (S (endpoint n j)).coeff k)‖ := norm_sum_le _ _
    _ = ∑ j : Fin (n + 1), outputWeight S d u j *
        ‖((S (endpoint n j)).coeff d)⁻¹ * (S (endpoint n j)).coeff k‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul, Real.norm_of_nonneg (ha j)]
    _ ≤ ∑ j : Fin (n + 1), outputWeight S d u j * M := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left ?_ (ha j)
      simpa only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using hbound j
    _ = M := by rw [← sum_mul, hsum, one_mul]

/-- All actual complex output zeros have a uniform bound, even as the input
approaches the kernel (`t:main`). -/
theorem NormalizedColumns.exists_root_bound {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : Fin n → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) →
      S (tupleInput u) ≠ 0 → ∀ z : ℂ, (complexify (S (tupleInput u))).IsRoot z → ‖z‖ ≤ R := by
  let M := ∑ j : Fin (n + 1), ∑ l : Fin (d + 1),
    ‖((((S (endpoint n j)).coeff d)⁻¹) • S (endpoint n j)).coeff l‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  refine ⟨M + 1, by linarith, fun u hu hne z hz => ?_⟩
  let q := (((S (tupleInput u)).coeff d)⁻¹) • S (tupleInput u)
  have hqmonic := (hS.tuple_output_degree u hu hne).2
  have hqmapmonic : (complexify q).Monic := hqmonic.map _
  have hqD : q.natDegree ≤ d := (natDegree_smul_le _ _).trans (hS.tuple_output_degree_le u)
  have hzq : (complexify q).IsRoot z := by
    change (q.map Complex.ofRealHom).IsRoot z
    change (map Complex.ofRealHom (S (tupleInput u))).eval z = 0 at hz
    simp only [q, smul_eq_C_mul, Polynomial.map_mul, map_C, IsRoot.def, eval_mul, eval_C]
    rw [hz, mul_zero]
  have hbound : (complexify q).cauchyBound ≤ Real.toNNReal M + 1 := by
    rw [cauchyBound, hqmapmonic.leadingCoeff, nnNorm_one, div_one]
    apply add_le_add ?_ le_rfl
    apply Finset.sup_le
    intro k hk
    have hkd : k ≤ d := by
      have hqmapD : (complexify q).natDegree ≤ d := by simpa [complexify] using hqD
      have hk' := mem_range.mp hk
      lia
    have hcoeff := hS.normalized_coeff_bound u hu hne k hkd
    change ‖(complexify q).coeff k‖₊ ≤ Real.toNNReal M
    rw [← NNReal.coe_le_coe]
    rw [Real.coe_toNNReal _ hM]
    change ‖(complexify q).coeff k‖ ≤ M
    change ‖q.coeff k‖ ≤ M at hcoeff
    simpa [complexify] using hcoeff
  have hzbound := (hzq.norm_lt_cauchyBound hqmapmonic.ne_zero).le.trans hbound
  rw [← NNReal.coe_le_coe] at hzbound
  simpa [Real.toNNReal_of_nonneg hM] using hzbound

end

end

end RealRooted.IntervalPreservers
