/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.AnalyticBasis.PartitionMinors
public import RealRooted.AnalyticBasis.Schur
import RealRooted.AnalyticBasis.Expansion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite Schur expansions for polynomial bases

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2601_19998/InitialMinors.lean`.
Reference: Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases
through Symmetric Functions*, arXiv:2601.19998. The source preprint is
copyright © 2026 Pablo Díaz and Esmeralda Mainar, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/); no endorsement is implied.

The paper's term “TP” means nonnegative minors. We use `IsTotallyNonnegSystemOn`
and the existing `Matrix.IsTotallyNonnegRect` predicate throughout.

For the transpose minor, the coefficient minor is `A[i, μ]`, and the Schur evaluation uses
the leading nodes. This corrects the indices and arguments printed in Eq. (13).
Neither invertibility of the coefficient matrix nor an ordering of the nodes is needed
for these identities.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace RealRooted.AnalyticBasis

/-- The finite set of Young diagrams fitting inside an `r × c` rectangle
(`μ.colLen 0 ≤ r` and `μ.rowLen 0 ≤ c`). -/
noncomputable def boundedYoungDiagrams (r c : ℕ) : Finset YoungDiagram := by
  classical
  have hfin : {μ : YoungDiagram | μ.colLen 0 ≤ r ∧ μ.rowLen 0 ≤ c}.Finite := by
    refine Set.Finite.of_finite_image (f := YoungDiagram.cells) ?_
      fun _ _ _ _ h ↦ YoungDiagram.ext h
    refine ((Finset.powerset (Finset.range r ×ˢ Finset.range c)).finite_toSet).subset ?_
    rintro _ ⟨μ, ⟨hr, hc⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, YoungDiagram.mem_cells,
      Finset.mem_product, Finset.mem_range, Prod.forall]
    intro a b hab
    exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le b) hab)).trans_le hr,
      (YoungDiagram.mem_iff_lt_rowLen.mp
        (μ.up_left_mem (Nat.zero_le a) le_rfl hab)).trans_le hc⟩
  exact hfin.toFinset

/-- Membership characterization for `boundedYoungDiagrams`. -/
@[simp, grind =]
theorem mem_boundedYoungDiagrams_iff (r c : ℕ) (μ : YoungDiagram) :
    μ ∈ boundedYoungDiagrams r c ↔ μ.colLen 0 ≤ r ∧ μ.rowLen 0 ≤ c := by
  classical
  simp [boundedYoungDiagrams]

/-- Every Young diagram in `boundedYoungDiagrams j (n - j)` satisfies `μ.rowLen 0 + j ≤ n` when
`j ≤ n`. -/
theorem rowLen_add_le_of_mem_boundedYoungDiagrams {n j : ℕ} (hjn : j ≤ n) {μ : YoungDiagram}
    (hμ : μ ∈ boundedYoungDiagrams j (n - j)) :
    μ.rowLen 0 + j ≤ n := by
  have h := (mem_boundedYoungDiagrams_iff j (n - j) μ).mp hμ
  lia

/-- Iterated derivatives at `0` of a polynomial `x ↦ ∑ k : Fin n, A m k * x ^ k.1`. -/
private theorem iteratedDeriv_polyBasis_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n)
    (r : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ ∑ k : Fin n, A m k * x ^ k.1) 0 =
      if h : r < n then (r.factorial : ℝ) * A m ⟨r, h⟩ else 0 := by
  have hcont : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ r (fun x : ℝ ↦ A m k * x ^ k.1) 0 := fun k _ ↦
    (contDiff_const.mul (contDiff_id.pow k.1)).contDiffAt
  rw [iteratedDeriv_fun_sum hcont]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp [mul_comm]
    · intro k _ hk
      have hne : r ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : r ≠ k.1 := fun h ↦ hr (h ▸ k.isLt)
    simp [hne]

/-- A polynomial `x ↦ ∑ k : Fin n, A m k * x ^ k.1` equals its Maclaurin series everywhere. -/
private theorem hasSum_polyBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) (y : ℝ) :
    HasSum
        (fun r : ℕ ↦
          iteratedDeriv r (fun z : ℝ ↦ ∑ k : Fin n, A m k * z ^ k.1) 0 / r.factorial * y ^ r)
        (∑ k : Fin n, A m k * y ^ k.1) ∧
      Summable
        (fun r : ℕ ↦
          ‖iteratedDeriv r (fun z : ℝ ↦ ∑ k : Fin n, A m k * z ^ k.1) 0 /
            r.factorial * y ^ r‖) := by
  let g : ℕ → ℝ := fun r ↦
    iteratedDeriv r (fun z : ℝ ↦ ∑ k : Fin n, A m k * z ^ k.1) 0 / r.factorial * y ^ r
  have hzero : ∀ r ∉ Finset.range n, g r = 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    simp [g, iteratedDeriv_polyBasis_zero, hr]
  have hsum : HasSum g (∑ r ∈ Finset.range n, g r) := hasSum_sum_of_ne_finset_zero hzero
  have hval : (∑ r ∈ Finset.range n, g r) = ∑ k : Fin n, A m k * y ^ k.1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, iteratedDeriv_polyBasis_zero, k.isLt, Nat.factorial_ne_zero]
  rw [hval] at hsum
  have habs : Summable (fun r ↦ ‖g r‖) := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun r hr ↦ ?_
    simp [hzero r hr]
  exact ⟨hsum, habs⟩

/-- Identity `(W_p^t)_{m, r} = r! · A_{m, r}` for `r < n` and `0` for `n ≤ r`. -/
private theorem infiniteWronskian_polyBasis_transpose_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) (r : ℕ) :
    (infiniteWronskian (fun i z ↦ ∑ k : Fin n, A i k * z ^ k.1))ᵀ m r =
      if h : r < n then (r.factorial : ℝ) * A m ⟨r, h⟩ else 0 := by
  simp [infiniteWronskian_apply, iteratedDeriv_polyBasis_zero]

/-- Polynomial-basis initial minor expansion (finite-sum form): for
`p_m(x) = ∑_{k < n} A_{m, k} x^k`, the initial minor expands over `boundedYoungDiagrams j (n - j)`
with coefficients `A[j, μ]`. -/
theorem initialMinor_polyBasis_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑ μ ∈ (boundedYoungDiagrams j (n - j)).attach,
          finitePartitionMinor A j j le_rfl (hji.trans hin) μ.1
            (rowLen_add_le_of_mem_boundedYoungDiagrams (hji.trans hin) μ.2) *
            schurEval μ.1 (initialNodes x j i hji hin) := by
  intro p
  have hjn : j ≤ n := hji.trans hin
  have hExp := (det_collocationMatrix_hasSum_of_hasSum (leadingNodes p j hjn)
    (initialNodes x j i hji hin) 0
    (fun m r ↦ by
      simpa only [sub_zero, leadingNodes_apply] using (hasSum_polyBasis A _ _).1)
    (fun m r ↦ by
      simpa only [sub_zero, leadingNodes_apply] using (hasSum_polyBasis A _ _).2)).1
  simp only [sub_zero, ← initialMinor_collocationMatrix] at hExp
  have hW_eq : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (leadingNodes p j hjn) 0)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskian p)ᵀ j j le_rfl hjn μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
  simp_rw [hW_eq] at hExp
  have hvanish : ∀ μ ∉ boundedYoungDiagrams j (n - j),
      vandermondeDet (initialNodes x j i hji hin) *
        ((partitionFactorialProd j μ : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskian p)ᵀ j j le_rfl hjn μ *
          schurEval μ (initialNodes x j i hji hin)) = 0 := by
    intro μ hμ
    rw [mem_boundedYoungDiagrams_iff, not_and_or, not_le, not_le] at hμ
    rcases hμ with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · by_cases hj0 : j = 0
      · subst hj0
        have hcol0 : 0 < μ.colLen 0 := by
          have hn0 : 0 < μ.rowLen 0 := by lia
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hn0)
        simp [schurEval_eq_zero_of_lt_colLen hcol0]
      · have hpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hcols0 : ∀ r : Fin n, ∀ k : ℕ, n ≤ k → (infiniteWronskian p)ᵀ r k = 0 := by
          intro r k hk
          rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_right (not_lt.mpr hk)]
        rw [infinitePartitionMinor_eq_zero_of_cols_zero hcols0 hpos le_rfl hjn (by lia)]
        simp
  have hsum_fin := hExp.tsum_eq.symm
  rw [tsum_eq_sum hvanish, ← Finset.mul_sum] at hsum_fin
  rw [hsum_fin]
  congr 1
  rw [← Finset.sum_attach (boundedYoungDiagrams j (n - j))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hμb := rowLen_add_le_of_mem_boundedYoungDiagrams hjn μ.2
  have hBA : ∀ r c : Fin n, (infiniteWronskian p)ᵀ r c.1 =
      (A * Matrix.diagonal fun d : Fin n ↦ (d.1.factorial : ℝ)) r c := by
    intro r c
    rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_left c.isLt, Matrix.mul_diagonal]
    simp [mul_comm]
  rw [infinitePartitionMinor_eq_finitePartitionMinor hBA j j le_rfl hjn μ.1 hμb,
    finitePartitionMinor_mul_diagonal_factorial, ← mul_assoc,
    inv_mul_cancel₀ (partitionFactorialProd_cast_ne_zero j μ.1), one_mul]

/-- Polynomial-basis initial minor expansion (`tsum` form over `partitionsBounded (n - j)`). -/
theorem initialMinor_polyBasis_eq_tsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑' μ : partitionsBounded (n - j),
          finitePartitionMinor A j j le_rfl (hji.trans hin) μ.1
            (by have h : μ.1.rowLen 0 ≤ n - j := μ.2; lia) *
            schurEval μ.1 (initialNodes x j i hji hin) := by
  classical
  intro p
  have hjn : j ≤ n := hji.trans hin
  rw [initialMinor_polyBasis_eq_sum A x j i hji hin]
  congr 1
  let s : Finset (partitionsBounded (n - j)) :=
    (boundedYoungDiagrams j (n - j)).attach.map
      { toFun := fun μ ↦ ⟨μ.1, ((mem_boundedYoungDiagrams_iff j (n - j) μ.1).mp μ.2).2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : partitionsBounded (n - j) ↦ z.1) h) }
  symm
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_map]
    rfl
  · intro μ hμ
    have hnot : ¬ (μ.1.colLen 0 ≤ j ∧ μ.1.rowLen 0 ≤ n - j) := by
      intro ⟨hc, hr⟩
      apply hμ
      simp only [s, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨μ.1, (mem_boundedYoungDiagrams_iff j (n - j) μ.1).mpr ⟨hc, hr⟩⟩, rfl⟩
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · have hmem : μ.1.rowLen 0 ≤ n - j := μ.2
      lia

/-- Polynomial-basis transpose initial minor expansion (finite-sum form): for
`p_m(x) = ∑_{k < n} A_{m, k} x^k`, the transpose initial minor expands over
`boundedYoungDiagrams j (n - j)` with coefficients `A[i, μ]` and Schur polynomials at the leading
nodes `(x_1, …, x_j)`. -/
theorem initialTransposeMinor_polyBasis_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialTransposeMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (leadingNodes x j (hji.trans hin)) *
        ∑ μ ∈ (boundedYoungDiagrams j (n - j)).attach,
          finitePartitionMinor A j i hji hin μ.1
            (rowLen_add_le_of_mem_boundedYoungDiagrams (hji.trans hin) μ.2) *
            schurEval μ.1 (leadingNodes x j (hji.trans hin)) := by
  intro p
  have hjn : j ≤ n := hji.trans hin
  have hExp := (det_collocationMatrix_hasSum_of_hasSum (initialNodes p j i hji hin)
    (leadingNodes x j hjn) 0
    (fun m r ↦ by
      simpa only [sub_zero, initialNodes_apply] using (hasSum_polyBasis A _ _).1)
    (fun m r ↦ by
      simpa only [sub_zero, initialNodes_apply] using (hasSum_polyBasis A _ _).2)).1
  simp only [sub_zero, ← initialTransposeMinor_collocationMatrix] at hExp
  have hW_eq : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (initialNodes p j i hji hin) 0)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskian p)ᵀ j i hji hin μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
    ext r k
    simp [p, initialNodes_apply, initialRowEmb_apply]
  simp_rw [hW_eq] at hExp
  have hvanish : ∀ μ ∉ boundedYoungDiagrams j (n - j),
      vandermondeDet (leadingNodes x j hjn) *
        ((partitionFactorialProd j μ : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskian p)ᵀ j i hji hin μ *
          schurEval μ (leadingNodes x j hjn)) = 0 := by
    intro μ hμ
    rw [mem_boundedYoungDiagrams_iff, not_and_or, not_le, not_le] at hμ
    rcases hμ with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · by_cases hj0 : j = 0
      · subst hj0
        have hcol0 : 0 < μ.colLen 0 := by
          have hn0 : 0 < μ.rowLen 0 := by lia
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hn0)
        simp [schurEval_eq_zero_of_lt_colLen hcol0]
      · have hpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hcols0 : ∀ r : Fin n, ∀ k : ℕ, n ≤ k → (infiniteWronskian p)ᵀ r k = 0 := by
          intro r k hk
          rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_right (not_lt.mpr hk)]
        rw [infinitePartitionMinor_eq_zero_of_cols_zero hcols0 hpos hji hin (by lia)]
        simp
  have hsum_fin := hExp.tsum_eq.symm
  rw [tsum_eq_sum hvanish, ← Finset.mul_sum] at hsum_fin
  rw [hsum_fin]
  congr 1
  rw [← Finset.sum_attach (boundedYoungDiagrams j (n - j))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hμb := rowLen_add_le_of_mem_boundedYoungDiagrams hjn μ.2
  have hBA : ∀ r c : Fin n, (infiniteWronskian p)ᵀ r c.1 =
      (A * Matrix.diagonal fun d : Fin n ↦ (d.1.factorial : ℝ)) r c := by
    intro r c
    rw [infiniteWronskian_polyBasis_transpose_apply, dite_eq_left c.isLt, Matrix.mul_diagonal]
    simp [mul_comm]
  rw [infinitePartitionMinor_eq_finitePartitionMinor hBA j i hji hin μ.1 hμb,
    finitePartitionMinor_mul_diagonal_factorial, ← mul_assoc,
    inv_mul_cancel₀ (partitionFactorialProd_cast_ne_zero j μ.1), one_mul]

/-- Polynomial-basis transpose initial minor expansion (`tsum` form over
`partitionsBounded (n - j)`). -/
theorem initialTransposeMinor_polyBasis_eq_tsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    let p : Fin n → ℝ → ℝ := fun m z ↦ ∑ k : Fin n, A m k * z ^ k.1
    initialTransposeMinor (collocationMatrix p x) j i hji hin =
      vandermondeDet (leadingNodes x j (hji.trans hin)) *
        ∑' μ : partitionsBounded (n - j),
          finitePartitionMinor A j i hji hin μ.1
            (by have h : μ.1.rowLen 0 ≤ n - j := μ.2; lia) *
            schurEval μ.1 (leadingNodes x j (hji.trans hin)) := by
  classical
  intro p
  have hjn : j ≤ n := hji.trans hin
  rw [initialTransposeMinor_polyBasis_eq_sum A x j i hji hin]
  congr 1
  let s : Finset (partitionsBounded (n - j)) :=
    (boundedYoungDiagrams j (n - j)).attach.map
      { toFun := fun μ ↦ ⟨μ.1, ((mem_boundedYoungDiagrams_iff j (n - j) μ.1).mp μ.2).2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : partitionsBounded (n - j) ↦ z.1) h) }
  symm
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_map]
    rfl
  · intro μ hμ
    have hnot : ¬ (μ.1.colLen 0 ≤ j ∧ μ.1.rowLen 0 ≤ n - j) := by
      intro ⟨hc, hr⟩
      apply hμ
      simp only [s, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨μ.1, (mem_boundedYoungDiagrams_iff j (n - j) μ.1).mpr ⟨hc, hr⟩⟩, rfl⟩
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hcol | hrow
    · simp [schurEval_eq_zero_of_lt_colLen hcol]
    · have hmem : μ.1.rowLen 0 ≤ n - j := μ.2
      lia

end RealRooted.AnalyticBasis
