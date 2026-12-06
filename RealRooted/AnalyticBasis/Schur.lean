/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Schur evaluations with the increasing-node Vandermonde

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2601_19998/Defs.lean`.
Reference: Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases
through Symmetric Functions*, arXiv:2601.19998. The source preprint is
copyright © 2026 Pablo Díaz and Esmeralda Mainar, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/); no endorsement is implied.

The paper's term “TP” means nonnegative minors. We use `IsTotallyNonnegSystemOn`
and the existing `Matrix.IsTotallyNonnegRect` predicate throughout.
-/

@[expose] public section

open scoped Matrix

namespace RealRooted.AnalyticBasis

private theorem sum_sub_fin (n : ℕ) :
    ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hshift : (∑ i : Fin n, (n - (i.1 + 1))) = ∑ i : Fin n, (n - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by lia
    rw [hshift, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [show (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m by ring,
        Nat.mul_add_div (by decide), add_comm]

/-- The sign of order reversal `Fin.revPerm` on `Fin n` is `(-1) ^ (n * (n - 1) / 2)`. -/
theorem sign_fin_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hprod :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) =
        ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : ℤˣ) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hnot : ¬ Fin.revPerm i < Fin.revPerm j := by
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
      exact hij.not_gt
    exact ite_eq_right hnot
  rw [hprod]
  simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_sub_fin]

/-- The **rising-power Vandermonde determinant** `V(x_1, …, x_n) = \det(x_i^{j-1})_{i,j=1}^n`,
equal to `\prod_{i < j} (x_j - x_i)`. -/
noncomputable def vandermondeDet {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  (Matrix.vandermonde x).det

/-- Definitional unfolding of `vandermondeDet`. -/
theorem vandermondeDet_def {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    vandermondeDet x = (Matrix.vandermonde x).det :=
  rfl

/-- Product formula for the rising-power Vandermonde determinant. -/
theorem vandermondeDet_eq_prod {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    vandermondeDet x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-- The `0 × 0` Vandermonde determinant is `1`. -/
@[simp]
theorem vandermondeDet_zero {R : Type*} [CommRing R] (x : Fin 0 → R) :
    vandermondeDet x = 1 := by
  simp [vandermondeDet_def]

/-- The `1 × 1` Vandermonde determinant is `1`. -/
@[simp]
theorem vandermondeDet_one {R : Type*} [CommRing R] (x : Fin 1 → R) :
    vandermondeDet x = 1 := by
  simp [vandermondeDet_eq_prod]

/-- The `2 × 2` Vandermonde determinant is `x 1 - x 0`. -/
theorem vandermondeDet_two {R : Type*} [CommRing R] (x : Fin 2 → R) :
    vandermondeDet x = x 1 - x 0 := by
  rw [vandermondeDet_eq_prod, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext k
    fin_cases k <;> simp
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext k
    fin_cases k <;> simp
  simp [h0, h1]

/-- Over an integral domain, `vandermondeDet x` vanishes iff `x` has a repeated entry. -/
theorem vandermondeDet_eq_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] (x : Fin n → R) :
    vandermondeDet x = 0 ↔ ∃ i j : Fin n, x i = x j ∧ i ≠ j :=
  Matrix.det_vandermonde_eq_zero_iff

/-- Over an integral domain, `vandermondeDet x ≠ 0` iff `x` is injective. -/
theorem vandermondeDet_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] (x : Fin n → R) :
    vandermondeDet x ≠ 0 ↔ Function.Injective x :=
  Matrix.det_vandermonde_ne_zero_iff

/-- For strictly increasing nodes in an ordered ring, `vandermondeDet x > 0`. -/
theorem vandermondeDet_pos_of_strictMono {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} (hx : StrictMono x) :
    0 < vandermondeDet x := by
  rw [vandermondeDet_eq_prod]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- For weakly increasing nodes in an ordered ring, `vandermondeDet x ≥ 0`. -/
theorem vandermondeDet_nonneg_of_monotone {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} (hx : Monotone x) :
    0 ≤ vandermondeDet x := by
  rw [vandermondeDet_eq_prod]
  refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦ ?_
  exact sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le)

/-- Scaling all variables by `c` multiplies `vandermondeDet` by `c ^ (n * (n - 1) / 2)`. -/
theorem vandermondeDet_smul {n : ℕ} {R : Type*} [CommRing R] (c : R) (x : Fin n → R) :
    vandermondeDet (fun i ↦ c * x i) = c ^ (n * (n - 1) / 2) * vandermondeDet x := by
  rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod]
  have hsub : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, c * x j - c * x i = c * (x j - x i) :=
    fun i j _ ↦ by ring
  calc
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (c * x j - c * x i)
      = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (c * (x j - x i)) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hsub i)
    _ = (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = c ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
        simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_sub_fin]

/-- Ring homomorphisms commute with `vandermondeDet`. -/
theorem vandermondeDet_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Fin n → R) :
    φ (vandermondeDet x) = vandermondeDet (φ ∘ x) := by
  simp only [vandermondeDet_eq_prod, map_prod, map_sub, Function.comp_apply]
/-- The **falling-power Vandermonde determinant** `\det(x_j^{n-i})_{i,j=1}^n`, equal to
`(-1)^{n(n-1)/2} vandermondeDet x`. -/
noncomputable def fallingVandermondeDet {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  (Matrix.of fun i j : Fin n ↦ x j ^ (n - 1 - i.1)).det

/-- Definitional unfolding of `fallingVandermondeDet`. -/
theorem fallingVandermondeDet_def {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    fallingVandermondeDet x = (Matrix.of fun i j : Fin n ↦ x j ^ (n - 1 - i.1)).det :=
  rfl

/-- Exact sign relation between `fallingVandermondeDet` and `vandermondeDet`:
`fallingVandermondeDet x = (-1) ^ (n * (n - 1) / 2) * vandermondeDet x`. -/
theorem fallingVandermondeDet_eq {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    fallingVandermondeDet x = (-1 : R) ^ (n * (n - 1) / 2) * vandermondeDet x := by
  have hmat : (Matrix.of fun i j : Fin n ↦ x j ^ (n - 1 - i.1)) =
      ((Matrix.vandermonde x).submatrix id Fin.revPerm)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    lia
  rw [fallingVandermondeDet_def, hmat, Matrix.det_transpose, Matrix.det_permute',
    sign_fin_revPerm, ← vandermondeDet_def]
  simp [Units.val_pow_eq_pow_val]

/-- The set `\Lambda_j` of integer partitions (modeled by `YoungDiagram`) whose first part is
at most `j`. -/
def partitionsBounded (j : ℕ) : Set YoungDiagram :=
  {μ : YoungDiagram | μ.rowLen 0 ≤ j}

/-- Definitional unfolding of `partitionsBounded`. -/
theorem partitionsBounded_def (j : ℕ) :
    partitionsBounded j = {μ : YoungDiagram | μ.rowLen 0 ≤ j} :=
  rfl

/-- Membership characterization for `partitionsBounded`. -/
@[simp, grind =]
theorem mem_partitionsBounded_iff (j : ℕ) (μ : YoungDiagram) :
    μ ∈ partitionsBounded j ↔ μ.rowLen 0 ≤ j :=
  Iff.rfl

/-- The empty partition belongs to `partitionsBounded j` for every `j`. -/
theorem bot_mem_partitionsBounded (j : ℕ) : (⊥ : YoungDiagram) ∈ partitionsBounded j := by
  simp

/-- `partitionsBounded` is monotone in the upper bound `j`. -/
theorem partitionsBounded_mono {j k : ℕ} (hjk : j ≤ k) :
    partitionsBounded j ⊆ partitionsBounded k :=
  fun _ hμ ↦ hμ.trans hjk

/-- Evaluation of the Schur polynomial `s_μ` of a `YoungDiagram` `μ` at `x : Fin n → R`, via
`TauCeti.diagramSchurPoly`. -/
noncomputable def schurEval {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram)
    (x : Fin n → R) : R :=
  MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ)

/-- Definitional unfolding of `schurEval`. -/
theorem schurEval_def {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram) (x : Fin n → R) :
    schurEval μ x = MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ) :=
  rfl

/-- Tableau generating-function expansion of `schurEval`. -/
theorem schurEval_eq_sum {n : ℕ} {R : Type*} [CommSemiring R] (μ : YoungDiagram)
    (x : Fin n → R) :
    schurEval μ x = ∑ T : TauCeti.BoundedSSYT n μ, ∏ i, x i ^ TauCeti.BoundedSSYT.weight T i :=
  TauCeti.eval_diagramSchurPoly x

/-- The Schur polynomial of the empty Young diagram evaluates to `1`. -/
@[simp, grind =]
theorem schurEval_bot {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) :
    schurEval (⊥ : YoungDiagram) x = 1 := by
  simp [schurEval_def]

/-- Ring homomorphisms commute with `schurEval`. -/
theorem schurEval_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (μ : YoungDiagram) (x : Fin n → R) :
    φ (schurEval μ x) = schurEval μ (φ ∘ x) := by
  simp only [schurEval_eq_sum, map_sum, map_prod, map_pow, Function.comp_apply]

/-- Evaluating `schurEval μ` at nonnegative entries yields a nonnegative value. -/
theorem schurEval_nonneg_of_nonneg {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (μ : YoungDiagram) {x : Fin n → R} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ schurEval μ x := by
  rw [schurEval_eq_sum]
  exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- Positivity of `schurEval`: if `μ.colLen 0 ≤ n` and every entry of `x` is strictly positive,
then `0 < schurEval μ x`. -/
theorem schurEval_pos_of_pos {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {x : Fin n → R}
    (hx : ∀ i, 0 < x i) :
    0 < schurEval μ x := by
  let T₀ : TauCeti.BoundedSSYT n μ :=
    ⟨_root_.SemistandardYoungTableau.highestWeight μ, fun i c hic ↦ by
      rw [_root_.SemistandardYoungTableau.highestWeight_apply, ite_eq_left hic]
      exact (_root_.YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem le_rfl (Nat.zero_le c) hic)).trans_le hμ⟩
  rw [schurEval_eq_sum]
  exact Finset.sum_pos (fun T _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (hx i) _)
    ⟨T₀, Finset.mem_univ _⟩

/-- Vanishing of `schurEval`: if the Young diagram has more than `n` rows (`n < μ.colLen 0`), then
`schurEval μ x = 0`. -/
theorem schurEval_eq_zero_of_lt_colLen {n : ℕ} {R : Type*} [CommSemiring R] {μ : YoungDiagram}
    (hμ : n < μ.colLen 0) (x : Fin n → R) :
    schurEval μ x = 0 := by
  rw [schurEval_def, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hμ, map_zero]

/-- Evaluating an alternant polynomial at `x` yields the determinant of the power matrix
`(x_i^{α_j})`. -/
private theorem eval_alternant_eq_det {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → ℕ)
    (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.alternant (Fin n) R α) =
      (Matrix.of fun i j : Fin n ↦ x i ^ α j).det := by
  rw [TauCeti.alternant_def, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- **Jacobi's bialternant formula** in falling-exponent form:
`\det(x_j^{λ_i + n - i}) = s_λ(x) · V_{fall}(x)` whenever `μ.colLen 0 ≤ n`. -/
theorem det_fallingExp_eq_schurEval_mul_fallingVandermondeDet {n : ℕ} {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (x : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ x j ^ (μ.rowLen i.1 + (n - 1 - i.1))).det =
      schurEval μ x * fallingVandermondeDet x := by
  have hpoly := congrArg (MvPolynomial.eval x)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) n μ hμ)
  rw [map_mul, eval_alternant_eq_det, eval_alternant_eq_det] at hpoly
  have hL : (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det = fallingVandermondeDet x := by
    rw [← Matrix.det_transpose, fallingVandermondeDet_def]
    congr 1
  have hR : (Matrix.of fun i j : Fin n ↦ x i ^ μ.betaNumber n j.1).det =
      (Matrix.of fun i j : Fin n ↦ x j ^ (μ.rowLen i.1 + (n - 1 - i.1))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [YoungDiagram.betaNumber_def]
  rw [hL, hR] at hpoly
  exact hpoly.symm

/-- **Jacobi's bialternant formula** in rising-exponent form:
`\det(x_r^{λ_{n-s} + s - 1}) = V(x) · s_λ(x)` whenever `μ.colLen 0 ≤ n`. -/
theorem det_risingExp_eq_vandermondeDet_mul_schurEval {n : ℕ} {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (x : Fin n → R) :
    (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen (n - 1 - s.1) + s.1)).det =
      vandermondeDet x * schurEval μ x := by
  have hsub : (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen (n - 1 - s.1) + s.1)) =
      (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen s.1 + (n - 1 - s.1))).submatrix id
        Fin.revPerm := by
    ext r s
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    rw [show n - (s.1 + 1) = n - 1 - s.1 by lia, show n - 1 - (n - 1 - s.1) = s.1 by lia]
  have hdet_tr : (Matrix.of fun r s : Fin n ↦ x r ^ (μ.rowLen s.1 + (n - 1 - s.1))).det =
      (Matrix.of fun i j : Fin n ↦ x j ^ (μ.rowLen i.1 + (n - 1 - i.1))).det := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [hsub, Matrix.det_permute', sign_fin_revPerm, hdet_tr,
    det_fallingExp_eq_schurEval_mul_fallingVandermondeDet hμ, fallingVandermondeDet_eq]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  set σ : R := (-1 : R) ^ (n * (n - 1) / 2)
  have hσ : σ * σ = 1 := by
    dsimp [σ]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    σ * (schurEval μ x * (σ * vandermondeDet x))
      = (σ * σ) * (vandermondeDet x * schurEval μ x) := by ring
    _ = vandermondeDet x * schurEval μ x := by rw [hσ, one_mul]

end RealRooted.AnalyticBasis
