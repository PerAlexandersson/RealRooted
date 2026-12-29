module

public import RealRooted.BasisTransform.AffineOrderTwoInterlacer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import RealRooted.CauchyInterlacing.RankOne

/-!
# The arrowhead-matrix representation of an affine order-two basis map

For the basis map `U = affineOrderTwoMap β K η s` of issue #2187, with the divided
differences `V_p = affineOrderTwoV β K p` and `F_p = affineOrderTwoF β K p`, the issue states a
partial-fraction expansion of `U(p) / V_p` and a symmetric arrowhead matrix `A` with
`U(p) = η det (y I - A)`.  We prove both as identities:

* `charpoly_arrowheadMatrix`: the characteristic polynomial of the arrowhead matrix
  `arrowheadMatrix d b c` (diagonal `d 0, ..., d (m - 1), c`, last row and column `b`) is
  `(X - c) * prod_i (X - d i) - sum_i b i ^ 2 * prod_{k != i} (X - d k)`;
* `natDegree_affineOrderTwoF_sub_le`: `F_p - (y + β) V_p` has degree at most `deg p - 2`;
* `affineOrderTwoMap_eq_sub_sum_residue`, `affineOrderTwoMap_eval_div_eq`: if `deg p ≤ m + 1`,
  `m ≥ 1` and `V_p = prod_j (y - ξ j)` with distinct `ξ j`, then
  `U(p) / V_p = η y + β + s - sum_j γ j / (y - ξ j)` with
  `γ j = -F_p(ξ j) / V_p'(ξ j)` (`affineOrderTwoResidue`);
* `affineOrderTwoMap_eq_C_mul_charpoly`: if moreover `η b j ^ 2 = γ j`, then
  `U(p) = η det (y I - A)` for the arrowhead matrix with diagonal `ξ, -(β + s) / η` and
  border `b`;
* `affineOrderTwoMap_exists_arrowhead`: for a monic input of degree at least `2` with roots in
  the open disk `|u + β| < √K` and `η > 0`, the roots `ξ 0 < ... < ξ (m - 1)` of `V_p` lie in the
  interior of `I`, every `γ j` is positive, and the representation holds with border
  `√(γ j / η)` for every `s`.

As noted on the issue, the matrix cannot be used to prove the common interlacer: its diagonal
needs the simple real roots of `V_p` and its border needs the sign of `F_p V_p'`.  We take both
from `affineOrderTwoMap_strictInterl` and `affineOrderTwoF_eval_mul_derivative_neg`, which were
proved without the matrix.  The only consequence we draw from the matrix is the dependence on
`s`, which is not circular:

* `affineOrderTwoMap_strictInterl_of_le`: for `s ≤ s'`, `A_s = A_{s'} + ((s' - s) / η) e eᵀ`, so
  Weyl interlacing (`charpoly_strictInterl_add_vecMulVec`) gives
  `StrictInterl (U_{s'}(p)) (U_s(p))`: the roots move down as `s` increases;
* `affineOrderTwoMap_not_isRoot_of_ne`: for `s ≠ s'` the two outputs share no root, so the
  roots decrease strictly.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The real symmetric arrowhead matrix of size `m + 1` with diagonal `d 0, ..., d (m - 1), c`
and last row and last column `b 0, ..., b (m - 1)` off the diagonal. -/
@[expose] def arrowheadMatrix {m : ℕ} (d b : Fin m → ℝ) (c : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.diagonal d) (Matrix.of fun i (_ : Fin 1) => b i)
      (Matrix.of fun (_ : Fin 1) j => b j) (Matrix.of fun _ _ => c))

/-- The arrowhead matrix is real symmetric. -/
theorem arrowheadMatrix_isHermitian {m : ℕ} (d b : Fin m → ℝ) (c : ℝ) :
    (arrowheadMatrix d b c).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, arrowheadMatrix, Matrix.reindex_apply]
  exact (Matrix.IsSymm.fromBlocks (Matrix.isSymm_diagonal d) (by ext; rfl)
    (by ext; rfl)).submatrix _

/-- The characteristic polynomial of the arrowhead matrix. -/
theorem charpoly_arrowheadMatrix {m : ℕ} (d b : Fin m → ℝ) (c : ℝ) :
    (arrowheadMatrix d b c).charpoly = (X - C c) * ∏ i, (X - C (d i)) -
      ∑ i, C (b i ^ 2) * ∏ k ∈ Finset.univ.erase i, (X - C (d k)) := by
  classical
  rw [arrowheadMatrix, Matrix.charpoly_reindex]
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.finite_range d).infinite_compl.mono fun t ht => ?_)
  have ht' : ∀ i, t - d i ≠ 0 := fun i h => ht ⟨i, (sub_eq_zero.1 h).symm⟩
  let _ : Invertible fun i => t - d i :=
    ⟨fun i => (t - d i)⁻¹, by ext i; simp [ht' i], by ext i; simp [ht' i]⟩
  have hM : Matrix.scalar (Fin m ⊕ Fin 1) t - Matrix.fromBlocks (Matrix.diagonal d)
      (Matrix.of fun i (_ : Fin 1) => b i) (Matrix.of fun (_ : Fin 1) j => b j)
      (Matrix.of fun _ _ => c) = Matrix.fromBlocks (Matrix.diagonal fun i => t - d i)
      (Matrix.of fun i (_ : Fin 1) => -b i) (Matrix.of fun (_ : Fin 1) j => -b j)
      (Matrix.of fun _ _ => t - c) := by
    ext (i | i) (j | j)
    · by_cases h : i = j <;> simp [h]
    · simp
    · simp
    · simp [Subsingleton.elim i j]
  let _ := Matrix.diagonalInvertible fun i => t - d i
  simp only [Set.mem_ofPred_eq, Matrix.eval_charpoly, hM, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_diagonal_eq, Matrix.det_diagonal, Matrix.det_unique]
  have key : (∏ i, (t - d i)) * (t - c - ∑ j, b j * (t - d j)⁻¹ * b j) =
      (t - c) * ∏ i, (t - d i) - ∑ i, b i ^ 2 * ∏ k ∈ Finset.univ.erase i, (t - d k) := by
    rw [mul_sub, Finset.mul_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    field_simp [ht' j]
  have hinv : ∀ j, (⅟fun i => t - d i) j = (t - d j)⁻¹ := fun _ => rfl
  simpa [Matrix.mul_apply, Matrix.diagonal_apply, eval_prod, eval_finsetSum, hinv] using key

private theorem basisTransform_X_mul (B : ℕ → ℝ[X]) (r : ℝ[X]) :
    basisTransform B (X * r) = basisTransform (fun n => B (n + 1)) r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, basisTransform_add, basisTransform_add, hp, hq]
  | monomial n a => rw [X_mul_monomial, basisTransform_monomial, basisTransform_monomial]

private theorem basisTransform_add_mul (A E : ℕ → ℝ[X]) (L r : ℝ[X]) :
    basisTransform (fun n => A n + L * E n) r =
      basisTransform A r + L * basisTransform E r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [basisTransform_add, basisTransform_add, basisTransform_add, hp, hq]; ring
  | monomial n a => simp only [basisTransform_monomial]; ring

/-- The rows `D (n + 1) - (y + β) D n` have degree less than `n` (or are constant). -/
private theorem natDegree_affineOrderTwoDiv_succ_sub_le (β K : ℝ) (n : ℕ) :
    (affineOrderTwoDiv β K (n + 1) - (X + C β) * affineOrderTwoDiv β K n).natDegree ≤
      n - 1 := by
  rcases n with _ | n
  · simp
  have hD := affineOrderTwoDiv_isMonicOfDegree β K
  have h1 : (affineOrderTwoDiv β K (n + 1) - X * affineOrderTwoDiv β K n).natDegree ≤ n := by
    have hX := (isMonicOfDegree_X ℝ).mul (hD n)
    rw [show 1 + n = n + 1 by lia] at hX
    have := (hD (n + 1)).natDegree_sub_lt (by lia) hX
    lia
  rw [show affineOrderTwoDiv β K (n + 1 + 1) - (X + C β) * affineOrderTwoDiv β K (n + 1) =
      -C β * (affineOrderTwoDiv β K (n + 1) - X * affineOrderTwoDiv β K n) +
        C (β ^ 2 - K) * affineOrderTwoDiv β K n by
    rw [affineOrderTwoDiv_add_two]; simp only [map_sub, map_pow]; ring]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans ?_)
    ((natDegree_C_mul_le _ _).trans ?_))
  · simpa using h1
  · rw [(hD n).natDegree_eq]
    lia

/-- `F_p - (y + β) V_p` has degree at most `deg p - 2`. -/
theorem natDegree_affineOrderTwoF_sub_le (β K : ℝ) (p : ℝ[X]) :
    (affineOrderTwoF β K p - (X + C β) * affineOrderTwoV β K p).natDegree ≤
      p.natDegree - 2 := by
  have hF := congrArg (basisTransform (affineOrderTwoDiv β K)) (X_mul_divX_add p)
  rw [basisTransform_add, basisTransform_X_mul, basisTransform_C] at hF
  have hG : affineOrderTwoF β K p - (X + C β) * affineOrderTwoV β K p =
      basisTransform (fun n => affineOrderTwoDiv β K (n + 1) +
        -(X + C β) * affineOrderTwoDiv β K n) p.divX + C (p.coeff 0) := by
    rw [basisTransform_add_mul, affineOrderTwoF, affineOrderTwoV, ← hF]
    simp only [affineOrderTwoDiv_zero, mul_one]
    ring
  rw [hG]
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine basisTransform_natDegree_le_of_support fun n hn => ?_
  have hn' := le_natDegree_of_mem_supp n hn
  rw [natDegree_divX_eq_natDegree_tsub_one] at hn'
  rw [neg_mul, ← sub_eq_add_neg]
  exact (natDegree_affineOrderTwoDiv_succ_sub_le β K n).trans (by lia)

/-- The residue `γ = -F_p(r) / V_p'(r)` of `-U(p) / V_p` at a root `r` of `V_p`. -/
@[expose] def affineOrderTwoResidue (β K : ℝ) (p : ℝ[X]) (r : ℝ) : ℝ :=
  -(affineOrderTwoF β K p).eval r / (derivative (affineOrderTwoV β K p)).eval r

/-- **Partial fractions (issue #2187).** If `deg p ≤ m + 1` with `m ≥ 1` and
`V_p = ∏ j, (y - ξ j)` for distinct `ξ j`, then
`U(p) = (η y + β + s) V_p - ∑ j, γ j ∏ k ≠ j, (y - ξ k)` with
`γ j = -F_p(ξ j) / V_p'(ξ j)`. -/
theorem affineOrderTwoMap_eq_sub_sum_residue {β K : ℝ} (η s : ℝ) {p : ℝ[X]} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) (hm : 0 < m) {ξ : Fin m → ℝ} (hξ : Function.Injective ξ)
    (hV : affineOrderTwoV β K p = ∏ j, (X - C (ξ j))) :
    affineOrderTwoMap β K η s p = (C η * X + C (β + s)) * affineOrderTwoV β K p -
      ∑ j, C (affineOrderTwoResidue β K p (ξ j)) * ∏ k ∈ Finset.univ.erase j, (X - C (ξ k)) := by
  classical
  have hnode : ∀ j, (derivative (affineOrderTwoV β K p)).eval (ξ j) =
      ∏ k ∈ Finset.univ.erase j, (ξ j - ξ k) := fun j => by
    rw [hV, ← Lagrange.nodal_eq, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
      Lagrange.eval_nodal]
  have hnode0 : ∀ j, ∏ k ∈ Finset.univ.erase j, (ξ j - ξ k) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.2 fun k hk =>
      sub_ne_zero.2 (hξ.ne (Finset.ne_of_mem_erase hk).symm)
  have hsum : affineOrderTwoF β K p - (X + C β) * affineOrderTwoV β K p =
      -∑ j, C (affineOrderTwoResidue β K p (ξ j)) *
        ∏ k ∈ Finset.univ.erase j, (X - C (ξ k)) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := ξ)
      hξ.injOn ?_ fun j _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin, sub_neg_eq_add]
      refine (degree_le_natDegree).trans_lt (Nat.cast_lt.2 ?_)
      refine ((natDegree_add_le _ _).trans (max_le
        ((natDegree_affineOrderTwoF_sub_le β K p).trans (Nat.sub_le_sub_right hp 2)) ?_)).trans_lt
          (by lia : m + 1 - 2 < m)
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans ?_
      rw [← Lagrange.nodal_eq, Lagrange.natDegree_nodal,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      lia
    · have hVj : (affineOrderTwoV β K p).eval (ξ j) = 0 := by
        rw [hV, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [eval_sub, eval_mul, hVj, mul_zero, sub_zero, eval_neg, eval_finsetSum,
        Finset.sum_eq_single j]
      · rw [eval_mul, eval_C, eval_prod, affineOrderTwoResidue, hnode j]
        simp only [eval_sub, eval_X, eval_C]
        field_simp [hnode0 j]
      · intro i _ hij
        rw [eval_mul, eval_prod, Finset.prod_eq_zero
          (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp), mul_zero]
      · simp
  rw [affineOrderTwoMap_eq]
  simp only [map_sub, map_add, map_one]
  linear_combination hsum

/-- **Partial fractions, evaluated.** Under the hypotheses of
`affineOrderTwoMap_eq_sub_sum_residue`, at every point `y` with `V_p(y) ≠ 0`,
`U(p)(y) / V_p(y) = η y + β + s - ∑ j, γ j / (y - ξ j)`. -/
theorem affineOrderTwoMap_eval_div_eq {β K : ℝ} (η s : ℝ) {p : ℝ[X]} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) (hm : 0 < m) {ξ : Fin m → ℝ} (hξ : Function.Injective ξ)
    (hV : affineOrderTwoV β K p = ∏ j, (X - C (ξ j))) {y : ℝ}
    (hy : (affineOrderTwoV β K p).eval y ≠ 0) :
    (affineOrderTwoMap β K η s p).eval y / (affineOrderTwoV β K p).eval y =
      η * y + β + s - ∑ j, affineOrderTwoResidue β K p (ξ j) / (y - ξ j) := by
  classical
  have hVy : (affineOrderTwoV β K p).eval y = ∏ k, (y - ξ k) := by simp [hV, eval_prod]
  have hy' : ∀ j, y - ξ j ≠ 0 := fun j h =>
    hy (by rw [hVy]; exact Finset.prod_eq_zero (Finset.mem_univ j) h)
  have hterm : ∀ j, (affineOrderTwoResidue β K p (ξ j) * ∏ k ∈ Finset.univ.erase j, (y - ξ k)) /
      (affineOrderTwoV β K p).eval y = affineOrderTwoResidue β K p (ξ j) / (y - ξ j) := fun j => by
    rw [hVy, ← Finset.mul_prod_erase _ (fun k => y - ξ k) (Finset.mem_univ j)]
    exact mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun k _ => hy' k)
  have hsum : (∑ j, (C (affineOrderTwoResidue β K p (ξ j)) *
      ∏ k ∈ Finset.univ.erase j, (X - C (ξ k))).eval y) / (affineOrderTwoV β K p).eval y =
      ∑ j, affineOrderTwoResidue β K p (ξ j) / (y - ξ j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact hterm j
  rw [affineOrderTwoMap_eq_sub_sum_residue η s hp hm hξ hV, eval_sub, eval_mul, eval_finsetSum,
    sub_div, mul_div_cancel_right₀ _ hy, hsum]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- **Arrowhead representation, algebraic form.** Under the hypotheses of
`affineOrderTwoMap_eq_sub_sum_residue`, if `η ≠ 0` and `η * b j ^ 2 = γ j`, then
`U(p) = η det (y I - A)`, where `A` is the symmetric arrowhead matrix with diagonal
`ξ 0, ..., ξ (m - 1), -(β + s) / η` and last row and column `b`. -/
theorem affineOrderTwoMap_eq_C_mul_charpoly {β K η : ℝ} (s : ℝ) (hη : η ≠ 0) {p : ℝ[X]}
    {m : ℕ} (hp : p.natDegree ≤ m + 1) (hm : 0 < m) {ξ : Fin m → ℝ}
    (hξ : Function.Injective ξ) (hV : affineOrderTwoV β K p = ∏ j, (X - C (ξ j)))
    {b : Fin m → ℝ} (hb : ∀ j, η * b j ^ 2 = affineOrderTwoResidue β K p (ξ j)) :
    affineOrderTwoMap β K η s p = C η * (arrowheadMatrix ξ b (-(β + s) / η)).charpoly := by
  rw [affineOrderTwoMap_eq_sub_sum_residue η s hp hm hξ hV, charpoly_arrowheadMatrix, ← hV]
  have hc : C η * C (-(β + s) / η) = -C (β + s) := by
    rw [← C_mul, ← C_neg]
    congr 1
    field_simp
  have hs : ∑ j, C (affineOrderTwoResidue β K p (ξ j)) *
      ∏ k ∈ Finset.univ.erase j, (X - C (ξ k)) =
      C η * ∑ j, C (b j ^ 2) * ∏ k ∈ Finset.univ.erase j, (X - C (ξ k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hb, C_mul, mul_assoc]
  rw [hs]
  linear_combination affineOrderTwoV β K p * hc

/-- The roots of `V_p` for a monic input of degree `m + 1` with roots in the open disk
`|u + β| < √K`: listed increasingly as `ξ 0 < ... < ξ (m - 1)`, they lie in the interior of
`I`, `V_p = ∏ j, (y - ξ j)`, and every residue `γ j = -F_p(ξ j) / V_p'(ξ j)` is positive. -/
theorem affineOrderTwoV_exists_strictMono_roots {β K : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hpm : p.Monic) {m : ℕ} (hp : p.natDegree = m + 1)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K) :
    ∃ ξ : Fin m → ℝ, StrictMono ξ ∧ affineOrderTwoV β K p = ∏ j, (X - C (ξ j)) ∧
      ∀ j, ξ j ∈ Set.Ioo (-2 * β - 2 * √K) (-2 * β + 2 * √K) ∧
        0 < affineOrderTwoResidue β K p (ξ j) := by
  classical
  have hp0 : 0 < p.natDegree := by lia
  obtain ⟨hVm, hVd⟩ := affineOrderTwoV_monic β K hpm hp0
  rw [hp, Nat.add_sub_cancel] at hVd
  have hVs := affineOrderTwoV_splits hK fun z hz => (hroots z hz).le
  have hnd := (affineOrderTwoMap_strictInterl 0 hK one_pos hpm hp0 hroots).2.2.1.roots_nodup
  have hcard : (affineOrderTwoV β K p).roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hVd, splits_iff_card_roots.mp hVs]
  set ξ := (affineOrderTwoV β K p).roots.toFinset.orderEmbOfFin hcard
  have hmem : ∀ j, (affineOrderTwoV β K p).IsRoot (ξ j) := fun j =>
    isRoot_of_mem_roots (Multiset.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard j))
  have hval : Finset.univ.val.map ξ = (affineOrderTwoV β K p).roots := by
    have := congrArg Finset.val
      (Finset.map_orderEmbOfFin_univ (affineOrderTwoV β K p).roots.toFinset hcard)
    rwa [Finset.map_val, Multiset.toFinset_val, hnd.dedup] at this
  refine ⟨ξ, ξ.strictMono, ?_, fun j =>
    ⟨affineOrderTwoV_isRoot_mem_Ioo hK hp0 hroots (hmem j), ?_⟩⟩
  · conv_lhs => rw [hVs.eq_prod_roots_of_monic hVm, ← hval, Multiset.map_map]
    rfl
  · have h := affineOrderTwoF_eval_mul_derivative_neg hK hp0 hroots (hmem j)
    have hd : (derivative (affineOrderTwoV β K p)).eval (ξ j) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h
      exact lt_irrefl _ h
    have hsq : 0 < (derivative (affineOrderTwoV β K p)).eval (ξ j) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
    have : affineOrderTwoResidue β K p (ξ j) = -((affineOrderTwoF β K p).eval (ξ j) *
        (derivative (affineOrderTwoV β K p)).eval (ξ j)) /
          (derivative (affineOrderTwoV β K p)).eval (ξ j) ^ 2 := by
      rw [affineOrderTwoResidue]
      field_simp
    rw [this]
    exact div_pos (by linarith) hsq

/-- **Arrowhead representation (issue #2187).** Let `K > 0`, `η > 0`, and let `p` be monic of
degree `m + 1 ≥ 2` with roots in the open disk `|u + β| < √K`.  List the roots of `V_p`
increasingly as `ξ 0 < ... < ξ (m - 1)` (they lie in the interior of `I`) and put
`γ j = -F_p(ξ j) / V_p'(ξ j) > 0`.  Then for every `s`, `U(p) = η det (y I - A_s)`, where `A_s` is
the real symmetric arrowhead matrix with diagonal `ξ 0, ..., ξ (m - 1), -(β + s) / η` and
last row and column `√(γ j / η)`. -/
theorem affineOrderTwoMap_exists_arrowhead {β K η : ℝ} (hK : 0 < K) (hη : 0 < η) {p : ℝ[X]}
    (hpm : p.Monic) {m : ℕ} (hp : p.natDegree = m + 1) (hm : 0 < m)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K) :
    ∃ ξ : Fin m → ℝ, StrictMono ξ ∧ affineOrderTwoV β K p = ∏ j, (X - C (ξ j)) ∧
      (∀ j, ξ j ∈ Set.Ioo (-2 * β - 2 * √K) (-2 * β + 2 * √K) ∧
        0 < affineOrderTwoResidue β K p (ξ j)) ∧
      ∀ s, affineOrderTwoMap β K η s p = C η *
        (arrowheadMatrix ξ (fun j => √(affineOrderTwoResidue β K p (ξ j) / η))
          (-(β + s) / η)).charpoly := by
  obtain ⟨ξ, hξ, hV, hj⟩ := affineOrderTwoV_exists_strictMono_roots hK hpm hp hroots
  refine ⟨ξ, hξ, hV, hj, fun s => affineOrderTwoMap_eq_C_mul_charpoly s hη.ne' hp.le hm
    hξ.injective hV fun j => ?_⟩
  rw [Real.sq_sqrt (div_nonneg (hj j).2.le hη.le)]
  field_simp

private theorem strictInterl_C_mul {f g : ℝ[X]} (h : StrictInterl f g) {c : ℝ} (hc : c ≠ 0) :
    StrictInterl (C c * f) (C c * g) := by
  obtain ⟨⟨hf, hfs⟩, ⟨hg, hgs⟩, ss, rs, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨mul_ne_zero (C_ne_zero.2 hc) hf, hfs.C_mul c⟩,
    ⟨mul_ne_zero (C_ne_zero.2 hc) hg, hgs.C_mul c⟩, ss, rs, h1, h2,
    by rw [roots_C_mul _ hc, h3], by rw [roots_C_mul _ hc, h4], h5⟩

/-- **Monotonicity in `s` (issue #2187).** Under the hypotheses of
`affineOrderTwoMap_exists_arrowhead`, if `s ≤ s'` then the roots of `U_{s'}(p)` interlace
those of `U_s(p)` from the left: increasing `s` subtracts the positive semidefinite rank-one
matrix `((s' - s) / η) e eᵀ` from `A_s`, so the roots move down (Weyl interlacing). -/
theorem affineOrderTwoMap_strictInterl_of_le {β K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    {p : ℝ[X]} (hpm : p.Monic) (hp : 2 ≤ p.natDegree)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K) {s s' : ℝ} (hss : s ≤ s') :
    StrictInterl (affineOrderTwoMap β K η s' p) (affineOrderTwoMap β K η s p) := by
  obtain ⟨m, hm⟩ : ∃ m, p.natDegree = m + 1 := ⟨p.natDegree - 1, by lia⟩
  obtain ⟨ξ, -, -, -, hU⟩ := affineOrderTwoMap_exists_arrowhead hK hη hpm hm (by lia) hroots
  set b := fun j => √(affineOrderTwoResidue β K p (ξ j) / η)
  set v : Fin (m + 1) → ℝ := fun k =>
    Sum.elim 0 (fun _ => √((s' - s) / η)) (finSumFinEquiv.symm k)
  have hA : arrowheadMatrix ξ b (-(β + s) / η) =
      arrowheadMatrix ξ b (-(β + s') / η) + Matrix.vecMulVec v v := by
    have h0 := Real.mul_self_sqrt (div_nonneg (sub_nonneg.2 hss) hη.le)
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [arrowheadMatrix, v, Matrix.vecMulVec_apply, h0]
    ring
  have h := charpoly_strictInterl_add_vecMulVec (arrowheadMatrix_isHermitian ξ b (-(β + s') / η)) v
  rw [← hA] at h
  rw [hU s', hU s]
  exact strictInterl_C_mul h hη.ne'

/-- For `s ≠ s'` the outputs `U_s(p)` and `U_{s'}(p)` have no common real root, so the
weak interlacing of `affineOrderTwoMap_strictInterl_of_le` is strict. -/
theorem affineOrderTwoMap_not_isRoot_of_ne {β K η : ℝ} (hK : 0 < K) {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K)
    {s s' : ℝ} (hss : s ≠ s') {r : ℝ} (hr : (affineOrderTwoMap β K η s' p).IsRoot r) :
    ¬ (affineOrderTwoMap β K η s p).IsRoot r := by
  intro hr'
  rw [IsRoot.def, affineOrderTwoMap_eq] at hr hr'
  simp only [eval_add, eval_mul, eval_C, eval_X] at hr hr'
  have hV : (affineOrderTwoV β K p).IsRoot r := by
    have : (s' - s) * (affineOrderTwoV β K p).eval r = 0 := by linear_combination hr - hr'
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hss.symm)
  have h := affineOrderTwoF_eval_mul_derivative_neg hK hp hroots hV
  rw [hV.eq_zero, mul_zero, add_zero] at hr
  rw [hr, zero_mul] at h
  exact lt_irrefl _ h

end RealRooted
