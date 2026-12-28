module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderDeformation
import RealRooted.FiniteFreeAdditive.LeakeRyderDerivativePinching
import RealRooted.FiniteFreeAdditive.LeakeRyderExtremal
import RealRooted.FiniteFreeAdditive.LeakeRyderMatchedPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderPinching
import RealRooted.FiniteFreeAdditive.LeakeRyderRemainder
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.Derivative.Algebra
import RealRooted.Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import RealRooted.WagnerRightSum.Sign
import Mathlib.Tactic

/-!
# Derivative concavity and the derivative lemma for Leake--Ryder submodularity

This module proves two lemmas on the route to Leake--Ryder, *On the Further Structure of the
Finite Free Convolutions*, arXiv:1811.06382v1, Theorem 1.10 (RealRooted issue #2362). Neither
appears in the paper; they repair the gap in its proof of Theorem 4.8 at inputs of degree
below the ambient degree.

* **Derivative concavity.** For a split polynomial `F` of degree at least three,
  `λ₁(F) + λ₁(F'') ≤ 2 λ₁(F')`, where `λ₁` is the largest root. The proof maximizes the
  defect over root vectors in a cube. At a maximizer with two distinct roots below a top
  root, the derivative analogue of Proposition 4.4 pinches them without moving `λ₁(F')`,
  and the induction hypothesis for the remainder shows that `λ₁(F'')` increases. The only
  other maximizers are two-point root sets, where the defect vanishes.
* **Derivative lemma.** For split `q`, `r` of degree `n ≥ 2`,
  `λ₁((q ⊞ₙ r)') + λ₁(r) ≤ λ₁(q ⊞ₙ r) + λ₁(r')`. The proof maximizes the defect over root
  vectors of `q`. Pinching `q` with kernel `r` (Proposition 4.4) and lowering the ambient
  degree of the remainder reduces it to the induction hypothesis and derivative concavity.
-/

public section

open Polynomial Set

namespace RealRooted

/-! ### Polynomial helpers -/

/-- The largest root of a split nonconstant polynomial is a zero. -/
private theorem eval_largestRoot_eq_zero {p : ℝ[X]} (hs : p.Splits) (hdeg : 0 < p.natDegree) :
    p.eval (largestRoot p) = 0 :=
  (isRoot_of_mem_roots (largestRoot_mem_roots hs hdeg)).eq_zero

/-- A positive-leading split nonconstant polynomial which is negative at `t` has its largest
root above `t`. -/
private theorem lt_largestRoot_of_eval_neg {p : ℝ[X]} (hs : p.Splits)
    (hpos : HasPosLeadingCoeff p) (hdeg : 0 < p.natDegree) {t : ℝ} (ht : p.eval t < 0) :
    t < largestRoot p := by
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with hlt | heq
  · exact lt_asymm (eval_pos_of_largestRoot_lt hs hpos hlt) ht
  · rw [← heq, eval_largestRoot_eq_zero hs hdeg] at ht
    exact lt_irrefl _ ht

/-- A positive-leading split polynomial is positive at every point above its roots, including
the constant case. -/
private theorem eval_pos_of_roots_lt {p : ℝ[X]} (hs : p.Splits) (hpos : HasPosLeadingCoeff p)
    {t : ℝ} (hlt : ∀ s ∈ p.roots, s < t) : 0 < p.eval t :=
  eval_pos_of_all_roots_lt hpos.ne_zero hs hpos hlt

/-- A polynomial of degree zero has no roots. -/
private theorem forall_roots_lt_of_natDegree_eq_zero {p : ℝ[X]} (hp : p.natDegree = 0)
    (t : ℝ) : ∀ s ∈ p.roots, s < t := by
  intro s hs
  rw [eq_C_of_natDegree_eq_zero hp, roots_C] at hs
  exact absurd hs (Multiset.notMem_zero s)

/-- A nonzero split polynomial is a nonzero constant times a monic split polynomial. -/
private theorem exists_C_mul_monic {F : ℝ[X]} (hF : F ≠ 0) (hs : F.Splits) :
    ∃ c F₀, c ≠ 0 ∧ F₀.Monic ∧ F₀.Splits ∧ F₀.natDegree = F.natDegree ∧ F = C c * F₀ := by
  have hc := leadingCoeff_ne_zero.mpr hF
  refine ⟨F.leadingCoeff, C F.leadingCoeff⁻¹ * F, hc,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc), hs.C_mul _,
    natDegree_C_mul (inv_ne_zero hc), ?_⟩
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

/-- Coefficientwise continuity passes to derivatives. -/
private theorem continuous_coeff_derivative {B : Type*} [TopologicalSpace B] {F : B → ℝ[X]}
    (hF : ∀ i, Continuous fun x => (F x).coeff i) (i : ℕ) :
    Continuous fun x => (derivative (F x)).coeff i := by
  simp only [coeff_derivative]
  exact (hF _).mul continuous_const

/-! ### Root vectors -/

/-- The product over a root vector is monic, split, and of the expected degree. -/
private theorem prod_X_sub_C_props {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, (X - C (x i))).Monic ∧ (∏ i, (X - C (x i))).Splits ∧
      (∏ i, (X - C (x i))).natDegree = n := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i),
    Splits.prod fun i _ => Splits.X_sub_C (x i), ?_⟩
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)]
  simp

/-- Every selected coordinate of a root vector is a zero of the partial product. -/
private theorem eval_prod_X_sub_C_coord {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∈ s) : (∏ k ∈ s, (X - C (x k))).eval (x i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

/-- Some coordinate of a nonempty root vector is the largest root of its product. -/
private theorem exists_coord_eq_largestRoot {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ k, x k = largestRoot (∏ i, (X - C (x i))) := by
  obtain ⟨-, hs, hd⟩ := prod_X_sub_C_props x
  have h := eval_largestRoot_eq_zero hs (by rw [hd]; exact hn)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨k, -, hk⟩ := h
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
  exact ⟨k, hk.symm⟩

/-- Every coordinate of a root vector is at most the largest root of its product. -/
private theorem coord_le_largestRoot {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ largestRoot (∏ k, (X - C (x k))) :=
  le_largestRoot ((mem_roots (prod_X_sub_C_props x).1.ne_zero).mpr
    (eval_prod_X_sub_C_coord x _ (Finset.mem_univ i)))

/-- Every root vector lies in a root cube. -/
private theorem mem_rootCube_sum_abs {n : ℕ} (x : Fin n → ℝ) :
    x ∈ LeakeRyder.rootCube n (∑ i, |x i|) := by
  refine LeakeRyder.mem_rootCube.mpr fun i => abs_le.mp ?_
  exact Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
    (Finset.mem_univ i)

/-- The cofactor left after removing two distinct coordinates of a root vector. -/
private theorem pinch_cofactor_props {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    HasPosLeadingCoeff (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (x k))) ∧
      (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (x k))).Splits ∧
      (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (x k))).natDegree = n - 2 := by
  refine ⟨hasPosLeadingCoeff_of_monic (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (x k)),
    Splits.prod fun k _ => Splits.X_sub_C (x k), ?_⟩
  rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C (x k)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  lia

/-! ### Derivative concavity -/

/-- The largest root of `(X - C w) ^ j * (C α * X - C β)` with `α > 0` and `w ≤ β / α`. -/
private theorem largestRoot_X_sub_C_pow_mul_linear {w α β : ℝ} (j : ℕ) (hα : 0 < α)
    (hw : w * α ≤ β) : largestRoot ((X - C w) ^ j * (C α * X - C β)) = β / α := by
  have hlin : C α * X - C β = C α * (X - C (β / α)) := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα.ne']
  have hws : w ≤ β / α := (le_div_iff₀ hα).mpr hw
  rw [hlin]
  have hne : (X - C w) ^ j * (C α * (X - C (β / α))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero w))
      (mul_ne_zero (C_ne_zero.mpr hα.ne') (X_sub_C_ne_zero _))
  have hroot : β / α ∈ ((X - C w) ^ j * (C α * (X - C (β / α)))).roots :=
    (mem_roots hne).mpr (by simp)
  refine le_antisymm ?_ (le_largestRoot hroot)
  have hz := (mem_roots hne).mp
    (isGreatest_largestRoot fun h0 => Multiset.notMem_zero _ (h0 ▸ hroot)).1
  simp only [IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · linarith [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)]
  · rcases mul_eq_zero.mp hz with hz | hz
    · exact absurd hz hα.ne'
    · linarith [sub_eq_zero.mp hz]

/-- Derivative concavity is an equality for the two-point root sets
`(X - C u) * (X - C w) ^ (m - 1)` with `w ≤ u`. -/
private theorem concavity_two_point {m : ℕ} (hm : 3 ≤ m) {u w : ℝ} (hwu : w ≤ u) :
    largestRoot ((X - C u) * (X - C w) ^ (m - 1)) +
        largestRoot (derivative (derivative ((X - C u) * (X - C w) ^ (m - 1)))) ≤
      2 * largestRoot (derivative ((X - C u) * (X - C w) ^ (m - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by lia⟩
  rw [show k + 3 - 1 = k + 2 by lia]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk2 : k + 2 - 1 = k + 1 := by lia
  have h0 : (X - C u) * (X - C w) ^ (k + 2) = (X - C w) ^ (k + 2) * (C 1 * X - C u) := by
    rw [C_1, one_mul, mul_comm]
  have h1 : derivative ((X - C u) * (X - C w) ^ (k + 2)) =
      (X - C w) ^ (k + 1) * (C ((k : ℝ) + 3) * X - C (w + ((k : ℝ) + 2) * u)) := by
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, hk2,
      map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_ofNat, map_ofNat]
    ring
  have h2 : derivative ((X - C w) ^ (k + 1) * (C ((k : ℝ) + 3) * X - C (w + ((k : ℝ) + 2) * u))) =
      (X - C w) ^ k * (C (((k : ℝ) + 2) * ((k : ℝ) + 3)) * X -
        C (((k : ℝ) + 2) * (2 * w + ((k : ℝ) + 1) * u))) := by
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      Nat.add_sub_cancel]
    simp only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_one, map_ofNat, map_one]
    ring
  have hd1 : 0 ≤ ((k : ℝ) + 2) * (u - w) := mul_nonneg (by positivity) (sub_nonneg.mpr hwu)
  have hd2 : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * (u - w) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hwu)
  rw [h1, h2, h0, largestRoot_X_sub_C_pow_mul_linear _ one_pos (by linarith),
    largestRoot_X_sub_C_pow_mul_linear _ (by positivity) (by nlinarith),
    largestRoot_X_sub_C_pow_mul_linear _ (by positivity) (by nlinarith)]
  refine le_of_eq ?_
  field_simp
  ring

/-- The extremal step for derivative concavity on monic polynomials given by root vectors,
assuming concavity in degree `m - 1` when `m ≥ 4`. -/
private theorem concavity_prod {m : ℕ} (hm : 3 ≤ m)
    (ih : 4 ≤ m → ∀ G : ℝ[X], G.Splits → G.natDegree = m - 1 →
      largestRoot G + largestRoot (derivative (derivative G)) ≤
        2 * largestRoot (derivative G))
    (x : Fin m → ℝ) :
    largestRoot (∏ i, (X - C (x i))) +
        largestRoot (derivative (derivative (∏ i, (X - C (x i))))) ≤
      2 * largestRoot (derivative (∏ i, (X - C (x i)))) := by
  let Φ : (Fin m → ℝ) → ℝ := fun y => largestRoot (∏ i, (X - C (y i))) +
    largestRoot (derivative (derivative (∏ i, (X - C (y i))))) -
      2 * largestRoot (derivative (∏ i, (X - C (y i))))
  suffices hΦ : Φ x ≤ 0 by
    simp only [Φ] at hΦ
    linarith
  have hcoeff := fun i => continuous_coeff_prod_X_sub_C (n := m) i
  have hcont : Continuous Φ := by
    have h0 := continuous_largestRoot_of_natDegree_eq
      (F := fun y : Fin m → ℝ => ∏ i, (X - C (y i))) (d := m) (by lia)
      (fun i _ => hcoeff i) (fun y => (prod_X_sub_C_props y).2.2)
      (fun y => (prod_X_sub_C_props y).2.1)
    have h1 := continuous_largestRoot_of_natDegree_eq
      (F := fun y : Fin m → ℝ => derivative (∏ i, (X - C (y i)))) (d := m - 1) (by lia)
      (fun i _ => continuous_coeff_derivative hcoeff i)
      (fun y => by rw [natDegree_derivative, (prod_X_sub_C_props y).2.2])
      (fun y => (prod_X_sub_C_props y).2.1.derivative)
    have h2 := continuous_largestRoot_of_natDegree_eq
      (F := fun y : Fin m → ℝ => derivative (derivative (∏ i, (X - C (y i))))) (d := m - 2)
      (by lia) (fun i _ => continuous_coeff_derivative (continuous_coeff_derivative hcoeff) i)
      (fun y => by rw [natDegree_derivative, natDegree_derivative, (prod_X_sub_C_props y).2.2]; lia)
      (fun y => (prod_X_sub_C_props y).2.1.derivative.derivative)
    exact (h0.add h2).sub (continuous_const.mul h1)
  refine LeakeRyder.nonpos_of_forall_improve Φ hcont.continuousOn ?_ x (mem_rootCube_sum_abs x)
  intro y hy hpos
  simp only [Φ] at hpos ⊢
  obtain ⟨-, hsplit, hdeg⟩ := prod_X_sub_C_props y
  obtain ⟨k, hk⟩ := exists_coord_eq_largestRoot (by lia : 0 < m) y
  by_cases hex : ∃ i j, i ≠ k ∧ j ≠ k ∧ y i < y j
  swap
  · exfalso
    push Not at hex
    obtain ⟨i₀, hi₀⟩ : (Finset.univ.erase k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin]
      lia
    have hi₀k := Finset.ne_of_mem_erase hi₀
    have hconst : ∀ i ∈ Finset.univ.erase k, X - C (y i) = X - C (y i₀) := fun i hi => by
      rw [le_antisymm (hex i₀ i hi₀k (Finset.ne_of_mem_erase hi))
        (hex i i₀ (Finset.ne_of_mem_erase hi) hi₀k)]
    have hF : ∏ i, (X - C (y i)) = (X - C (y k)) * (X - C (y i₀)) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_eq_pow_card hconst,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have h2 := concavity_two_point hm ((coord_le_largestRoot y i₀).trans_eq hk.symm)
    rw [← hF] at h2
    linarith
  obtain ⟨i, j, hik, hjk, hij⟩ := hex
  have hne : i ≠ j := ne_of_apply_ne y hij.ne
  obtain ⟨hhpos, hhs, hhdeg⟩ := pinch_cofactor_props y hne
  have hF := LeakeRyder.prod_X_sub_C_eq_pinch y hne
  have hupd := LeakeRyder.prod_X_sub_C_update_update y hne
  have hkmem : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  have hhu := eval_prod_X_sub_C_coord y _ hkmem
  set h := ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (y k)) with hh_def
  obtain ⟨μ, hμ, hD1, hD2⟩ :=
    LeakeRyder.exists_derivative_pinching_largestRoots_eq hhpos hhs (by lia) hij
  have hμ' : y i + y j < 2 * μ := by linarith [hμ.1]
  refine ⟨Function.update (Function.update y i μ) j μ,
    LeakeRyder.update_update_mem_rootCube hy i j ?_, ?_⟩
  · exact ⟨by linarith [(LeakeRyder.mem_rootCube.mp hy i).1, hμ.1],
      by linarith [(LeakeRyder.mem_rootCube.mp hy j).2, hμ.2]⟩
  rw [hupd μ]
  rw [hF] at hpos hk hsplit hdeg ⊢
  -- The pinched polynomial `(X - C μ) ^ 2 * h`.
  have hFt_ne : (X - C μ) ^ 2 * h ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero μ)) hhpos.ne_zero
  have hFt_deg : ((X - C μ) ^ 2 * h).natDegree = m := by
    rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero μ)) hhpos.ne_zero, natDegree_pow,
      natDegree_X_sub_C, hhdeg]
    lia
  have hFt_s : ((X - C μ) ^ 2 * h).Splits := ((Splits.X_sub_C μ).pow 2).mul hhs
  have hFt_pos : HasPosLeadingCoeff ((X - C μ) ^ 2 * h) := by
    change 0 < _
    rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X_sub_C, one_pow, one_mul]
    exact hhpos
  have hu_Ft : y k ≤ largestRoot ((X - C μ) ^ 2 * h) :=
    le_largestRoot ((mem_roots hFt_ne).mpr (by simp [hhu]))
  -- The remainder `D`.
  obtain ⟨hDne, hDs, hDdeg⟩ :=
    LeakeRyder.pinching_difference_ne_zero_splits_natDegree hhpos.ne_zero hhs hμ'
  have hDpos := LeakeRyder.hasPosLeadingCoeff_pinching_difference hhpos hμ'
  have hT := eval_largestRoot_eq_zero hsplit.derivative.derivative
    (by rw [natDegree_derivative, natDegree_derivative, hdeg]; lia)
  have hD2pos : HasPosLeadingCoeff (derivative (derivative
      ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h))) :=
    (hDpos.derivative (by lia)).derivative (by rw [natDegree_derivative, hDdeg]; lia)
  have hroots : ∀ t ∈ (derivative (derivative
      ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h))).roots,
      t < largestRoot (derivative (derivative ((X - C (y i)) * (X - C (y j)) * h))) := by
    by_cases hm4 : 4 ≤ m
    · have hu_D : y k ≤
          largestRoot ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) :=
        le_largestRoot ((mem_roots hDne).mpr (by simp [hhu]))
      have hih := ih hm4 _ hDs (by rw [hDdeg]; lia)
      rw [hD2] at hih
      intro t ht
      exact (le_largestRoot ht).trans_lt (by linarith)
    · exact forall_roots_lt_of_natDegree_eq_zero
        (by rw [natDegree_derivative, natDegree_derivative, hDdeg]; lia) _
  have hDT := eval_pos_of_roots_lt hDs.derivative.derivative hD2pos hroots
  have key : derivative (derivative ((X - C μ) ^ 2 * h)) =
      derivative (derivative ((X - C (y i)) * (X - C (y j)) * h)) -
        derivative (derivative ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h)) := by
    simp only [derivative_sub]
    ring
  have hFtT : (derivative (derivative ((X - C μ) ^ 2 * h))).eval
      (largestRoot (derivative (derivative ((X - C (y i)) * (X - C (y j)) * h)))) < 0 := by
    rw [key, eval_sub, hT]
    linarith
  have hlt := lt_largestRoot_of_eval_neg hFt_s.derivative.derivative
    ((hFt_pos.derivative (by lia)).derivative (by rw [natDegree_derivative, hFt_deg]; lia))
    (by rw [natDegree_derivative, natDegree_derivative, hFt_deg]; lia) hFtT
  linarith

/-- Concavity in degree `m`, assuming it in degree `m - 1` when `m ≥ 4`. -/
private theorem concavity_of_ih {m : ℕ} (hm : 3 ≤ m)
    (ih : 4 ≤ m → ∀ G : ℝ[X], G.Splits → G.natDegree = m - 1 →
      largestRoot G + largestRoot (derivative (derivative G)) ≤
        2 * largestRoot (derivative G))
    {G : ℝ[X]} (hG : G.Splits) (hGd : G.natDegree = m) :
    largestRoot G + largestRoot (derivative (derivative G)) ≤
      2 * largestRoot (derivative G) := by
  obtain ⟨c, F₀, hc, hm₀, hs₀, hd₀, rfl⟩ :=
    exists_C_mul_monic (ne_zero_of_natDegree_gt (n := 0) (by lia)) hG
  simp only [derivative_C_mul, largestRoot_C_mul _ hc]
  obtain ⟨x, hx, -⟩ := exists_eq_prod_X_sub_C hm₀ hs₀
  have hF₀ : F₀.natDegree = m := hd₀.trans hGd
  subst hF₀
  have key := concavity_prod hm ih x
  rwa [← hx] at key

/-- **Derivative concavity.** For a split polynomial of degree at least three,
`λ₁(F) + λ₁(F'') ≤ 2 λ₁(F')`. This lemma is not in Leake--Ryder, arXiv:1811.06382v1; it is the
special case `p = q = X ^ (n - 1)` of their Corollary 4.9, needed to repair the proof of
Theorem 4.8. -/
theorem largestRoot_add_largestRoot_derivative_derivative_le {F : ℝ[X]} (hF : F.Splits)
    (hdeg : 3 ≤ F.natDegree) :
    largestRoot F + largestRoot (derivative (derivative F)) ≤
      2 * largestRoot (derivative F) := by
  suffices key : ∀ m, 3 ≤ m → ∀ G : ℝ[X], G.Splits → G.natDegree = m →
      largestRoot G + largestRoot (derivative (derivative G)) ≤
        2 * largestRoot (derivative G) from key _ hdeg F hF rfl
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun G hG hGd => concavity_of_ih le_rfl (fun h => absurd h (by norm_num)) hG hGd
  | succ m hm ih =>
    exact fun G hG hGd =>
      concavity_of_ih (by lia) (fun _ G' hG' hGd' => ih G' hG' (by lia)) hG hGd

/-! ### The derivative lemma -/

/-- The extremal step for the derivative lemma, for a monic kernel and an input given by a root
vector, assuming the lemma in ambient degree `n - 1` when `n ≥ 3`. -/
private theorem derivative_lemma_prod {n : ℕ} (hn : 2 ≤ n)
    (ih : 3 ≤ n → ∀ q r : ℝ[X], q.Splits → r.Splits → q.natDegree = n - 1 →
      r.natDegree = n - 1 →
      largestRoot (derivative (finiteFreeAdditiveConvolution (n - 1) q r)) + largestRoot r ≤
        largestRoot (finiteFreeAdditiveConvolution (n - 1) q r) + largestRoot (derivative r))
    {r : ℝ[X]} (hr : r.Monic) (hrs : r.Splits) (hrn : r.natDegree = n) (x : Fin n → ℝ) :
    largestRoot (derivative (finiteFreeAdditiveConvolution n (∏ i, (X - C (x i))) r)) +
        largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n (∏ i, (X - C (x i))) r) +
        largestRoot (derivative r) := by
  let Φ : (Fin n → ℝ) → ℝ := fun y =>
    largestRoot (derivative (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r)) -
      largestRoot (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r) +
        largestRoot r - largestRoot (derivative r)
  suffices hΦ : Φ x ≤ 0 by
    simp only [Φ] at hΦ
    linarith
  have hKdeg : ∀ y : Fin n → ℝ,
      (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r).natDegree = n := fun y => by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq (prod_X_sub_C_props y).2.2.le
      (prod_X_sub_C_props y).1.ne_zero hr hrn, (prod_X_sub_C_props y).2.2]
  have hKs : ∀ y : Fin n → ℝ,
      (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r).Splits := fun y =>
    splits_finiteFreeAdditiveConvolution n (prod_X_sub_C_props y).2.1 hrs
      (prod_X_sub_C_props y).2.2.le hrn.le
  have hcoeff : ∀ j, Continuous fun y : Fin n → ℝ =>
      (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r).coeff j :=
    continuous_coeff_finiteFreeAdditiveConvolution n
      (fun i _ => continuous_coeff_prod_X_sub_C i) (fun i _ => continuous_const)
  have hcont : Continuous Φ := by
    have h0 := continuous_largestRoot_of_natDegree_eq
      (F := fun y : Fin n → ℝ => finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r)
      (d := n) (by lia) (fun i _ => hcoeff i) hKdeg hKs
    have h1 := continuous_largestRoot_of_natDegree_eq
      (F := fun y : Fin n → ℝ =>
        derivative (finiteFreeAdditiveConvolution n (∏ i, (X - C (y i))) r))
      (d := n - 1) (by lia) (fun i _ => continuous_coeff_derivative hcoeff i)
      (fun y => by rw [natDegree_derivative, hKdeg y]) (fun y => (hKs y).derivative)
    exact ((h1.sub h0).add continuous_const).sub continuous_const
  refine LeakeRyder.nonpos_of_forall_improve Φ hcont.continuousOn ?_ x (mem_rootCube_sum_abs x)
  intro y hy hpos
  simp only [Φ] at hpos ⊢
  by_cases hex : ∃ i j, y i < y j
  swap
  · exfalso
    push Not at hex
    have hc : ∀ i, y i = y ⟨0, by lia⟩ := fun i => le_antisymm (hex _ _) (hex _ _)
    have hr0 : r.roots ≠ 0 := roots_ne_zero_of_splits_of_natDegree_pos hrs (by lia)
    have hr'0 : (derivative r).roots ≠ 0 := roots_ne_zero_of_splits_of_natDegree_pos
      hrs.derivative (by rw [natDegree_derivative, hrn]; lia)
    rw [LeakeRyder.prod_X_sub_C_eq_pow_of_forall_eq y _ hc,
      finiteFreeAdditiveConvolution_X_sub_C_pow_left n _ hrn.le, derivative_comp,
      derivative_X_sub_C, one_mul, largestRoot_comp_X_sub_C hr0,
      largestRoot_comp_X_sub_C hr'0] at hpos
    linarith
  obtain ⟨i, j, hij⟩ := hex
  have hne : i ≠ j := ne_of_apply_ne y hij.ne
  obtain ⟨hhpos, hhs, hhdeg⟩ := pinch_cofactor_props y hne
  have hF := LeakeRyder.prod_X_sub_C_eq_pinch y hne
  have hupd := LeakeRyder.prod_X_sub_C_update_update y hne
  have hKd := hKdeg y
  have hKsy := hKs y
  set h := ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (y k)) with hh_def
  have hhn : h.natDegree + 2 ≤ n := by rw [hhdeg]; lia
  obtain ⟨μ, hμ, hE1, hE2⟩ :=
    LeakeRyder.exists_pinching_largestRoots_eq hhpos hhs hr hrs hrn hhn hij
  have hμ' : y i + y j < 2 * μ := by linarith [hμ.1]
  refine ⟨Function.update (Function.update y i μ) j μ,
    LeakeRyder.update_update_mem_rootCube hy i j ?_, ?_⟩
  · exact ⟨by linarith [(LeakeRyder.mem_rootCube.mp hy i).1, hμ.1],
      by linarith [(LeakeRyder.mem_rootCube.mp hy j).2, hμ.2]⟩
  rw [hupd μ]
  rw [hF] at hpos hKd hKsy ⊢
  have hT := eval_largestRoot_eq_zero hKsy.derivative (by rw [natDegree_derivative, hKd]; lia)
  -- The pinched input `(X - C μ) ^ 2 * h`.
  have hqt_ne : (X - C μ) ^ 2 * h ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero μ)) hhpos.ne_zero
  have hqt_deg : ((X - C μ) ^ 2 * h).natDegree = n := by
    rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero μ)) hhpos.ne_zero, natDegree_pow,
      natDegree_X_sub_C, hhdeg]
    lia
  have hqt_pos : HasPosLeadingCoeff ((X - C μ) ^ 2 * h) := by
    change 0 < _
    rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X_sub_C, one_pow, one_mul]
    exact hhpos
  have hKt_deg : (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r).natDegree = n := by
    rw [natDegree_finiteFreeAdditiveConvolution_right_eq hqt_deg.le hqt_ne hr hrn, hqt_deg]
  have hKt_s : (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r).Splits :=
    splits_finiteFreeAdditiveConvolution n (((Splits.X_sub_C μ).pow 2).mul hhs) hrs
      hqt_deg.le hrn.le
  have hKt_pos : HasPosLeadingCoeff (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) := by
    change 0 < _
    rw [leadingCoeff_finiteFreeAdditiveConvolution_right hqt_deg.le hqt_ne hr hrn]
    exact hqt_pos
  -- The remainder convolution.
  obtain ⟨hDpos, hDs, hDdeg⟩ :=
    LeakeRyder.convolution_pinching_difference_properties hhpos hhs hr hrs hrn hhn hμ'
  have hD1pos := hDpos.derivative (by rw [hDdeg]; lia)
  have hroots : ∀ t ∈ (derivative (finiteFreeAdditiveConvolution n
      ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) r)).roots,
      t < largestRoot (derivative (finiteFreeAdditiveConvolution n
        ((X - C (y i)) * (X - C (y j)) * h) r)) := by
    by_cases hn3 : 3 ≤ n
    · obtain ⟨-, hqds, hqddeg⟩ :=
        LeakeRyder.pinching_difference_ne_zero_splits_natDegree hhpos.ne_zero hhs hμ'
      have hamb := finiteFreeAdditiveConvolution_eq_pred (by lia : 1 ≤ n)
        (p := (X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h)
        (by rw [hqddeg, hhdeg]; lia) r
      have hninv : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (by lia : n ≠ 0))
      have hih := ih hn3 _ (derivative r) hqds hrs.derivative (by rw [hqddeg, hhdeg]; lia)
        (by rw [natDegree_derivative, hrn])
      have hC := largestRoot_add_largestRoot_derivative_derivative_le hrs (by rw [hrn]; exact hn3)
      have hL0 : largestRoot (finiteFreeAdditiveConvolution n
          ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) r) =
          largestRoot (finiteFreeAdditiveConvolution (n - 1)
            ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) (derivative r)) := by
        rw [hamb, largestRoot_C_mul _ hninv]
      have hL1 : largestRoot (derivative (finiteFreeAdditiveConvolution n
          ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) r)) =
          largestRoot (derivative (finiteFreeAdditiveConvolution (n - 1)
            ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) (derivative r))) := by
        rw [hamb, derivative_C_mul, largestRoot_C_mul _ hninv]
      intro t ht
      exact (le_largestRoot ht).trans_lt (by linarith)
    · exact forall_roots_lt_of_natDegree_eq_zero
        (by rw [natDegree_derivative, hDdeg, hhdeg]; lia) _
  have hDT := eval_pos_of_roots_lt hDs.derivative hD1pos hroots
  have key : derivative (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r) =
      derivative (finiteFreeAdditiveConvolution n ((X - C (y i)) * (X - C (y j)) * h) r) -
        derivative (finiteFreeAdditiveConvolution n
          ((X - C (y i)) * (X - C (y j)) * h - (X - C μ) ^ 2 * h) r) := by
    rw [finiteFreeAdditiveConvolution_sub_left, derivative_sub]
    ring
  have hKtT : (derivative (finiteFreeAdditiveConvolution n ((X - C μ) ^ 2 * h) r)).eval
      (largestRoot (derivative (finiteFreeAdditiveConvolution n
        ((X - C (y i)) * (X - C (y j)) * h) r))) < 0 := by
    rw [key, eval_sub, hT]
    linarith
  have hlt := lt_largestRoot_of_eval_neg hKt_s.derivative
    (hKt_pos.derivative (by rw [hKt_deg]; lia)) (by rw [natDegree_derivative, hKt_deg]; lia)
    hKtT
  linarith

/-- The derivative lemma in ambient degree `n`, assuming it in ambient degree `n - 1` when
`n ≥ 3`. -/
private theorem derivative_lemma_of_ih {n : ℕ} (hn : 2 ≤ n)
    (ih : 3 ≤ n → ∀ q r : ℝ[X], q.Splits → r.Splits → q.natDegree = n - 1 →
      r.natDegree = n - 1 →
      largestRoot (derivative (finiteFreeAdditiveConvolution (n - 1) q r)) + largestRoot r ≤
        largestRoot (finiteFreeAdditiveConvolution (n - 1) q r) + largestRoot (derivative r))
    {q r : ℝ[X]} (hqs : q.Splits) (hrs : r.Splits) (hqn : q.natDegree = n)
    (hrn : r.natDegree = n) :
    largestRoot (derivative (finiteFreeAdditiveConvolution n q r)) + largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n q r) + largestRoot (derivative r) := by
  obtain ⟨c, q₀, hc, hqm, hq₀s, hq₀d, rfl⟩ :=
    exists_C_mul_monic (ne_zero_of_natDegree_gt (n := 0) (by lia)) hqs
  obtain ⟨d, r₀, hd, hrm, hr₀s, hr₀d, rfl⟩ :=
    exists_C_mul_monic (ne_zero_of_natDegree_gt (n := 0) (by lia)) hrs
  simp only [finiteFreeAdditiveConvolution_C_mul_left, finiteFreeAdditiveConvolution_C_mul_right,
    derivative_C_mul, largestRoot_C_mul _ hc, largestRoot_C_mul _ hd]
  obtain ⟨x, hx, -⟩ := exists_eq_prod_X_sub_C hqm hq₀s
  have hq₀n : q₀.natDegree = n := hq₀d.trans hqn
  subst hq₀n
  have key := derivative_lemma_prod hn ih hrm hr₀s (hr₀d.trans hrn) x
  rwa [← hx] at key

/-- **Derivative lemma.** For split `q` and `r` of degree `n ≥ 2`,
`λ₁((q ⊞ₙ r)') + λ₁(r) ≤ λ₁(q ⊞ₙ r) + λ₁(r')`. This lemma is not in Leake--Ryder,
arXiv:1811.06382v1; it bounds the degenerate inputs `(X - C c) ^ k` with `k < n` which their
proof of Theorem 4.8 omits, and it is the inductive step of the repaired proof of
Theorem 1.10. -/
theorem largestRoot_derivative_finiteFreeAdditiveConvolution_add_le {n : ℕ} (hn : 2 ≤ n)
    {q r : ℝ[X]} (hqs : q.Splits) (hrs : r.Splits) (hqn : q.natDegree = n)
    (hrn : r.natDegree = n) :
    largestRoot (derivative (finiteFreeAdditiveConvolution n q r)) + largestRoot r ≤
      largestRoot (finiteFreeAdditiveConvolution n q r) + largestRoot (derivative r) := by
  suffices key : ∀ N, 2 ≤ N → ∀ q r : ℝ[X], q.Splits → r.Splits → q.natDegree = N →
      r.natDegree = N →
      largestRoot (derivative (finiteFreeAdditiveConvolution N q r)) + largestRoot r ≤
        largestRoot (finiteFreeAdditiveConvolution N q r) + largestRoot (derivative r) from
    key n hn q r hqs hrs hqn hrn
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    exact fun q r hq hr hqd hrd =>
      derivative_lemma_of_ih le_rfl (fun h => absurd h (by norm_num)) hq hr hqd hrd
  | succ N hN ih =>
    exact fun q r hq hr hqd hrd => derivative_lemma_of_ih (by lia)
      (fun _ q' r' hq' hr' hqd' hrd' => by
        simpa only [Nat.add_sub_cancel] using ih q' r' hq' hr' (by lia) (by lia))
      hq hr hqd hrd

end RealRooted
