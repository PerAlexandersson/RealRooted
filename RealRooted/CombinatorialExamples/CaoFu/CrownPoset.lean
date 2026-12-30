/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real
import RealRooted.CombinatorialExamples.CaoFu.InteriorComparison
import RealRooted.CombinatorialExamples.CaoFu.MinimumMatrix
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# The crown poset and its order-polytope lattice-point count

We define the crown poset `C_(2r)` of Cao–Fu, *Real-rooted Ehrhart h*-polynomials of
crown posets and wheel and whirl matroids*, arXiv:2610.40496v1, Section 1 (issue #2189),
and count the lattice points of the dilates `q O(C_(2r))` of its order polytope as the
order-preserving maps from `C_(2r)` to the chain `{0, …, q}`. We prove:

* the transfer-matrix count of Proposition 3.1 (prop:spectral-count): the number of
  lattice points is the trace `tr(K_(q+1)^r)` of the minimum-entry matrix
  (`crownEhrhart_eq_transferTrace`);
* hence the explicit polynomial `crownPolynomial` of `CaoFu/Basic.lean` is the Ehrhart
  `h*`-polynomial of the crown order polytope: `Σ_q ehr(q) t^q = H_r(t)/(1-t)^(2r+1)`,
  both analytically (`hasSum_crownEhrhart_mul_pow`) and as formal power series
  (`crownEhrhart_powerSeries`);
* the shift decomposition from the proof of Theorem 2.1 (thm:whirl-difference): the
  order-preserving maps with minimum value zero satisfy
  `ehr(q+1) = #{min zero at q+1} + ehr(q)` (`crownEhrhart_succ`), so their generating
  series is `H_r(t)/(1-t)^(2r)` (`crownMinZero_powerSeries`). By Theorem 2.1 these are the
  lattice points of the whirl base polytope `q P(N_r)`;
* the affine map `Φ_q` of Theorem 2.1 to the wheel edges (`whirlMap`): its image lies in
  the box `[0, q]^E` with coordinate sum `q r`, and it is injective on the minimum-zero
  points (`whirlMap_injOn`), so its image has `crownMinZero r q` points.

The identification of the image of `Φ_q` with `q P(N_r) ∩ ℤ^E` (Lemma 2.1, which uses the
vertex description of order polytopes and matroid base polytopes) is not formalized here.
`CaoFu.WheelCount` proves that the image is an explicit cyclic set of lattice points cut out by
rank inequalities of the whirl, and the wheel (`λ = 1`) count with numerator `pencil n 1`.

The carrier of `C_(2r)` is `Fin r ⊕ Fin r`. The element `inl i` is the maximal element
`2(i+1)` of Cao–Fu, and `inr j` is the minimal element `2j+3` (indices modulo `2r`), which
lies below `inl j` and `inl (j+1)`.
-/

@[expose] public section

noncomputable section

open Finset

namespace RealRooted.CaoFu

/-- The crown poset `C_(2r)` on `2r` elements; see the module docstring for the labels. -/
def Crown (r : ℕ) : Type := Fin r ⊕ Fin r

/-- The minimal crown element `inr j` lies below the maximal elements `inl j` and
`inl (j+1)`, indices modulo `r`. -/
def CrownBelow {r : ℕ} (j i : Fin r) : Prop := i = j ∨ i = finRotate r j

instance (r : ℕ) : Fintype (Crown r) := inferInstanceAs (Fintype (Fin r ⊕ Fin r))

instance (r : ℕ) : DecidableEq (Crown r) := inferInstanceAs (DecidableEq (Fin r ⊕ Fin r))

instance (r : ℕ) : PartialOrder (Crown r) where
  le x y := x = y ∨ ∃ i j, x = Sum.inr j ∧ y = Sum.inl i ∧ CrownBelow j i
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨i, j, rfl, rfl, h⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, _, h', _, _⟩
      · exact Or.inr ⟨i, j, rfl, rfl, h⟩
      · exact (Sum.inl_ne_inr h').elim
  le_antisymm x y hxy hyx := by
    rcases hxy with h | ⟨i, j, rfl, rfl, _⟩
    · exact h
    · rcases hyx with h | ⟨_, _, h', _, _⟩
      · exact h.symm
      · exact (Sum.inl_ne_inr h').elim

/-- The number `ehr(O(C_(2r)), q)` of lattice points of the `q`-th dilate of the crown
order polytope, that is, of order-preserving maps from `C_(2r)` to `{0, …, q}`. -/
def crownEhrhart (r q : ℕ) : ℕ := Nat.card {f : Crown r → Fin (q + 1) // Monotone f}

/-- The number of lattice points of `q O(C_(2r))` with minimum coordinate zero. By
Cao–Fu, Theorem 2.1, these are in bijection with the lattice points of the dilated whirl
base polytope `q P(N_r)`. -/
def crownMinZero (r q : ℕ) : ℕ :=
  Nat.card {f : Crown r → Fin (q + 1) // Monotone f ∧ ∃ x, f x = 0}

/-- A map from the crown is order preserving exactly when every minimal element is sent
below the images of its two neighbours. -/
theorem crown_monotone_iff {r q : ℕ} (f : Crown r → Fin (q + 1)) :
    Monotone f ↔ ∀ j : Fin r, f (Sum.inr j) ≤ f (Sum.inl j) ∧
      f (Sum.inr j) ≤ f (Sum.inl (finRotate r j)) := by
  constructor
  · intro h j
    exact ⟨h (Or.inr ⟨j, j, rfl, rfl, Or.inl rfl⟩),
      h (Or.inr ⟨finRotate r j, j, rfl, rfl, Or.inr rfl⟩)⟩
  · rintro h x y (rfl | ⟨i, j, rfl, rfl, hij⟩)
    · exact le_rfl
    · rcases hij with rfl | rfl
      exacts [(h _).1, (h _).2]

private theorem card_le_min (q : ℕ) (u v : Fin (q + 1)) :
    Nat.card {c : Fin (q + 1) // c ≤ u ∧ c ≤ v} = min u.val v.val + 1 := by
  rw [← Fin.val_min, ← Fin.card_Iic (min u v), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [le_min_iff])

/-- The lattice-point count with the maximal values fixed: the minimal values are chosen
independently, as in the proof of Cao–Fu, Proposition 3.1. -/
theorem crownEhrhart_eq_sum (r q : ℕ) :
    crownEhrhart r q = ∑ a : Fin r → Fin (q + 1),
      ∏ j, (min (a j).val (a (finRotate r j)).val + 1) := by
  let e : {f : Crown r → Fin (q + 1) // Monotone f} ≃
      {p : (Fin r → Fin (q + 1)) × (Fin r → Fin (q + 1)) //
        ∀ j : Fin r, p.2 j ≤ p.1 j ∧ p.2 j ≤ p.1 (finRotate r j)} :=
    (Equiv.sumArrowEquivProdArrow (Fin r) (Fin r) (Fin (q + 1))).subtypeEquiv
      fun f => crown_monotone_iff f
  rw [crownEhrhart, Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun a b : Fin r → Fin (q + 1) => ∀ j, b j ≤ a j ∧ b j ≤ a (finRotate r j)))),
    Nat.card_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.card_congr (Equiv.subtypePiEquivPi
    (p := fun j (c : Fin (q + 1)) => c ≤ a j ∧ c ≤ a (finRotate r j))), Nat.card_pi]
  exact prod_congr rfl fun j _ => card_le_min q _ _

/-- Matrix powers as sums over walks with `k` intermediate vertices. -/
private theorem pow_succ_apply_eq_sum {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) (k : ℕ) (x y : V) :
    (M ^ (k + 1)) x y = ∑ a : Fin k → V,
      ∏ i : Fin (k + 1), M ((Fin.cons x a : Fin (k + 1) → V) i)
        ((Fin.snoc a y : Fin (k + 1) → V) i) := by
  induction k generalizing x with
  | zero => simp [Fin.snoc]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv fun _ => V).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.cons_snoc_eq_snoc_cons]
    rw [Fin.prod_univ_succ (n := k + 1)]
    simp

/-- The trace of a positive matrix power as a sum over closed walks. -/
private theorem trace_pow_succ_eq_sum {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) (k : ℕ) :
    Matrix.trace (M ^ (k + 1)) =
      ∑ a : Fin (k + 1) → V, ∏ i, M (a i) (a (finRotate (k + 1) i)) := by
  simp only [Matrix.trace, Matrix.diag, pow_succ_apply_eq_sum]
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  simp [Fin.consEquiv, Fin.snoc_eq_cons_rotate]

/-- Cao–Fu, Proposition 3.1 (transfer-matrix part): the crown order polytope has
`tr(K_(q+1)^r)` lattice points in its `q`-th dilate. -/
theorem crownEhrhart_eq_transferTrace {r : ℕ} (hr : r ≠ 0) (q : ℕ) :
    (crownEhrhart r q : ℝ) = transferTrace r q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [transferTrace_eq_trace_minimumMatrix_pow, trace_pow_succ_eq_sum, crownEhrhart_eq_sum]
  push_cast
  simp [minimumMatrix]

/-- The crown lattice-point count in the `h*`-basis, Cao–Fu, equation (eq:ehrhart-series). -/
theorem crownEhrhart_eq_sum_coeff_mul_choose (n q : ℕ) :
    (crownEhrhart (n + 2) q : ℝ) = ∑ i ∈ range (2 * (n + 1) + 1),
      (crownPolynomial n).coeff i *
        (Nat.choose (q + (2 * (n + 1) - i) + 2) (2 * (n + 2)) : ℝ) := by
  rw [crownEhrhart_eq_transferTrace (by lia), transferTrace_eq_sum_coeff_mul_choose]

/-- The explicit crown polynomial is the Ehrhart `h*`-polynomial of the crown order
polytope: `Σ_q ehr(O(C_(2r)), q) t^q = H_r(t)/(1-t)^(2r+1)` for `|t| < 1`, `r = n + 2`. -/
theorem hasSum_crownEhrhart_mul_pow (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun q => (crownEhrhart (n + 2) q : ℝ) * t ^ q)
      ((crownPolynomial n).eval t / (1 - t) ^ (2 * (n + 2) + 1)) := by
  simpa only [crownEhrhart_eq_transferTrace (show n + 2 ≠ 0 by lia)] using
    hasSum_transferTrace_mul_pow n ht

/-- The crown Ehrhart series as a product of the numerator and `(1-t)^(-(2r+1))`. -/
private theorem crownEhrhart_mk_eq (n : ℕ) :
    PowerSeries.mk (fun q => (crownEhrhart (n + 2) q : ℝ)) =
      (crownPolynomial n : PowerSeries ℝ) *
        PowerSeries.mk fun m => (Nat.choose (2 * (n + 2) + m) (2 * (n + 2)) : ℝ) := by
  ext q
  have hH : (crownPolynomial n).natDegree = 2 * (n + 1) :=
    (crownPolynomial_monic_natDegree n).2
  let g : ℕ → ℝ := fun i =>
    (crownPolynomial n).coeff i * (Nat.choose (q + 2 * (n + 2) - i) (2 * (n + 2)) : ℝ)
  rw [PowerSeries.coeff_mk, crownEhrhart_eq_sum_coeff_mul_choose, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ i ∈ range (2 * (n + 1) + 1), (crownPolynomial n).coeff i *
      (Nat.choose (q + (2 * (n + 1) - i) + 2) (2 * (n + 2)) : ℝ) =
      ∑ i ∈ range (q + 2 * (n + 2)), g i := by
    refine (sum_congr rfl fun i hi => ?_).trans
      (sum_subset (range_subset_range.mpr (by lia)) fun i _ hi => ?_)
    · have := mem_range.mp hi
      simp only [g]
      congr 3
      lia
    · have hi' : 2 * (n + 1) < i := by simpa using hi
      simp only [g]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hH]; exact hi'), zero_mul]
  have h2 : ∑ i ∈ range (q + 1), PowerSeries.coeff i (crownPolynomial n : PowerSeries ℝ) *
      PowerSeries.coeff (q - i)
        (PowerSeries.mk fun m => (Nat.choose (2 * (n + 2) + m) (2 * (n + 2)) : ℝ)) =
      ∑ i ∈ range (q + 2 * (n + 2)), g i := by
    refine (sum_congr rfl fun i hi => ?_).trans
      (sum_subset (range_subset_range.mpr (by lia)) fun i _ hi => ?_)
    · have := mem_range.mp hi
      simp only [g, Polynomial.coeff_coe, PowerSeries.coeff_mk]
      congr 3
      lia
    · have hi' : q < i := by simpa using hi
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, mul_zero]
  rw [h1, h2]

/-- The crown polynomial is the `h*`-polynomial of the crown order polytope, as formal
power series: `(Σ_q ehr(O(C_(2r)), q) X^q) (1-X)^(2r+1) = H_r`, with `r = n + 2`. -/
theorem crownEhrhart_powerSeries (n : ℕ) :
    PowerSeries.mk (fun q => (crownEhrhart (n + 2) q : ℝ)) *
      (1 - PowerSeries.X) ^ (2 * (n + 2) + 1) = (crownPolynomial n : PowerSeries ℝ) := by
  rw [crownEhrhart_mk_eq, mul_assoc, PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one,
    mul_one]

/-- The shift `f ↦ f + 1` identifies order-preserving maps to `{0, …, q}` with the
order-preserving maps to `{0, …, q+1}` avoiding zero. -/
private def shiftEquiv (r q : ℕ) :
    {g : Crown r → Fin (q + 1) // Monotone g} ≃
      {f : Crown r → Fin (q + 2) // Monotone f ∧ ∀ x, f x ≠ 0} where
  toFun g := ⟨fun x => (g.1 x).succ, fun _ _ h => Fin.succ_le_succ_iff.mpr (g.2 h),
    fun _ => Fin.succ_ne_zero _⟩
  invFun f := ⟨fun x => (f.1 x).pred (f.2.2 x),
    fun _ _ h => (Fin.pred_le_pred_iff).mpr (f.2.1 h)⟩
  left_inv g := by ext x; simp
  right_inv f := by ext x; simp

/-- The shift decomposition in the proof of Cao–Fu, Theorem 2.1: a lattice point of
`(q+1) O(C_(2r))` either has minimum zero or is a shifted lattice point of `q O(C_(2r))`. -/
theorem crownEhrhart_succ (r q : ℕ) :
    crownEhrhart r (q + 1) = crownMinZero r (q + 1) + crownEhrhart r q := by
  classical
  let P : {f : Crown r → Fin (q + 2) // Monotone f} → Prop := fun f => ∃ x, f.1 x = 0
  rw [crownEhrhart, ← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum, crownMinZero,
    crownEhrhart, Nat.card_congr (shiftEquiv r q)]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f : Crown r → Fin (q + 2) => Monotone f) (fun f => ∃ x, f x = 0))
  · exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f : Crown r → Fin (q + 2) => Monotone f) (fun f => ¬∃ x, f x = 0)).trans
      (Equiv.subtypeEquivRight fun _ => and_congr_right' not_exists))

/-- At dilation zero every lattice point has minimum zero, since the crown is nonempty. -/
theorem crownMinZero_zero {r : ℕ} (hr : r ≠ 0) : crownMinZero r 0 = crownEhrhart r 0 := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
  exact ⟨fun h => h.1, fun h => ⟨h, Sum.inl ⟨0, Nat.pos_of_ne_zero hr⟩,
    Subsingleton.elim (α := Fin 1) _ _⟩⟩

/-- The minimum-zero lattice points of the crown order polytope, which Cao–Fu, Theorem 2.1
identifies with the lattice points of the whirl base polytope, have generating series
`H_r(t)/(1-t)^(2r)`; this is the counting content of Cao–Fu, Theorem 1.1. -/
theorem crownMinZero_powerSeries (n : ℕ) :
    PowerSeries.mk (fun q => (crownMinZero (n + 2) q : ℝ)) *
      (1 - PowerSeries.X) ^ (2 * (n + 2)) = (crownPolynomial n : PowerSeries ℝ) := by
  have hmk : PowerSeries.mk (fun q => (crownMinZero (n + 2) q : ℝ)) =
      (1 - PowerSeries.X) * PowerSeries.mk (fun q => (crownEhrhart (n + 2) q : ℝ)) := by
    ext q
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    cases q with
    | zero => simp [crownMinZero_zero (show n + 2 ≠ 0 by lia)]
    | succ q =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, crownEhrhart_succ]
      push_cast
      ring
  rw [hmk, ← crownEhrhart_powerSeries, pow_succ]
  ring


-- ## The crown–whirl map

/-- The affine map `Φ_q` of Cao–Fu, equation (eq:affine-map), on crown lattice points.
The wheel edges are `Fin r ⊕ Fin r`: `inl i` is the spoke at the rim vertex of the maximal
element `inl i`, and `inr i` is the following rim edge. Spokes record the rise into a
maximal element and rim edges `q` minus the following drop. -/
def whirlMap (r q : ℕ) (f : Crown r → Fin (q + 1)) : Fin r ⊕ Fin r → ℤ
  | Sum.inl i => ((f (Sum.inl i) : ℕ) : ℤ) - ((f (Sum.inr ((finRotate r).symm i)) : ℕ) : ℤ)
  | Sum.inr i => (q : ℤ) + ((f (Sum.inr i) : ℕ) : ℤ) - ((f (Sum.inl i) : ℕ) : ℤ)

/-- The coordinates of `Φ_q(x)` sum to `q r`, the rank of the dilated whirl. -/
theorem whirlMap_sum (r q : ℕ) (f : Crown r → Fin (q + 1)) :
    ∑ e, whirlMap r q f e = (q : ℤ) * r := by
  rw [Fintype.sum_sum_type]
  simp only [whirlMap, sum_sub_distrib, sum_add_distrib]
  rw [Equiv.sum_comp (finRotate r).symm fun i => ((f (Sum.inr i) : ℕ) : ℤ)]
  simp
  ring

/-- `Φ_q` sends lattice points of `q O(C_(2r))` into the box `[0, q]^E`. -/
theorem whirlMap_mem_Icc {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f)
    (e : Fin r ⊕ Fin r) : whirlMap r q f e ∈ Set.Icc 0 (q : ℤ) := by
  have hle := (crown_monotone_iff f).mp hf
  rcases e with i | i
  · have h := (hle ((finRotate r).symm i)).2
    rw [Equiv.apply_symm_apply] at h
    have hi := (f (Sum.inl i)).is_le
    simp only [whirlMap, Set.mem_Icc]
    constructor <;> lia
  · have h := (hle i).1
    have hi := (f (Sum.inl i)).is_le
    simp only [whirlMap, Set.mem_Icc]
    constructor <;> lia

/-- Equal images under `Φ_q` force a constant difference of the crown coordinates. -/
private theorem whirlMap_eq_sub_const {r q : ℕ} {f g : Crown r → Fin (q + 1)}
    (h : whirlMap r q f = whirlMap r q g) (x y : Crown r) :
    ((f x : ℕ) : ℤ) - (g x : ℕ) = ((f y : ℕ) : ℤ) - (g y : ℕ) := by
  let d : Crown r → ℤ := fun x => ((f x : ℕ) : ℤ) - (g x : ℕ)
  have hrim (i : Fin r) : d (Sum.inr i) = d (Sum.inl i) := by
    have := congrFun h (Sum.inr i)
    simp only [whirlMap] at this
    simp only [d]
    lia
  have hspoke (i : Fin r) : d (Sum.inl (finRotate r i)) = d (Sum.inl i) := by
    have := congrFun h (Sum.inl (finRotate r i))
    simp only [whirlMap, Equiv.symm_apply_apply] at this
    rw [← hrim i]
    simp only [d]
    lia
  have hconst (x : Crown r) :
      ∀ i : Fin r, d x = d (Sum.inl i) → ∀ j, d x = d (Sum.inl j) := by
    intro i hi j
    cases r with
    | zero => exact i.elim0
    | succ k =>
      have h0 : d x = d (Sum.inl 0) := by
        induction i using Fin.reverseInduction with
        | last => rw [hi, ← hspoke (Fin.last k), finRotate_last]
        | cast i ih =>
          refine ih ?_
          rw [hi, ← hspoke i.castSucc, finRotate_apply, Fin.coeSucc_eq_succ]
      induction j using Fin.induction with
      | zero => exact h0
      | succ j ih => rw [ih, ← hspoke j.castSucc, finRotate_apply, Fin.coeSucc_eq_succ]
  change d x = d y
  rcases x with i | i <;> rcases y with j | j
  · exact hconst _ i rfl j
  · rw [hrim j]; exact hconst _ i rfl j
  · rw [hrim i]; exact hconst _ i rfl j
  · rw [hrim i, hrim j]; exact hconst _ i rfl j

/-- Cao–Fu, Theorem 2.1 (thm:whirl-difference), injectivity part: `Φ_q` is injective on
crown lattice points with minimum coordinate zero. -/
theorem whirlMap_injOn (r q : ℕ) :
    Set.InjOn (whirlMap r q) {f | ∃ x, f x = 0} := by
  rintro f ⟨x, hx⟩ g ⟨y, hy⟩ h
  have hxy := whirlMap_eq_sub_const h x y
  funext z
  have hz := whirlMap_eq_sub_const h z x
  have hz' := whirlMap_eq_sub_const h z y
  rw [hx] at hxy hz
  rw [hy] at hxy hz'
  simp only [Fin.val_zero, Nat.cast_zero] at hxy hz hz'
  have := (f y).is_le
  have := (g x).is_le
  exact Fin.ext (by lia)

/-- The image of the minimum-zero crown lattice points under `Φ_q` has exactly
`crownMinZero r q` points; by Cao–Fu, Theorem 2.1 this image is `q P(N_r) ∩ ℤ^E`. -/
theorem ncard_whirlMap_image (r q : ℕ) :
    (whirlMap r q '' {f | Monotone f ∧ ∃ x, f x = 0}).ncard = crownMinZero r q := by
  have hinj : Set.InjOn (whirlMap r q) {f | Monotone f ∧ ∃ x, f x = 0} :=
    (whirlMap_injOn r q).mono fun _ hf => hf.2
  rw [hinj.ncard_image, crownMinZero,
    ← Nat.card_coe_set_eq]
  rfl

end RealRooted.CaoFu
