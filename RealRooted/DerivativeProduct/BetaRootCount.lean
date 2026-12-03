module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.Coefficients
import RealRooted.DerivativeProduct.BetaMultiplicity
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.RootShift
import RealRooted.LiuOppositeSigns.JensenRootCount
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Sharp root-count bounds for generalized diamond products

Simultaneous root-replacement rounds prove the sharp largest-degree Kolmogorov bound
for `0 < β ≤ 1`. Endpoint multiplicities prove sharpness. Source: the unpublished
manuscript in RealRooted issue #2369, equation (12), using the merged proof of issue #2368.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem strictInterl_betaProductList_of_interval {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) {fs hs : List ℝ[X]}
    (hpair : List.Forall₂ (fun f h => StrictInterl f h ∧ f.natDegree = h.natDegree) fs hs)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h) :
    StrictInterl (betaProductList β fs) (betaProductList β hs) :=
  strictInterl_betaProductList hβ hβ1 hpair (fun f hm => (hf f hm).1)
    (fun h hm => (hh h hm).1) (fun f hm => (hf f hm).2) (fun h hm => (hh h hm).2)

private theorem betaProductList_map_C_mul (β : ℝ) {α : Type*} (l : List α)
    (c : α → ℝ) (p : α → ℝ[X]) :
    betaProductList β (l.map fun a => C (c a) * p a) =
      C (l.map c).prod * betaProductList β (l.map p) := by
  induction l with
  | nil => simp [betaProductList]
  | cons a l ih =>
    simp only [List.map_cons, betaProductList, ih, betaProduct_C_mul_left,
      betaProduct_C_mul_right, List.prod_cons, map_mul, mul_assoc, mul_left_comm]

private theorem roots_betaProductList_shift_end (β : ℝ) {fs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, f ≠ 0 ∧ f.Splits ∧ f.natDegree ≤ D) :
    (betaProductList β (fs.map fun f => polynomialShiftStage f D)).roots =
      (betaProductList β (fs.map fun f => X ^ f.natDegree)).roots := by
  have hmap : fs.map (fun f => polynomialShiftStage f D) =
      fs.map (fun f => C f.leadingCoeff * X ^ f.natDegree) := by
    apply List.map_congr_left
    intro f hmem
    rw [polynomialShiftStage, rootShiftStage_eq_X_pow (by
      rw [Multiset.length_toList, ← (hf f hmem).2.1.natDegree_eq_card_roots]
      exact (hf f hmem).2.2), Multiset.length_toList,
      ← (hf f hmem).2.1.natDegree_eq_card_roots]
  rw [hmap, betaProductList_map_C_mul, roots_C_mul]
  apply List.prod_ne_zero
  intro hzero
  obtain ⟨f, hmem, hfzero⟩ := List.mem_map.mp hzero
  exact (leadingCoeff_ne_zero.mpr (hf f hmem).1) hfzero


private theorem rootCountAbove_betaProductList_shift {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (n : ℕ) (t : ℝ) :
    ((betaProductList β fs).roots.filter (t < ·)).card ≤
        ((betaProductList β (fs.map fun f => polynomialShiftStage f n)).roots.filter
          (t < ·)).card ∧
      ((betaProductList β (fs.map fun f => polynomialShiftStage f n)).roots.filter (t < ·)).card ≤
        ((betaProductList β fs).roots.filter (t < ·)).card + n := by
  induction n with
  | zero =>
    have heq : fs.map (fun f => polynomialShiftStage f 0) = fs := by
      calc
        _ = fs.map id := List.map_congr_left
          (fun f hmem => polynomialShiftStage_zero (hf f hmem).1.splits)
        _ = fs := List.map_id fs
    rw [heq]
    exact ⟨le_rfl, by lia⟩
  | succ n ih =>
    have hstep : StrictInterl
        (betaProductList β (fs.map fun f => polynomialShiftStage f n))
        (betaProductList β (fs.map fun f => polynomialShiftStage f (n + 1))) := by
      apply strictInterl_betaProductList_of_interval hβ hβ1
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        apply List.forall₂_same.mpr
        intro f hmem
        exact ⟨strictInterl_polynomialShiftStage (hf f hmem).1 n,
          (polynomialShiftStage_spec (hf f hmem).1 (hf f hmem).2 n).2.2.trans
            (polynomialShiftStage_spec (hf f hmem).1 (hf f hmem).2 (n + 1)).2.2.symm⟩
      · intro p hp
        obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hp
        exact ⟨(polynomialShiftStage_spec (hf f hmem).1 (hf f hmem).2 n).1,
          (polynomialShiftStage_spec (hf f hmem).1 (hf f hmem).2 n).2.1⟩
      · intro p hp
        obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hp
        exact ⟨(polynomialShiftStage_spec (hf f hmem).1 (hf f hmem).2 (n + 1)).1,
          (polynomialShiftStage_spec (hf f hmem).1 (hf f hmem).2 (n + 1)).2.1⟩
    have hcounts := rootCountAboveOriented_of_strictInterl hstep t
    have hle :
        ((betaProductList β (fs.map fun f => polynomialShiftStage f n)).roots.filter
          (t < ·)).card ≤
        ((betaProductList β (fs.map fun f => polynomialShiftStage f (n + 1))).roots.filter
          (t < ·)).card := by exact_mod_cast hcounts.1
    have hle' :
        ((betaProductList β (fs.map fun f => polynomialShiftStage f (n + 1))).roots.filter
          (t < ·)).card ≤
        ((betaProductList β (fs.map fun f => polynomialShiftStage f n)).roots.filter
          (t < ·)).card + 1 := by exact_mod_cast hcounts.2
    exact ⟨ih.1.trans hle, by lia⟩

/-- The uniform finite root-count bound: for fixed factor degrees, two arbitrary interval
products differ by at most the largest factor degree at every threshold. Dividing by the
common positive total degree gives the Kolmogorov bound of issue #2368, Theorem 4. -/
theorem abs_rootCountAbove_betaProductList_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {fs hs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h)
    (hdeg : fs.map natDegree = hs.map natDegree)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (t : ℝ) :
    |(((betaProductList β fs).roots.filter (t < ·)).card : ℤ) -
      ((betaProductList β hs).roots.filter (t < ·)).card| ≤ D := by
  have hhD : ∀ h ∈ hs, h.natDegree ≤ D := by
    intro h hmem
    have hm : h.natDegree ∈ fs.map natDegree := by
      rw [hdeg]
      exact List.mem_map.mpr ⟨h, hmem, rfl⟩
    obtain ⟨f, hmemf, heq⟩ := List.mem_map.mp hm
    exact heq ▸ hD f hmemf
  have heq : (fs.map fun f => X ^ f.natDegree : List ℝ[X]) =
      hs.map fun f => X ^ f.natDegree := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map fun n => (X : ℝ[X]) ^ n) hdeg
  have hfc := rootCountAbove_betaProductList_shift hβ hβ1 hf D t
  have hhc := rootCountAbove_betaProductList_shift hβ hβ1 hh D t
  rw [roots_betaProductList_shift_end β (fun f hmem =>
    ⟨(hf f hmem).1.ne_zero, (hf f hmem).1.splits, hD f hmem⟩), heq] at hfc
  rw [roots_betaProductList_shift_end β (fun h hmem =>
    ⟨(hh h hmem).1.ne_zero, (hh h hmem).1.splits, hhD h hmem⟩)] at hhc
  apply abs_le.mpr
  constructor
  · have hb : (((betaProductList β hs).roots.filter (t < ·)).card : ℤ) ≤
        ((betaProductList β fs).roots.filter (t < ·)).card + D := by
      exact_mod_cast (by lia : ((betaProductList β hs).roots.filter (t < ·)).card ≤
        ((betaProductList β fs).roots.filter (t < ·)).card + D)
    linarith
  · have hb : (((betaProductList β fs).roots.filter (t < ·)).card : ℤ) ≤
        ((betaProductList β hs).roots.filter (t < ·)).card + D := by
      exact_mod_cast (by lia : ((betaProductList β fs).roots.filter (t < ·)).card ≤
        ((betaProductList β hs).roots.filter (t < ·)).card + D)
    linarith

/-- The order at zero of a finite diamond product is the largest input order. -/
theorem rootMultiplicity_betaProductList_zero {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (betaProductList β fs).rootMultiplicity 0 =
      (fs.map fun f => f.rootMultiplicity 0).foldr max 0 := by
  induction fs with
  | nil => simp [betaProductList]
  | cons f fs ih =>
    have ht := fun g hg => hf g (List.mem_cons_of_mem f hg)
    rw [betaProductList, rootMultiplicity_betaProduct_zero hβ
      ((hf f (by simp)).mono (fun r hr => hr.2))
      ((isRealRootedIn_betaProductList hβ ht).mono (fun r hr => hr.2)), ih ht]
    rfl

private theorem eval_betaProductList_zero (β : ℝ) (fs : List ℝ[X]) :
    (betaProductList β fs).eval 0 = (fs.map fun f => f.eval 0).prod := by
  induction fs with
  | nil => simp [betaProductList]
  | cons f fs ih =>
    rw [betaProductList, betaProduct,
      eval_derivProduct_of_eval_eq_zero (by simp), betaCoeff_zero, one_mul, ih]
    rfl

/-- The largest-degree root-count bound is attained by the two endpoint products, for
every prescribed finite list of degrees (issue #2368, sharpness in Theorem 4). -/
theorem exists_rootCountAbove_betaProductList_endpoints {β : ℝ} (hβ : 0 < β) (ds : List ℕ) :
    ∃ t : ℝ, t < 0 ∧
      (((betaProductList β (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter (t < ·)).card : ℤ) -
        ((betaProductList β (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter (t < ·)).card =
          ds.foldr max 0 := by
  let U := betaProductList β (ds.map fun d => (X : ℝ[X]) ^ d)
  let L := betaProductList β (ds.map fun d => (X + 1 : ℝ[X]) ^ d)
  have hX : IsRealRootedIn (Icc (-1 : ℝ) 0) (X : ℝ[X]) := IsRealRootedIn.X (by norm_num)
  have h1 : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + 1 : ℝ[X]) := by
    simpa using IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
  have hU : IsRealRootedIn (Icc (-1 : ℝ) 0) U := by
    apply isRealRootedIn_betaProductList hβ
    intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    exact hX.pow d
  have hL : IsRealRootedIn (Icc (-1 : ℝ) 0) L := by
    apply isRealRootedIn_betaProductList hβ
    intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    exact h1.pow d
  have hUm : U.rootMultiplicity 0 = ds.foldr max 0 := by
    change (betaProductList β (ds.map fun d => (X : ℝ[X]) ^ d)).rootMultiplicity 0 = _
    rw [rootMultiplicity_betaProductList_zero hβ]
    · simp only [List.map_map, Function.comp_def]
      have hm (d : ℕ) : ((X : ℝ[X]) ^ d).rootMultiplicity 0 = d := by
        simpa only [C_0, sub_zero] using rootMultiplicity_X_sub_C_pow (0 : ℝ) d
      simp only [hm, List.map_id']
    · intro p hp
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
      exact hX.pow d
  have hL0 : L.eval 0 = 1 := by
    simp [L, eval_betaProductList_zero, Function.comp_def]
  have hLm : L.rootMultiplicity 0 = 0 :=
    rootMultiplicity_eq_zero (by simp only [IsRoot.def, hL0, one_ne_zero, not_false_eq_true])
  obtain ⟨t, ht, hb⟩ := exists_negative_root_upper_bound (U.roots + L.roots)
  have hUc : (U.roots.filter (t < ·)).card = ds.foldr max 0 := by
    rw [card_filter_gt_eq_rootMultiplicity_zero ht
      (fun r hr => (hU.mem_of_mem_roots hr).2)
      (fun r hr => hb r (Multiset.mem_add.mpr (Or.inl hr))), hUm]
  have hLc : (L.roots.filter (t < ·)).card = 0 := by
    rw [card_filter_gt_eq_rootMultiplicity_zero ht
      (fun r hr => (hL.mem_of_mem_roots hr).2)
      (fun r hr => hb r (Multiset.mem_add.mpr (Or.inr hr))), hLm]
  exact ⟨t, ht, by change ((U.roots.filter (t < ·)).card : ℤ) -
    (L.roots.filter (t < ·)).card = _; rw [hUc, hLc, Nat.cast_zero, sub_zero]⟩

/-- The finite bound for empirical distribution functions, using counts of roots in
`(-∞, t]` and the common positive total degree as denominator. -/
theorem abs_rootCDF_betaProductList_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {fs hs : List ℝ[X]} {D N : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h)
    (hdeg : fs.map natDegree = hs.map natDegree) (hN : (fs.map natDegree).sum = N)
    (hNpos : 0 < N) (hD : ∀ f ∈ fs, f.natDegree ≤ D) (t : ℝ) :
    |(((betaProductList β fs).roots.filter (· ≤ t)).card : ℝ) / N -
      (((betaProductList β hs).roots.filter (· ≤ t)).card : ℝ) / N| ≤ (D : ℝ) / N := by
  have hcount : |(((betaProductList β fs).roots.filter (t < ·)).card : ℝ) -
      ((betaProductList β hs).roots.filter (t < ·)).card| ≤ D := by
    exact_mod_cast abs_rootCountAbove_betaProductList_sub_le hβ hβ1 hf hh hdeg hD t
  have hcard {ps : List ℝ[X]}
      (hp : ∀ p ∈ ps, IsRealRootedIn (Icc (-1 : ℝ) 0) p)
      (hpd : (ps.map natDegree).sum = N) :
      (((betaProductList β ps).roots.filter (· ≤ t)).card : ℝ) +
        ((betaProductList β ps).roots.filter (t < ·)).card = N := by
    have he := congrArg Multiset.card
      (Multiset.filter_add_not (fun r : ℝ => r ≤ t) (betaProductList β ps).roots)
    have hd := natDegree_betaProductList hβ (fun p hmem => (hp p hmem).ne_zero)
    have hs := (isRealRootedIn_betaProductList hβ hp).splits.natDegree_eq_card_roots
    simp only [Multiset.card_add, not_le] at he
    exact_mod_cast (show ((betaProductList β ps).roots.filter (· ≤ t)).card +
      ((betaProductList β ps).roots.filter (t < ·)).card = N by lia)
  have hfcard := hcard (fun f hmem => (hf f hmem).1) hN
  have hhcard := hcard (fun h hmem => (hh h hmem).1) (hdeg ▸ hN)
  have heq : (((betaProductList β fs).roots.filter (· ≤ t)).card : ℝ) -
      ((betaProductList β hs).roots.filter (· ≤ t)).card =
        -((((betaProductList β fs).roots.filter (t < ·)).card : ℝ) -
          ((betaProductList β hs).roots.filter (t < ·)).card) := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [← sub_div, heq, abs_div, abs_neg, abs_of_pos hNr]
  exact (div_le_div_iff_of_pos_right hNr).mpr hcount

/-- The normalized bound is attained for every prescribed list of factor degrees with
positive total degree, at one threshold strictly below zero. -/
theorem exists_rootCDF_betaProductList_endpoints {β : ℝ} (hβ : 0 < β)
    (ds : List ℕ) (hds : ds.sum ≠ 0) :
    ∃ t : ℝ, t < 0 ∧
      |(((betaProductList β (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter
          (· ≤ t)).card : ℝ) / ds.sum -
        (((betaProductList β (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter
          (· ≤ t)).card : ℝ) / ds.sum| = ((ds.foldr max 0 : ℕ) : ℝ) / ds.sum := by
  obtain ⟨t, ht, hcount⟩ := exists_rootCountAbove_betaProductList_endpoints hβ ds
  have hcard (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      (((betaProductList β (ds.map fun d => (X + C a : ℝ[X]) ^ d)).roots.filter
        (· ≤ t)).card : ℝ) +
      ((betaProductList β (ds.map fun d => (X + C a : ℝ[X]) ^ d)).roots.filter
        (t < ·)).card = ds.sum := by
    have hlinear : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + C a : ℝ[X]) := by
      simpa only [map_neg, sub_neg_eq_add] using IsRealRootedIn.X_sub_C
        (show -a ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [ha.2], by linarith [ha.1]⟩)
    have hp : ∀ p ∈ ds.map (fun d => (X + C a : ℝ[X]) ^ d),
        IsRealRootedIn (Icc (-1 : ℝ) 0) p := by
      intro p hmem
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmem
      exact hlinear.pow d
    have hd := natDegree_betaProductList hβ (fun p hmem => (hp p hmem).ne_zero)
    have hsplit := (isRealRootedIn_betaProductList hβ hp).splits.natDegree_eq_card_roots
    have hn : (betaProductList β (ds.map fun d => (X + C a : ℝ[X]) ^ d)).natDegree =
        ds.sum := by
      simpa only [List.map_map, Function.comp_def, natDegree_pow, natDegree_X_add_C,
        mul_one, List.map_id'] using hd
    have he := congrArg Multiset.card (Multiset.filter_add_not (fun r : ℝ => r ≤ t)
      (betaProductList β (ds.map fun d => (X + C a : ℝ[X]) ^ d)).roots)
    simp only [Multiset.card_add, not_le] at he
    rw [← hsplit, hn] at he
    exact_mod_cast he
  have hL := hcard 1 (by norm_num)
  have hU := hcard 0 (by norm_num)
  simp only [C_1] at hL
  simp only [C_0, add_zero] at hU
  have hcr :
      (((betaProductList β (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter (t < ·)).card : ℝ) -
      ((betaProductList β (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter (t < ·)).card =
        ds.foldr max 0 := by exact_mod_cast hcount
  have heq :
      (((betaProductList β (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter
        (· ≤ t)).card : ℝ) -
      ((betaProductList β (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter
        (· ≤ t)).card = ds.foldr max 0 := by linarith
  refine ⟨t, ht, ?_⟩
  rw [← sub_div, heq, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (show (0 : ℝ) < ds.sum by exact_mod_cast Nat.pos_of_ne_zero hds)]

/-- A finite diamond product of repeated copies is the canonical diamond power. -/
theorem betaProductList_replicate (β : ℝ) (f : ℝ[X]) (n : ℕ) :
    betaProductList β (List.replicate n f) =
      derivProductPow (X * (X + 1)) (betaCoeff β) f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, betaProductList, ih, derivProductPow_succ]
    rfl

/-- Equal-degree diamond powers have root-count discrepancy at most the kernel degree. -/
theorem abs_rootCountAbove_betaProductPow_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {f h : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree = h.natDegree) (n : ℕ) (t : ℝ) :
    |(((derivProductPow (X * (X + 1)) (betaCoeff β) f n).roots.filter (t < ·)).card : ℤ) -
      ((derivProductPow (X * (X + 1)) (betaCoeff β) h n).roots.filter (t < ·)).card| ≤
        f.natDegree := by
  rw [← betaProductList_replicate, ← betaProductList_replicate]
  apply abs_rootCountAbove_betaProductList_sub_le hβ hβ1
  · intro p hp
    have heq := List.eq_of_mem_replicate hp
    subst p
    exact ⟨hf, hfpos⟩
  · intro p hp
    have heq := List.eq_of_mem_replicate hp
    subst p
    exact ⟨hh, hhpos⟩
  · simp only [List.map_replicate, hdeg]
  · intro p hp
    exact (List.eq_of_mem_replicate hp) ▸ le_rfl

/-- For positive-degree kernels the empirical distribution functions of their `n`th diamond
powers differ by at most `1 / n` at every threshold (issue #2368, formula (8)). -/
theorem abs_rootCDF_betaProductPow_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {f h : ℝ[X]} {n : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree = h.natDegree) (hd : f.natDegree ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    |(((derivProductPow (X * (X + 1)) (betaCoeff β) f n).roots.filter (· ≤ t)).card : ℝ) /
        (n * f.natDegree) -
      (((derivProductPow (X * (X + 1)) (betaCoeff β) h n).roots.filter (· ≤ t)).card : ℝ) /
        (n * f.natDegree)| ≤ 1 / (n : ℝ) := by
  have hb := abs_rootCDF_betaProductList_sub_le hβ hβ1 (D := f.natDegree)
    (N := n * f.natDegree) (fs := List.replicate n f) (hs := List.replicate n h)
    (fun p hp => by have heq := List.eq_of_mem_replicate hp; subst p; exact ⟨hf, hfpos⟩)
    (fun p hp => by have heq := List.eq_of_mem_replicate hp; subst p; exact ⟨hh, hhpos⟩)
    (by simp only [List.map_replicate, hdeg])
    (by simp) (Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hd))
    (fun p hp => (List.eq_of_mem_replicate hp) ▸ le_rfl) t
  rw [betaProductList_replicate, betaProductList_replicate] at hb
  have heq : (f.natDegree : ℝ) / (n * f.natDegree) = 1 / (n : ℝ) := by
    have hdn : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  simpa only [Nat.cast_mul, heq] using hb

end RealRooted
