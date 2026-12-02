module

public import RealRooted.DerivativeProduct.DiamondFinite
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.DiamondMultiplicity
import RealRooted.RootPolynomial
import RealRooted.LiuOppositeSigns.JensenRootCount
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import Mathlib.Tactic

/-!
# Uniform root-count bounds for finite diamond products

In each round we move one root of every factor to zero. The two-pair theorem gives an
interlacing chain whose length is the largest factor degree, rather than their sum.

Source: RealRooted issue #2368, Theorem 4 (integer root-count formulation).
-/

public section

open Polynomial Set

namespace RealRooted

private noncomputable def rootShiftStage : ℕ → List ℝ → ℝ[X]
  | 0, xs => rootPolynomial (xs : Multiset ℝ)
  | _ + 1, [] => 1
  | k + 1, _ :: xs => X * rootShiftStage k xs

private theorem rootShiftStage_zero_cons (r : ℝ) (xs : List ℝ) :
    rootShiftStage 0 (r :: xs) = (X - C r) * rootShiftStage 0 xs := by
  simp [rootShiftStage, rootPolynomial]

private theorem rootShiftStage_monic (k : ℕ) (xs : List ℝ) :
    (rootShiftStage k xs).Monic := by
  induction k generalizing xs with
  | zero => exact rootPolynomial_monic _
  | succ k ih =>
    cases xs with
    | nil => exact monic_one
    | cons r xs => exact monic_X.mul (ih xs)

private theorem natDegree_rootShiftStage (k : ℕ) (xs : List ℝ) :
    (rootShiftStage k xs).natDegree = xs.length := by
  induction k generalizing xs with
  | zero => simp [rootShiftStage]
  | succ k ih =>
    cases xs with
    | nil => simp [rootShiftStage]
    | cons r xs =>
      rw [rootShiftStage, natDegree_X_mul (rootShiftStage_monic k xs).ne_zero, ih,
        List.length_cons]

private theorem isRealRootedIn_rootShiftStage {xs : List ℝ}
    (hx : ∀ r ∈ xs, r ∈ Icc (-1 : ℝ) 0) (k : ℕ) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (rootShiftStage k xs) := by
  induction k generalizing xs with
  | zero =>
    exact ⟨rootPolynomial_ne_zero _, rootPolynomial_splits _, by
      simpa only [rootShiftStage, roots_rootPolynomial, Multiset.mem_coe] using hx⟩
  | succ k ih =>
    cases xs with
    | nil => exact IsRealRootedIn.one
    | cons r xs =>
      exact (IsRealRootedIn.X (by norm_num)).mul
        (ih (fun s hs => hx s (List.mem_cons_of_mem _ hs)))

private theorem strictInterl_rootShiftStage {xs : List ℝ}
    (hx : ∀ r ∈ xs, r ∈ Icc (-1 : ℝ) 0) (k : ℕ) :
    StrictInterl (rootShiftStage k xs) (rootShiftStage (k + 1) xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact StrictInterl.refl one_ne_zero Splits.one
    | cons r xs =>
      rw [rootShiftStage_zero_cons]
      change StrictInterl ((X - C r) * rootShiftStage 0 xs) (X * rootShiftStage 0 xs)
      have hlinear : StrictInterl (X - C r) X := by
        simpa only [C_0, add_zero, map_neg, sub_eq_add_neg] using
          (StrictInterl.X_add_C_iff (a := 0) (b := -r)).mpr (by linarith [(hx r (by simp)).2])
      simpa only [mul_comm (rootShiftStage 0 xs)] using
        hlinear.mul_common_factor (rootShiftStage_monic 0 xs).ne_zero
          (isRealRootedIn_rootShiftStage (fun s hs => hx s (List.mem_cons_of_mem _ hs)) 0).splits
  | succ k ih =>
    cases xs with
    | nil => exact StrictInterl.refl one_ne_zero Splits.one
    | cons r xs =>
      exact (ih (fun s hs => hx s (List.mem_cons_of_mem _ hs))).mul_common_factor
        X_ne_zero Splits.X

private theorem rootShiftStage_eq_X_pow {xs : List ℝ} {k : ℕ} (hk : xs.length ≤ k) :
    rootShiftStage k xs = X ^ xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [rootShiftStage, rootPolynomial]
  | cons r xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [rootShiftStage, ih (by simp only [List.length_cons] at hk; lia),
        List.length_cons, pow_succ']

private noncomputable def polynomialShiftStage (f : ℝ[X]) (k : ℕ) : ℝ[X] :=
  C f.leadingCoeff * rootShiftStage k f.roots.toList

private theorem polynomialShiftStage_zero {f : ℝ[X]} (hf : f.Splits) :
    polynomialShiftStage f 0 = f := by
  simpa only [polynomialShiftStage, rootShiftStage, Multiset.coe_toList, rootPolynomial] using
    C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp hf)

private theorem polynomialShiftStage_data {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hfpos : HasPosLeadingCoeff f) (k : ℕ) :
    IsRealRootedIn (Icc (-1 : ℝ) 0) (polynomialShiftStage f k) ∧
      HasPosLeadingCoeff (polynomialShiftStage f k) ∧
      (polynomialShiftStage f k).natDegree = f.natDegree := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  refine ⟨(isRealRootedIn_rootShiftStage (fun r hr =>
    hf.mem_of_mem_roots (Multiset.mem_toList.mp hr)) k).C_mul hlc, ?_, ?_⟩
  · change 0 < (C f.leadingCoeff * rootShiftStage k f.roots.toList).leadingCoeff
    simpa only [leadingCoeff_mul, leadingCoeff_C, (rootShiftStage_monic k _).leadingCoeff,
      mul_one] using (show 0 < f.leadingCoeff from hfpos)
  · rw [polynomialShiftStage, natDegree_C_mul hlc, natDegree_rootShiftStage,
      Multiset.length_toList, hf.splits.natDegree_eq_card_roots]

private theorem strictInterl_polynomialShiftStage {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (k : ℕ) :
    StrictInterl (polynomialShiftStage f k) (polynomialShiftStage f (k + 1)) :=
  ((strictInterl_rootShiftStage (fun _ hr =>
    hf.mem_of_mem_roots (Multiset.mem_toList.mp hr)) k).C_mul_left
      (leadingCoeff_ne_zero.mpr hf.ne_zero)).C_mul_right (leadingCoeff_ne_zero.mpr hf.ne_zero)

private theorem diamondProductList_map_C_mul {α : Type*} (l : List α)
    (c : α → ℝ) (p : α → ℝ[X]) :
    diamondProductList (l.map fun a => C (c a) * p a) =
      C (l.map c).prod * diamondProductList (l.map p) := by
  induction l with
  | nil => simp [diamondProductList]
  | cons a l ih =>
    simp only [List.map_cons, diamondProductList, ih, betaProduct_C_mul_left,
      betaProduct_C_mul_right, List.prod_cons, map_mul, mul_assoc, mul_left_comm]

private theorem roots_diamondProductList_shift_end {fs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, f ≠ 0 ∧ f.Splits ∧ f.natDegree ≤ D) :
    (diamondProductList (fs.map fun f => polynomialShiftStage f D)).roots =
      (diamondProductList (fs.map fun f => X ^ f.natDegree)).roots := by
  have hmap : fs.map (fun f => polynomialShiftStage f D) =
      fs.map (fun f => C f.leadingCoeff * X ^ f.natDegree) := by
    apply List.map_congr_left
    intro f hmem
    rw [polynomialShiftStage, rootShiftStage_eq_X_pow (by
      rw [Multiset.length_toList, ← (hf f hmem).2.1.natDegree_eq_card_roots]
      exact (hf f hmem).2.2), Multiset.length_toList,
      ← (hf f hmem).2.1.natDegree_eq_card_roots]
  rw [hmap, diamondProductList_map_C_mul, roots_C_mul]
  apply List.prod_ne_zero
  intro hzero
  obtain ⟨f, hmem, hfzero⟩ := List.mem_map.mp hzero
  exact (leadingCoeff_ne_zero.mpr (hf f hmem).1) hfzero


private theorem rootCountAbove_diamondProductList_shift {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (n : ℕ) (t : ℝ) :
    ((diamondProductList fs).roots.filter (t < ·)).card ≤
        ((diamondProductList (fs.map fun f => polynomialShiftStage f n)).roots.filter
          (t < ·)).card ∧
      ((diamondProductList (fs.map fun f => polynomialShiftStage f n)).roots.filter (t < ·)).card ≤
        ((diamondProductList fs).roots.filter (t < ·)).card + n := by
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
        (diamondProductList (fs.map fun f => polynomialShiftStage f n))
        (diamondProductList (fs.map fun f => polynomialShiftStage f (n + 1))) := by
      apply strictInterl_diamondProductList
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        apply List.forall₂_same.mpr
        intro f hmem
        exact ⟨strictInterl_polynomialShiftStage (hf f hmem).1 n,
          (polynomialShiftStage_data (hf f hmem).1 (hf f hmem).2 n).2.2.trans
            (polynomialShiftStage_data (hf f hmem).1 (hf f hmem).2 (n + 1)).2.2.symm⟩
      · intro p hp
        obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hp
        exact ⟨(polynomialShiftStage_data (hf f hmem).1 (hf f hmem).2 n).1,
          (polynomialShiftStage_data (hf f hmem).1 (hf f hmem).2 n).2.1⟩
      · intro p hp
        obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hp
        exact ⟨(polynomialShiftStage_data (hf f hmem).1 (hf f hmem).2 (n + 1)).1,
          (polynomialShiftStage_data (hf f hmem).1 (hf f hmem).2 (n + 1)).2.1⟩
    have hcounts := rootCountAboveOriented_of_strictInterl hstep t
    have hle :
        ((diamondProductList (fs.map fun f => polynomialShiftStage f n)).roots.filter
          (t < ·)).card ≤
        ((diamondProductList (fs.map fun f => polynomialShiftStage f (n + 1))).roots.filter
          (t < ·)).card := by exact_mod_cast hcounts.1
    have hle' :
        ((diamondProductList (fs.map fun f => polynomialShiftStage f (n + 1))).roots.filter
          (t < ·)).card ≤
        ((diamondProductList (fs.map fun f => polynomialShiftStage f n)).roots.filter
          (t < ·)).card + 1 := by exact_mod_cast hcounts.2
    exact ⟨ih.1.trans hle, by lia⟩

/-- The uniform finite root-count bound: for fixed factor degrees, two arbitrary interval
products differ by at most the largest factor degree at every threshold. Dividing by the
common positive total degree gives the Kolmogorov bound of issue #2368, Theorem 4. -/
theorem abs_rootCountAbove_diamondProductList_sub_le {fs hs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h)
    (hdeg : fs.map natDegree = hs.map natDegree)
    (hD : ∀ f ∈ fs, f.natDegree ≤ D) (t : ℝ) :
    |(((diamondProductList fs).roots.filter (t < ·)).card : ℤ) -
      ((diamondProductList hs).roots.filter (t < ·)).card| ≤ D := by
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
  have hfc := rootCountAbove_diamondProductList_shift hf D t
  have hhc := rootCountAbove_diamondProductList_shift hh D t
  rw [roots_diamondProductList_shift_end (fun f hmem =>
    ⟨(hf f hmem).1.ne_zero, (hf f hmem).1.splits, hD f hmem⟩), heq] at hfc
  rw [roots_diamondProductList_shift_end (fun h hmem =>
    ⟨(hh h hmem).1.ne_zero, (hh h hmem).1.splits, hhD h hmem⟩)] at hhc
  apply abs_le.mpr
  constructor
  · have hb : (((diamondProductList hs).roots.filter (t < ·)).card : ℤ) ≤
        ((diamondProductList fs).roots.filter (t < ·)).card + D := by
      exact_mod_cast (by lia : ((diamondProductList hs).roots.filter (t < ·)).card ≤
        ((diamondProductList fs).roots.filter (t < ·)).card + D)
    linarith
  · have hb : (((diamondProductList fs).roots.filter (t < ·)).card : ℤ) ≤
        ((diamondProductList hs).roots.filter (t < ·)).card + D := by
      exact_mod_cast (by lia : ((diamondProductList fs).roots.filter (t < ·)).card ≤
        ((diamondProductList hs).roots.filter (t < ·)).card + D)
    linarith

/-- The order at zero of a finite diamond product is the largest input order. -/
theorem rootMultiplicity_diamondProductList_zero {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) :
    (diamondProductList fs).rootMultiplicity 0 =
      (fs.map fun f => f.rootMultiplicity 0).foldr max 0 := by
  induction fs with
  | nil => simp [diamondProductList]
  | cons f fs ih =>
    have ht := fun g hg => hf g (List.mem_cons_of_mem f hg)
    rw [diamondProductList, rootMultiplicity_betaProduct_one_zero
      ((hf f (by simp)).mono (fun r hr => hr.2))
      ((isRealRootedIn_diamondProductList ht).mono (fun r hr => hr.2)), ih ht]
    rfl

private theorem eval_diamondProductList_zero (fs : List ℝ[X]) :
    (diamondProductList fs).eval 0 = (fs.map fun f => f.eval 0).prod := by
  induction fs with
  | nil => simp [diamondProductList]
  | cons f fs ih =>
    rw [diamondProductList, betaProduct,
      eval_derivProduct_of_eval_eq_zero (by simp), betaCoeff_zero, one_mul, ih]
    rfl

private theorem exists_negative_root_upper_bound (s : Multiset ℝ) :
    ∃ t : ℝ, t < 0 ∧ ∀ r ∈ s, r < 0 → r ≤ t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨-1, by norm_num, by simp⟩
  | @cons r s ih =>
    obtain ⟨t, ht, hr⟩ := ih
    by_cases hr0 : r < 0
    · refine ⟨max r t, max_lt hr0 ht, ?_⟩
      intro x hx hx0
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hr x hx hx0).trans (le_max_right _ _)
    · refine ⟨t, ht, ?_⟩
      intro x hx hx0
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact (hr0 hx0).elim
      · exact hr x hx hx0

private theorem card_filter_gt_eq_rootMultiplicity_zero {p : ℝ[X]} {t : ℝ}
    (ht : t < 0) (hp : ∀ r ∈ p.roots, r ≤ 0)
    (hbound : ∀ r ∈ p.roots, r < 0 → r ≤ t) :
    (p.roots.filter (t < ·)).card = p.rootMultiplicity 0 := by
  rw [← count_roots, Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro r hr
  rw [eq_comm (a := (0 : ℝ))]
  constructor
  · intro htr
    by_contra hr0
    have hrneg : r < 0 := lt_of_le_of_ne (hp r hr) hr0
    exact (not_lt_of_ge (hbound r hr hrneg)) htr
  · rintro rfl
    exact ht

/-- The largest-degree root-count bound is attained by the two endpoint products, for
every prescribed finite list of degrees (issue #2368, sharpness in Theorem 4). -/
theorem exists_rootCountAbove_diamondProductList_endpoints (ds : List ℕ) :
    ∃ t : ℝ, t < 0 ∧
      (((diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter (t < ·)).card : ℤ) -
        ((diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter (t < ·)).card =
          ds.foldr max 0 := by
  let U := diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)
  let L := diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)
  have hX : IsRealRootedIn (Icc (-1 : ℝ) 0) (X : ℝ[X]) := IsRealRootedIn.X (by norm_num)
  have h1 : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + 1 : ℝ[X]) := by
    simpa using IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
  have hU : IsRealRootedIn (Icc (-1 : ℝ) 0) U := by
    apply isRealRootedIn_diamondProductList
    intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    exact hX.pow d
  have hL : IsRealRootedIn (Icc (-1 : ℝ) 0) L := by
    apply isRealRootedIn_diamondProductList
    intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    exact h1.pow d
  have hUm : U.rootMultiplicity 0 = ds.foldr max 0 := by
    change (diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).rootMultiplicity 0 = _
    rw [rootMultiplicity_diamondProductList_zero]
    · simp only [List.map_map, Function.comp_def]
      have hm (d : ℕ) : ((X : ℝ[X]) ^ d).rootMultiplicity 0 = d := by
        simpa only [C_0, sub_zero] using rootMultiplicity_X_sub_C_pow (0 : ℝ) d
      simp only [hm, List.map_id']
    · intro p hp
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
      exact hX.pow d
  have hL0 : L.eval 0 = 1 := by
    simp [L, eval_diamondProductList_zero, Function.comp_def]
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
theorem abs_rootCDF_diamondProductList_sub_le {fs hs : List ℝ[X]} {D N : ℕ}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h ∧ HasPosLeadingCoeff h)
    (hdeg : fs.map natDegree = hs.map natDegree) (hN : (fs.map natDegree).sum = N)
    (hNpos : 0 < N) (hD : ∀ f ∈ fs, f.natDegree ≤ D) (t : ℝ) :
    |(((diamondProductList fs).roots.filter (· ≤ t)).card : ℝ) / N -
      (((diamondProductList hs).roots.filter (· ≤ t)).card : ℝ) / N| ≤ (D : ℝ) / N := by
  have hcount : |(((diamondProductList fs).roots.filter (t < ·)).card : ℝ) -
      ((diamondProductList hs).roots.filter (t < ·)).card| ≤ D := by
    exact_mod_cast abs_rootCountAbove_diamondProductList_sub_le hf hh hdeg hD t
  have hcard {ps : List ℝ[X]}
      (hp : ∀ p ∈ ps, IsRealRootedIn (Icc (-1 : ℝ) 0) p)
      (hpd : (ps.map natDegree).sum = N) :
      (((diamondProductList ps).roots.filter (· ≤ t)).card : ℝ) +
        ((diamondProductList ps).roots.filter (t < ·)).card = N := by
    have he := congrArg Multiset.card
      (Multiset.filter_add_not (fun r : ℝ => r ≤ t) (diamondProductList ps).roots)
    have hd := natDegree_diamondProductList (fun p hmem => (hp p hmem).ne_zero)
    have hs := (isRealRootedIn_diamondProductList hp).splits.natDegree_eq_card_roots
    simp only [Multiset.card_add, not_le] at he
    exact_mod_cast (show ((diamondProductList ps).roots.filter (· ≤ t)).card +
      ((diamondProductList ps).roots.filter (t < ·)).card = N by lia)
  have hfcard := hcard (fun f hmem => (hf f hmem).1) hN
  have hhcard := hcard (fun h hmem => (hh h hmem).1) (hdeg ▸ hN)
  have heq : (((diamondProductList fs).roots.filter (· ≤ t)).card : ℝ) -
      ((diamondProductList hs).roots.filter (· ≤ t)).card =
        -((((diamondProductList fs).roots.filter (t < ·)).card : ℝ) -
          ((diamondProductList hs).roots.filter (t < ·)).card) := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [← sub_div, heq, abs_div, abs_neg, abs_of_pos hNr]
  exact (div_le_div_iff_of_pos_right hNr).mpr hcount

/-- The normalized bound is attained for every prescribed list of factor degrees with
positive total degree, at one threshold strictly below zero. -/
theorem exists_rootCDF_diamondProductList_endpoints (ds : List ℕ) (hds : ds.sum ≠ 0) :
    ∃ t : ℝ, t < 0 ∧
      |(((diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter
          (· ≤ t)).card : ℝ) / ds.sum -
        (((diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter
          (· ≤ t)).card : ℝ) / ds.sum| = ((ds.foldr max 0 : ℕ) : ℝ) / ds.sum := by
  obtain ⟨t, ht, hcount⟩ := exists_rootCountAbove_diamondProductList_endpoints ds
  have hcard (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      (((diamondProductList (ds.map fun d => (X + C a : ℝ[X]) ^ d)).roots.filter
        (· ≤ t)).card : ℝ) +
      ((diamondProductList (ds.map fun d => (X + C a : ℝ[X]) ^ d)).roots.filter
        (t < ·)).card = ds.sum := by
    have hlinear : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + C a : ℝ[X]) := by
      simpa only [map_neg, sub_neg_eq_add] using IsRealRootedIn.X_sub_C
        (show -a ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [ha.2], by linarith [ha.1]⟩)
    have hp : ∀ p ∈ ds.map (fun d => (X + C a : ℝ[X]) ^ d),
        IsRealRootedIn (Icc (-1 : ℝ) 0) p := by
      intro p hmem
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmem
      exact hlinear.pow d
    have hd := natDegree_diamondProductList (fun p hmem => (hp p hmem).ne_zero)
    have hsplit := (isRealRootedIn_diamondProductList hp).splits.natDegree_eq_card_roots
    have hn : (diamondProductList (ds.map fun d => (X + C a : ℝ[X]) ^ d)).natDegree =
        ds.sum := by
      simpa only [List.map_map, Function.comp_def, natDegree_pow, natDegree_X_add_C,
        mul_one, List.map_id'] using hd
    have he := congrArg Multiset.card (Multiset.filter_add_not (fun r : ℝ => r ≤ t)
      (diamondProductList (ds.map fun d => (X + C a : ℝ[X]) ^ d)).roots)
    simp only [Multiset.card_add, not_le] at he
    rw [← hsplit, hn] at he
    exact_mod_cast he
  have hL := hcard 1 (by norm_num)
  have hU := hcard 0 (by norm_num)
  simp only [C_1] at hL
  simp only [C_0, add_zero] at hU
  have hcr :
      (((diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter (t < ·)).card : ℝ) -
      ((diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter (t < ·)).card =
        ds.foldr max 0 := by exact_mod_cast hcount
  have heq :
      (((diamondProductList (ds.map fun d => (X + 1 : ℝ[X]) ^ d)).roots.filter
        (· ≤ t)).card : ℝ) -
      ((diamondProductList (ds.map fun d => (X : ℝ[X]) ^ d)).roots.filter
        (· ≤ t)).card = ds.foldr max 0 := by linarith
  refine ⟨t, ht, ?_⟩
  rw [← sub_div, heq, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (show (0 : ℝ) < ds.sum by exact_mod_cast Nat.pos_of_ne_zero hds)]

/-- A finite diamond product of repeated copies is the canonical diamond power. -/
theorem diamondProductList_replicate (f : ℝ[X]) (n : ℕ) :
    diamondProductList (List.replicate n f) =
      derivProductPow (X * (X + 1)) (betaCoeff 1) f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, diamondProductList, ih, derivProductPow_succ]
    rfl

/-- Equal-degree diamond powers have root-count discrepancy at most the kernel degree. -/
theorem abs_rootCountAbove_derivProductPow_sub_le {f h : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree = h.natDegree) (n : ℕ) (t : ℝ) :
    |(((derivProductPow (X * (X + 1)) (betaCoeff 1) f n).roots.filter (t < ·)).card : ℤ) -
      ((derivProductPow (X * (X + 1)) (betaCoeff 1) h n).roots.filter (t < ·)).card| ≤
        f.natDegree := by
  rw [← diamondProductList_replicate, ← diamondProductList_replicate]
  apply abs_rootCountAbove_diamondProductList_sub_le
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
theorem abs_rootCDF_derivProductPow_sub_le {f h : ℝ[X]} {n : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree = h.natDegree) (hd : f.natDegree ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    |(((derivProductPow (X * (X + 1)) (betaCoeff 1) f n).roots.filter (· ≤ t)).card : ℝ) /
        (n * f.natDegree) -
      (((derivProductPow (X * (X + 1)) (betaCoeff 1) h n).roots.filter (· ≤ t)).card : ℝ) /
        (n * f.natDegree)| ≤ 1 / (n : ℝ) := by
  have hb := abs_rootCDF_diamondProductList_sub_le (D := f.natDegree)
    (N := n * f.natDegree) (fs := List.replicate n f) (hs := List.replicate n h)
    (fun p hp => by have heq := List.eq_of_mem_replicate hp; subst p; exact ⟨hf, hfpos⟩)
    (fun p hp => by have heq := List.eq_of_mem_replicate hp; subst p; exact ⟨hh, hhpos⟩)
    (by simp only [List.map_replicate, hdeg])
    (by simp) (Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hd))
    (fun p hp => (List.eq_of_mem_replicate hp) ▸ le_rfl) t
  rw [diamondProductList_replicate, diamondProductList_replicate] at hb
  have heq : (f.natDegree : ℝ) / (n * f.natDegree) = 1 / (n : ℝ) := by
    have hdn : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  simpa only [Nat.cast_mul, heq] using hb

end RealRooted
