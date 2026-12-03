module

public import RealRooted.RootPolynomial
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Replacing roots by an interval endpoint

Successive replacement of roots in `[-1,0]` by zero preserves degree and gives an
interlacing chain. Source: RealRooted issue #2368, Theorem 4, and the unpublished
manuscript in issue #2369, equation (12).
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- Replace the first `k` roots in a list by zero, preserving all remaining roots. -/
noncomputable def rootShiftStage : ℕ → List ℝ → ℝ[X]
  | 0, xs => rootPolynomial (xs : Multiset ℝ)
  | _ + 1, [] => 1
  | k + 1, _ :: xs => X * rootShiftStage k xs

/-- With no roots moved, a list head contributes its original linear factor. -/
theorem rootShiftStage_zero_cons (r : ℝ) (xs : List ℝ) :
    rootShiftStage 0 (r :: xs) = (X - C r) * rootShiftStage 0 xs := by
  simp [rootShiftStage, rootPolynomial]

/-- Root replacement preserves monicity. -/
theorem rootShiftStage_monic (k : ℕ) (xs : List ℝ) :
    (rootShiftStage k xs).Monic := by
  induction k generalizing xs with
  | zero => exact rootPolynomial_monic _
  | succ k ih =>
    cases xs with
    | nil => exact monic_one
    | cons r xs => exact monic_X.mul (ih xs)

/-- Moving roots to zero preserves the length degree of the root polynomial. -/
theorem natDegree_rootShiftStage (k : ℕ) (xs : List ℝ) :
    (rootShiftStage k xs).natDegree = xs.length := by
  induction k generalizing xs with
  | zero => simp [rootShiftStage]
  | succ k ih =>
    cases xs with
    | nil => simp [rootShiftStage]
    | cons r xs =>
      rw [rootShiftStage, natDegree_X_mul (rootShiftStage_monic k xs).ne_zero, ih,
        List.length_cons]

/-- Root replacement by zero preserves the closed unit interval. -/
theorem isRealRootedIn_rootShiftStage {xs : List ℝ}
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

/-- Each simultaneous root-replacement round is a directed weak interlacing step. -/
theorem strictInterl_rootShiftStage {xs : List ℝ}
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

/-- After sufficiently many rounds all listed roots have moved to zero. -/
theorem rootShiftStage_eq_X_pow {xs : List ℝ} {k : ℕ} (hk : xs.length ≤ k) :
    rootShiftStage k xs = X ^ xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [rootShiftStage, rootPolynomial]
  | cons r xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [rootShiftStage, ih (by simp only [List.length_cons] at hk; lia),
        List.length_cons, pow_succ']

/-- Move roots to zero successively, retaining the leading coefficient. -/
noncomputable def polynomialShiftStage (f : ℝ[X]) (k : ℕ) : ℝ[X] :=
  C f.leadingCoeff * rootShiftStage k f.roots.toList

/-- The initial root-replacement stage is the original split polynomial. -/
theorem polynomialShiftStage_zero {f : ℝ[X]} (hf : f.Splits) :
    polynomialShiftStage f 0 = f := by
  simpa only [polynomialShiftStage, rootShiftStage, Multiset.coe_toList, rootPolynomial] using
    C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp hf)

/-- Root replacement preserves the interval, positive leading sign, and degree. -/
theorem polynomialShiftStage_spec {f : ℝ[X]}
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

/-- Consecutive root-replacement stages are directed weak interlacers. -/
theorem strictInterl_polynomialShiftStage {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (k : ℕ) :
    StrictInterl (polynomialShiftStage f k) (polynomialShiftStage f (k + 1)) :=
  ((strictInterl_rootShiftStage (fun _ hr =>
    hf.mem_of_mem_roots (Multiset.mem_toList.mp hr)) k).C_mul_left
      (leadingCoeff_ne_zero.mpr hf.ne_zero)).C_mul_right (leadingCoeff_ne_zero.mpr hf.ne_zero)

/-- Finitely many negative real numbers admit a common negative upper bound. -/
theorem exists_negative_root_upper_bound (s : Multiset ℝ) :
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

/-- Above a threshold containing all negative roots, only zero roots remain. -/
theorem card_filter_gt_eq_rootMultiplicity_zero {p : ℝ[X]} {t : ℝ}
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

end RealRooted
