module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import RealRooted.Derivative.Algebra
import RealRooted.Mathlib.Algebra.Polynomial.FieldDivision
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Operations
import RealRooted.Interlacing.Residue
import RealRooted.Interlacing.ResidueCriterion
import RealRooted.Interlacing.SecondOrderClassification

/-!
# A sum of squares for consecutive zig-zag rows

We expand two rational functions by interpolation and exchange the two sums.
Taking a cofactor for the test polynomial gives the slope formula at a new root.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.ZigzagEulerian

variable {P Q U : ℝ[X]}

/-- The residue of the test polynomial divided by the row with both endpoints added,
at an interior simple root of the row. -/
def flux (P U : ℝ[X]) (u : ℝ) : ℝ :=
  U.eval u / ((u ^ 2 - 1) * P.derivative.eval u)

/-- The weighted derivative of the next row at one of its roots. -/
def slope (P Q : ℝ[X]) (s : ℝ) : ℝ :=
  (1 - s ^ 2) * Q.derivative.eval s / P.eval s

/-- The sum of squares that controls the lower terms in the recurrence. -/
def energy (P U : ℝ[X]) : ℝ :=
  ∑ u ∈ P.roots.toFinset, flux P U u ^ 2

/-- The residues of `U²/(P Q)` at the two sets of poles cancel. -/
private theorem residue_exchange (hp : P.Splits) (hn : P.roots.Nodup)
    (hq : Q.Splits) (hm : Q.roots.Nodup)
    (hu : U.natDegree < P.natDegree) (hv : U.natDegree < Q.natDegree)
    (hd : ∀ x ∈ P.roots, Q.eval x ≠ 0) :
    (∑ x ∈ P.roots.toFinset, U.eval x / P.derivative.eval x * (U.eval x / Q.eval x)) =
    ∑ y ∈ Q.roots.toFinset, U.eval y / Q.derivative.eval y * (-(U.eval y / P.eval y)) := by
  have he (y : ℝ) (hy : y ∈ Q.roots.toFinset) : P.eval y ≠ 0 := by
    intro h
    exact hd y ((mem_roots (ne_zero_of_natDegree_gt (by lia : 0 < P.natDegree))).mpr h)
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  trans ∑ x ∈ P.roots.toFinset, ∑ y ∈ Q.roots.toFinset,
      U.eval x / P.derivative.eval x * (U.eval y / Q.derivative.eval y / (x - y))
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [eval_div_eq_sum_residue_div hq hm (by lia)
      (degree_le_natDegree.trans_lt (by exact_mod_cast hv)) (hd x (Multiset.mem_toFinset.mp hx)),
      Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [eval_div_eq_sum_residue_div hp hn (by lia)
    (degree_le_natDegree.trans_lt (by exact_mod_cast hu)) (he y hy),
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← neg_sub x y, div_neg]
  ring

/-- A nonzero row with simple roots in the open interval. -/
structure IsRow (P : ℝ[X]) : Prop where
  /-- The row is nonzero. -/
  ne : P ≠ 0
  /-- All roots are real. -/
  splits : P.Splits
  /-- The roots are distinct. -/
  nodup : P.roots.Nodup
  /-- The roots lie strictly between the endpoints. -/
  inside : ∀ x ∈ P.roots, -1 < x ∧ x < 1

variable {x : ℝ}

theorem IsRow.deriv_ne (hp : IsRow P) (hx : x ∈ P.roots) :
    P.derivative.eval x ≠ 0 :=
  eval_derivative_ne_zero_of_rootMultiplicity_eq_one (isRoot_of_mem_roots hx)
    (by simpa [count_roots] using Multiset.count_eq_one_of_mem hp.nodup hx)

theorem IsRow.sq_lt (hp : IsRow P) (hx : x ∈ P.roots) : x ^ 2 < 1 := by
  obtain ⟨hl, hr⟩ := hp.inside x hx
  nlinarith

theorem IsRow.ends (hp : IsRow P) : P.eval (-1) ≠ 0 ∧ P.eval 1 ≠ 0 :=
  ⟨fun h ↦ (lt_irrefl _) (hp.inside _ ((mem_roots hp.ne).mpr h)).1,
   fun h ↦ (lt_irrefl _) (hp.inside _ ((mem_roots hp.ne).mpr h)).2⟩

private abbrev frame (P : ℝ[X]) : ℝ[X] := (X ^ 2 - 1) * P

private theorem factor : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
  rw [map_neg, map_one]
  ring

private theorem IsRow.frame_roots (hp : IsRow P) :
    (frame P).roots = 1 ::ₘ -1 ::ₘ P.roots := by
  rw [frame, factor, mul_assoc, roots_mul (mul_ne_zero (X_sub_C_ne_zero _)
    (mul_ne_zero (X_sub_C_ne_zero _) hp.ne)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hp.ne),
    roots_X_sub_C, roots_X_sub_C, Multiset.singleton_add, Multiset.singleton_add]

private theorem IsRow.frame_data (hp : IsRow P) :
    (frame P).Splits ∧ (frame P).roots.Nodup ∧ (frame P).natDegree = P.natDegree + 2 := by
  refine ⟨by
    rw [frame, factor]
    exact ((Splits.X_sub_C _).mul (.X_sub_C _)).mul hp.splits, ?_, ?_⟩
  · rw [hp.frame_roots]
    norm_num [hp.nodup, mem_roots hp.ne, IsRoot.def, hp.ends.1, hp.ends.2]
  · rw [frame, factor, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hp.ne,
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
    lia

private theorem IsRow.frame_sum (hp : IsRow P) (f : ℝ → ℝ) :
    ∑ x ∈ (frame P).roots.toFinset, f x =
      f 1 + (f (-1) + ∑ x ∈ P.roots.toFinset, f x) := by
  rw [hp.frame_roots, Multiset.toFinset_cons, Multiset.toFinset_cons, Finset.sum_insert,
    Finset.sum_insert] <;> norm_num [mem_roots hp.ne, IsRoot.def, hp.ends.1, hp.ends.2]

private theorem frame_deriv (P : ℝ[X]) (x : ℝ) :
    (frame P).derivative.eval x = 2 * x * P.eval x + (x ^ 2 - 1) * P.derivative.eval x := by
  simp [frame, derivative_mul, derivative_pow]

/-- Consecutive rows with the endpoint normalization and positive interior residues. -/
structure IsStep (P Q : ℝ[X]) : Prop where
  /-- The old row. -/
  left : IsRow P
  /-- The new row. -/
  right : IsRow Q
  /-- The degree goes up by one. -/
  degree : Q.natDegree = P.natDegree + 1
  /-- The right endpoint doubles. -/
  plus : Q.eval 1 = 2 * P.eval 1
  /-- At the left endpoint the sign changes too. -/
  minus : Q.eval (-1) = -2 * P.eval (-1)
  /-- The correction in the recurrence leaves positive residues. -/
  weight : ∀ u ∈ P.roots, 1 / 3 ≤ flux P Q u

theorem IsStep.eval_ne (h : IsStep P Q) (hx : x ∈ P.roots) : Q.eval x ≠ 0 := by
  intro hx0
  have hw := h.weight x hx
  rw [flux, hx0, zero_div] at hw
  norm_num at hw

theorem IsStep.old_ne (h : IsStep P Q) (hx : x ∈ Q.roots) : P.eval x ≠ 0 :=
  fun hz ↦ h.eval_ne ((mem_roots h.left.ne).mpr hz) (isRoot_of_mem_roots hx)

private theorem frame_ratio (h : IsStep P Q) :
    Q.eval 1 / (frame P).derivative.eval 1 = 1 ∧
    Q.eval (-1) / (frame P).derivative.eval (-1) = 1 := by
  obtain ⟨hl, hr⟩ := h.left.ends
  rw [frame_deriv, frame_deriv, h.plus, h.minus]
  constructor <;> norm_num [hl, hr]

/-- The total weight is the leading coefficient ratio less the two endpoint weights. -/
theorem IsStep.sum_flux (h : IsStep P Q) :
    2 + ∑ x ∈ P.roots.toFinset, flux P Q x = Q.leadingCoeff / P.leadingCoeff := by
  obtain ⟨hs, hn, hd⟩ := h.left.frame_data
  have hh := leadingCoeffRatio_eq_sum_residues (p := Q) hs hn (by rw [hd, h.degree])
  rw [h.left.frame_sum, (frame_ratio h).1, (frame_ratio h).2] at hh
  have hl : (frame P).leadingCoeff = P.leadingCoeff := by
    rw [frame, factor, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_sub_C,
      leadingCoeff_X_sub_C, one_mul, one_mul]
  rw [hl, ← add_assoc, one_add_one_eq_two] at hh
  rw [← hh]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [frame_deriv, (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)).eq_zero,
    mul_zero, zero_add, flux]

private theorem at_old_root (h : IsStep P Q) (hx : x ∈ P.roots) :
    U.eval x / (frame P).derivative.eval x * (U.eval x / Q.eval x) =
      flux P U x ^ 2 / flux P Q x := by
  have hxq := h.eval_ne hx
  have hxd := h.left.deriv_ne hx
  have hx2 := (h.left.sq_lt hx).ne
  rw [frame_deriv, (isRoot_of_mem_roots hx).eq_zero, mul_zero, zero_add, flux, flux]
  field_simp

private theorem at_new_root (h : IsStep P Q) (hx : x ∈ Q.roots) :
    U.eval x / Q.derivative.eval x * -(U.eval x / (frame P).eval x) =
      slope P Q x * flux Q U x ^ 2 := by
  have hxq := h.old_ne hx
  have hxd := h.right.deriv_ne hx
  have hx2 := (h.right.sq_lt hx).ne
  rw [slope, flux, frame, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  field_simp
  ring

/-- Sum of squares identity including both endpoints. No parity assumption is needed. -/
theorem IsStep.sum_slope_mul_flux_sq (h : IsStep P Q) (hu : U.natDegree ≤ P.natDegree) :
    ∑ y ∈ Q.roots.toFinset, slope P Q y * flux Q U y ^ 2 =
      (U.eval 1 / Q.eval 1) ^ 2 + ((U.eval (-1) / Q.eval (-1)) ^ 2 +
        ∑ x ∈ P.roots.toFinset, flux P U x ^ 2 / flux P Q x) := by
  obtain ⟨hs, hn, hd⟩ := h.left.frame_data
  have hdeg := h.degree
  have hz : ∀ x ∈ (frame P).roots, Q.eval x ≠ 0 := by
    rw [h.left.frame_roots]
    simp only [Multiset.mem_cons]
    rintro x (rfl | rfl | hx)
    · exact h.right.ends.2
    · exact h.right.ends.1
    · exact h.eval_ne hx
  have hh := residue_exchange (U := U) hs hn h.right.splits h.right.nodup (by lia) (by lia) hz
  rw [h.left.frame_sum] at hh
  refine Eq.trans (Finset.sum_congr rfl fun y hy ↦
    (at_new_root h (Multiset.mem_toFinset.mp hy)).symm) (hh.symm.trans ?_)
  rw [show (frame P).derivative.eval 1 = Q.eval 1 by rw [frame_deriv, h.plus]; ring,
    show (frame P).derivative.eval (-1) = Q.eval (-1) by rw [frame_deriv, h.minus]; ring,
    ← sq, ← sq]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ at_old_root h (Multiset.mem_toFinset.mp hx)

/-- A cofactor of the new row evaluated away from the deleted root. -/
private theorem cofactor_eval {s : ℝ} (hs : s ∈ Q.roots) (hxs : Q.eval x ≠ 0) :
    (Q /ₘ (X - C s)).eval x / Q.eval x = 1 / (x - s) := by
  have he := congrArg (eval x) (mul_divByMonic_eq_iff_isRoot.mpr (isRoot_of_mem_roots hs))
  rw [eval_mul, eval_sub, eval_X, eval_C] at he
  have hx : x ≠ s := fun h ↦ hxs (h.symm ▸ (isRoot_of_mem_roots hs).eq_zero)
  rw [div_eq_div_iff hxs (sub_ne_zero.mpr hx), one_mul, mul_comm, he]

private theorem cofactor_term (h : IsStep P Q) {s : ℝ} (hs : s ∈ Q.roots) (hx : x ∈ P.roots) :
    flux P (Q /ₘ (X - C s)) x ^ 2 / flux P Q x = flux P Q x / (x - s) ^ 2 := by
  have hw : flux P Q x ≠ 0 := (lt_of_lt_of_le (by norm_num) (h.weight x hx)).ne'
  have he : flux P (Q /ₘ (X - C s)) x = 1 / (x - s) * flux P Q x := by
    rw [← cofactor_eval hs (h.eval_ne hx), flux, flux]
    have := h.eval_ne hx
    field_simp
  rw [he, mul_pow, div_pow]
  field_simp

/-- Testing the sum of squares on a cofactor isolates the slope at one root. -/
theorem IsStep.slope_eq (h : IsStep P Q) {s : ℝ} (hs : s ∈ Q.roots) :
    slope P Q s = 2 * (1 + s ^ 2) +
      (1 - s ^ 2) ^ 2 * ∑ x ∈ P.roots.toFinset, flux P Q x / (x - s) ^ 2 := by
  have hs2 := h.right.sq_lt hs
  have hd := h.right.deriv_ne hs
  have hl := (h.right.inside s hs).1.ne
  have hr := (h.right.inside s hs).2.ne
  have he := h.sum_slope_mul_flux_sq (U := Q /ₘ (X - C s))
    (by rw [natDegree_divByMonic_X_sub_C, h.degree]; lia)
  rw [Finset.sum_eq_single_of_mem s (Multiset.mem_toFinset.mpr hs),
    cofactor_eval hs h.right.ends.2, cofactor_eval hs h.right.ends.1] at he
  · have hh : ∑ x ∈ P.roots.toFinset, flux P (Q /ₘ (X - C s)) x ^ 2 / flux P Q x =
        ∑ x ∈ P.roots.toFinset, flux P Q x / (x - s) ^ 2 :=
      Finset.sum_congr rfl fun _ hx ↦ cofactor_term h hs (Multiset.mem_toFinset.mp hx)
    have hv : flux Q (Q /ₘ (X - C s)) s = 1 / (s ^ 2 - 1) := by
      rw [flux, eval_divByMonic_at_root (isRoot_of_mem_roots hs)]
      field_simp
    rw [hh, hv] at he
    have hc : (1 / (1 - s)) ^ 2 + (1 / (-1 - s)) ^ 2 =
        2 * (1 + s ^ 2) / (s ^ 2 - 1) ^ 2 := by
      rw [show s ^ 2 - 1 = (1 - s) * (-1 - s) by ring]
      field_simp
      ring
    rw [← add_assoc, hc, div_pow, one_pow, ← mul_div_assoc, mul_one] at he
    have hz := (div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hs2.ne))).mp he
    rw [hz, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hs2.ne))]
    ring
  · intro y hy hys
    rw [flux, eval_divByMonic_at_other_root (isRoot_of_mem_roots hs)
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)) hys, zero_div, zero_pow (by decide),
      mul_zero]

/-- Pairing opposite evaluations gives a uniform lower bound on each kernel. -/
private theorem kernel_pair {u s : ℝ} (hu : u ^ 2 < 1) (hs : s ^ 2 < 1)
    (hne : u ≠ s) (hneg : u ≠ -s) :
    2 ≤ 1 / (u - s) ^ 2 + 1 / (u - -s) ^ 2 := by
  have ha : (u ^ 2 - s ^ 2) ^ 2 ≤ u ^ 2 + s ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg s), mul_pos (sub_pos.mpr hu) (sub_pos.mpr hs)]
  field_simp
  rw [le_div_iff₀ (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hneg)))]
  linarith

/-- Positivity of this slope gives the interlacing sign at every new root. -/
theorem IsStep.two_le_slope (h : IsStep P Q) {s : ℝ} (hs : s ∈ Q.roots) :
    2 ≤ slope P Q s := by
  rw [h.slope_eq hs]
  apply le_add_of_le_of_nonneg (by nlinarith [sq_nonneg s])
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun u hu ↦ ?_)
  exact div_nonneg (le_trans (by norm_num) (h.weight _ (Multiset.mem_toFinset.mp hu)))
    (sq_nonneg _)

/-- We need only the symmetry of the slope, so we need not pair the old roots. -/
private theorem IsStep.slope_neg (h : IsStep P Q) {a s : ℝ} (ha : a ≠ 0)
    (hp : P.comp (-X) = C a * P) (hq : Q.comp (-X) = C (-a) * Q)
    (hs : s ∈ Q.roots) : -s ∈ Q.roots ∧ slope P Q (-s) = slope P Q s := by
  have he := congrArg (eval s) hp
  have hf := congrArg (eval s) hq
  have hg := congrArg (fun R : ℝ[X] ↦ R.derivative.eval s) hq
  simp only [derivative_comp, derivative_neg, derivative_X, derivative_C_mul,
    eval_mul, eval_C, eval_comp, eval_neg, eval_X, eval_one] at he hf hg
  constructor
  · rw [mem_roots h.right.ne, IsRoot.def, hf, (isRoot_of_mem_roots hs).eq_zero, mul_zero]
  · have hg' : Q.derivative.eval (-s) = a * Q.derivative.eval s := by linarith
    have := h.old_ne hs
    rw [slope, slope, hg', he, neg_sq]
    field_simp

private theorem IsStep.three_le_slope_of_sum (h : IsStep P Q) {s : ℝ}
    (hs : s ∈ Q.roots) (ht : -s ∈ Q.roots) (he : slope P Q (-s) = slope P Q s)
    (hw : 1 ≤ ∑ u ∈ P.roots.toFinset, flux P Q u) : 3 ≤ slope P Q s := by
  have hh : 2 ≤ (∑ u ∈ P.roots.toFinset, flux P Q u / (u - s) ^ 2) +
      ∑ u ∈ P.roots.toFinset, flux P Q u / (u - -s) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply le_trans (b := 2 * ∑ u ∈ P.roots.toFinset, flux P Q u) (by linarith)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hr := Multiset.mem_toFinset.mp hu
    have hp := (isRoot_of_mem_roots hr).eq_zero
    have hk := kernel_pair (h.left.sq_lt hr) (h.right.sq_lt hs)
      (fun he ↦ h.old_ne hs (he ▸ hp)) (fun he ↦ h.old_ne ht (he ▸ hp))
    have hn : 0 ≤ flux P Q u := le_trans (by norm_num) (h.weight u hr)
    simpa only [add_mul, div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right hk hn
  have ha := mul_le_mul_of_nonneg_left hh (sq_nonneg (1 - s ^ 2))
  have hb := h.slope_eq ht
  rw [neg_sq, he] at hb
  linarith [h.slope_eq hs, sq_nonneg (s ^ 2)]

private theorem IsStep.three_le_slope_of_zero (h : IsStep P Q) {s : ℝ}
    (hs : s ∈ Q.roots) (h0 : 0 ∈ P.roots) : 3 ≤ slope P Q s := by
  have hs0 : s ≠ 0 := fun he ↦ h.old_ne hs (he.symm ▸ (isRoot_of_mem_roots h0).eq_zero)
  have hc : (1 / 3 : ℝ) / s ^ 2 ≤
      ∑ u ∈ P.roots.toFinset, flux P Q u / (u - s) ^ 2 := by
    apply le_trans _ (Finset.single_le_sum (f := fun u ↦ flux P Q u / (u - s) ^ 2)
      (fun u hu ↦ div_nonneg (le_trans (by norm_num)
        (h.weight u (Multiset.mem_toFinset.mp hu))) (sq_nonneg _)) (Multiset.mem_toFinset.mpr h0))
    rw [zero_sub, neg_sq]
    exact div_le_div_of_nonneg_right (h.weight 0 h0) (sq_nonneg _)
  rw [h.slope_eq hs]
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) _)
  field_simp
  rw [le_div_iff₀ (sq_pos_of_ne_zero hs0)]
  nlinarith [sq_nonneg (14 * s ^ 2 - 5)]

/-- A slope bound uniform from the first nonconstant row onwards. -/
theorem IsStep.three_le_slope (h : IsStep P Q)
    (hp : P.comp (-X) = C ((-1 : ℝ) ^ P.natDegree) * P)
    (hq : Q.comp (-X) = C (-((-1 : ℝ) ^ P.natDegree)) * Q)
    (hl : 2 ≤ P.natDegree → 3 ≤ Q.leadingCoeff / P.leadingCoeff)
    (hd : P.natDegree ≠ 0) {s : ℝ} (hs : s ∈ Q.roots) : 3 ≤ slope P Q s := by
  by_cases hn : P.natDegree = 1
  · apply h.three_le_slope_of_zero hs
    have he := congrArg (eval 0) hp
    simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C, hn, pow_one] at he
    rw [mem_roots h.left.ne, IsRoot.def]
    linarith
  obtain ⟨ht, he⟩ := h.slope_neg (by simp) hp hq hs
  apply h.three_le_slope_of_sum hs ht he
  linarith [h.sum_flux, hl (by lia)]

/-- The diagonal entry vanishes. -/
theorem energy_self (P : ℝ[X]) : energy P P = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [flux, (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)).eq_zero, zero_div]
  norm_num

/-- Each squared residue is at most the sum. -/
theorem flux_sq_le_energy (U : ℝ[X]) (hx : x ∈ P.roots) :
    flux P U x ^ 2 ≤ energy P U :=
  Finset.single_le_sum (f := fun u ↦ flux P U u ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Multiset.mem_toFinset.mpr hx)

private theorem IsStep.energy_le_of_slope (h : IsStep P Q)
    (hu : U.natDegree ≤ P.natDegree)
    (he : U.eval (-1) ^ 2 = U.eval 1 ^ 2) (hf : Q.eval (-1) ^ 2 = Q.eval 1 ^ 2)
    {c : ℝ} (hc : ∀ s ∈ Q.roots, c ≤ slope P Q s) :
    c * energy Q U ≤ 3 * energy P U + 2 * (U.eval 1 / Q.eval 1) ^ 2 := by
  have hh : c * energy Q U ≤ ∑ y ∈ Q.roots.toFinset, slope P Q y * flux Q U y ^ 2 := by
    rw [energy, Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
      (hc y (Multiset.mem_toFinset.mp hy)) (sq_nonneg _)
  have ht : (∑ x ∈ P.roots.toFinset, flux P U x ^ 2 / flux P Q x) ≤ 3 * energy P U := by
    rw [energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hw := h.weight _ (Multiset.mem_toFinset.mp hx)
    rw [div_le_iff₀ (by linarith : 0 < flux P Q x)]
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (flux P U x))]
  rw [h.sum_slope_mul_flux_sq hu, div_pow, div_pow, he, hf] at hh
  rw [div_pow]
  linarith

/-- Propagate the invariant `3 Z + (U(1)/P(1))² ≤ 1`. The very first step uses
only the endpoint contribution, since the constant row has no roots. -/
theorem IsStep.energy_bound (h : IsStep P Q)
    (hu : U.natDegree ≤ P.natDegree)
    (he : U.eval (-1) ^ 2 = U.eval 1 ^ 2) (hf : Q.eval (-1) ^ 2 = Q.eval 1 ^ 2)
    (hs : P.natDegree ≠ 0 → ∀ s ∈ Q.roots, 3 ≤ slope P Q s)
    (hb : 3 * energy P U + (U.eval 1 / P.eval 1) ^ 2 ≤ 1) :
    3 * energy Q U + (U.eval 1 / Q.eval 1) ^ 2 ≤ 1 := by
  have hr : (U.eval 1 / P.eval 1) ^ 2 = 4 * (U.eval 1 / Q.eval 1) ^ 2 := by
    rw [h.plus, div_mul_eq_div_div]
    ring
  rw [hr] at hb
  by_cases hd : P.natDegree = 0
  · have hz : energy P U = 0 := by
      rw [energy, eq_C_of_natDegree_eq_zero hd]
      simp
    have hh := h.energy_le_of_slope hu he hf fun _ hx ↦ h.two_le_slope hx
    linarith
  · linarith [h.energy_le_of_slope hu he hf (hs hd), sq_nonneg (U.eval 1 / Q.eval 1)]

end RealRooted.ZigzagEulerian
