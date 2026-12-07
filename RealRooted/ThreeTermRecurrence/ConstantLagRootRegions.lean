module

public import RealRooted.ThreeTermRecurrence.ShiftedChebyshevFamily
import RealRooted.ThreeTermRecurrence.ShiftedChebyshevRootRegions
import Mathlib.Analysis.Real.Sqrt
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# All-row root regions for constant negative lag

For `b > 0`, all rows of `constantLagFamily b d c` have nonpositive roots
exactly when `2 * b ≤ d` and `-(d + sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ c`.
Every root is then strictly negative. This includes the repeated characteristic
root at `d = 2 * b`.

For necessity we use the infimum of the positive consecutive evaluation ratios.
This replaces the tridiagonal-matrix argument in issue #2290 and avoids a
separate limiting argument at the repeated-root boundary.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A positive scalar recurrence bounds its center and initial ratio. -/
private theorem scalar_necessary {b d : ℝ} (hb : 0 < b) (s : ℕ → ℝ)
    (hs : ∀ n, 0 < s n)
    (hrec : ∀ n, s (n + 2) = d * s (n + 1) - b ^ 2 * s n) :
    2 * b ≤ d ∧ (d - Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ s 1 / s 0 := by
  let u := fun n => s (n + 1) / s n
  have hu : ∀ n, 0 < u n := fun n => div_pos (hs _) (hs _)
  have hurec (n : ℕ) : u (n + 1) = d - b ^ 2 / u n := by
    dsimp [u]
    rw [hrec]
    field_simp [ne_of_gt (hs n), ne_of_gt (hs (n + 1))]
  let L := sInf (Set.range u)
  have hne : (Set.range u).Nonempty := Set.range_nonempty u
  have hbounded : BddBelow (Set.range u) :=
    ⟨0, by rintro x ⟨n, rfl⟩; exact (hu n).le⟩
  have hL (n : ℕ) : L ≤ u n := csInf_le hbounded (Set.mem_range_self n)
  have hdL : 0 < d - L := by
    have := hL 1
    rw [hurec 0] at this
    have := div_pos (sq_pos_of_pos hb) (hu 0)
    linarith
  have hbound (n : ℕ) : b ^ 2 / (d - L) ≤ u n := by
    apply (div_le_iff₀ hdL).2
    have h := hL (n + 1)
    rw [hurec n] at h
    have h' := (div_le_iff₀ (hu n)).mp (show b ^ 2 / u n ≤ d - L by linarith)
    nlinarith
  have hLL : b ^ 2 / (d - L) ≤ L :=
    le_csInf hne (by rintro x ⟨n, rfl⟩; exact hbound n)
  have hLpos : 0 < L := lt_of_lt_of_le (div_pos (sq_pos_of_pos hb) hdL) hLL
  have hquad : b ^ 2 ≤ L * (d - L) := (div_le_iff₀ hdL).mp hLL
  have hd : 2 * b ≤ d := by
    nlinarith [sq_nonneg (L - b)]
  have hdisc : 0 ≤ d ^ 2 - 4 * b ^ 2 := by nlinarith
  have hsqrt := Real.sq_sqrt hdisc
  have hsqrt0 := Real.sqrt_nonneg (d ^ 2 - 4 * b ^ 2)
  have hlow : (d - Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ L := by
    by_contra h
    have hdiff : Real.sqrt (d ^ 2 - 4 * b ^ 2) < d - 2 * L := by linarith
    have hsq := sq_lt_sq₀ hsqrt0 (by linarith : 0 ≤ d - 2 * L) |>.2 hdiff
    nlinarith
  exact ⟨hd, hlow.trans (hL 0)⟩

/-- The two positive characteristic roots, including their coincident boundary. -/
private theorem characteristic_roots {b d : ℝ} (hb : 0 < b) (hd : 2 * b ≤ d) :
    let l := (d - Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2
    let u := (d + Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2
    0 < l ∧ 0 < u ∧ l + u = d ∧ l * u = b ^ 2 := by
  have hdpos : 0 < d := by linarith
  have hdisc : 0 ≤ d ^ 2 - 4 * b ^ 2 := by nlinarith
  have hsqrt := Real.sq_sqrt hdisc
  have hsqrt0 := Real.sqrt_nonneg (d ^ 2 - 4 * b ^ 2)
  dsimp only
  refine ⟨?_, by positivity, by ring, ?_⟩ <;> nlinarith [sq_pos_of_pos hb]

/-- The admissible parameter region gives strictly positive evaluations on the
closed nonnegative ray, even when the characteristic roots coincide. -/
theorem constantLagFamily_eval_pos_of_nonneg
    {b d c : ℝ} (hb : 0 < b) (hd : 2 * b ≤ d)
    (hc : -(d + Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ c)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 < (constantLagFamily b d c n).eval x := by
  let l := (d - Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2
  let u := (d + Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2
  have hchar := characteristic_roots hb hd
  change 0 < l ∧ 0 < u ∧ l + u = d ∧ l * u = b ^ 2 at hchar
  obtain ⟨hl, hu, hsum, hprod⟩ := hchar
  have hcu : 0 ≤ u + c := by dsimp [u]; linarith
  have hpair : ∀ n, 0 < (constantLagFamily b d c n).eval x ∧
      l * (constantLagFamily b d c n).eval x ≤
        (constantLagFamily b d c (n + 1)).eval x := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.zero_add, constantLagFamily_zero, constantLagFamily_one,
          eval_one, eval_add, eval_X, eval_C, mul_one]
        exact ⟨zero_lt_one, by linarith⟩
    | succ n ih =>
        have hp : 0 < (constantLagFamily b d c (n + 1)).eval x :=
          lt_of_lt_of_le (mul_pos hl ih.1) ih.2
        refine ⟨hp, ?_⟩
        rw [show n + 1 + 1 = n + 2 by lia, constantLagFamily_add_two]
        simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C]
        have hm := mul_le_mul_of_nonneg_left ih.2 hu.le
        have hxq := mul_nonneg hx hp.le
        nlinarith [hprod]
  exact (hpair n).1

/-- In the admissible all-row region, every root is strictly negative. -/
theorem constantLagFamily_isRoot_neg
    {b d c : ℝ} (hb : 0 < b) (hd : 2 * b ≤ d)
    (hc : -(d + Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ c)
    (n : ℕ) {r : ℝ} (hr : (constantLagFamily b d c n).IsRoot r) : r < 0 := by
  by_contra h
  exact (constantLagFamily_eval_pos_of_nonneg hb hd hc (le_of_not_gt h) n).ne' hr

/-- The sharp arbitrary-center all-row criterion from issue #2290. -/
theorem forall_constantLagFamily_isRoot_nonpos_iff
    {b : ℝ} (hb : 0 < b) (d c : ℝ) :
    (∀ n r, (constantLagFamily b d c n).IsRoot r → r ≤ 0) ↔
      2 * b ≤ d ∧ -(d + Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ c := by
  constructor
  · intro hroots
    let s := fun n => (constantLagFamily b d c n).eval 0
    have hs0 : s 0 = 1 := by simp [s]
    have hrec (n : ℕ) : s (n + 2) = d * s (n + 1) - b ^ 2 * s n := by
      simp only [s, constantLagFamily_add_two, eval_sub, eval_mul, eval_add,
        eval_X, eval_C, zero_add]
    have hs : ∀ n, 0 ≤ s n := by
      intro n
      have hm := (constantLagFamily_isMonicOfDegree b d c n).monic
      have hsplit := (constantLagFamily_strictInterl hb.ne' d c n).1.2
      have hnn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hsplit).2
        ⟨hasPosLeadingCoeff_of_monic hm,
          fun r hr => hroots n r ((mem_roots hm.ne_zero).mp hr)⟩).1
      simpa only [coeff_zero_eq_eval_zero] using hnn 0
    have hspos : ∀ n, 0 < s n := by
      intro n
      induction n with
      | zero => rw [hs0]; exact zero_lt_one
      | succ n ih =>
          by_contra h
          have heq : s (n + 1) = 0 := le_antisymm (le_of_not_gt h) (hs _)
          have hnext := hs (n + 2)
          rw [hrec, heq, mul_zero, zero_sub] at hnext
          have hmul := mul_pos (sq_pos_of_pos hb) ih
          linarith
    obtain ⟨hd, hc⟩ := scalar_necessary hb s hspos hrec
    have hs1 : s 1 = d + c := by simp [s]
    rw [hs1, hs0, div_one] at hc
    exact ⟨hd, by linarith⟩
  · rintro ⟨hd, hc⟩ n r hr
    exact (constantLagFamily_isRoot_neg hb hd hc n hr).le

/-- The same parameter region characterizes strict negativity for all rows. -/
theorem forall_constantLagFamily_isRoot_neg_iff
    {b : ℝ} (hb : 0 < b) (d c : ℝ) :
    (∀ n r, (constantLagFamily b d c n).IsRoot r → r < 0) ↔
      2 * b ≤ d ∧ -(d + Real.sqrt (d ^ 2 - 4 * b ^ 2)) / 2 ≤ c := by
  constructor
  · intro h
    exact (forall_constantLagFamily_isRoot_nonpos_iff hb d c).mp
      (fun n r hr => (h n r hr).le)
  · rintro ⟨hd, hc⟩ n r hr
    exact constantLagFamily_isRoot_neg hb hd hc n hr

/-- Reflection about the center negates the initial perturbation. -/
theorem constantLagFamily_eval_neg_two_mul_sub (b d c x : ℝ) : ∀ n,
    (constantLagFamily b d c n).eval (-2 * d - x) =
      (-1 : ℝ) ^ n * (constantLagFamily b d (-c) n).eval x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp only [constantLagFamily_zero, eval_one, pow_zero, one_mul]
  | one =>
      simp only [constantLagFamily_one, eval_add, eval_X, eval_C, pow_one]
      ring
  | more n ih ih_succ =>
      rw [constantLagFamily_add_two, constantLagFamily_add_two]
      simp only [eval_sub, eval_mul, eval_add, eval_X, eval_C]
      rw [ih, ih_succ]
      ring

/-- The nonpositive-root all-row criterion at center two and unit lag. -/
theorem forall_shiftedChebyshevFamily_isRoot_nonpos_iff (c : ℝ) :
    (∀ n r, (shiftedChebyshevFamily c n).IsRoot r → r ≤ 0) ↔ -1 ≤ c := by
  have h := forall_constantLagFamily_isRoot_nonpos_iff (b := 1) zero_lt_one 2 c
  norm_num [shiftedChebyshevFamily] at h ⊢
  exact h

/-- At the sharp all-row boundary every root is still strictly negative. -/
theorem forall_shiftedChebyshevFamily_isRoot_neg_iff (c : ℝ) :
    (∀ n r, (shiftedChebyshevFamily c n).IsRoot r → r < 0) ↔ -1 ≤ c := by
  have h := forall_constantLagFamily_isRoot_neg_iff (b := 1) zero_lt_one 2 c
  norm_num [shiftedChebyshevFamily] at h ⊢
  exact h

/-- The closed-interval all-row criterion for the shifted Chebyshev family. -/
theorem forall_shiftedChebyshevFamily_isRoot_mem_Icc_iff (c : ℝ) :
    (∀ n r, (shiftedChebyshevFamily c n).IsRoot r → r ∈ Set.Icc (-4) 0) ↔
      |c| ≤ 1 := by
  have hreflect (n : ℕ) (x : ℝ) :
      (shiftedChebyshevFamily c n).eval (-4 - x) =
        (-1 : ℝ) ^ n * (shiftedChebyshevFamily (-c) n).eval x := by
    simpa only [shiftedChebyshevFamily, show (-2 * (2 : ℝ)) = -4 by norm_num] using
      constantLagFamily_eval_neg_two_mul_sub 1 2 c x n
  constructor
  · intro h
    have hc := (forall_shiftedChebyshevFamily_isRoot_nonpos_iff c).mp
      (fun n r hr => (h n r hr).2)
    have hnc := (forall_shiftedChebyshevFamily_isRoot_nonpos_iff (-c)).mp
      (fun n r hr => by
        have hroot : (shiftedChebyshevFamily c n).IsRoot (-4 - r) := by
          rw [IsRoot.def, hreflect, hr, mul_zero]
        linarith [(h n (-4 - r) hroot).1])
    exact abs_le.mpr ⟨hc, by linarith⟩
  · intro hc n r hr
    by_cases hn : n = 0
    · subst n
      simp only [shiftedChebyshevFamily, constantLagFamily_zero, IsRoot.def,
        eval_one, one_ne_zero] at hr
    · exact (shiftedChebyshevFamily_isRoot_mem_Icc_iff c n (Nat.pos_of_ne_zero hn)).mpr
        (hc.trans (le_add_of_nonneg_right (by positivity))) r hr

/-- In the all-row interval region, the roots avoid both endpoints. -/
theorem forall_shiftedChebyshevFamily_isRoot_mem_Ioo_iff (c : ℝ) :
    (∀ n r, (shiftedChebyshevFamily c n).IsRoot r → r ∈ Set.Ioo (-4) 0) ↔
      |c| ≤ 1 := by
  constructor
  · intro h
    exact (forall_shiftedChebyshevFamily_isRoot_mem_Icc_iff c).mp
      (fun n r hr => ⟨(h n r hr).1.le, (h n r hr).2.le⟩)
  · intro hc n r hr
    have hupper := (forall_shiftedChebyshevFamily_isRoot_neg_iff c).mpr
      (abs_le.mp hc).1 n r hr
    have hreflect := constantLagFamily_eval_neg_two_mul_sub 1 2 (-c) r n
    have hroot : (shiftedChebyshevFamily (-c) n).IsRoot (-4 - r) := by
      change (constantLagFamily 1 2 (-c) n).eval (-4 - r) = 0
      rw [show (-4 - r : ℝ) = -2 * 2 - r by ring, hreflect, neg_neg]
      exact mul_eq_zero.mpr (Or.inr hr)
    have hlower := (forall_shiftedChebyshevFamily_isRoot_neg_iff (-c)).mpr
      (by have := (abs_le.mp hc).2; linarith) n (-4 - r) hroot
    exact ⟨by linarith, hupper⟩

end RealRooted
