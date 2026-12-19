module

public import RealRooted.EulerBidiagonal.QuadraticEulerStep
public import RealRooted.Interlacing.RootCountSigns
import RealRooted.RootCounting.SignChanges
import RealRooted.Interlacing.Residue
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.MaWang.StrictSigns.RootSigns

/-!
# Comparison roots of the general Euler step

For `q` with simple negative roots, the zeros of `generalComparison κ a b v q` interlace the roots
of `q` (with one extra zero to the left when `v > 0` and one positive zero when `v < 0`), and
`generalStep q` has the sign opposite to `q` at each nonpositive comparison zero.  These are the
inputs for locating the roots of `generalStep q` (`EulerBidiagonal.Location`).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.EulerBidiagonal

private lemma generalComparison_eq (κ a b v : ℝ) (p : ℝ[X]) :
    generalComparison κ a b v p =
      C (2 * κ) * theta p + C (κ * (a + b + 1)) * p + C v * (X * p) := by
  simp only [generalComparison, C_mul, C_add, C_1, C_ofNat]
  ring

/-- Coefficients of the comparison polynomial. -/
theorem coeff_generalComparison_succ (κ a b v : ℝ) (p : ℝ[X]) (k : ℕ) :
    (generalComparison κ a b v p).coeff (k + 1) =
      κ * (2 * ((k + 1 : ℕ) : ℝ) + (a + b + 1)) * p.coeff (k + 1) + v * p.coeff k := by
  rw [generalComparison_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_theta]
  ring

/-- The constant coefficient of the comparison polynomial. -/
theorem coeff_zero_generalComparison (κ a b v : ℝ) (p : ℝ[X]) :
    (generalComparison κ a b v p).coeff 0 = κ * (a + b + 1) * p.coeff 0 := by
  rw [generalComparison_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_theta, Nat.cast_zero, zero_mul]
  ring

/-- Degree and leading coefficient of the comparison polynomial when `v = 0`. -/
theorem generalComparison_natDegree_of_v_eq_zero (κ a b : ℝ) (q : ℝ[X]) (m : ℕ)
    (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b)
    (hqdeg : q.natDegree = m) (hqpos : 0 < q.leadingCoeff) :
    (generalComparison κ a b 0 q).natDegree = m ∧
      0 < (generalComparison κ a b 0 q).leadingCoeff := by
  have htop : (generalComparison κ a b 0 q).coeff m =
      κ * (2 * (m : ℝ) + (a + b + 1)) * q.leadingCoeff := by
    cases m with
    | zero =>
      rw [coeff_zero_generalComparison]
      simp [leadingCoeff, hqdeg]
    | succ k =>
      rw [coeff_generalComparison_succ]
      simp [leadingCoeff, hqdeg]
  have hpos : 0 < κ * (2 * (m : ℝ) + (a + b + 1)) * q.leadingCoeff := by positivity
  have hle : (generalComparison κ a b 0 q).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    cases k with
    | zero => lia
    | succ k =>
      rw [coeff_generalComparison_succ]
      have h1 : q.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      rw [h1]
      simp
  have hdeg : (generalComparison κ a b 0 q).natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact hpos.ne')
  refine ⟨hdeg, ?_⟩
  rwa [leadingCoeff, hdeg, htop]

/-- Degree and leading coefficient of the comparison polynomial when `v ≠ 0`. -/
theorem generalComparison_natDegree_of_v_ne_zero (κ a b v : ℝ) (q : ℝ[X]) (m : ℕ)
    (hv : v ≠ 0) (hqdeg : q.natDegree = m) (hqpos : 0 < q.leadingCoeff) :
    (generalComparison κ a b v q).natDegree = m + 1 ∧
      (generalComparison κ a b v q).leadingCoeff = v * q.leadingCoeff := by
  have htop : (generalComparison κ a b v q).coeff (m + 1) = v * q.leadingCoeff := by
    rw [coeff_generalComparison_succ]
    have h1 : q.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    rw [h1]
    simp [leadingCoeff, hqdeg]
  have hle : (generalComparison κ a b v q).natDegree ≤ m + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    cases k with
    | zero => lia
    | succ k =>
      rw [coeff_generalComparison_succ]
      have h1 : q.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      have h2 : q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      rw [h1, h2]
      simp
  have hdeg : (generalComparison κ a b v q).natDegree = m + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by
      rw [htop]
      exact mul_ne_zero hv hqpos.ne')
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, htop]


/-! ## The extra root of the comparison polynomial -/

/-- For `v > 0` the comparison polynomial has a root to the left of all roots of `q`. -/
theorem exists_comparison_root_lt_roots_of_pos
    (κ a b v : ℝ) (q : ℝ[X]) (m : ℕ) (hv : 0 < v) (hκ : 0 < κ)
    (hq : IsNegativeSimple q) (hqdeg : q.natDegree = m) (rs : List ℝ)
    (hrs : rs.Pairwise (· < ·)) (hrs_eq : (↑rs : Multiset ℝ) = q.roots)
    (hrs_len : rs.length = m) (hm : 1 ≤ m) :
    ∃ e, (generalComparison κ a b v q).IsRoot e ∧ ∀ r ∈ q.roots, e < r := by
  obtain ⟨r0, tl, rfl⟩ := List.exists_cons_of_length_pos (by lia : 0 < rs.length)
  have hr0_roots : r0 ∈ q.roots := by simp [← hrs_eq]
  have hr0root : q.IsRoot r0 := isRoot_of_mem_roots hr0_roots
  have hr0neg : r0 < 0 := hq.2.2.2.2 r0 hr0_roots
  have hall : ∀ r ∈ tl, r0 < r := fun r hr => List.rel_of_pairwise_cons hrs hr
  have hcnt : q.roots.countP (fun r => r0 < r) = m - 1 := by
    rw [← hrs_eq, Multiset.coe_countP, List.countP_cons,
      List.countP_eq_length.mpr (fun x hx => by simpa using hall x hx)]
    simp only [List.length_cons] at hrs_len
    simpa using (by lia : tl.length = m - 1)
  have hder := deriv_at_root_sign hq.2.1 hq.2.2.2.1 r0 hr0_roots
    (hq.2.2.1.roots_count_eq_one hr0root)
  rw [hcnt] at hder
  obtain ⟨hGdeg, hGlc⟩ := generalComparison_natDegree_of_v_ne_zero κ a b v q m hv.ne' hqdeg
    hq.2.2.2.1
  obtain ⟨R, hR, hRsign⟩ := exists_left_endpoint_sign hGdeg (hGlc ▸ mul_pos hv hq.2.2.2.1) r0
  have hG0 : (generalComparison κ a b v q).eval r0 = 2 * κ * r0 * q.derivative.eval r0 := by
    rw [generalComparison]
    simp only [eval_add, eval_mul, eval_C, eval_X, theta, hr0root.eq_zero]
    ring
  have hpow : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 by lia, pow_add]
    norm_num
  rw [hpow] at hRsign
  have hprod : 0 < (generalComparison κ a b v q).eval R * q.derivative.eval r0 := by
    rcases neg_one_pow_eq_or ℝ (m - 1) with h | h <;> rw [h] at hRsign hder <;> nlinarith
  have hmul : (generalComparison κ a b v q).eval R *
      (generalComparison κ a b v q).eval r0 < 0 := by
    rw [hG0]
    nlinarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0 < 2 * κ) hr0neg) hprod]
  obtain ⟨e, -, he2, heroot⟩ :=
    MaWang.exists_isRoot_between_of_eval_mul_neg (p := generalComparison κ a b v q) hR hmul
  refine ⟨e, heroot, fun r hr => ?_⟩
  rw [← hrs_eq] at hr
  rcases List.mem_cons.mp (Multiset.mem_coe.mp hr) with rfl | hr
  · exact he2
  · exact he2.trans (hall r hr)

/-- For `v < 0` the comparison polynomial has a positive root. -/
theorem exists_comparison_root_pos_of_neg
    (κ a b v : ℝ) (q : ℝ[X]) (m : ℕ) (hv : v < 0) (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b)
    (hq : IsNegativeSimple q) (hqdeg : q.natDegree = m) :
    ∃ e, (generalComparison κ a b v q).IsRoot e ∧ 0 < e := by
  obtain ⟨hGdeg, hGlc⟩ := generalComparison_natDegree_of_v_ne_zero κ a b v q m hv.ne hqdeg
    hq.2.2.2.1
  have hGneg : (generalComparison κ a b v q).leadingCoeff ≤ 0 := by
    rw [hGlc]
    exact (mul_neg_of_neg_of_pos hv hq.2.2.2.1).le
  have hdegpos : 0 < (generalComparison κ a b v q).degree := by
    apply natDegree_pos_iff_degree_pos.mp
    lia
  have ht := (generalComparison κ a b v q).tendsto_atBot_of_leadingCoeff_nonpos hdegpos hGneg
  have hzero := generalComparison_eval_zero_pos κ a b v q hκ ha hb hq
  obtain ⟨e, he0, heroot⟩ :=
    exists_isRoot_ge_of_eval_nonneg_of_tendsto_atTop_atBot hzero.le ht
  refine ⟨e, heroot, lt_of_le_of_ne he0 ?_⟩
  intro h
  have := heroot.eq_zero
  rw [← h] at this
  linarith

/-- A nonzero polynomial with a nodup list of roots of full length splits with exactly these
roots. -/
theorem roots_eq_of_nodup_of_natDegree_le {G : ℝ[X]} {M : Multiset ℝ} (hG : G ≠ 0)
    (hnd : M.Nodup) (hsub : ∀ x ∈ M, G.IsRoot x) (hcard : G.natDegree ≤ M.card) :
    G.roots = M ∧ G.Splits := by
  have hle : M ≤ G.roots := by
    rw [Multiset.le_iff_subset hnd]
    exact fun x hx => (mem_roots hG).mpr (hsub x hx)
  have hcard' : G.roots.card ≤ M.card := (card_roots' G).trans hcard
  have heq : M = G.roots := Multiset.eq_of_le_of_card_le hle hcard'
  refine ⟨heq.symm, ?_⟩
  apply Polynomial.splits_iff_card_roots.mpr
  apply le_antisymm (card_roots' G)
  rwa [← heq]

end RealRooted.EulerBidiagonal
