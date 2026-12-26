module

public import RealRooted.DescentHit.Defs
import RealRooted.Hadamard.SchurSzegoSigns
import RealRooted.Linear
import RealRooted.SimpleRoots

/-!
# Graphical descent `q`-hit polynomials: the insertion operator

Algebra of `insertPoly q N h P`: unfolding lemmas, the difference in `h`, values at the
points where one of the two terms vanishes, degree bound, and exact degree and positivity
of the leading coefficient for negative simple `P` and `1 ≤ q`.  We also record that
`IsNegativeSimple` is preserved by `P ↦ P(a t)` and `P ↦ c P` for `a, c > 0`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.DescentHit

variable {q : ℝ} {N h : ℕ} {P : ℝ[X]}

/-- Unfolding of `insertPoly` for `q ≠ 1`. -/
lemma insertPoly_of_ne_one (hq : q ≠ 1) (N h : ℕ) (P : ℝ[X]) :
    insertPoly q N h P = C (q - 1)⁻¹ * (C (q ^ h) * (1 - X) * P.comp (C q * X) -
      (1 - C (q ^ N) * X) * P) := by
  simp [insertPoly, hq]

/-- Unfolding of `insertPoly` for `q = 1`. -/
lemma insertPoly_one (N h : ℕ) (P : ℝ[X]) :
    insertPoly 1 N h P = (C (h : ℝ) * (1 - X) + C (N : ℝ) * X) * P +
      X * (1 - X) * derivative P := by
  simp [insertPoly]

/-- The difference of consecutive insertion heights. -/
lemma insertPoly_succ_sub (q : ℝ) (N h : ℕ) (P : ℝ[X]) :
    insertPoly q N (h + 1) P - insertPoly q N h P =
      C (q ^ h) * (1 - X) * P.comp (C q * X) := by
  by_cases hq : q = 1
  · subst hq
    have : P.comp (C 1 * X) = P := by simp
    rw [this]
    simp only [insertPoly_one, one_pow, C_1, one_mul, Nat.cast_add, Nat.cast_one, C_add]
    ring
  · have hq' : q - 1 ≠ 0 := sub_ne_zero.2 hq
    rw [insertPoly_of_ne_one hq, insertPoly_of_ne_one hq]
    have h1 : C (q - 1)⁻¹ * C (q - 1) = (1 : ℝ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hq']; simp
    have h2 : (C (q ^ (h + 1)) : ℝ[X]) = C (q ^ h) * (C (q - 1) + 1) := by
      rw [← C_1, ← C_add, ← C_mul]; congr 1; ring
    calc _ = (C (q - 1)⁻¹ * C (q - 1)) * (C (q ^ h) * (1 - X) * P.comp (C q * X)) := by
          rw [h2]; ring
      _ = _ := by rw [h1, one_mul]

/-- The value at zero. -/
lemma eval_insertPoly_zero (q : ℝ) (N h : ℕ) (P : ℝ[X]) :
    (insertPoly q N h P).eval 0 = (∑ i ∈ Finset.range h, q ^ i) * P.eval 0 := by
  by_cases hq : q = 1
  · subst hq
    simp [insertPoly_one]
  · have hq' : q - 1 ≠ 0 := sub_ne_zero.2 hq
    rw [insertPoly_of_ne_one hq]
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, mul_zero, sub_zero, one_mul]
    have hc : (P.comp (C q * X)).eval 0 = P.eval 0 := by simp
    have hg : q ^ h - 1 = (∑ i ∈ Finset.range h, q ^ i) * (q - 1) := (geom_sum_mul q h).symm
    have he : q ^ h * 1 * P.eval 0 - P.eval 0 = (q ^ h - 1) * P.eval 0 := by ring
    rw [hc, he, hg]
    field_simp

/-- The value at a root `r` of `P` (`q ≠ 1`). -/
lemma eval_insertPoly_of_isRoot (hq : q ≠ 1) {r : ℝ} (hr : P.IsRoot r) :
    (insertPoly q N h P).eval r = (q - 1)⁻¹ * (q ^ h * (1 - r) * P.eval (q * r)) := by
  rw [insertPoly_of_ne_one hq]
  have : P.eval r = 0 := hr
  simp [this]

/-- The value at a point `s` where `P(q s) = 0` (`q ≠ 1`). -/
lemma eval_insertPoly_of_eval_mul_eq_zero (hq : q ≠ 1) {s : ℝ} (hs : P.eval (q * s) = 0) :
    (insertPoly q N h P).eval s = -((q - 1)⁻¹ * ((1 - q ^ N * s) * P.eval s)) := by
  rw [insertPoly_of_ne_one hq]
  simp [hs]

/-- The value at a root `r` of `P` for `q = 1`. -/
lemma eval_insertPoly_one_of_isRoot {r : ℝ} (hr : P.IsRoot r) :
    (insertPoly 1 N h P).eval r = r * (1 - r) * (derivative P).eval r := by
  have : P.eval r = 0 := hr
  simp [insertPoly_one, this]

/-- The degree bound. -/
lemma natDegree_insertPoly_le (q : ℝ) (N h : ℕ) (P : ℝ[X]) :
    (insertPoly q N h P).natDegree ≤ P.natDegree + 1 := by
  have hCX : ∀ a : ℝ, (C a * X : ℝ[X]).natDegree ≤ 1 := fun a =>
    (natDegree_C_mul_le a X).trans natDegree_X_le
  have hcomp : (P.comp (C q * X)).natDegree ≤ P.natDegree := by
    refine (natDegree_comp_le).trans ?_
    simpa using Nat.mul_le_mul_left P.natDegree (hCX q)
  have hX : ∀ a : ℝ, (1 - C a * X : ℝ[X]).natDegree ≤ 1 := fun a =>
    (natDegree_sub_le _ _).trans (by simpa using hCX a)
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by simpa using hX 1
  have hlin : ∀ a b : ℝ, (C a * (1 - X) + C b * X : ℝ[X]).natDegree ≤ 1 := by
    intro a b
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans h1X
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  unfold insertPoly
  split_ifs
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le).trans (by have := hlin h N; lia)
    · rcases eq_or_ne P.natDegree 0 with h0 | h0
      · rw [derivative_of_natDegree_zero h0, mul_zero, natDegree_zero]; lia
      · refine (natDegree_mul_le).trans ?_
        have h2 : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by
          refine natDegree_mul_le.trans ?_
          have : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
          lia
        have := natDegree_derivative_lt h0
        lia
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · refine natDegree_mul_le.trans ?_
      have := (natDegree_C_mul_le (q ^ h) (1 - X)).trans h1X
      lia
    · have := hX (q ^ N)
      exact natDegree_mul_le.trans (by lia)

/-- Coefficients of `insertPoly` for `q ≠ 1`. -/
lemma coeff_insertPoly_succ_of_ne_one (hq : q ≠ 1) (N h k : ℕ) (P : ℝ[X]) :
    (insertPoly q N h P).coeff (k + 1) = (q - 1)⁻¹ * (q ^ h * (q ^ (k + 1) * P.coeff (k + 1) -
      q ^ k * P.coeff k) - (P.coeff (k + 1) - q ^ N * P.coeff k)) := by
  rw [insertPoly_of_ne_one hq]
  simp only [coeff_C_mul, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_X_mul,
    comp_C_mul_X_coeff, mul_sub]
  ring

/-- The constant coefficient of `insertPoly` for `q ≠ 1`. -/
lemma coeff_insertPoly_zero_of_ne_one (hq : q ≠ 1) (N h : ℕ) (P : ℝ[X]) :
    (insertPoly q N h P).coeff 0 = (q - 1)⁻¹ * ((q ^ h - 1) * P.coeff 0) := by
  rw [insertPoly_of_ne_one hq]
  simp only [coeff_C_mul, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_X_mul_zero,
    comp_C_mul_X_coeff, mul_sub, mul_zero, sub_zero, pow_zero, mul_one]

private lemma coeff_X_mul_derivative (P : ℝ[X]) (k : ℕ) :
    (X * derivative P).coeff k = k * P.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Coefficients of `insertPoly` for `q = 1`. -/
lemma coeff_insertPoly_one_succ (N h k : ℕ) (P : ℝ[X]) :
    (insertPoly 1 N h P).coeff (k + 1) = (h + k + 1) * P.coeff (k + 1) +
      (N - h - k) * P.coeff k := by
  rw [insertPoly_one]
  simp only [add_mul, sub_mul, one_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_mul, coeff_derivative, mul_sub, coeff_X_mul_derivative]
  ring

/-- The constant coefficient of `insertPoly` for `q = 1`. -/
lemma coeff_insertPoly_one_zero (N h : ℕ) (P : ℝ[X]) :
    (insertPoly 1 N h P).coeff 0 = h * P.coeff 0 := by
  rw [insertPoly_one]
  simp [add_mul, sub_mul, mul_assoc]

private lemma coeff_pos_of_isNegativeSimple (hP : IsNegativeSimple P) {k : ℕ}
    (hk : k ≤ P.natDegree) : 0 < P.coeff k := by
  obtain ⟨h0, hs, -, hlc, hneg⟩ := hP
  have := leadingCoeff_mul_coeff_pos_of_roots_neg hs h0 hneg hk
  exact (mul_pos_iff_of_pos_left hlc).1 this

private lemma coeff_succ_degree_eq (M : ℕ)
    (hN : N = P.natDegree + 1 + M) :
    (insertPoly q N h P).coeff (P.natDegree + 1) =
      P.leadingCoeff * (if q = 1 then ((M : ℝ) + 1 - h) else
        (q - 1)⁻¹ * (q ^ N - q ^ (h + P.natDegree))) := by
  have hz : P.coeff (P.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  split_ifs with h1
  · subst h1
    rw [coeff_insertPoly_one_succ, hz, hN]
    push_cast
    simp only [leadingCoeff, mul_zero, zero_add]
    ring
  · rw [coeff_insertPoly_succ_of_ne_one h1, hz]
    simp only [leadingCoeff]
    ring

private lemma coeff_succ_degree_pos (hq : 1 ≤ q) (hP : IsNegativeSimple P) {M : ℕ}
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M) :
    0 < (insertPoly q N h P).coeff (P.natDegree + 1) := by
  rw [coeff_succ_degree_eq M hN]
  refine mul_pos hP.2.2.2.1 ?_
  split_ifs with h1
  · have : (h : ℝ) ≤ M := by exact_mod_cast hh
    linarith
  · have hq1 : 1 < q := lt_of_le_of_ne hq (Ne.symm h1)
    refine mul_pos (inv_pos.2 (sub_pos.2 hq1)) (sub_pos.2 ?_)
    exact pow_lt_pow_right₀ hq1 (by lia)

private lemma coeff_succ_degree_eq_zero {M : ℕ}
    (hN : N = P.natDegree + 1 + M) (hh : h = M + 1) :
    (insertPoly q N h P).coeff (P.natDegree + 1) = 0 := by
  rw [coeff_succ_degree_eq M hN]
  have : N = h + P.natDegree := by lia
  split_ifs with h1
  · subst hh; push_cast; ring_nf
  · rw [this, add_comm h]; simp

private lemma coeff_degree_pos (hq : 1 ≤ q) (hP : IsNegativeSimple P) {M : ℕ}
    (hN : N = P.natDegree + 1 + M) (hh : h = M + 1) :
    0 < (insertPoly q N h P).coeff P.natDegree := by
  have hpd := coeff_pos_of_isNegativeSimple hP le_rfl
  rcases hd : P.natDegree with _ | k
  · rw [hd] at hpd hN
    by_cases h1 : q = 1
    · subst h1
      rw [coeff_insertPoly_one_zero]
      have : (0 : ℝ) < h := by exact_mod_cast (by lia : 0 < h)
      positivity
    · have hq1 : 1 < q := lt_of_le_of_ne hq (Ne.symm h1)
      rw [coeff_insertPoly_zero_of_ne_one h1]
      refine mul_pos (inv_pos.2 (sub_pos.2 hq1)) (mul_pos (sub_pos.2 ?_) hpd)
      exact one_lt_pow₀ hq1 (by lia)
  · rw [hd] at hpd hN
    have hpk : 0 < P.coeff k := coeff_pos_of_isNegativeSimple hP (by lia)
    by_cases h1 : q = 1
    · subst h1
      rw [coeff_insertPoly_one_succ]
      have : (0 : ℝ) < h := by exact_mod_cast (by lia : 0 < h)
      have hN' : (N : ℝ) - h - k = 1 := by
        have hN2 : (N : ℝ) = k + 2 + M := by exact_mod_cast (by lia : N = k + 2 + M)
        rw [hh]; push_cast; linarith
      rw [hN']
      positivity
    · have hq1 : 1 < q := lt_of_le_of_ne hq (Ne.symm h1)
      rw [coeff_insertPoly_succ_of_ne_one h1]
      have hN' : N = k + 1 + h := by lia
      have e : q ^ h * (q ^ (k + 1) * P.coeff (k + 1) - q ^ k * P.coeff k) -
          (P.coeff (k + 1) - q ^ N * P.coeff k) =
          P.coeff (k + 1) * (q ^ (k + 1 + h) - 1) +
            P.coeff k * (q ^ (h + k) * (q - 1)) := by
        rw [hN']; ring
      rw [e]
      refine mul_pos (inv_pos.2 (sub_pos.2 hq1)) (add_pos_of_pos_of_nonneg
        (mul_pos hpd (sub_pos.2 (one_lt_pow₀ hq1 (by lia)))) ?_)
      exact mul_nonneg hpk.le (mul_nonneg (by positivity) (sub_pos.2 hq1).le)

/-- Exact degree and leading coefficient of `insertPoly` for negative simple `P`:
the degree is `d + 1` for `h ≤ M` and drops to `d` for `h = M + 1`. -/
theorem natDegree_insertPoly (hq : 1 ≤ q) (hP : IsNegativeSimple P) {M : ℕ}
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    (insertPoly q N h P).natDegree = (if h ≤ M then P.natDegree + 1 else P.natDegree) ∧
      HasPosLeadingCoeff (insertPoly q N h P) := by
  have hle := natDegree_insertPoly_le q N h P
  by_cases hM : h ≤ M
  · have hpos := coeff_succ_degree_pos hq hP hN hM
    have hdeg : (insertPoly q N h P).natDegree = P.natDegree + 1 :=
      le_antisymm hle (le_natDegree_of_ne_zero hpos.ne')
    simp only [hM, ↓reduceIte]
    exact ⟨hdeg, by unfold HasPosLeadingCoeff leadingCoeff; rw [hdeg]; exact hpos⟩
  · have hh' : h = M + 1 := by lia
    have hz := coeff_succ_degree_eq_zero (q := q) (P := P) hN hh'
    have hpos := coeff_degree_pos hq hP hN hh'
    have hle' : (insertPoly q N h P).natDegree ≤ P.natDegree := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
      have : P.natDegree + 1 ≤ m := hm
      rcases this.eq_or_lt with rfl | hlt
      · exact hz
      · exact coeff_eq_zero_of_natDegree_lt (by lia)
    have hdeg : (insertPoly q N h P).natDegree = P.natDegree :=
      le_antisymm hle' (le_natDegree_of_ne_zero hpos.ne')
    simp only [hM, ↓reduceIte]
    exact ⟨hdeg, by unfold HasPosLeadingCoeff leadingCoeff; rw [hdeg]; exact hpos⟩

/-- Scaling the variable by a positive number preserves `IsNegativeSimple`. -/
lemma IsNegativeSimple.comp_C_mul_X {a : ℝ} (ha : 0 < a) (hP : IsNegativeSimple P) :
    IsNegativeSimple (P.comp (C a * X)) ∧ (P.comp (C a * X)).natDegree = P.natDegree := by
  obtain ⟨h0, hs, hsimple, hlc, hneg⟩ := hP
  have hdeg : (C a * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X a ha.ne'
  have hnat : (P.comp (C a * X)).natDegree = P.natDegree := by
    rw [natDegree_comp, hdeg, mul_one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hnat⟩
  · exact (isRealRooted_comp_C_mul_X h0 hs ha.ne').1
  · exact (isRealRooted_comp_C_mul_X h0 hs ha.ne').2
  · simpa using hsimple.comp_C_mul_X_add_C (b := 0) ha.ne'
  · unfold HasPosLeadingCoeff at hlc ⊢
    rw [leadingCoeff_comp (by lia)]
    simp only [leadingCoeff_C_mul_X, ]
    exact mul_pos hlc (pow_pos ha _)
  · intro r hr
    have hr' : (P.comp (C a * X)).IsRoot r := (mem_roots (by
      exact (isRealRooted_comp_C_mul_X h0 hs ha.ne').1)).1 hr
    have : P.IsRoot (a * r) := by simpa [IsRoot.def] using hr'
    have := hneg _ ((mem_roots h0).2 this)
    by_contra hcon
    push Not at hcon
    nlinarith

/-- Multiplying by a positive constant preserves `IsNegativeSimple`. -/
lemma IsNegativeSimple.C_mul {c : ℝ} (hc : 0 < c) (hP : IsNegativeSimple P) :
    IsNegativeSimple (C c * P) := by
  obtain ⟨h0, hs, hsimple, hlc, hneg⟩ := hP
  have hne : C c * P ≠ 0 := mul_ne_zero (C_ne_zero.2 hc.ne') h0
  refine ⟨hne, ?_, hsimple.C_mul hc.ne', ?_, ?_⟩
  · exact (Splits.C c).mul hs
  · unfold HasPosLeadingCoeff at hlc ⊢
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact mul_pos hc hlc
  · intro r hr
    rw [roots_C_mul _ hc.ne'] at hr
    exact hneg r hr

end RealRooted.DescentHit
