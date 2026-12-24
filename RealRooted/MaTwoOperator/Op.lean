module

public import RealRooted.MaTwoOperator.Defs
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.BalancedArrays.CountInterl
import RealRooted.SimpleRoots

/-!
# Ma's two-operator interlacing problem: the operator `op`

Degree and leading coefficient of `op a b h`, its values at roots of `h` and at `±1`, the
interlacing `G ≪ op a b G` for `G` with simple roots in `(-1, 1)`, the location of the roots
of `op a b G`, and the evaluation identity at roots of `op a b G` (RealRooted issue #2972).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.MaTwoOperator

/-- Evaluation of `op`. -/
theorem eval_op (a b : ℝ) (h : ℝ[X]) (x : ℝ) :
    (op a b h).eval x =
      (x ^ 2 - 1) * h.derivative.eval x + (a * (x + 1) + b * (x - 1)) * h.eval x := by
  simp [op]

/-- At a root `r` of `h`, `op a b h` takes the value `(r ^ 2 - 1) * h'(r)`. -/
theorem eval_op_of_isRoot {a b : ℝ} {h : ℝ[X]} {r : ℝ} (hr : h.IsRoot r) :
    (op a b h).eval r = (r ^ 2 - 1) * h.derivative.eval r := by
  rw [eval_op, hr.eq_zero]
  ring

/-- Value of `op a b h` at `1`. -/
theorem eval_op_one (a b : ℝ) (h : ℝ[X]) : (op a b h).eval 1 = 2 * a * h.eval 1 := by
  rw [eval_op]
  ring

/-- Value of `op a b h` at `-1`. -/
theorem eval_op_neg_one (a b : ℝ) (h : ℝ[X]) :
    (op a b h).eval (-1) = -(2 * b * h.eval (-1)) := by
  rw [eval_op]
  ring

private theorem op_eq (a b : ℝ) (h : ℝ[X]) :
    op a b h = X ^ 2 * derivative h - derivative h + C (a + b) * (X * h) + C (a - b) * h := by
  simp only [op, C_add, C_sub]
  ring

private theorem natDegree_op_le (a b : ℝ) (h : ℝ[X]) : (op a b h).natDegree ≤ h.natDegree + 1 := by
  rw [op_eq]
  have h1 : (X ^ 2 * derivative h).natDegree ≤ h.natDegree + 1 := by
    rcases Nat.eq_zero_or_pos h.natDegree with h0 | hpos
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
      simp
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_derivative_le h
      simp only [natDegree_pow, natDegree_X]
      lia
  have h2 : (derivative h).natDegree ≤ h.natDegree + 1 := (natDegree_derivative_le h).trans (by lia)
  have h3 : (C (a + b) * (X * h)).natDegree ≤ h.natDegree + 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_mul_le.trans ?_
    simp
    lia
  have h4 : (C (a - b) * h).natDegree ≤ h.natDegree + 1 :=
    (natDegree_C_mul_le _ _).trans (by lia)
  have h5 : (X ^ 2 * derivative h - derivative h).natDegree ≤ h.natDegree + 1 :=
    (natDegree_sub_le _ _).trans (max_le h1 h2)
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le h5 h3)) h4)

private theorem coeff_op_succ (a b : ℝ) (h : ℝ[X]) :
    (op a b h).coeff (h.natDegree + 1) = h.leadingCoeff * (h.natDegree + a + b) := by
  rw [op_eq]
  have hd : (derivative h).coeff (h.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_derivative_le h).trans_lt (by lia))
  rcases Nat.eq_zero_or_pos h.natDegree with h0 | hpos
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
    have e : (C a + C b) * (C c * X) = C ((a + b) * c) * X := by
      simp only [C_mul, C_add]
      ring
    simp [e]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, h.natDegree = m + 1 := ⟨h.natDegree - 1, by lia⟩
    have e1 : (X ^ 2 * derivative h).coeff (h.natDegree + 1) = h.leadingCoeff * h.natDegree := by
      simp only [coeff_X_pow_mul', show 2 ≤ h.natDegree + 1 by lia, ↓reduceIte]
      rw [show h.natDegree + 1 - 2 = m by lia, coeff_derivative,
        leadingCoeff, hm]
      push_cast
      ring
    simp only [coeff_add, coeff_sub, hd, e1, coeff_C_mul, coeff_X_mul]
    rw [coeff_eq_zero_of_natDegree_lt (p := h) (n := h.natDegree + 1) (by lia)]
    simp only [leadingCoeff]
    ring

/-- The degree of `op a b h` is `deg h + 1` unless the leading coefficient cancels. -/
theorem natDegree_op {a b : ℝ} {h : ℝ[X]} (h0 : h ≠ 0)
    (hn : (h.natDegree : ℝ) + a + b ≠ 0) : (op a b h).natDegree = h.natDegree + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_op_le a b h) ?_
  rw [coeff_op_succ]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr h0) hn

/-- The leading coefficient of `op a b h` is `lc(h) * (deg h + a + b)`. -/
theorem leadingCoeff_op {a b : ℝ} {h : ℝ[X]} (h0 : h ≠ 0)
    (hn : (h.natDegree : ℝ) + a + b ≠ 0) :
    (op a b h).leadingCoeff = h.leadingCoeff * (h.natDegree + a + b) := by
  rw [leadingCoeff, natDegree_op h0 hn, coeff_op_succ]

/-- `op a b` preserves positive leading coefficients for `a, b > 0`. -/
theorem hasPosLeadingCoeff_op {a b : ℝ} {h : ℝ[X]} (ha : 0 < a) (hb : 0 < b)
    (hh : HasPosLeadingCoeff h) : HasPosLeadingCoeff (op a b h) := by
  have hn : (0 : ℝ) < h.natDegree + a + b := by positivity
  unfold HasPosLeadingCoeff
  rw [leadingCoeff_op hh.ne_zero hn.ne']
  exact mul_pos hh hn

/-- Evaluation identity at a root of `op a b G`. -/
theorem eval_op_mul_eval_of_isRoot {F G : ℝ[X]} {α β a b x : ℝ}
    (hx : (op a b G).IsRoot x) :
    (op α β F).eval x * G.eval x =
      (x ^ 2 - 1) * (F.derivative.eval x * G.eval x - F.eval x * G.derivative.eval x)
        + ((α - a) * (x + 1) + (β - b) * (x - 1)) * F.eval x * G.eval x := by
  have h := hx.eq_zero
  rw [eval_op] at h ⊢
  linear_combination F.eval x * h

/-- `G ≪ op a b G` for `G` with simple roots in `(-1, 1)`. -/
theorem strictInterl_op_self {a b : ℝ} {G : ℝ[X]} (ha : 0 < a) (hb : 0 < b)
    (hG : HasPosLeadingCoeff G) (hs : G.Splits) (hn : G.roots.Nodup)
    (hint : ∀ x ∈ G.roots, -1 < x ∧ x < 1) : StrictInterl G (op a b G) := by
  have hpos : (0 : ℝ) < G.natDegree + a + b := by positivity
  have hdeg := natDegree_op hG.ne_zero hpos.ne'
  refine strictInterl_of_eval_mul_derivative_nonpos hG hs hn (hasPosLeadingCoeff_op ha hb hG)
    (by lia) (by lia) fun r hr ↦ ?_
  rw [eval_op_of_isRoot hr]
  have hr1 := hint r ((mem_roots hG.ne_zero).mpr hr)
  have : r ^ 2 - 1 ≤ 0 := by nlinarith [hr1.1, hr1.2]
  nlinarith [sq_nonneg (G.derivative.eval r)]

/-- No root of `G` is a root of `op a b G` when `G` has simple roots. -/
theorem not_isRoot_op_of_isRoot {a b : ℝ} {G : ℝ[X]} (hG : HasPosLeadingCoeff G)
    (hn : G.roots.Nodup) (hint : ∀ x ∈ G.roots, -1 < x ∧ x < 1) {r : ℝ} (hr : G.IsRoot r) :
    ¬ (op a b G).IsRoot r := by
  intro h
  rw [IsRoot.def, eval_op_of_isRoot hr] at h
  have hr1 := hint r ((mem_roots hG.ne_zero).mpr hr)
  have h1 : r ^ 2 - 1 ≠ 0 := by nlinarith [hr1.1, hr1.2]
  have h2 : G.derivative.eval r ≠ 0 := by
    intro hd
    have hder : G.derivative.IsRoot r := hd
    have hmult : 1 < G.rootMultiplicity r :=
      (one_lt_rootMultiplicity_iff_isRoot hG.ne_zero).2 ⟨hr, hder⟩
    have hle := Multiset.nodup_iff_count_le_one.mp hn r
    rw [count_roots] at hle
    lia
  exact mul_ne_zero h1 h2 h

/-- The roots of `op a b G` are simple. -/
theorem roots_nodup_op {a b : ℝ} {G : ℝ[X]} (ha : 0 < a) (hb : 0 < b)
    (hG : HasPosLeadingCoeff G) (hs : G.Splits) (hn : G.roots.Nodup)
    (hint : ∀ x ∈ G.roots, -1 < x ∧ x < 1) : (op a b G).roots.Nodup := by
  have hI := strictInterl_op_self ha hb hG hs hn hint
  have := (hI.hasSimpleRoots_of_no_common_root fun r hr ↦
    not_isRoot_op_of_isRoot hG hn hint hr.1 hr.2).2
  exact this.roots_nodup

private theorem rootCount_eq_natDegree_of_gt {f : ℝ[X]} (hf : f.Splits) {x : ℝ}
    (h : ∀ r ∈ f.roots, x < r) : BalancedArrays.rootCount f x = f.natDegree :=
  BalancedArrays.rootCount_eq_natDegree_of_forall_lt hf h

/-- All roots of `op a b G` lie in `(-1, 1)`. -/
theorem roots_op_mem_Ioo {a b : ℝ} {G : ℝ[X]} (ha : 0 < a) (hb : 0 < b)
    (hG : HasPosLeadingCoeff G) (hs : G.Splits) (hn : G.roots.Nodup)
    (hint : ∀ x ∈ G.roots, -1 < x ∧ x < 1) : ∀ x ∈ (op a b G).roots, -1 < x ∧ x < 1 := by
  have hI := strictInterl_op_self ha hb hG hs hn hint
  have hQ := hasPosLeadingCoeff_op ha hb hG
  have hpos : (0 : ℝ) < G.natDegree + a + b := by positivity
  have hdeg := natDegree_op hG.ne_zero hpos.ne'
  have hQs : (op a b G).Splits := hI.2.1.2
  have hbd := fun x ↦ BalancedArrays.rootCount_bounds_of_strictInterl hI x
  have hGne := hG.ne_zero
  have hQne := hQ.ne_zero
  -- the point 1
  have hG1 : 0 < G.eval 1 := by
    have h1 : BalancedArrays.rootCount G 1 = 0 := by
      rw [BalancedArrays.rootCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro r hr
      exact not_lt.mpr (hint r hr).2.le
    have := BalancedArrays.neg_one_pow_rootCount_mul_eval_pos hs hG
      (x := 1) (by
        intro h0
        have := (mem_roots hGne).mpr (IsRoot.def.mpr h0)
        exact absurd (hint 1 this).2 (lt_irrefl _))
    simpa [h1] using this
  have hQ1 : 0 < (op a b G).eval 1 := by
    rw [eval_op_one]
    positivity
  have hcount1 : BalancedArrays.rootCount (op a b G) 1 = 0 := by
    have hG1c : BalancedArrays.rootCount G 1 = 0 := by
      rw [BalancedArrays.rootCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro r hr
      exact not_lt.mpr (hint r hr).2.le
    have hle := (hbd 1).2
    have hs1 := BalancedArrays.neg_one_pow_rootCount_mul_eval_pos hQs hQ (x := 1) hQ1.ne'
    rcases (by lia : BalancedArrays.rootCount (op a b G) 1 = 0 ∨
        BalancedArrays.rootCount (op a b G) 1 = 1) with h | h
    · exact h
    · rw [h] at hs1
      linarith
  -- the point -1
  have hG2 : ∀ r ∈ G.roots, -1 < r := fun r hr ↦ (hint r hr).1
  have hGc : BalancedArrays.rootCount G (-1) = G.natDegree := rootCount_eq_natDegree_of_gt hs hG2
  have hGm1 : (-1 : ℝ) ^ G.natDegree * G.eval (-1) > 0 := by
    have := BalancedArrays.neg_one_pow_rootCount_mul_eval_pos hs hG (x := -1) (by
        intro h0
        have := (mem_roots hGne).mpr (IsRoot.def.mpr h0)
        exact absurd (hint (-1) this).1 (lt_irrefl _))
    rwa [hGc] at this
  have hQm1 : (op a b G).eval (-1) ≠ 0 := by
    rw [eval_op_neg_one]
    intro h0
    have : G.eval (-1) = 0 := by
      have : 2 * b * G.eval (-1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    rw [this] at hGm1
    simp at hGm1
  have hcountm1 : BalancedArrays.rootCount (op a b G) (-1) = G.natDegree + 1 := by
    have hle := (hbd (-1)).1
    have hle2 := (hbd (-1)).2
    rw [hGc] at hle hle2
    have hs1 := BalancedArrays.neg_one_pow_rootCount_mul_eval_pos hQs hQ (x := -1) hQm1
    rcases (by lia : BalancedArrays.rootCount (op a b G) (-1) = G.natDegree ∨
        BalancedArrays.rootCount (op a b G) (-1) = G.natDegree + 1) with h | h
    · rw [h, eval_op_neg_one] at hs1
      nlinarith [mul_pos hb hGm1]
    · exact h
  intro x hx
  constructor
  · by_contra hlt
    have hxle : x ≤ -1 := not_lt.mp hlt
    have hall : (op a b G).roots.filter (fun y ↦ -1 < y) = (op a b G).roots := by
      have hc : ((op a b G).roots.filter (fun y ↦ -1 < y)).card = (op a b G).roots.card := by
        have := hcountm1
        rw [BalancedArrays.rootCount] at this
        rw [splits_iff_card_roots.mp hQs, hdeg]
        exact this
      exact Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hc.ge
    have : x ∈ (op a b G).roots.filter (fun y ↦ -1 < y) := by rw [hall]; exact hx
    exact absurd (Multiset.mem_filter.mp this).2 (not_lt.mpr hxle)
  · by_contra hlt
    have hxle : 1 ≤ x := not_lt.mp hlt
    have : x ∈ (op a b G).roots.filter (fun y ↦ 1 < y) := by
      refine Multiset.mem_filter.mpr ⟨hx, ?_⟩
      rcases hxle.lt_or_eq with h | h
      · exact h
      · exfalso
        have hroot := (mem_roots hQne).mp hx
        rw [← h] at hroot
        linarith [hroot.eq_zero]
    have h0 := hcount1
    rw [BalancedArrays.rootCount, Multiset.card_eq_zero] at h0
    rw [h0] at this
    simp at this

/-- Package: `G ≪ op a b G`, simple roots, roots in `(-1, 1)`, disjoint from the roots of `G`. -/
theorem admissible_op_self {a b : ℝ} {G : ℝ[X]} (ha : 0 < a) (hb : 0 < b)
    (hG : HasPosLeadingCoeff G) (hs : G.Splits) (hn : G.roots.Nodup)
    (hint : ∀ x ∈ G.roots, -1 < x ∧ x < 1) :
    StrictInterl G (op a b G) ∧ (op a b G).roots.Nodup ∧
      (∀ x ∈ (op a b G).roots, -1 < x ∧ x < 1) ∧ (∀ x, G.IsRoot x → ¬ (op a b G).IsRoot x) :=
  ⟨strictInterl_op_self ha hb hG hs hn hint, roots_nodup_op ha hb hG hs hn hint,
    roots_op_mem_Ioo ha hb hG hs hn hint, fun _ hr ↦ not_isRoot_op_of_isRoot hG hn hint hr⟩

/-- For constant `G` (degree zero), `op a b G` is linear with root `(b - a) / (a + b)`. -/
theorem isRoot_op_of_natDegree_eq_zero {a b : ℝ} {G : ℝ[X]} (ha : 0 < a) (hb : 0 < b)
    (hG : HasPosLeadingCoeff G) (h0 : G.natDegree = 0) :
    (op a b G).natDegree = 1 ∧ (op a b G).IsRoot ((b - a) / (a + b)) := by
  have hn : (G.natDegree : ℝ) + a + b ≠ 0 := by
    rw [h0]
    positivity
  refine ⟨by simpa [h0] using natDegree_op hG.ne_zero hn, ?_⟩
  rw [IsRoot.def, eval_op]
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
  have hab : a + b ≠ 0 := by positivity
  simp
  field_simp
  left
  ring

end RealRooted.MaTwoOperator
