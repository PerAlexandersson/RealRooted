module

public import RealRooted.DescentHit.Defs
import RealRooted.DescentHit.Insert
import RealRooted.DescentHit.RootCount
import RealRooted.Hadamard.SchurSzegoSigns
import RealRooted.Interlacing.OuterDifference
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.SimpleRoots

/-!
# Graphical descent `q`-hit polynomials: root motion under insertion

Let `P` satisfy the invariant `RootInv q P` (simple negative roots, separated by the factor `q`
when `q > 1`), let `N = deg P + 1 + M` and `h ≤ M + 1`, and write `T = insertPoly q N h P` and
`G = P(q t)`.  For `q ≥ 1` we show:

* `P ≪ T` and `G ≪ T`, each without common roots (sign criteria at the roots of `P` and `G`);
* for `h ≥ 1`, `T` again satisfies the invariant (`rootInv_insertPoly`);
* for `h ≥ 1`, lowering `h` by one moves the roots strictly to the left
  (`strictRootShift_insertPoly`).

Throughout, the library's `StrictInterl` is weak interlacing (common roots allowed); the absence
of common roots is stated as a separate conjunct.
-/

public section

open Polynomial

namespace RealRooted.DescentHit

open BalancedArrays

variable {q : ℝ} {N h M : ℕ} {P : ℝ[X]}

/-- The constant polynomial `1` is negative simple (it has no roots). -/
theorem isNegativeSimple_one : IsNegativeSimple (1 : ℝ[X]) := by
  refine ⟨one_ne_zero, Splits.one, fun r hr => ?_, ?_, by simp⟩
  · simp at hr
  · simp [HasPosLeadingCoeff]

/-- **J0.**  The polynomial of the empty list satisfies the invariant. -/
theorem rootInv_one (q : ℝ) : RootInv q 1 := by
  refine ⟨isNegativeSimple_one, fun _ => ⟨?_, by simp⟩⟩
  simp only [one_comp]
  exact StrictInterl.of_natDegree_eq_zero_left one_ne_zero natDegree_one one_ne_zero (by simp)

private lemma eval_zero_pos (hP : IsNegativeSimple P) : 0 < P.eval 0 := by
  obtain ⟨h0, hs, -, hlc, hneg⟩ := hP
  have := leadingCoeff_mul_coeff_pos_of_roots_neg hs h0 hneg (Nat.zero_le _)
  rw [← coeff_zero_eq_eval_zero]
  exact (mul_pos_iff_of_pos_left hlc).1 this

private lemma natDegree_bounds (hq : 1 ≤ q) (hP : IsNegativeSimple P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    P.natDegree ≤ (insertPoly q N h P).natDegree ∧
      (insertPoly q N h P).natDegree ≤ P.natDegree + 1 ∧
        HasPosLeadingCoeff (insertPoly q N h P) := by
  obtain ⟨hd, hlc⟩ := natDegree_insertPoly hq hP hN hh
  refine ⟨?_, ?_, hlc⟩ <;> split_ifs at hd <;> lia

/-- Sign criterion: a strict sign condition at the simple roots of `f` gives `f ≪ T` without
common roots. -/
private lemma strictInterl_of_sign {f T : ℝ[X]} (hf : IsNegativeSimple f)
    (hT : HasPosLeadingCoeff T) (hlo : f.natDegree ≤ T.natDegree)
    (hhi : T.natDegree ≤ f.natDegree + 1)
    (hsign : ∀ r, f.IsRoot r → T.eval r * f.derivative.eval r < 0) :
    StrictInterl f T ∧ ∀ x, f.IsRoot x → ¬ T.IsRoot x := by
  refine ⟨strictInterl_of_eval_mul_derivative_nonpos hf.2.2.2.1 hf.2.1 hf.2.2.1.roots_nodup hT
    hlo hhi fun r hr => (hsign r hr).le, fun x hx hTx => ?_⟩
  have := hsign x hx
  rw [hTx.eq_zero, zero_mul] at this
  exact lt_irrefl _ this

/-- **J2.**  For `q > 1`, `P ≪ insertPoly q N h P` without common roots: at a root `r` of `P`,
`insertPoly q N h P (r) = (q - 1)⁻¹ q^h (1 - r) P(q r)`. -/
theorem strictInterl_insertPoly_of_one_lt (hq : 1 < q) (hP : RootInv q P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    StrictInterl P (insertPoly q N h P) ∧ ∀ x, P.IsRoot x → ¬ (insertPoly q N h P).IsRoot x := by
  obtain ⟨hPn, hsep⟩ := hP
  obtain ⟨hPG, hno⟩ := hsep hq
  obtain ⟨hlo, hhi, hlc⟩ := natDegree_bounds hq.le hPn hN hh
  have hG := (IsNegativeSimple.comp_C_mul_X (by linarith : (0 : ℝ) < q) hPn).1
  refine strictInterl_of_sign hPn hlc hlo hhi fun r hr => ?_
  have hle := hPG.eval_mul_derivative_nonpos_of_left_root hPn.2.2.2.1 hG.2.2.2.1 hr
  have hGr : (P.comp (C q * X)).eval r ≠ 0 := hno r hr
  have hd : P.derivative.eval r ≠ 0 := hPn.2.2.1.eval_derivative_ne_zero hr
  have hrneg : r < 0 := hPn.2.2.2.2 r ((mem_roots hPn.1).2 hr)
  have hlt : P.eval (q * r) * P.derivative.eval r < 0 := by
    have := lt_of_le_of_ne hle (mul_ne_zero hGr hd)
    simpa using this
  have hc : 0 < (q - 1)⁻¹ * (q ^ h * (1 - r)) := by
    have : 0 < q - 1 := sub_pos.2 hq
    have : 0 < 1 - r := by linarith
    have : 0 < q ^ h := pow_pos (by linarith) h
    positivity
  rw [eval_insertPoly_of_isRoot hq.ne' hr]
  calc _ = ((q - 1)⁻¹ * (q ^ h * (1 - r))) * (P.eval (q * r) * P.derivative.eval r) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hc hlt

/-- **J3.**  For `q = 1`, `P ≪ insertPoly 1 N h P` without common roots: at a root `r` of `P`,
`insertPoly 1 N h P (r) P'(r) = r (1 - r) P'(r)² < 0`. -/
theorem strictInterl_insertPoly_one (hP : IsNegativeSimple P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    StrictInterl P (insertPoly 1 N h P) ∧ ∀ x, P.IsRoot x → ¬ (insertPoly 1 N h P).IsRoot x := by
  obtain ⟨hlo, hhi, hlc⟩ := natDegree_bounds le_rfl hP hN hh
  refine strictInterl_of_sign hP hlc hlo hhi fun r hr => ?_
  have hd : P.derivative.eval r ≠ 0 := hP.2.2.1.eval_derivative_ne_zero hr
  have hrneg : r < 0 := hP.2.2.2.2 r ((mem_roots hP.1).2 hr)
  rw [eval_insertPoly_one_of_isRoot hr]
  calc _ = (r * (1 - r)) * (P.derivative.eval r * P.derivative.eval r) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hrneg (by linarith))
      (mul_self_pos.2 hd)

/-- **J1.**  For `q > 1`, `P(q t) ≪ insertPoly q N h P` without common roots: at a root `s` of
`P(q t)`, `insertPoly q N h P (s) = -(q - 1)⁻¹ (1 - q^N s) P(s)`. -/
theorem strictInterl_comp_insertPoly_of_one_lt (hq : 1 < q) (hP : RootInv q P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    StrictInterl (P.comp (C q * X)) (insertPoly q N h P) ∧
      ∀ x, (P.comp (C q * X)).IsRoot x → ¬ (insertPoly q N h P).IsRoot x := by
  obtain ⟨hPn, hsep⟩ := hP
  obtain ⟨hPG, hno⟩ := hsep hq
  obtain ⟨hlo, hhi, hlc⟩ := natDegree_bounds hq.le hPn hN hh
  obtain ⟨hG, hGd⟩ := IsNegativeSimple.comp_C_mul_X (by linarith : (0 : ℝ) < q) hPn
  refine strictInterl_of_sign hG hlc (hGd ▸ hlo) (hGd ▸ hhi) fun s hs => ?_
  have hpos := hPG.eval_mul_derivative_pos_of_right_root_of_no_common hPn.2.2.2.1 hG.2.2.2.1
    hno hs
  have hsneg : s < 0 := hG.2.2.2.2 s ((mem_roots hG.1).2 hs)
  have hs' : P.eval (q * s) = 0 := by simpa using hs.eq_zero
  have hc : 0 < (q - 1)⁻¹ * (1 - q ^ N * s) := by
    have : 0 < q - 1 := sub_pos.2 hq
    have : 0 < q ^ N := pow_pos (by linarith) N
    have : 0 < 1 - q ^ N * s := by nlinarith
    positivity
  rw [eval_insertPoly_of_eval_mul_eq_zero hq.ne' hs']
  calc _ = -(((q - 1)⁻¹ * (1 - q ^ N * s)) *
        (P.eval s * (P.comp (C q * X)).derivative.eval s)) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos hc hpos)

/-- `P ≪ insertPoly q N h P` without common roots, for every `q ≥ 1` (J2 and J3). -/
theorem strictInterl_insertPoly (hq : 1 ≤ q) (hP : RootInv q P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    StrictInterl P (insertPoly q N h P) ∧ ∀ x, P.IsRoot x → ¬ (insertPoly q N h P).IsRoot x := by
  rcases hq.lt_or_eq with hq | rfl
  · exact strictInterl_insertPoly_of_one_lt hq hP hN hh
  · exact strictInterl_insertPoly_one hP.1 hN hh

/-- `P(q t) ≪ insertPoly q N h P` without common roots, for every `q ≥ 1` (J1, and J3 for
`q = 1` where `P(q t) = P`). -/
theorem strictInterl_comp_insertPoly (hq : 1 ≤ q) (hP : RootInv q P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) :
    StrictInterl (P.comp (C q * X)) (insertPoly q N h P) ∧
      ∀ x, (P.comp (C q * X)).IsRoot x → ¬ (insertPoly q N h P).IsRoot x := by
  rcases hq.lt_or_eq with hq | rfl
  · exact strictInterl_comp_insertPoly_of_one_lt hq hP hN hh
  · have e : P.comp (C 1 * X) = P := by simp
    rw [e]
    exact strictInterl_insertPoly_one hP.1 hN hh

/-- **J4.**  If `P ≪ T` with all roots of `P` negative, `T` has positive leading coefficient and
`T(0) > 0`, then all roots of `T` are negative. -/
theorem roots_neg_of_strictInterl_of_eval_zero_pos {P T : ℝ[X]} (hPT : StrictInterl P T)
    (hP : ∀ r ∈ P.roots, r < 0) (hT : HasPosLeadingCoeff T) (h0 : 0 < T.eval 0) :
    ∀ r ∈ T.roots, r < 0 := by
  have hP0 : rootCount P 0 = 0 := by
    unfold rootCount
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro r hr h
    linarith [hP r hr]
  have hb := (rootCount_bounds_of_strictInterl hPT 0).2
  have hsgn := neg_one_pow_rootCount_mul_eval_pos hPT.2.1.2 hT h0.ne'
  have hT0 : rootCount T 0 = 0 := by
    rw [hP0] at hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h | h
    · exact h
    · rw [h, pow_one] at hsgn
      linarith
  intro r hr
  by_contra hge
  push Not at hge
  rcases hge.lt_or_eq with hlt | heq
  · have : 0 < rootCount T 0 := by
      unfold rootCount
      exact Multiset.card_pos_iff_exists_mem.2 ⟨r, Multiset.mem_filter.2 ⟨hr, hlt⟩⟩
    lia
  · subst heq
    have := ((mem_roots hPT.2.1.1).1 hr).eq_zero
    linarith

/-- **J5.**  For `q ≥ 1` and `1 ≤ h ≤ M + 1`, inserting `h` preserves the invariant. -/
theorem rootInv_insertPoly (hq : 1 ≤ q) (hP : RootInv q P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) (h1 : 1 ≤ h) :
    RootInv q (insertPoly q N h P) := by
  obtain ⟨hPT, hno⟩ := strictInterl_insertPoly hq hP hN hh
  obtain ⟨-, -, hlc⟩ := natDegree_bounds hq hP.1 hN hh
  have hT0 : 0 < (insertPoly q N h P).eval 0 := by
    rw [eval_insertPoly_zero]
    refine mul_pos ?_ (eval_zero_pos hP.1)
    exact Finset.sum_pos (fun i _ => pow_pos (by linarith) i)
      (Finset.nonempty_range_iff.2 (by lia))
  have hTn : IsNegativeSimple (insertPoly q N h P) :=
    ⟨hPT.2.1.1, hPT.2.1.2,
      (hPT.hasSimpleRoots_of_no_common_root fun r hr => hno r hr.1 hr.2).2, hlc,
      roots_neg_of_strictInterl_of_eval_zero_pos hPT hP.1.2.2.2.2 hlc hT0⟩
  refine ⟨hTn, fun hq1 => ?_⟩
  obtain ⟨hGT, hnoG⟩ := strictInterl_comp_insertPoly hq hP hN hh
  exact strictInterl_comp_C_mul_X_self_of_interl hq1 hPT hGT (fun x hx hG => hnoG x hG hx) hTn

/-- **J6.**  For `q ≥ 1` and `1 ≤ h ≤ M + 1`, lowering the inserted shift from `h` to `h - 1`
moves the roots strictly to the left (in the counting sense). -/
theorem strictRootShift_insertPoly (hq : 1 ≤ q) (hP : RootInv q P)
    (hN : N = P.natDegree + 1 + M) (hh : h ≤ M + 1) (h1 : 1 ≤ h) :
    StrictRootShift (insertPoly q N h P) (insertPoly q N (h - 1) P) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hGA, hnoA⟩ := strictInterl_comp_insertPoly hq hP hN hh
  obtain ⟨hGB, -⟩ := strictInterl_comp_insertPoly (h := h - 1) hq hP hN (by lia)
  obtain ⟨-, -, hBlc⟩ := natDegree_bounds (h := h - 1) hq hP.1 hN (by lia)
  have hG := (IsNegativeSimple.comp_C_mul_X hq0 hP.1).1
  have hA := (rootInv_insertPoly hq hP hN hh h1).1
  have hB : insertPoly q N (h - 1) P =
      insertPoly q N h P - C (q ^ (h - 1)) * (1 - X) * P.comp (C q * X) := by
    have := insertPoly_succ_sub q N (h - 1) P
    rw [Nat.sub_add_cancel h1] at this
    rw [← this]
    ring
  intro x _
  exact rootCountGe_le_of_eq_sub hGA (fun y hy hGy => hnoA y hGy hy) hGB hG.2.2.2.1 hBlc
    (pow_pos hq0 _) hB (fun r hr => by linarith [hA.2.2.2.2 r hr]) x

end RealRooted.DescentHit
