module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorInterlacing
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.MaWang.StrictSigns.RootSigns

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Real roots between the Chebyshev grid points

The sign-counting step of issue #2687 gives at least `n - 2` distinct real
roots in every degree-`n` row when `v ≠ s`. It is independent of the analytic
argument producing the nonreal pair.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The numerator perturbation expressed relative to the unperturbed Chebyshev rows. -/
theorem polynomial_eq_chebyshev (s u v : ℝ) (n : ℕ) :
    polynomial s u v (n + 2) =
      (X + C u) * polynomial s 0 0 (n + 1) + C (v - s) * polynomial s 0 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial_two]; ring
  | one =>
    rw [polynomial_add_three, polynomial_two, polynomial_one, polynomial_two]
    simp only [polynomial_one, C_0, zero_mul, add_zero, C_sub]
    ring
  | more n hprev hnext =>
    have hrec : polynomial s 0 0 (n + 2) =
        X * polynomial s 0 0 (n + 1) - C s * polynomial s 0 0 n := by
      cases n with
      | zero => simp [polynomial_two]; ring
      | succ n => exact polynomial_add_three s 0 0 n
    rw [polynomial_add_three, hprev, hnext, polynomial_add_three, hrec]
    ring

/-- At every Chebyshev grid root, the evaluation is a fixed nonzero multiple
of the preceding Chebyshev row. -/
theorem eval_of_chebyshev_root (s u v : ℝ) (n : ℕ) {r : ℝ}
    (hr : (polynomial s 0 0 (n + 1)).IsRoot r) :
    (polynomial s u v (n + 2)).eval r = (v - s) * (polynomial s 0 0 n).eval r := by
  rw [polynomial_eq_chebyshev, eval_add, eval_mul, hr, mul_zero, zero_add, eval_mul, eval_C]

/-- Every row has at least its degree minus two distinct real roots when `v ≠ s`. -/
theorem le_card_real_roots {s v : ℝ} (hs : 0 < s) (hv : v ≠ s) (u : ℝ) (n : ℕ) :
    n ≤ (polynomial s u v (n + 2)).roots.toFinset.card := by
  classical
  have hint := (strictInterl_of_lt hs hs 0 n).toInterlaces (by
    rw [(isMonicOfDegree s 0 0 n).natDegree_eq,
      (isMonicOfDegree s 0 0 (n + 1)).natDegree_eq])
  obtain ⟨hf, hg, _, rs, ss, hrs, _, hfr, hgr, hlist⟩ := hint
  have hlen : rs.length = n + 1 := by
    rw [← Multiset.coe_card, hfr, ← hf.2.natDegree_eq_card_roots,
      (isMonicOfDegree s 0 0 (n + 1)).natDegree_eq]
  have hsign : ∀ (pre : List ℝ) {a b : ℝ} {rest : List ℝ},
      rs = pre ++ a :: b :: rest →
        (polynomial s u v (n + 2)).eval a * (polynomial s u v (n + 2)).eval b < 0 := by
    intro pre a b rest heq
    have ha := MaWang.isRoot_of_mem_sorted_roots_eq hfr heq
    have hb := MaWang.isRoot_of_mem_sorted_roots_eq hfr
      (show rs = (pre ++ [a]) ++ b :: rest by simpa [List.append_assoc] using heq)
    have hane : (polynomial s 0 0 n).eval a ≠ 0 := by
      intro he
      exact no_common_root_of_lt hs hs 0 n a ⟨he, ha⟩
    have hbne : (polynomial s 0 0 n).eval b ≠ 0 := by
      intro he
      exact no_common_root_of_lt hs hs 0 n b ⟨he, hb⟩
    have hneg : (polynomial s 0 0 n).eval a * (polynomial s 0 0 n).eval b < 0 :=
      lt_of_le_of_ne (eval_mul_eval_nonpos_of_interlacing_consecutive hg.2 hrs hgr hlist heq)
        (mul_ne_zero hane hbne)
    rw [eval_of_chebyshev_root s u v n ha, eval_of_chebyshev_root s u v n hb]
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hv)) hneg]
  obtain ⟨ts, htslen, _, hroots, hsorted⟩ :=
    exists_roots_strictly_interlacing_of_consecutive_signs hrs hsign
  have hnodup : ts.Nodup := hsorted.nodup
  have hsubset : ts.toFinset ⊆ (polynomial s u v (n + 2)).roots.toFinset := by
    intro r hr
    apply Multiset.mem_toFinset.2
    apply (mem_roots (isMonicOfDegree s u v (n + 2)).monic.ne_zero).2
    exact hroots r (List.mem_toFinset.1 hr)
  have he := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hnodup] at he
  lia

end RealRooted.QuadraticNumerator
