module

public import Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.Interlacing.Multiplicity
import RealRooted.Interlacing.Residue
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.Wronskian.Forward
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Operations
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

/-!
# Weak forward Wronskian orientation

This file extends the strict forward Wronskian theorems to interlacing
pairs with common roots.
-/

public section

open Polynomial

namespace RealRooted

noncomputable section

/-- Interlacing with positive leading coefficients gives global
nonnegativity of the oriented Wronskian.  Common roots are removed
recursively; after they are exhausted, the existing strict same-degree and
successor-degree Wronskian theorems apply. -/
theorem wronskian_eval_nonneg_of_strictInterl {p q : ℝ[X]}
    (hp_pos : HasPosLeadingCoeff p) (hq_pos : HasPosLeadingCoeff q)
    (hstrictInterl : StrictInterl q p) (t : ℝ) :
    0 ≤ (Polynomial.wronskian q p).eval t := by
  generalize hn : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
      subst hn
      by_cases hcommon : ∃ r : ℝ, p.IsRoot r ∧ q.IsRoot r
      · obtain ⟨r, hrp, hrq⟩ := hcommon
        let p₁ := p /ₘ (X - C r)
        let q₁ := q /ₘ (X - C r)
        have hpdeg : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root hp_pos.ne_zero hrp)
        have hrec := ih p₁.natDegree (by simp only [p₁]; rw [natDegree_divByMonic_X_sub_C]; lia)
          (hp_pos.divByMonic_X_sub_C hrp) (hq_pos.divByMonic_X_sub_C hrq)
          (hstrictInterl.cofactor_of_common_root hrp hrq) rfl
        rw [← mul_divByMonic_eq_iff_isRoot.mpr hrp, ← mul_divByMonic_eq_iff_isRoot.mpr hrq,
          wronskian_mul_both, eval_mul, eval_pow]
        exact mul_nonneg (sq_nonneg _) hrec
      · push Not at hcommon
        rcases hstrictInterl.natDegree_eq_or_eq_succ with hsame | hsucc
        · by_cases hpdeg : p.natDegree = 0
          · rw [eq_C_of_natDegree_eq_zero hpdeg,
              eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0)]
            simp [wronskian]
          · have hpos := wronskian_pos_of_strictInterlSameDegree hq_pos hp_pos
              (Nat.pos_of_ne_zero hpdeg)
              (StrictInterlSameDegree.of_strictInterl_of_no_common hstrictInterl hsame.symm
                fun r hrq hrp => hcommon r hrp hrq) t
            rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul]
            linarith
        · have hp_nodup : p.roots.Nodup := by
            by_contra hdup
            obtain ⟨r, hrp, hrq⟩ := exists_common_root_of_not_nodup hstrictInterl hdup
            exact hcommon r (mem_roots'.mp hrp).2 (mem_roots'.mp hrq).2
          have hq_nodup : q.roots.Nodup := by
            by_contra hdup
            obtain ⟨r, hrp, hrq⟩ := exists_common_root_of_not_nodup_g hstrictInterl hdup
            exact hcommon r (mem_roots'.mp hrp).2 (mem_roots'.mp hrq).2
          have hpos := wronskian_pos_of_strictInterl_succ hp_pos hq_pos hsucc
            hstrictInterl hp_nodup hq_nodup hcommon t
          rw [Polynomial.wronskian, eval_sub, eval_mul, eval_mul]
          linarith

end

end RealRooted
