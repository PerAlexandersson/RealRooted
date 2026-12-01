module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.Residue
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Operations
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian
import RealRooted.SimpleRoots
import RealRooted.Wronskian.Forward
import Mathlib.Tactic

/-!
# Real zeros of the Wronskian of an interlacing pair

For a weakly ordered real-rooted pair with positive leading coefficients,
the Wronskian is either identically zero or strictly positive away from the
common real roots. Its real zero set is therefore exactly the common root
set unless the input polynomials are proportional.

The proof removes common linear factors and uses the existing strict
Wronskian theorems. At the origin, a nonzero constant coefficient in the
left input turns equality of the first coefficient ratios into
proportionality. This supplies a structural strictness test for Schur's
factorial product without requiring input simplicity.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A coprime interlacing pair with a nonzero Wronskian has positive
Wronskian everywhere. The nonzero hypothesis excludes a pair of constants. -/
private theorem wronskian_eval_pos_of_no_common_root {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hfpos : HasPosLeadingCoeff f)
    (hgpos : HasPosLeadingCoeff g) (hW : wronskian f g ≠ 0)
    (hno : ∀ r, ¬ (f.IsRoot r ∧ g.IsRoot r)) (x : ℝ) :
    0 < (wronskian f g).eval x := by
  rcases hfg.natDegree_eq_or_eq_succ with hsame | hsucc
  · have hgdeg : g.natDegree ≠ 0 := by
      intro hgdeg
      have hfdeg : f.natDegree = 0 := by lia
      apply hW
      rw [eq_C_of_natDegree_eq_zero hfdeg, eq_C_of_natDegree_eq_zero hgdeg]
      simp [wronskian]
    have hstrict := StrictInterlSameDegree.of_strictInterl_of_no_common hfg hsame.symm
      (fun r hfr hgr => hno r ⟨hfr, hgr⟩)
    simpa only [wronskian, eval_sub, eval_mul, mul_comm] using
      wronskian_pos_of_strictInterlSameDegree hfpos hgpos
        (Nat.pos_of_ne_zero hgdeg) hstrict x
  · have hs := hfg.hasSimpleRoots_of_no_common_root hno
    simpa only [wronskian, eval_sub, eval_mul, mul_comm] using
      wronskian_pos_of_strictInterl_succ hgpos hfpos hsucc hfg
        hs.2.roots_nodup hs.1.roots_nodup (fun r hgr hfr => hno r ⟨hfr, hgr⟩) x

/-- A nonzero Wronskian of an interlacing pair is positive at every point
that is not a common root. Input roots may be repeated or shared. -/
theorem StrictInterl.wronskian_eval_pos_of_ne_zero {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hfpos : HasPosLeadingCoeff f)
    (hgpos : HasPosLeadingCoeff g) (hW : wronskian f g ≠ 0)
    {x : ℝ} (hx : ¬ (f.IsRoot x ∧ g.IsRoot x)) :
    0 < (wronskian f g).eval x := by
  generalize hn : g.natDegree = n
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
      subst hn
      by_cases hcommon : ∃ r : ℝ, f.IsRoot r ∧ g.IsRoot r
      · obtain ⟨r, hfr, hgr⟩ := hcommon
        let f₁ := f /ₘ (X - C r)
        let g₁ := g /ₘ (X - C r)
        have hf₁pos : HasPosLeadingCoeff f₁ := hfpos.divByMonic_X_sub_C hfr
        have hg₁pos : HasPosLeadingCoeff g₁ := hgpos.divByMonic_X_sub_C hgr
        have hfg₁ : StrictInterl f₁ g₁ := hfg.cofactor_of_common_root hgr hfr
        have hg₁deg : g₁.natDegree < g.natDegree := by
          simp only [g₁]
          rw [natDegree_divByMonic_X_sub_C]
          have hgdeg : 0 < g.natDegree := by
            simpa [degree_eq_natDegree hgpos.ne_zero] using
              degree_pos_of_root hgpos.ne_zero hgr
          lia
        have hffactor : (X - C r) * f₁ = f := mul_divByMonic_eq_iff_isRoot.mpr hfr
        have hgfactor : (X - C r) * g₁ = g := mul_divByMonic_eq_iff_isRoot.mpr hgr
        have hfactor : wronskian f g = (X - C r) ^ 2 * wronskian f₁ g₁ := by
          rw [← hffactor, ← hgfactor, wronskian_mul_both]
        have hW₁ : wronskian f₁ g₁ ≠ 0 := by
          intro hzero
          apply hW
          rw [hfactor, hzero, mul_zero]
        have hx₁ : ¬ (f₁.IsRoot x ∧ g₁.IsRoot x) := by
          rintro ⟨hfroot, hgroot⟩
          apply hx
          constructor
          · rw [IsRoot.def, ← hffactor, eval_mul, hfroot.eq_zero, mul_zero]
          · rw [IsRoot.def, ← hgfactor, eval_mul, hgroot.eq_zero, mul_zero]
        have hxr : x - r ≠ 0 := by
          intro hzero
          have hxr : x = r := sub_eq_zero.mp hzero
          apply hx
          simpa only [hxr] using (show f.IsRoot r ∧ g.IsRoot r from ⟨hfr, hgr⟩)
        have hrec := ih g₁.natDegree hg₁deg hfg₁ hf₁pos hg₁pos hW₁ hx₁ rfl
        rw [hfactor, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        exact mul_pos (sq_pos_of_ne_zero hxr) hrec
      · exact wronskian_eval_pos_of_no_common_root hfg hfpos hgpos hW
          (fun r hr => hcommon ⟨r, hr⟩) x

/-- The Wronskian is positive exactly when it is not the zero polynomial
and the evaluation point is not a common root. -/
theorem StrictInterl.wronskian_eval_pos_iff {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hfpos : HasPosLeadingCoeff f)
    (hgpos : HasPosLeadingCoeff g) (x : ℝ) :
    0 < (wronskian f g).eval x ↔
      wronskian f g ≠ 0 ∧ ¬ (f.IsRoot x ∧ g.IsRoot x) := by
  constructor
  · intro hpos
    refine ⟨?_, ?_⟩
    · intro hzero
      simpa only [hzero, eval_zero, lt_self_iff_false] using hpos
    · rintro ⟨hfr, hgr⟩
      simp only [wronskian, eval_sub, eval_mul, hfr.eq_zero, hgr.eq_zero,
        zero_mul, mul_zero, sub_self, lt_self_iff_false] at hpos
  · rintro ⟨hW, hx⟩
    exact hfg.wronskian_eval_pos_of_ne_zero hfpos hgpos hW hx

/-- The real zeros of a nonzero interlacing Wronskian are exactly the
common real roots of the two inputs. The disjunction includes proportional
polynomials and pairs of constants. -/
theorem StrictInterl.wronskian_eval_eq_zero_iff {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hfpos : HasPosLeadingCoeff f)
    (hgpos : HasPosLeadingCoeff g) (x : ℝ) :
    (wronskian f g).eval x = 0 ↔
      wronskian f g = 0 ∨ f.IsRoot x ∧ g.IsRoot x := by
  constructor
  · intro hzero
    by_cases hW : wronskian f g = 0
    · exact Or.inl hW
    · right
      by_contra hx
      exact (hfg.wronskian_eval_pos_of_ne_zero hfpos hgpos hW hx).ne' hzero
  · rintro (hW | ⟨hfr, hgr⟩)
    · simp only [hW, eval_zero]
    · simp only [wronskian, eval_sub, eval_mul, hfr.eq_zero, hgr.eq_zero,
        zero_mul, mul_zero, sub_self]

/-- If the left constant coefficient is nonzero, equality of the first
coefficient ratios of an interlacing pair forces proportionality. -/
theorem StrictInterl.coeff_zero_mul_coeff_one_eq_iff_C_mul {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hfpos : HasPosLeadingCoeff f)
    (hgpos : HasPosLeadingCoeff g) (hf0 : f.coeff 0 ≠ 0) :
    f.coeff 0 * g.coeff 1 = f.coeff 1 * g.coeff 0 ↔
      ∃ c : ℝ, g = C c * f := by
  have heval : (wronskian f g).eval 0 =
      f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0 := by
    simp only [wronskian, eval_sub, eval_mul]
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  constructor
  · intro hcoeff
    have hzero : (wronskian f g).eval 0 = 0 := by
      rw [heval, hcoeff, sub_self]
    rcases (hfg.wronskian_eval_eq_zero_iff hfpos hgpos 0).mp hzero with hW | hroot
    · exact Polynomial.exists_C_mul_eq_of_wronskian_eq_zero hfg.1.1 hW
    · exact (hf0 (by simpa only [IsRoot.def, ← coeff_zero_eq_eval_zero] using hroot.1)).elim
  · rintro ⟨c, rfl⟩
    simp only [coeff_C_mul]
    ring

end RealRooted
