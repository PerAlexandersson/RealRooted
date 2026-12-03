module

public import RealRooted.Applications.OEIS.A099759.EulerSeeds
public import RealRooted.SimpleRoots
import RealRooted.GammaTransform.StrictLifting
import RealRooted.MaWang.ForcingBudget
import RealRooted.Interlacing.OuterDifference
import RealRooted.Linear
import Mathlib.Tactic.ComputeDegree

import RealRooted.Applications.OEIS.A099759.EulerRows

/-!
# The strict initial interlacing pair for A099759

The unpublished short proof starts with the reciprocal rows of degrees six
and seven. Their gamma polynomials are cubics. We verify a short positive
remainder chain for those cubics and use the library's strict gamma lifting.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A099759

private def seedA : ℝ[X] := C 622 + C 50556 * X + C 293094 * X ^ 2 + C 106164 * X ^ 3
private def seedB : ℝ[X] := C 1260 + C 217040 * X + C 2567684 * X ^ 2 + C 3193952 * X ^ 3
private def seedQ : ℝ[X] := C 115804469 + C 8651975172 * X + C 41470785207 * X ^ 2
private def seedL : ℝ[X] := C 726809867295662291 + C 33842619834972381054 * X

private theorem seed_degrees :
    seedA.natDegree = 3 ∧ seedB.natDegree = 3 ∧
      seedQ.natDegree = 2 ∧ seedL.natDegree = 1 := by
  constructor
  · dsimp [seedA]; compute_degree!
  constructor
  · dsimp [seedB]; compute_degree!
  constructor
  · dsimp [seedQ]; compute_degree!
  · dsimp [seedL]; compute_degree!

private theorem seed_leading_signs :
    HasPosLeadingCoeff seedA ∧ HasPosLeadingCoeff seedB ∧
      HasPosLeadingCoeff seedQ ∧ HasPosLeadingCoeff seedL := by
  obtain ⟨hA, hB, hQ, hL⟩ := seed_degrees
  simp only [HasPosLeadingCoeff, leadingCoeff, hA, hB, hQ, hL]
  norm_num [seedA, seedB, seedQ, seedL, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]

private theorem seed_remainder_identity :
    C 21232420070186790529 * seedA =
      (C 54354375811308 * X + C 138719876880250) * seedQ - C 3932 * seedL := by
  norm_num [seedA, seedQ, seedL, map_ofNat]
  ring

private theorem seed_cubic_identity :
    C 106164 * seedB = C 3193952 * seedA - C 16 * seedQ := by
  norm_num [seedA, seedB, seedQ, map_ofNat]
  ring

private theorem seed_cubic_interlacing : StrictInterl seedA seedB ∧ IsCoprime seedA seedB := by
  obtain ⟨hAd, hBd, hQd, hLd⟩ := seed_degrees
  obtain ⟨hAp, hBp, hQp, hLp⟩ := seed_leading_signs
  have hLs : seedL.Splits := Splits.of_natDegree_le_one hLd.le
  have hLn := hasSimpleRoots_of_natDegree_le_one hLp.ne_zero hLd.le
  have hLQ := (strictInterl_isCoprime_iff_eval_mul_derivative_neg hLp hLs hLn.roots_nodup hQp
    (by lia) (by lia)).mpr (by
      intro r hr
      have he := hr.eq_zero
      simp only [seedL, eval_add, eval_mul, eval_C, eval_X] at he
      have hrval : r = -(726809867295662291 / 33842619834972381054 : ℝ) := by linarith
      subst r
      norm_num [seedL, seedQ, eval_add, eval_mul, eval_C, eval_X, eval_pow,
        derivative_add, derivative_mul, derivative_C, derivative_X])
  have hQA := (strictInterl_isCoprime_iff_eval_mul_derivative_neg hQp hLQ.1.2.1.2
    (hLQ.1.hasSimpleRoots_of_isCoprime hLQ.2).2.roots_nodup hAp
    (by lia) (by lia)).mpr (by
      intro r hr
      have hs := hLQ.1.eval_mul_derivative_pos_of_right_root_of_isCoprime hLp hQp hLQ.2 hr
      have he := congrArg (Polynomial.eval r) seed_remainder_identity
      simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, hr.eq_zero, mul_zero,
        zero_sub] at he
      have hm := congrArg (fun z : ℝ => z * seedQ.derivative.eval r) he
      nlinarith only [hs, hm])
  exact (strictInterl_isCoprime_iff_eval_mul_derivative_neg hAp hQA.1.2.1.2
    (hQA.1.hasSimpleRoots_of_isCoprime hQA.2).2.roots_nodup hBp
    (by lia) (by lia)).mpr (by
      intro r hr
      have hs := hQA.1.eval_mul_derivative_pos_of_right_root_of_isCoprime hQp hAp hQA.2 hr
      have he := congrArg (Polynomial.eval r) seed_cubic_identity
      simp only [eval_mul, eval_C, eval_sub, hr.eq_zero, mul_zero, zero_sub] at he
      have hm := congrArg (fun z : ℝ => z * seedA.derivative.eval r) he
      nlinarith only [hs, hm])

/-- The rank-eight and rank-nine interior rows strictly interlace with no shared root. -/
theorem interiorRow_seed_interlacing :
    StrictInterl (interiorRow 8) (interiorRow 9) ∧
      IsCoprime (interiorRow 8) (interiorRow 9) ∧
      (∀ r, (interiorRow 8).IsRoot r → r < 0) ∧
      (∀ r, (interiorRow 9).IsRoot r → r < 0) := by
  obtain ⟨hAd, hBd, -, -⟩ := seed_degrees
  obtain ⟨hAp, hBp, -, -⟩ := seed_leading_signs
  have hpair := seed_cubic_interlacing
  have hAnn : HasNonnegCoeffs seedA := by
    apply hasNonnegCoeffs_of_forall_coeff_pos
    intro k hk
    rw [hAd] at hk
    interval_cases k <;> norm_num [seedA, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
  have hBnn : HasNonnegCoeffs seedB := by
    apply hasNonnegCoeffs_of_forall_coeff_pos
    intro k hk
    rw [hBd] at hk
    interval_cases k <;> norm_num [seedB, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
  have hAneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hAnn
    (by norm_num [seedA, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow])
  have hBneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hBnn
    (by norm_num [seedB, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow])
  have hfa : gammaTransform 6 seedA = interiorRow 8 := by
    rw [interiorRow_eight]
    norm_num [gammaTransform, gammaBasisTerm, seedA, Finset.sum_range_succ,
      coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_natCast_ite, map_ofNat]
    ring
  have hfb : gammaTransform 7 seedB = interiorRow 9 := by
    rw [interiorRow_nine]
    norm_num [gammaTransform, gammaBasisTerm, seedB, Finset.sum_range_succ,
      coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_natCast_ite, map_ofNat]
    ring
  have hlift := GammaTransform.strictInterl_succ_of_no_common
    (n := 7) (A := seedA) (B := seedB) (by decide)
    (by norm_num only [hAd]) (by norm_num only [hBd]) hAp hBp hAneg hBneg
    hpair.1 (fun r hr => hpair.2.not_isRoot_right hr.1 hr.2)
  rw [hfa, hfb] at hlift
  obtain ⟨-, -, -, -, hnegA, hnegB, hi, hno⟩ := hlift
  exact ⟨hi, isCoprime_of_no_common_real_root_of_isRealRooted hi.1.1 hi.1.2 hno,
    fun r hr => hnegA r ((mem_roots hi.1.1).mpr hr),
    fun r hr => hnegB r ((mem_roots hi.2.1.1).mpr hr)⟩

end RealRooted.Applications.OEIS.A099759
