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

/-- One remainder step of the seed chain: the new row inherits strict flux. -/
private theorem seed_step {g f h m : ℝ[X]} {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hg : HasPosLeadingCoeff g) (hf : HasPosLeadingCoeff f) (hh : HasPosLeadingCoeff h)
    (hgf : StrictInterl g f ∧ IsCoprime g f) (hlo : f.natDegree ≤ h.natDegree)
    (hhi : h.natDegree ≤ f.natDegree + 1) (hid : C c * h = m * f - C k * g) :
    StrictInterl f h ∧ IsCoprime f h := by
  refine (strictInterl_isCoprime_iff_eval_mul_derivative_neg hf hgf.1.2.1.2
    (hgf.1.hasSimpleRoots_of_isCoprime hgf.2).2.roots_nodup hh hlo hhi).mpr fun r hr => ?_
  have hs := hgf.1.eval_mul_derivative_pos_of_right_root_of_isCoprime hg hf hgf.2 hr
  have he := congrArg (Polynomial.eval r) hid
  simp only [eval_mul, eval_C, eval_sub, hr.eq_zero, mul_zero, zero_sub] at he
  nlinarith only [hs, congrArg (fun z : ℝ => z * f.derivative.eval r) he, hc, hk]

private theorem seed_cubic_interlacing : StrictInterl seedA seedB ∧ IsCoprime seedA seedB := by
  obtain ⟨hAd, hBd, hQd, hLd⟩ := seed_degrees
  obtain ⟨hAp, hBp, hQp, hLp⟩ := seed_leading_signs
  have hLn := hasSimpleRoots_of_natDegree_le_one hLp.ne_zero hLd.le
  have hLQ := (strictInterl_isCoprime_iff_eval_mul_derivative_neg hLp
    (Splits.of_natDegree_le_one hLd.le) hLn.roots_nodup hQp (by lia) (by lia)).mpr (by
      intro r hr
      have he := hr.eq_zero
      norm_num [seedL, seedQ, eval_add, eval_mul, eval_C, eval_X, eval_pow,
        derivative_add, derivative_mul, derivative_C, derivative_X] at he ⊢
      nlinarith only [he, congrArg (· * r) he])
  exact seed_step (by norm_num) (by norm_num) hQp hAp hBp
    (seed_step (by norm_num) (by norm_num) hLp hQp hAp hLQ (by lia) (by lia)
      seed_remainder_identity) (by lia) (by lia) seed_cubic_identity

/-- The rank-eight and rank-nine interior rows strictly interlace with no shared root. -/
theorem interiorRow_seed_interlacing :
    StrictInterl (interiorRow 8) (interiorRow 9) ∧
      IsCoprime (interiorRow 8) (interiorRow 9) ∧
      (∀ r, (interiorRow 8).IsRoot r → r < 0) ∧
      (∀ r, (interiorRow 9).IsRoot r → r < 0) := by
  obtain ⟨hAd, hBd, -, -⟩ := seed_degrees
  obtain ⟨hAp, hBp, -, -⟩ := seed_leading_signs
  have hneg (p : ℝ[X]) (hp : p.natDegree = 3) (h : ∀ k ≤ 3, 0 < p.coeff k) :
      ∀ r ∈ p.roots, r < 0 :=
    roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
      (hasNonnegCoeffs_of_forall_coeff_pos fun k hk => h k (hp ▸ hk)) (h 0 (by lia)).ne'
  have hf : gammaTransform 6 seedA = interiorRow 8 ∧ gammaTransform 7 seedB = interiorRow 9 := by
    rw [interiorRow_eight, interiorRow_nine]
    constructor <;> norm_num [gammaTransform, gammaBasisTerm, seedA, seedB, Finset.sum_range_succ,
      coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_natCast_ite, map_ofNat] <;> ring
  have hc : ∀ k ≤ 3, 0 < seedA.coeff k ∧ 0 < seedB.coeff k := fun k hk => by
    interval_cases k <;> norm_num [seedA, seedB, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
  have hlift := GammaTransform.strictInterl_succ_of_no_common
    (n := 7) (A := seedA) (B := seedB) (by decide)
    (by norm_num only [hAd]) (by norm_num only [hBd]) hAp hBp
    (hneg _ hAd fun k hk => (hc k hk).1) (hneg _ hBd fun k hk => (hc k hk).2)
    seed_cubic_interlacing.1 (fun r hr => seed_cubic_interlacing.2.not_isRoot_right hr.1 hr.2)
  rw [hf.1, hf.2] at hlift
  obtain ⟨-, -, -, -, hnegA, hnegB, hi, hno⟩ := hlift
  exact ⟨hi, isCoprime_of_no_common_real_root_of_isRealRooted hi.1.1 hi.1.2 hno,
    fun r hr => hnegA r ((mem_roots hi.1.1).mpr hr),
    fun r hr => hnegB r ((mem_roots hi.2.1.1).mpr hr)⟩

end RealRooted.Applications.OEIS.A099759
