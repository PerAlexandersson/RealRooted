module

public import RealRooted.DerivativeRecurrence.SecondDerivativeDegree
import RealRooted.GammaTransform.TwoStep
import RealRooted.GammaTransform.ProperPosition
public import RealRooted.GammaTransform.Basic
public import RealRooted.Basic.ProperPosition

/-!
# Gamma-conjugated second-derivative families

Target module: `RealRooted.DerivativeRecurrence.SecondOrder.GammaFamily`.

This consolidates the generic transport layer developed downstream in
`ProofsOeis/SecondDerivativeTop.lean`, `ProofsOeis/EulerPencil.lean`, and
`ProofsOeis/SecondDerivativeA157Port.lean` for issue #1061. Credit for those
modules goes to Per Alexandersson and the downstream ProofsOeis/Claude Code
contributors.

The recurrence is used through `IsSecondDerivativeFamily`, which supplies the
ambient degree and the nonzero constant terms of the gamma polynomials. The
family-specific work remains the hypothesis `hpair`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A second-derivative family represented in gamma coordinates splits and
has interlacing adjacent rows once its gamma rows form strict interlacing
pairs. The explicit degree bound is essential because `gammaTransform d`
discards coefficients above `d / 2`.

On odd-to-even steps the proof uses
`strictInterl_gammaTransform_two_step`; even-to-odd steps use its underlying
adjacent-degree equivalence because the gamma row changes at every index. -/
theorem secondDerivativeGammaFamily
    {P G : ℕ → ℝ[X]} {b : ℝ}
    (hrec : IsSecondDerivativeFamily P b)
    (hgamma : ∀ n, P n = gammaTransform n (G n))
    (hdeg : ∀ n, (G n).natDegree ≤ n / 2)
    (hG : ∀ n, HasNonnegCoeffs (G n))
    (hpair : ∀ n, StrictInterl (G n) (G (n + 1))) :
    (∀ n, (P n).Splits) ∧
      (∀ n, Interlaces (P n) (P (n + 1))) := by
  have hcoeff (n : ℕ) : (G n).coeff 0 ≠ 0 := by
    have htop := (hrec.top_and_above n).1
    rw [hgamma n, coeff_ambient_gammaTransform] at htop
    grind
  have hstrict (n : ℕ) : StrictInterl (P n) (P (n + 1)) := by
    rw [hgamma n, hgamma (n + 1)]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (strictInterl_gammaTransform_succ_iff (hdeg _) (hdeg _) (hG _) (hG _)
        (hcoeff _) (hcoeff _)).2 (hpair _)
    · rw [gammaTransform_pad_one (d := 2 * m) (by grind [hdeg (2 * m + 1)])]
      exact (strictInterl_gammaTransform_two_step (n := m) (by grind [hdeg (2 * m + 1)])
        (by grind [hdeg (2 * m + 1 + 1)]) (hG _) (hG _) (hcoeff _) (hcoeff _) (hpair _)).2
  refine ⟨fun n ↦ (hstrict n).1.2, fun n ↦ (hstrict n).toInterlaces ?_⟩
  rw [hrec.natDegree n, hrec.natDegree (n + 1)]

end RealRooted
