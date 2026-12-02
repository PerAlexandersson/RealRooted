module

public import RealRooted.ExponentialRows.SubstitutionRows
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionMixedPreserver
import RealRooted.ExponentialRows.SubstitutionPolynomialKernel
import RealRooted.ExponentialRows.SubstitutionFactor
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Exponential substitution under the mixed PF criterion

If `K + α Φ + β X Φ'` is a nonzero PF polynomial, `K, α, β ≥ 0`,
`α + β > 0`, and `Φ(0) = 0`, the exponential substitution operator preserves
PF polynomials and directed zero-aware interlacing. For arbitrary zero-constant
unmarked and marked formal series, each PF input row remains PF and every
directed interlacing of PF input rows survives. No coefficient assumption on
either input series is imposed.

Source: RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
The Euler-symbol specialization credits silverdolphin863's cubic-threshold argument:
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721.
-/

public section

open Polynomial

namespace RealRooted.ExponentialRows

/-- Coefficient nonnegativity of the outer polynomial follows from the mixed
symbol: the coefficient of degree `k ≥ 1` is divided by `α + β k > 0`. -/
theorem hasNonnegCoeffs_of_mixed_symbol {Φ : ℝ[X]} {K α β : ℝ}
    (hΦ0 : Φ.coeff 0 = 0) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hP : HasNonnegCoeffs (C K + C α * Φ + C β * (X * Φ.derivative))) :
    HasNonnegCoeffs Φ := by
  intro k
  cases k with
  | zero => exact hΦ0.ge
  | succ k =>
    have hp := hP (k + 1)
    simp only [coeff_add, coeff_C_mul, coeff_X_mul_derivative,
      coeff_C_succ, zero_add] at hp
    have hc : 0 < α + β * (k + 1 : ℕ) := by
      have := mul_nonneg hβ (show (0 : ℝ) ≤ k by positivity)
      push_cast
      linarith
    apply nonneg_of_mul_nonneg_right (a := α + β * (k + 1 : ℕ)) (b := Φ.coeff (k + 1))
      (by nlinarith) hc

/-- A zero-constant polynomial is already its zero-constant part as a formal series. -/
private theorem constantCoeff_polynomial {Φ : ℝ[X]} (hΦ0 : Φ.coeff 0 = 0) :
    PowerSeries.constantCoeff (Φ : PowerSeries ℝ) = 0 := by
  simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe] using hΦ0

/-- The two kernel identities instantiate the mixed-symbol preserver theorem. -/
private theorem mixed_kernel_preserver {Φ : ℝ[X]} {K α β : ℝ}
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β)
    (hP : IsPFPolynomial (C K + C α * Φ + C β * (X * Φ.derivative)))
    (hPne : C K + C α * Φ + C β * (X * Φ.derivative) ≠ 0) :
    (∀ {p}, IsPFPolynomial p →
      IsPFPolynomial (exponentialSubstitution (Φ : PowerSeries ℝ) p)) ∧
    (∀ {p}, IsPFPolynomial p → 0 < p.coeff 0 → ∀ r : ℝ, 0 < r →
      StrictInterl (exponentialSubstitution (Φ : PowerSeries ℝ) p)
        (exponentialSubstitution (Φ : PowerSeries ℝ) ((X + C r) * p))) := by
  have hΦ := hasNonnegCoeffs_of_mixed_symbol hΦ0 hβ hαβ hP.hasNonnegCoeffs
  have hB := constantCoeff_polynomial hΦ0
  apply isPFPolynomial_map_and_strictInterl_of_mixed_symbol
    (exponentialSubstitution (Φ : PowerSeries ℝ)) hK hα hβ hαβ hΦ0 hΦ hP hPne rfl
    (fun p hp => hasNonnegCoeffs_exponentialSubstitution hB
      (fun k => by simpa only [coeff_coe] using hΦ k) hp)
    (coeff_zero_exponentialSubstitution hB) (exponentialSubstitution_one hB)
    (natDegree_exponentialSubstitution_le hB)
  · intro p
    simpa only [hΦ0, map_zero, sub_zero, zero_mul, add_zero] using
      exponentialSubstitution_applyDifferential (P := Φ) p
  · intro p
    simpa only [hΦ0, map_zero, sub_zero] using
      exponentialSubstitution_X_mul_polynomial (P := Φ) p

/-- The mixed PF criterion preserves every PF polynomial under exponential
substitution, including zero inputs and outputs, zero roots, and constant symbols. -/
theorem isPFPolynomial_exponentialSubstitution_mixed {Φ : ℝ[X]} {K α β : ℝ}
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β)
    (hP : IsPFPolynomial (C K + C α * Φ + C β * (X * Φ.derivative)))
    (hPne : C K + C α * Φ + C β * (X * Φ.derivative) ≠ 0)
    {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (Φ : PowerSeries ℝ) p) := by
  exact (mixed_kernel_preserver hΦ0 hK hα hβ hαβ hP hPne).1 hp

/-- The mixed PF criterion preserves the direction of every weak PF interlacing.
The relation is zero-aware and allows shared and repeated roots. -/
theorem interl_exponentialSubstitution_mixed {Φ : ℝ[X]} {K α β : ℝ}
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β)
    (hP : IsPFPolynomial (C K + C α * Φ + C β * (X * Φ.derivative)))
    (hPne : C K + C α * Φ + C β * (X * Φ.derivative) ≠ 0)
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl (exponentialSubstitution (Φ : PowerSeries ℝ) f)
      (exponentialSubstitution (Φ : PowerSeries ℝ) g) := by
  have hΦ := hasNonnegCoeffs_of_mixed_symbol hΦ0 hβ hαβ hP.hasNonnegCoeffs
  have hB := constantCoeff_polynomial hΦ0
  exact interl_map_of_pos_constant_factor _
    (fun p hp => hasNonnegCoeffs_exponentialSubstitution hB
      (fun k => by simpa only [coeff_coe] using hΦ k) hp)
    (coeff_zero_exponentialSubstitution hB) (natDegree_exponentialSubstitution_le hB)
    (fun hp _ => (mixed_kernel_preserver hΦ0 hK hα hβ hαβ hP hPne).1 hp)
    (fun hp hp0 _ => (mixed_kernel_preserver hΦ0 hK hα hβ hαβ hP hPne).2 hp hp0)
    hf hg (le_max_left f.natDegree g.natDegree) (le_max_right f.natDegree g.natDegree) hfg

/-- Under the mixed criterion, each PF exponential row stays PF after marked-series
substitution. The input formal series may have signed coefficients. -/
theorem insertionRow_isPFPolynomial_mixed_subst {A B : PowerSeries ℝ}
    {Φ : ℝ[X]} {K α β : ℝ}
    (hA : PowerSeries.constantCoeff A = 0) (hB : PowerSeries.constantCoeff B = 0)
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β)
    (hP : IsPFPolynomial (C K + C α * Φ + C β * (X * Φ.derivative)))
    (hPne : C K + C α * Φ + C β * (X * Φ.derivative) ≠ 0)
    (n : ℕ) (hrow : IsPFPolynomial (insertionRow (affineBlockWeights A B) n)) :
    IsPFPolynomial (insertionRow (affineBlockWeights A (Polynomial.aeval B Φ)) n) := by
  rw [← PowerSeries.subst_coe (PowerSeries.HasSubst.of_constantCoeff_zero' hB)]
  rw [← exponentialSubstitution_insertionRow hA hB (constantCoeff_polynomial hΦ0)]
  exact isPFPolynomial_exponentialSubstitution_mixed hΦ0 hK hα hβ hαβ hP hPne hrow

/-- Every directed interlacing of PF input rows survives mixed-symbol substitution,
with no sign hypotheses on the two input formal series. -/
theorem insertionRow_interl_mixed_subst {A B : PowerSeries ℝ}
    {Φ : ℝ[X]} {K α β : ℝ}
    (hA : PowerSeries.constantCoeff A = 0) (hB : PowerSeries.constantCoeff B = 0)
    (hΦ0 : Φ.coeff 0 = 0) (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β)
    (hP : IsPFPolynomial (C K + C α * Φ + C β * (X * Φ.derivative)))
    (hPne : C K + C α * Φ + C β * (X * Φ.derivative) ≠ 0)
    {m n : ℕ} (hm : IsPFPolynomial (insertionRow (affineBlockWeights A B) m))
    (hn : IsPFPolynomial (insertionRow (affineBlockWeights A B) n))
    (hinterl : Interl (insertionRow (affineBlockWeights A B) m)
      (insertionRow (affineBlockWeights A B) n)) :
    Interl (insertionRow (affineBlockWeights A (Polynomial.aeval B Φ)) m)
      (insertionRow (affineBlockWeights A (Polynomial.aeval B Φ)) n) := by
  rw [← PowerSeries.subst_coe (PowerSeries.HasSubst.of_constantCoeff_zero' hB)]
  rw [← exponentialSubstitution_insertionRow hA hB (constantCoeff_polynomial hΦ0),
    ← exponentialSubstitution_insertionRow hA hB (constantCoeff_polynomial hΦ0)]
  exact interl_exponentialSubstitution_mixed hΦ0 hK hα hβ hαβ hP hPne hm hn hinterl

end RealRooted.ExponentialRows
