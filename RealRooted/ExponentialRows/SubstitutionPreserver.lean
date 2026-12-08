module

public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionRationalPreserver
import Mathlib.Tactic

/-!
# Substitution operators for exponential rows

The operator associated with `Φ' = a + b X + λ Φ` is the rational
substitution rule with its Euler parameter set to zero. We specialize that
rule's single-deletion and preservation theorems. Its stronger hypotheses
allow us to retain the original nonnegativity assumption on `a` only for API compatibility.

Source: unpublished manuscript (RealRooted issue #2415), Theorem 1,
https://github.com/PerAlexandersson/RealRooted/issues/2415.
-/

public section

open Polynomial Finset

namespace RealRooted.ExponentialRows

/-- An operator with the substitution product rule preserves the single-deletion
interlacing invariant on products of strictly positive linear factors.
The coefficient and constant-coefficient assumptions are elementary properties
of the exponential kernel, rather than real-rootedness assumptions. -/
theorem interl_map_prod_erase_of_substitution_rule
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {a b l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hT1 : T 1 = 1)
    (hstep : ∀ (r : ℝ) (p : ℝ[X]),
      T ((X + C r) * p) = (C r + C a * X) * T p +
        C l * X * (T p).derivative + C b * X * T p.derivative)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    IsPFPolynomial (T (∏ i ∈ s, (X + C (r i)))) ∧
      ∀ i ∈ s, StrictInterl
        (T (∏ j ∈ s.erase i, (X + C (r j))))
        (T (∏ j ∈ s, (X + C (r j)))) := by
  have _ := ha
  exact interl_map_prod_erase_of_rational_substitution_rule
    T hb hl (d := 0) le_rfl hTnn hTc hT1
    (fun r p => by simpa only [map_zero, zero_mul, add_zero] using hstep r p) s r hr

/-- A substitution-rule operator sends every PF polynomial with positive
constant coefficient to a PF polynomial, and preserves its positive-factor
interlacing edges. -/
theorem isPFPolynomial_map_and_strictInterl_of_substitution_rule
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {a b l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hT1 : T 1 = 1)
    (hstep : ∀ (r : ℝ) (p : ℝ[X]),
      T ((X + C r) * p) = (C r + C a * X) * T p +
        C l * X * (T p).derivative + C b * X * T p.derivative)
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) :
    IsPFPolynomial (T p) ∧
      ∀ r : ℝ, 0 < r → StrictInterl (T p) (T ((X + C r) * p)) := by
  have _ := ha
  exact isPFPolynomial_map_and_strictInterl_of_rational_substitution_rule
    T hb hl (d := 0) le_rfl hTnn hTc hT1
    (fun r p => by simpa only [map_zero, zero_mul, add_zero] using hstep r p) hp hp0

/-- The substitution product rule preserves the PF cone, including zero
outputs and roots at zero. -/
theorem isPFPolynomial_map_of_substitution_rule
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {a b l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hT1 : T 1 = 1)
    (hstep : ∀ (r : ℝ) (p : ℝ[X]),
      T ((X + C r) * p) = (C r + C a * X) * T p +
        C l * X * (T p).derivative + C b * X * T p.derivative)
    {p : ℝ[X]} (hp : IsPFPolynomial p) : IsPFPolynomial (T p) := by
  have _ := ha
  exact isPFPolynomial_map_of_rational_substitution_rule
    T hb hl (d := 0) le_rfl hTnn hTc hT1
    (fun r p => by simpa only [map_zero, zero_mul, add_zero] using hstep r p) hp

/-- A degree-nonincreasing substitution-rule operator preserves every directed
PF interlacing, including vanishing outputs. Positive input translation makes
all intermediate constant coefficients positive; bounded-degree closure removes
that translation. -/
theorem interl_map_of_substitution_rule
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {a b l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hT1 : T 1 = 1)
    (hstep : ∀ (r : ℝ) (p : ℝ[X]),
      T ((X + C r) * p) = (C r + C a * X) * T p +
        C l * X * (T p).derivative + C b * X * T p.derivative)
    (hTdeg : ∀ p, (T p).natDegree ≤ p.natDegree)
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g)
    (hfg : Interl f g) : Interl (T f) (T g) := by
  have _ := ha
  exact interl_map_of_rational_substitution_rule
    T hb hl (d := 0) le_rfl hTnn hTc hT1
    (fun r p => by simpa only [map_zero, zero_mul, add_zero] using hstep r p) hTdeg hf hg hfg

end RealRooted.ExponentialRows
