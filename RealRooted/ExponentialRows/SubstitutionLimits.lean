module

public import RealRooted.ExponentialRows.SubstitutionKernel
public import RealRooted.PFPolynomial
import RealRooted.Mathlib.RingTheory.PowerSeries.PiTopology
import RealRooted.PFPolynomial.Closure
import Mathlib.Tactic

/-!
# Coefficient limits of exponential substitution operators

Every fixed input depends on finitely many outer-series coefficients. PF preservation
and directed weak interlacing therefore pass to coefficientwise limits of outer series.
Source: the entire-family argument in RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
-/

public section

open Polynomial Filter Topology

namespace RealRooted.ExponentialRows

/-- Coefficientwise convergence of zero-constant outer series gives coefficientwise
convergence of their exponential substitution operators on every fixed input. -/
theorem tendsto_coeff_exponentialSubstitution {B : ℕ → PowerSeries ℝ} {B₀ : PowerSeries ℝ}
    (hB : ∀ n, PowerSeries.constantCoeff (B n) = 0)
    (hB₀ : PowerSeries.constantCoeff B₀ = 0)
    (hlim : ∀ k, Tendsto (fun n => PowerSeries.coeff k (B n)) atTop
      (𝓝 (PowerSeries.coeff k B₀))) (p : ℝ[X]) (k : ℕ) :
    Tendsto (fun n => (exponentialSubstitution (B n) p).coeff k) atTop
      (𝓝 ((exponentialSubstitution B₀ p).coeff k)) := by
  simp only [exponentialSubstitution, basisTransformₗ_apply, coeff_basisTransform,
    Polynomial.sum_def]
  apply tendsto_finsetSum
  intro j _
  simp only [coeff_exponentialKernelRow (hB _), coeff_exponentialKernelRow hB₀]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
    (PowerSeries.WithPiTopology.tendsto_coeff_pow_of_coeff_tendsto hlim k j))

/-- Coefficient limits of PF-preserving exponential substitutions preserve PF inputs. -/
theorem isPFPolynomial_exponentialSubstitution_of_coeff_tendsto
    {B : ℕ → PowerSeries ℝ} {B₀ : PowerSeries ℝ}
    (hB : ∀ n, PowerSeries.constantCoeff (B n) = 0)
    (hB₀ : PowerSeries.constantCoeff B₀ = 0)
    (hlim : ∀ k, Tendsto (fun n => PowerSeries.coeff k (B n)) atTop
      (𝓝 (PowerSeries.coeff k B₀)))
    (hpf : ∀ n {p}, IsPFPolynomial p → IsPFPolynomial (exponentialSubstitution (B n) p))
    {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution B₀ p) := by
  exact IsPFPolynomial.of_coeff_tendsto (fun n => hpf n hp)
    (tendsto_coeff_exponentialSubstitution hB hB₀ hlim p)

/-- Directed zero-aware PF interlacing is closed under coefficient limits of
outer series. Degree bounds come from the fixed input polynomials. -/
theorem interl_exponentialSubstitution_of_coeff_tendsto
    {B : ℕ → PowerSeries ℝ} {B₀ : PowerSeries ℝ}
    (hB : ∀ n, PowerSeries.constantCoeff (B n) = 0)
    (hB₀ : PowerSeries.constantCoeff B₀ = 0)
    (hlim : ∀ k, Tendsto (fun n => PowerSeries.coeff k (B n)) atTop
      (𝓝 (PowerSeries.coeff k B₀)))
    (hpf : ∀ n {p}, IsPFPolynomial p → IsPFPolynomial (exponentialSubstitution (B n) p))
    (hinterl : ∀ n {f g}, IsPFPolynomial f → IsPFPolynomial g → Interl f g →
      Interl (exponentialSubstitution (B n) f) (exponentialSubstitution (B n) g))
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl (exponentialSubstitution B₀ f) (exponentialSubstitution B₀ g) := by
  exact interl_of_pf_coeff_tendsto_of_natDegree_le (N := max f.natDegree g.natDegree)
    (fun n => hpf n hf) (fun n => hpf n hg) (fun n => hinterl n hf hg hfg)
    (fun n => (natDegree_exponentialSubstitution_le (hB n) f).trans (le_max_left _ _))
    (fun n => (natDegree_exponentialSubstitution_le (hB n) g).trans (le_max_right _ _))
    (tendsto_coeff_exponentialSubstitution hB hB₀ hlim f)
    (tendsto_coeff_exponentialSubstitution hB hB₀ hlim g)

end RealRooted.ExponentialRows
