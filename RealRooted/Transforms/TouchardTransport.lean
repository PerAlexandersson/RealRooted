module

public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.Touchard
public import RealRooted.Transforms.PoissonTransport
import RealRooted.Transforms.StirlingRootRegions

/-!
# Touchard transport of product recurrences

The Touchard transform takes multiplication to the parameter-one Poisson
product. Initial identities and independently supplied recurrences therefore
identify every target row, including the exceptional prefix.

PF certificates require the transformed factors and transformed prefix to
be PF. The original factors and source rows need not be real-rooted. Zero
factors and zero seeds are permitted, and no interlacing conclusion is used.
-/

@[expose] public section

open Polynomial

namespace RealRooted

noncomputable section

/-- Identify an independently defined Poisson recurrence as the Touchard
image of a product recurrence. Every row before the first recurrence output
has a checked image, and `g` uses the displayed relative recurrence index. -/
theorem eq_basisTransform_touchard_of_mul_recurrence
    {P Q : ℕ → ℝ[X]} (start : ℕ) (g : ℕ → ℝ[X])
    (hinit : ∀ i < start + 1, Q i = basisTransform touchard (P i))
    (hsource : ∀ n, P (start + n + 1) = g n * P (start + n))
    (htarget : ∀ n, Q (start + n + 1) =
      Poisson.starC 1 (basisTransform touchard (g n)) (Q (start + n)))
    (n : ℕ) : Q n = basisTransform touchard (P n) := by
  let source : ℕ → (Fin 1 → ℝ[X]) → ℝ[X] := fun m w => g m * w 0
  let target : ℕ → (Fin 1 → ℝ[X]) → ℝ[X] := fun m w =>
    Poisson.starC 1 (basisTransform touchard (g m)) (w 0)
  have hcert :
      RecurrenceTransformCertificate (basisTransform touchard) P Q start 1 source target := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      simpa [source, Nat.add_assoc] using hsource m
    · intro m
      simpa [target, Nat.add_assoc] using htarget m
    · intro i hi
      exact hinit (start + i) (by lia)
    · intro m w
      exact basisTransform_touchard_mul (g m) (w 0)
  exact hcert.eq_transform_of_prefix (fun i hi => hinit i (by lia)) n

/-- Touchard recurrence replay with separately supplied target factors.
The factor identities, seed identities and both recurrences are independent
obligations; none is inferred from agreement of finitely many output rows. -/
theorem eq_basisTransform_touchard_of_factor_recurrence
    {P Q : ℕ → ℝ[X]} (start : ℕ) (g F : ℕ → ℝ[X])
    (hfactor : ∀ n, F n = basisTransform touchard (g n))
    (hinit : ∀ i < start + 1, Q i = basisTransform touchard (P i))
    (hsource : ∀ n, P (start + n + 1) = g n * P (start + n))
    (htarget : ∀ n, Q (start + n + 1) =
      Poisson.starC 1 (F n) (Q (start + n)))
    (n : ℕ) : Q n = basisTransform touchard (P n) := by
  apply eq_basisTransform_touchard_of_mul_recurrence start g hinit hsource ?_ n
  intro m
  rw [htarget m, hfactor m]

namespace Poisson.RecurrenceCertificate

/-- Build an ordinary Poisson certificate for the Touchard images of a
product recurrence. Only transformed factors and transformed prefix rows
are required to be PF. -/
def ofTouchardMulRecurrence
    {P : ℕ → ℝ[X]} (start : ℕ) (g : ℕ → ℝ[X])
    (hg : ∀ n, IsPFPolynomial (basisTransform touchard (g n)))
    (hinit : ∀ i ≤ start, IsPFPolynomial (basisTransform touchard (P i)))
    (hrec : ∀ n, P (start + n + 1) = g n * P (start + n)) :
    Poisson.RecurrenceCertificate (fun n => basisTransform touchard (P n)) where
  start := start
  parameter := fun _ => 1
  factor := fun n => basisTransform touchard (g n)
  nonneg_parameter := fun _ => zero_le_one
  factor_isPFPolynomial := hg
  seeds_isPFPolynomial := hinit
  recurrence := fun n => by rw [hrec n, basisTransform_touchard_mul]

end Poisson.RecurrenceCertificate

/-- The Touchard images of a product recurrence are PF whenever its
transformed factors and every transformed prefix row are PF. -/
theorem isPFPolynomial_basisTransform_touchard_of_mul_recurrence
    {P : ℕ → ℝ[X]} (start : ℕ) (g : ℕ → ℝ[X])
    (hg : ∀ n, IsPFPolynomial (basisTransform touchard (g n)))
    (hinit : ∀ i ≤ start, IsPFPolynomial (basisTransform touchard (P i)))
    (hrec : ∀ n, P (start + n + 1) = g n * P (start + n)) (n : ℕ) :
    IsPFPolynomial (basisTransform touchard (P n)) :=
  (Poisson.RecurrenceCertificate.ofTouchardMulRecurrence start g hg hinit hrec).isPFPolynomial n

end

end RealRooted
