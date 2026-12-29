module

public import RealRooted.Toeplitz.SiteWeightedRunPF
import RealRooted.Interlacing.ResidueExpansion

/-!
# Positive-residue ratio representation of site-weighted run polynomials

This file completes issue #2485. Let `B_N(t) = Z_N(a₀ t, …, a_{N-1} t)` be the site-weighted
run polynomials of a run kernel `u` with nonnegative site weights `a`. Whenever the certificate
`SiteWeightedRunCertificate` holds at `N` and `N + 1` (negative real roots, `B(0) = 1`,
nonnegative coefficients and `B_N ≪ B_{N+1}`), the ratio of consecutive rows has a
positive-residue representation
`B_N(t) / B_{N+1}(t) = c₀ + ∑_ℓ c_ℓ / (1 + λ_ℓ t)` with `c₀ ≥ 0`, `c_ℓ > 0`, `λ_ℓ > 0` and
`c₀ + ∑_ℓ c_ℓ = 1` (`SiteWeightedRunCertificate.eval_div_eq_ratio_repr`). The polynomial form
`B_N = c₀ B_{N+1} + ∑_ℓ c_ℓ B_{N+1} / (1 + λ_ℓ X)` is
`SiteWeightedRunCertificate.exists_ratio_repr`.

Both sufficient classes of the issue are covered: finite `TP2` matrices with decreasing columns
(`siteWeightedRunRatio_of_runKernel`) and Polya-frequency kernels with `u₀ = 1`
(`siteWeightedRunRatio_of_isPolyaFreqSeq`). Zero site weights and degree plateaus are allowed.
The representation is derived directly from the interlacing certificate by the positive partial
fractions of `RealRooted.Interlacing.ResidueExpansion`, so no separate limit argument is needed.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

namespace SiteWeightedRunCertificate

variable {u a : ℕ → ℝ} {N : ℕ}

/-- A certified site-weighted run polynomial has positive leading coefficient. -/
theorem hasPosLeadingCoeff (h : SiteWeightedRunCertificate u a N) :
    HasPosLeadingCoeff (siteWeightedRunPolynomial u a N) := by
  have hne : siteWeightedRunPolynomial u a N ≠ 0 := fun h0 => by
    simpa [h0] using h.1
  exact lt_of_le_of_ne (h.2.2.1 _) (Ne.symm (leadingCoeff_ne_zero.mpr hne))

/-- **Positive ratio representation, polynomial form.** If the site-weighted run certificate
holds at `N` and `N + 1`, then `B_N = c₀ B_{N+1} + ∑_λ c_λ Q_λ` with `B_{N+1} = (1 + λ X) Q_λ`,
`c₀ ≥ 0`, finitely many `λ > 0`, weights `c_λ > 0`, and `c₀ + ∑_λ c_λ = 1`. -/
theorem exists_ratio_repr (h : SiteWeightedRunCertificate u a N)
    (h' : SiteWeightedRunCertificate u a (N + 1)) :
    ∃ (c₀ : ℝ) (Λ : Finset ℝ) (c : ℝ → ℝ) (Q : ℝ → ℝ[X]), 0 ≤ c₀ ∧
      (∀ l ∈ Λ, 0 < l ∧ 0 < c l ∧
        siteWeightedRunPolynomial u a (N + 1) = (1 + C l * X) * Q l) ∧
      siteWeightedRunPolynomial u a N =
        C c₀ * siteWeightedRunPolynomial u a (N + 1) + ∑ l ∈ Λ, C (c l) * Q l ∧
      c₀ + ∑ l ∈ Λ, c l = 1 := by
  obtain ⟨c₀, Λ, c, Q, hc₀, hΛ, heq, h0⟩ := h.2.2.2.2.exists_ratio_repr_of_roots_neg
    h.hasPosLeadingCoeff h'.hasPosLeadingCoeff fun r hr => h'.2.2.2.1.2.2 r hr
  refine ⟨c₀, Λ, c, Q, hc₀, hΛ, heq, ?_⟩
  rwa [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, h.1, h'.1, mul_one] at h0

/-- **Positive ratio representation.** If the site-weighted run certificate holds at `N` and
`N + 1`, then `B_N(t) / B_{N+1}(t) = c₀ + ∑_λ c_λ / (1 + λ t)` wherever `B_{N+1}(t) ≠ 0`, with
`c₀ ≥ 0`, finitely many `λ > 0`, weights `c_λ > 0`, and `c₀ + ∑_λ c_λ = 1`. -/
theorem eval_div_eq_ratio_repr (h : SiteWeightedRunCertificate u a N)
    (h' : SiteWeightedRunCertificate u a (N + 1)) :
    ∃ (c₀ : ℝ) (Λ : Finset ℝ) (c : ℝ → ℝ), 0 ≤ c₀ ∧ (∀ l ∈ Λ, 0 < l ∧ 0 < c l) ∧
      c₀ + ∑ l ∈ Λ, c l = 1 ∧
      ∀ t, (siteWeightedRunPolynomial u a (N + 1)).eval t ≠ 0 →
        (siteWeightedRunPolynomial u a N).eval t /
            (siteWeightedRunPolynomial u a (N + 1)).eval t =
          c₀ + ∑ l ∈ Λ, c l / (1 + l * t) := by
  obtain ⟨c₀, Λ, c, hc₀, hΛ, h0, hev⟩ := h.2.2.2.2.eval_div_eq_ratio_repr
    h.hasPosLeadingCoeff h'.hasPosLeadingCoeff fun r hr => h'.2.2.2.1.2.2 r hr
  refine ⟨c₀, Λ, c, hc₀, hΛ, ?_, hev⟩
  rwa [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, h.1, h'.1, div_one] at h0

end SiteWeightedRunCertificate

/-- **Positive ratio representation for finite `TP2` kernels** (statement 1 of issue #2485).
If `u_k = e₁ᵀ Aᵏ 𝟙` for a `TP2` matrix `A` with decreasing columns and `a ≥ 0`, then
`B_N(t) / B_{N+1}(t) = c₀ + ∑_λ c_λ / (1 + λ t)` wherever `B_{N+1}(t) ≠ 0`, with `c₀ ≥ 0`,
finitely many `λ > 0`, weights `c_λ > 0`, and `c₀ + ∑_λ c_λ = 1`. -/
theorem siteWeightedRunRatio_of_runKernel {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {u a : ℕ → ℝ} (hA : A.IsTP2) (hcol : ∀ ⦃i i' j : Fin (n + 1)⦄, i ≤ i' → A i' j ≤ A i j)
    (ha : ∀ k, 0 ≤ a k) (hu : ∀ k, u k = runKernel A k) (N : ℕ) :
    ∃ (c₀ : ℝ) (Λ : Finset ℝ) (c : ℝ → ℝ), 0 ≤ c₀ ∧ (∀ l ∈ Λ, 0 < l ∧ 0 < c l) ∧
      c₀ + ∑ l ∈ Λ, c l = 1 ∧
      ∀ t, (siteWeightedRunPolynomial u a (N + 1)).eval t ≠ 0 →
        (siteWeightedRunPolynomial u a N).eval t /
            (siteWeightedRunPolynomial u a (N + 1)).eval t =
          c₀ + ∑ l ∈ Λ, c l / (1 + l * t) :=
  SiteWeightedRunCertificate.eval_div_eq_ratio_repr
    (siteWeightedRunPolynomial_certificate hA hcol ha hu N)
    (siteWeightedRunPolynomial_certificate hA hcol ha hu (N + 1))

/-- **Positive ratio representation for Polya-frequency kernels** (statement 2 of issue #2485).
If `u` is a Polya-frequency sequence with `u₀ = 1` and `a ≥ 0`, then
`B_N(t) / B_{N+1}(t) = c₀ + ∑_λ c_λ / (1 + λ t)` wherever `B_{N+1}(t) ≠ 0`, with `c₀ ≥ 0`,
finitely many `λ > 0`, weights `c_λ > 0`, and `c₀ + ∑_λ c_λ = 1`. -/
theorem siteWeightedRunRatio_of_isPolyaFreqSeq {u a : ℕ → ℝ} (hu : IsPolyaFreqSeq u)
    (hu0 : u 0 = 1) (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∃ (c₀ : ℝ) (Λ : Finset ℝ) (c : ℝ → ℝ), 0 ≤ c₀ ∧ (∀ l ∈ Λ, 0 < l ∧ 0 < c l) ∧
      c₀ + ∑ l ∈ Λ, c l = 1 ∧
      ∀ t, (siteWeightedRunPolynomial u a (N + 1)).eval t ≠ 0 →
        (siteWeightedRunPolynomial u a N).eval t /
            (siteWeightedRunPolynomial u a (N + 1)).eval t =
          c₀ + ∑ l ∈ Λ, c l / (1 + l * t) :=
  SiteWeightedRunCertificate.eval_div_eq_ratio_repr
    (siteWeightedRunCertificate_of_isPolyaFreqSeq hu hu0 ha N)
    (siteWeightedRunCertificate_of_isPolyaFreqSeq hu hu0 ha (N + 1))

end RealRooted
