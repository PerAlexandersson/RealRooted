module

public import RealRooted.MultiplierSequence.EulerCoefficientRatio

/-!
# Variable scales in hypergeometric coefficient certificates

The coefficient-ratio interfaces from issue #2068 admit an explicit real scale
`ρ` on the right-hand side. Coefficient uniqueness identifies the polynomial
with a scalar multiple of the existing Jensen model evaluated at `ρ * X`.
This identity needs no sign or nonzero assumption on `ρ`. Nonnegative scales
certify the PF property, including the constant degeneration at zero; arbitrary
real scales certify splitting. Empty and repeated parameter lists are allowed.

This transports the already formalized positive-parameter region; it does not
assert the additional paired-positive or negative-lower-parameter regions.
Source: https://github.com/PerAlexandersson/RealRooted/issues/2068.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Scaling the right side of a coefficient recurrence scales the variable
in its unique normalized polynomial solution, including when the scale is zero. -/
theorem eq_C_mul_comp_of_coeff_ratio {p q : ℝ[X]} {d : ℕ} {A B : ℕ → ℝ} (ρ : ℝ)
    (hA : ∀ k < d, A k ≠ 0) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hq0 : q.coeff 0 ≠ 0)
    (hpr : ∀ k < d, A k * p.coeff (k + 1) = ρ * B k * p.coeff k)
    (hqr : ∀ k < d, A k * q.coeff (k + 1) = B k * q.coeff k) :
    p = C (p.coeff 0 / q.coeff 0) * q.comp (C ρ * X) := by
  have hdegree : (q.comp (C ρ * X)).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk), zero_mul]
  have hzero : (q.comp (C ρ * X)).coeff 0 = q.coeff 0 := by simp
  have hscaled : ∀ k < d,
      A k * (q.comp (C ρ * X)).coeff (k + 1) =
        ρ * B k * (q.comp (C ρ * X)).coeff k := by
    intro k hk
    simp only [comp_C_mul_X_coeff, pow_succ]
    linear_combination ρ ^ k * ρ * hqr k hk
  have hq0' : (q.comp (C ρ * X)).coeff 0 ≠ 0 := by rwa [hzero]
  simpa only [hzero] using eq_C_mul_of_coeff_ratio hA hp hdegree hq0' hpr hscaled

/-- A scaled positive-parameter Pochhammer certificate identifies its exact
Jensen model, with the normalization fixed by the constant coefficient. -/
theorem eq_C_mul_comp_pochhammer_of_coeff_ratio
    {p : ℝ[X]} {d : ℕ} {lower upper : List ℝ} (ρ : ℝ)
    (hl : ∀ a ∈ lower, 0 < a) (hu : ∀ b ∈ upper, 0 < b)
    (hdegree : p.natDegree ≤ d)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (lower.map (fun a : ℝ => a + k)).prod * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (upper.map (fun b : ℝ => b + d - k - 1)).prod) *
          p.coeff k) :
    p = C (p.coeff 0 / (pochhammerJensenPolynomial d lower upper).coeff 0) *
      (pochhammerJensenPolynomial d lower upper).comp (C ρ * X) := by
  exact eq_C_mul_comp_of_coeff_ratio ρ
    (fun k _ => by have := prod_map_add_natCast_pos hl k; positivity) hdegree
    (natDegree_twoSidedJensenPolynomial (invPochhammerProduct_pos hl)
      (invPochhammerProduct_pos hu) d).le
    (pochhammerJensenPolynomial_coeff_pos hl hu (Nat.zero_le d)).ne' hratio
    (fun _ hk => pochhammerJensenPolynomial_coeff_ratio hl hu hk)

/-- A nonnegative variable scale in a Pochhammer coefficient certificate
preserves the PF conclusion. The zero scale is allowed. -/
theorem isPFPolynomial_of_scaled_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {lower upper : List ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hl : ∀ a ∈ lower, 0 < a) (hu : ∀ b ∈ upper, 0 < b)
    (hdegree : p.natDegree ≤ d) (hzero : 0 < p.coeff 0)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (lower.map (fun a : ℝ => a + k)).prod * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (upper.map (fun b : ℝ => b + d - k - 1)).prod) *
          p.coeff k) : IsPFPolynomial p := by
  rw [eq_C_mul_comp_pochhammer_of_coeff_ratio ρ hl hu hdegree hratio]
  apply IsPFPolynomial.const_mul
    (div_pos hzero (pochhammerJensenPolynomial_coeff_pos hl hu (Nat.zero_le d)))
  apply IsPFPolynomial.of_realRooted_nonneg
  · intro k
    rw [comp_C_mul_X_coeff]
    exact mul_nonneg ((pochhammerJensenPolynomial_isPF hl hu d).hasNonnegCoeffs k)
      (pow_nonneg hρ k)
  · exact (pochhammerJensenPolynomial_isPF hl hu d).splits.comp_of_natDegree_le_one
      ((natDegree_C_mul_le ρ X).trans natDegree_X_le)

/-- A Pochhammer coefficient certificate splits over the reals for every
real variable scale, without a positivity assumption on its normalization. -/
theorem splits_of_scaled_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {lower upper : List ℝ} (ρ : ℝ)
    (hl : ∀ a ∈ lower, 0 < a) (hu : ∀ b ∈ upper, 0 < b)
    (hdegree : p.natDegree ≤ d)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (lower.map (fun a : ℝ => a + k)).prod * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (upper.map (fun b : ℝ => b + d - k - 1)).prod) *
          p.coeff k) : p.Splits := by
  rw [eq_C_mul_comp_pochhammer_of_coeff_ratio ρ hl hu hdegree hratio]
  exact ((pochhammerJensenPolynomial_isPF hl hu d).splits.comp_of_natDegree_le_one
    ((natDegree_C_mul_le ρ X).trans natDegree_X_le)).C_mul _

/-- A scaled Euler-weighted certificate identifies the exact existing
Euler--Pochhammer model after variable substitution. -/
theorem eq_C_mul_comp_eulerPochhammer_of_coeff_ratio
    {p : ℝ[X]} {d : ℕ} {lower upper rising falling : List ℝ} (ρ : ℝ)
    (hl : ∀ a ∈ lower, 0 < a) (hu : ∀ b ∈ upper, 0 < b)
    (hr : ∀ r ∈ rising, 0 < r) (hs : ∀ s ∈ falling, 0 < s)
    (hdegree : p.natDegree ≤ d)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (lower.map (fun a : ℝ => a + k)).prod *
          eulerWeight d rising falling k * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (upper.map (fun b : ℝ => b + d - k - 1)).prod *
          eulerWeight d rising falling (k + 1)) * p.coeff k) :
    p = C (p.coeff 0 /
        (eulerPochhammerPolynomial d lower upper rising falling).coeff 0) *
      (eulerPochhammerPolynomial d lower upper rising falling).comp (C ρ * X) := by
  apply eq_C_mul_comp_of_coeff_ratio ρ (fun k _ => by
    have := prod_map_add_natCast_pos hl k
    have := eulerWeight_pos hr hs d k
    positivity) hdegree
    (natDegree_twoSidedJensenPolynomial
      (fun k => mul_pos (eulerProduct_pos hr k) (invPochhammerProduct_pos hl k))
      (fun k => mul_pos (eulerProduct_pos hs k) (invPochhammerProduct_pos hu k)) d).le
    ?_ hratio (fun _ hk => eulerPochhammerPolynomial_coeff_ratio hl hu hs hk)
  change (eulerPochhammerPolynomial d lower upper rising falling).coeff 0 ≠ 0
  rw [eulerPochhammerPolynomial_coeff hu hs]
  exact (mul_pos (eulerWeight_pos hr hs d 0)
    (pochhammerJensenPolynomial_coeff_pos hl hu (Nat.zero_le d))).ne'

/-- Nonnegative scales preserve the PF conclusion of the arbitrary-list
Euler--Pochhammer coefficient certificate, including zero scale. -/
theorem isPFPolynomial_of_scaled_euler_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {lower upper rising falling : List ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hl : ∀ a ∈ lower, 0 < a) (hu : ∀ b ∈ upper, 0 < b)
    (hr : ∀ r ∈ rising, 0 < r) (hs : ∀ s ∈ falling, 0 < s)
    (hdegree : p.natDegree ≤ d) (hzero : 0 < p.coeff 0)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (lower.map (fun a : ℝ => a + k)).prod *
          eulerWeight d rising falling k * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (upper.map (fun b : ℝ => b + d - k - 1)).prod *
          eulerWeight d rising falling (k + 1)) * p.coeff k) : IsPFPolynomial p := by
  rw [eq_C_mul_comp_eulerPochhammer_of_coeff_ratio ρ hl hu hr hs hdegree hratio]
  have hqzero : 0 < (eulerPochhammerPolynomial d lower upper rising falling).coeff 0 := by
    rw [eulerPochhammerPolynomial_coeff hu hs]
    exact mul_pos (eulerWeight_pos hr hs d 0)
      (pochhammerJensenPolynomial_coeff_pos hl hu (Nat.zero_le d))
  apply IsPFPolynomial.const_mul (div_pos hzero hqzero)
  apply IsPFPolynomial.of_realRooted_nonneg
  · intro k
    rw [comp_C_mul_X_coeff]
    exact mul_nonneg ((eulerPochhammerPolynomial_isPF hl hu hr hs d).hasNonnegCoeffs k)
      (pow_nonneg hρ k)
  · exact (eulerPochhammerPolynomial_isPF hl hu hr hs d).splits.comp_of_natDegree_le_one
      ((natDegree_C_mul_le ρ X).trans natDegree_X_le)

/-- Every real scale gives splitting for an Euler--Pochhammer certificate;
its constant coefficient may have either sign or vanish. -/
theorem splits_of_scaled_euler_pochhammer_ratio
    {p : ℝ[X]} {d : ℕ} {lower upper rising falling : List ℝ} (ρ : ℝ)
    (hl : ∀ a ∈ lower, 0 < a) (hu : ∀ b ∈ upper, 0 < b)
    (hr : ∀ r ∈ rising, 0 < r) (hs : ∀ s ∈ falling, 0 < s)
    (hdegree : p.natDegree ≤ d)
    (hratio : ∀ k < d,
      ((k : ℝ) + 1) * (lower.map (fun a : ℝ => a + k)).prod *
          eulerWeight d rising falling k * p.coeff (k + 1) =
        ρ * (((d : ℝ) - k) * (upper.map (fun b : ℝ => b + d - k - 1)).prod *
          eulerWeight d rising falling (k + 1)) * p.coeff k) : p.Splits := by
  rw [eq_C_mul_comp_eulerPochhammer_of_coeff_ratio ρ hl hu hr hs hdegree hratio]
  exact ((eulerPochhammerPolynomial_isPF hl hu hr hs d).splits.comp_of_natDegree_le_one
    ((natDegree_C_mul_le ρ X).trans natDegree_X_le)).C_mul _

end RealRooted
