module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.QuadraticRoot
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Source domains of canonical derivative rows

We use the existing product-power map with kernel `X` and associative
coefficients. The square test gives the general quadratic source obstruction.
Requiring preservation for every integer multiple of the parameter gives
exactly the nonpositive region of the weight.

Source: unpublished manuscript, RealRooted #2360, canonical derivative
recurrences, exact domains and repeated convolution.
-/

public section

open Polynomial Set

namespace RealRooted.CanonicalDerivative

/-- The image of two linear factors under the canonical derivative sequence map. -/
theorem pair (w : ℝ[X]) (θ r s : ℝ) :
    derivProductPowMap w (assocCoeff θ⁻¹ (w.coeff 2)) X ((X - C r) * (X - C s)) =
      (X - C r) * (X - C s) + C θ⁻¹ * w := by
  rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _),
    show X - C r = X + C (-r) by simp only [map_neg, sub_eq_add_neg],
    derivProduct_add_left, derivProduct_C_left, assocCoeff_zero,
    derivProduct_X_left (assocCoeff_zero _ _), assocCoeff_one]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    Polynomial.C_neg, one_mul]
  ring

/-- The square test for an arbitrary quadratic weight is precisely the discriminant
inequality from the exact source-domain theorem. -/
theorem splits_square_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (r : ℝ) :
    (derivProductPowMap (C A * X ^ 2 + C B * X + C D)
      (assocCoeff θ⁻¹ A) X ((X - C r) ^ 2)).Splits ↔
      4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D := by
  have hw : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hp := pair (C A * X ^ 2 + C B * X + C D) θ r r
  rw [hw] at hp
  rw [show (X - C r) ^ 2 = (X - C r) * (X - C r) by ring, hp]
  have he : (X - C r) * (X - C r) + C θ⁻¹ * (C A * X ^ 2 + C B * X + C D) =
      C (1 + θ⁻¹ * A) * X ^ 2 + C (θ⁻¹ * B - 2 * r) * X + C (r ^ 2 + θ⁻¹ * D) := by
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
    ring
  rw [he, quadraticPoly_splits_iff_le (by positivity : 0 < 1 + θ⁻¹ * A)]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have heq : θ ^ 2 * ((θ⁻¹ * B - 2 * r) ^ 2 -
      4 * (1 + θ⁻¹ * A) * (r ^ 2 + θ⁻¹ * D)) =
      B ^ 2 - 4 * A * D - 4 * θ * (A * r ^ 2 + B * r + D) := by
    field_simp
    ring
  have hpos : 0 < θ ^ 2 := sq_pos_of_pos hθ
  constructor
  · intro h
    have := mul_nonneg hpos.le (sub_nonneg.mpr h)
    linarith
  · intro h
    have : 0 ≤ θ ^ 2 * ((θ⁻¹ * B - 2 * r) ^ 2 -
        4 * (1 + θ⁻¹ * A) * (r ^ 2 + θ⁻¹ * D)) := by linarith
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp this)

/-- Every source set on which the canonical quadratic map preserves splitting
is contained in the sharp square-test domain. -/
theorem source_subset_of_forall_splits {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    {J : Set ℝ}
    (h : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D)
        (assocCoeff θ⁻¹ A) X p).Splits) :
    J ⊆ {r | 4 * θ * (A * r ^ 2 + B * r + D) ≤ B ^ 2 - 4 * A * D} := by
  intro r hr
  exact (splits_square_iff hθ hA r).mp (h _ ((IsRealRootedIn.X_sub_C hr).pow 2))

/-- The nonpositive region of a quadratic with nonnegative quadratic coefficient
is an interval, including empty sets, singletons, rays and the whole line. -/
theorem ordConnected_nonpos {A B D : ℝ} (hA : 0 ≤ A) :
    ({r | A * r ^ 2 + B * r + D ≤ 0} : Set ℝ).OrdConnected := by
  constructor
  intro r hr s hs x hx
  change A * x ^ 2 + B * x + D ≤ 0
  change A * r ^ 2 + B * r + D ≤ 0 at hr
  change A * s ^ 2 + B * s + D ≤ 0 at hs
  change r ≤ x ∧ x ≤ s at hx
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hrs | hrs
  · have hxr : x = r := le_antisymm (hrs ▸ hx.2) hx.1
    simpa only [hxr] using hr
  · have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) hs
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) hr
    have h3 := mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hrs.le)) (mul_nonneg (sub_nonneg.mpr hx.1)
      (sub_nonneg.mpr hx.2))
    have he : (s - r) * (A * x ^ 2 + B * x + D) =
        (x - r) * (A * s ^ 2 + B * s + D) +
        (s - x) * (A * r ^ 2 + B * r + D) - A * (s - r) * ((x - r) * (s - x)) := by ring
    exact nonpos_of_mul_nonpos_right (by linarith [he] :
      (s - r) * (A * x ^ 2 + B * x + D) ≤ 0) (sub_pos.mpr hrs)

/-- The canonical map preserves the nonpositive region of any quadratic weight
with nonnegative leading quadratic coefficient. -/
theorem isRealRootedIn_nonpos {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    {p : ℝ[X]} (hp : IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0} p) :
    IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0}
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p) := by
  have hcoeff : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hset : {r | (C A * X ^ 2 + C B * X + C D : ℝ[X]).eval r ≤ 0} =
      {r | A * r ^ 2 + B * r + D ≤ 0} := by
    ext r
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hclosed : ∀ f g : ℝ[X],
      IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0} f →
      IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0} g →
      IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0}
        (derivProduct (C A * X ^ 2 + C B * X + C D)
          (assocCoeff θ⁻¹ ((C A * X ^ 2 + C B * X + C D).coeff 2)) f g) := by
    intro f g hf hg
    have h := assocProduct_isRealRootedIn (inv_pos.mpr hθ)
      (by compute_degree) (hcoeff.symm ▸ hA)
      (hset.symm ▸ ordConnected_nonpos hA) (hset.symm ▸ hf) (hset.symm ▸ hg)
    exact hset ▸ h
  have h := isRealRootedIn_derivProductPowMap (assocCoeff_zero _ _) hclosed
    (fun r hr => IsRealRootedIn.X_sub_C hr) hp
  simpa only [hcoeff] using h

/-- Repeated parameter addition has the exact source domain `w ≤ 0`.
The source is an arbitrary set and the outputs retain nonvanishing. -/
theorem forall_multiples_isRealRootedIn_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (J : Set ℝ) :
    (∀ m : ℕ, m ≠ 0 → ∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap (C A * X ^ 2 + C B * X + C D)
        (assocCoeff ((m : ℝ) * θ)⁻¹ A) X p)) ↔
      J ⊆ {r | A * r ^ 2 + B * r + D ≤ 0} := by
  constructor
  · intro h r hr
    change A * r ^ 2 + B * r + D ≤ 0
    by_contra hn
    have hw : 0 < A * r ^ 2 + B * r + D := lt_of_not_ge hn
    obtain ⟨m, hm⟩ := exists_nat_gt
      (max 0 ((B ^ 2 - 4 * A * D) / (4 * θ * (A * r ^ 2 + B * r + D))))
    have hmpos : (0 : ℝ) < m := (le_max_left _ _).trans_lt hm
    have hmne : m ≠ 0 := by exact_mod_cast hmpos.ne'
    have hs := (splits_square_iff (mul_pos hmpos hθ) hA r).mp
      (h m hmne _ ((IsRealRootedIn.X_sub_C hr).pow 2)).splits
    have hlt := (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hθ) hw)).mp
      ((le_max_right _ _).trans_lt hm)
    nlinarith
  · intro h m hm p hp
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    exact (isRealRootedIn_nonpos (mul_pos hmpos hθ) hA (hp.mono h)).mono (subset_univ _)

end RealRooted.CanonicalDerivative
