module

public import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
public import RealRooted.Touchard
import RealRooted.Transforms.TouchardTransport
import RealRooted.Transforms.FallingFactorialTransport
import RealRooted.Transforms.StirlingRootRegions
import RealRooted.QuadraticRoot
import RealRooted.Tactic.Row.Frontend

/-!
# Touchard and falling-factorial recurrence replay

Product rows and Poisson rows are defined independently. Their transform
identities hold for arbitrary factors and seeds. PF conclusions require
only transformed source factors and transformed seeds to be PF, including
the full variable grouped-cubic region.

A shifted recurrence cannot certify an incompatible prefix. The inverse
falling-factorial identity is algebraic and does not preserve splitting.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Tactic.Examples.TouchardProduct

/-- Independently defined product rows with arbitrary factors and seed. -/
def productRows (g : ℕ → ℝ[X]) (seed : ℝ[X]) : ℕ → ℝ[X]
  | 0 => seed
  | n + 1 => g n * productRows g seed n

/-- Independently defined Poisson rows with a fixed real parameter. -/
def poissonRows (c : ℝ) (F : ℕ → ℝ[X]) (seed : ℝ[X]) : ℕ → ℝ[X]
  | 0 => seed
  | n + 1 => Poisson.starC c (F n) (poissonRows c F seed n)

/-- Product recurrence replay identifies every independently defined
Poisson row with its Touchard image. -/
theorem poissonRows_eq_touchard (g : ℕ → ℝ[X]) (seed : ℝ[X]) (n : ℕ) :
    poissonRows 1 (fun k => basisTransform touchard (g k))
        (basisTransform touchard seed) n =
      basisTransform touchard (productRows g seed n) := by
  refine eq_basisTransform_touchard_of_mul_recurrence 0 g ?_ ?_ ?_ n
  · intro i hi
    have hi0 : i = 0 := by lia
    subst i
    rfl
  · intro m
    simp only [Nat.zero_add]
    rfl
  · intro m
    simp only [Nat.zero_add]
    rfl

/-- A fixed-parameter falling-factorial transform recovers product rows.
The parameter may be negative, since this is an algebraic identity. -/
theorem productRows_eq_fallingFactorialTransform
    (c : ℝ) (F : ℕ → ℝ[X]) (seed : ℝ[X]) (n : ℕ) :
    productRows (fun k => Poisson.fallingFactorialTransform c (F k))
        (Poisson.fallingFactorialTransform c seed) n =
      Poisson.fallingFactorialTransform c (poissonRows c F seed n) := by
  refine Poisson.eq_fallingFactorialTransform_of_starC_recurrence c 0 F ?_ ?_ ?_ n
  · intro i hi
    have hi0 : i = 0 := by lia
    subst i
    rfl
  · intro m
    simp only [Nat.zero_add]
    rfl
  · intro m
    simp only [Nat.zero_add]
    rfl

private def productCertificate (g : ℕ → ℝ[X]) (seed : ℝ[X])
    (hg : ∀ n, IsPFPolynomial (basisTransform touchard (g n)))
    (hseed : IsPFPolynomial (basisTransform touchard seed)) :
    Poisson.RecurrenceCertificate (fun n => basisTransform touchard (productRows g seed n)) :=
  Poisson.RecurrenceCertificate.ofTouchardMulRecurrence 0 g hg
    (by
      intro i hi
      have hi0 : i = 0 := by lia
      subst i
      exact hseed)
    (by
      intro n
      simp only [Nat.zero_add]
      rfl)

/-- PF of transformed factors and the transformed seed proves PF of every
transformed product row, without a PF assumption on the source. -/
theorem isPFPolynomial_productRows (g : ℕ → ℝ[X]) (seed : ℝ[X])
    (hg : ∀ n, IsPFPolynomial (basisTransform touchard (g n)))
    (hseed : IsPFPolynomial (basisTransform touchard seed)) (n : ℕ) :
    IsPFPolynomial (basisTransform touchard (productRows g seed n)) :=
  (productCertificate g seed hg hseed).isPFPolynomial n

example (g : ℕ → ℝ[X]) (seed : ℝ[X])
    (hg : ∀ n, IsPFPolynomial (basisTransform touchard (g n)))
    (hseed : IsPFPolynomial (basisTransform touchard seed)) (n : ℕ) :
    (basisTransform touchard (productRows g seed n)).Splits := by
  rr_row_splits (certificate := productCertificate g seed hg hseed)

/-- Grouped-cubic factors with parameters that may vary at every row. -/
def groupedCubicFactor (b w : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  (X + C (b n + 1 / 2)) * ((X + C (b n)) ^ 2 + C (w n))

/-- The complete sharp grouped-cubic region gives PF Touchard images of
product rows for arbitrary varying parameters and any transformed PF seed. -/
theorem isPFPolynomial_groupedCubic_productRows (b w : ℕ → ℝ) (seed : ℝ[X])
    (hb : ∀ n, -(1 / 2 : ℝ) ≤ b n) (hw : ∀ n, 0 ≤ w n)
    (hupper : ∀ n, w n ≤ 3 * b n + 9 / 4)
    (hseed : IsPFPolynomial (basisTransform touchard seed)) (n : ℕ) :
    IsPFPolynomial (basisTransform touchard (productRows (groupedCubicFactor b w) seed n)) := by
  apply isPFPolynomial_productRows _ seed ?_ hseed n
  intro k
  exact (isPFPolynomial_touchard_half_shifted_cubic_iff_of_nonneg (hw k)).mpr ⟨hb k, hupper k⟩

private theorem one_image : basisTransform touchard (1 : ℝ[X]) = 1 := by
  simpa only [pow_zero, touchard_zero] using basisTransform_X_pow touchard 0

private def badPrefixRows : ℕ → ℝ[X]
  | 0 => 0
  | _ + 1 => 1

example (n : ℕ) : badPrefixRows (1 + n + 1) =
    Poisson.starC 1 (basisTransform touchard 1) (badPrefixRows (1 + n)) := by
  simp [badPrefixRows, one_image, Nat.add_comm]

-- The valid recurrence after row one does not supply the missing prefix identity.
example : badPrefixRows 0 ≠ basisTransform touchard (1 : ℝ[X]) := by
  simp [badPrefixRows, one_image]

private theorem fallingFactorial_square :
    Poisson.fallingFactorialTransform 1 ((1 + X : ℝ[X]) ^ 2) = X ^ 2 + X + 1 := by
  have hexpand : ((1 + X : ℝ[X]) ^ 2) = X ^ 2 + C 2 * X ^ 1 + X ^ 0 := by
    norm_num [C_ofNat]; ring
  rw [hexpand, Poisson.fallingFactorialTransform_add,
    Poisson.fallingFactorialTransform_add, Poisson.fallingFactorialTransform_C_mul]
  simp only [Poisson.fallingFactorialTransform_X_pow]
  norm_num [Poisson.stepFallingFactorial, Finset.prod_range_succ, C_ofNat]; ring

example : IsPFPolynomial ((1 + X : ℝ[X]) ^ 2) := by
  simpa only [add_comm] using isPFPolynomial_X_add_one.pow 2

/-- Even a repeated-root PF input can have a nonsplitting falling-factorial image. -/
theorem not_splits_fallingFactorial_square :
    ¬ (Poisson.fallingFactorialTransform 1 ((1 + X : ℝ[X]) ^ 2)).Splits := by
  rw [fallingFactorial_square]
  have hbad : ¬ ((X ^ 2 + C 1 * X + C 1) : ℝ[X]).Splits :=
    monicQuadraticPoly_not_splits_iff_discrim_neg.mpr (by norm_num)
  simpa using hbad

example : ¬ IsPFPolynomial (Poisson.fallingFactorialTransform 1 ((1 + X : ℝ[X]) ^ 2)) :=
  fun h => not_splits_fallingFactorial_square h.splits

end RealRooted.Tactic.Examples.TouchardProduct
