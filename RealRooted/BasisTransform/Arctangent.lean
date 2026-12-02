module

public import RealRooted.Favard.JacobiPerturbation
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.Wronskian.Forward
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Arctangent monomial rows

The A331333 → A049218 transition in RealRooted issue #2416 has exponential
generating function `(1 + z/2)/(1 + z + z²/2) exp(x arctan(z/(z+2)))`.
We use its explicit four-term recurrence to define the rows, and prove the
all-degree Jacobi identity from issue #2682, comment 7304897098 of #2416
(unpublished proof). The formal definition is algebraic; no analytic generating
function identity is assumed in the proofs.
-/

@[expose] public section

open Polynomial
open RealRooted.JacobiPerturbation

noncomputable section

namespace RealRooted.Arctangent

/-- The monic normalization of the arctangent monomial rows, defined by the
four-term recurrence obtained from their exponential generating function. -/
def monicRow : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - 1
  | 2 => X ^ 2 - C 4 * X
  | n + 3 => (X - C (3 * (n : ℝ) + 7)) * monicRow (n + 2) +
      C ((n : ℝ) + 2) * (X - C (4 * ((n : ℝ) + 2))) * monicRow (n + 1) -
      C (2 * ((n : ℝ) + 2) * (n + 1) ^ 2) * monicRow n

private theorem perturbation_recurrence (n : ℕ) :
    perturbation 2 2 1 1 (n + 3) =
      (X - C (3 * (n : ℝ) + 7)) * perturbation 2 2 1 1 (n + 2) +
        C ((n : ℝ) + 2) * (X - C (4 * ((n : ℝ) + 2))) * perturbation 2 2 1 1 (n + 1) -
        C (2 * ((n : ℝ) + 2) * (n + 1) ^ 2) * perturbation 2 2 1 1 n := by
  cases n with
  | zero => norm_num [perturbation, row, C_ofNat]; ring
  | succ n =>
      simp only [perturbation, row, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        C_add, C_mul, C_pow, C_1, map_ofNat]
      ring

/-- The normalized arctangent rows are exactly the `c = 1` Jacobi perturbations. -/
theorem monicRow_eq_perturbation (n : ℕ) : monicRow n = perturbation 2 2 1 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | _ | n
      · rfl
      · norm_num [monicRow, perturbation, row, C_ofNat]
        ring
      · norm_num [monicRow, perturbation, row, C_ofNat]
        ring
      · rw [monicRow, ih (n + 2) (by lia), ih (n + 1) (by lia), ih n (by lia)]
        exact (perturbation_recurrence n).symm

/-- The actual, unnormalized arctangent monomial image. -/
def row (n : ℕ) : ℝ[X] := C ((2 : ℝ)⁻¹ ^ n) * monicRow n

/-- The arctangent basis transform, sending `u^n` to the arctangent row. -/
def transform : ℝ[X] →ₗ[ℝ] ℝ[X] := basisTransformₗ row

/-- Monomials are sent to the prescribed arctangent rows. -/
@[simp] theorem transform_X_pow (n : ℕ) : transform (X ^ n) = row n :=
  basisTransform_X_pow _ _

/-- The Jacobi identity for the monomial images, with its exact normalization. -/
theorem two_pow_mul_transform_X_pow (n : ℕ) :
    C ((2 : ℝ) ^ n) * transform (X ^ n) = perturbation 2 2 1 1 n := by
  rw [transform_X_pow, row, ← mul_assoc, ← C_mul, ← mul_pow]
  norm_num only [mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, C_1, one_mul]
  exact monicRow_eq_perturbation n

/-- The arctangent rows have their exact index degree. -/
theorem row_natDegree (n : ℕ) : (row n).natDegree = n := by
  rw [row, natDegree_C_mul (by positivity), monicRow_eq_perturbation]
  exact (perturbation_isMonicOfDegree 2 2 1 1 n).natDegree_eq

/-- Each arctangent row has simple real roots. -/
theorem row_isSimpleRealRooted (n : ℕ) : IsSimpleRealRooted (row n) := by
  have h := perturbation_isSimpleRealRooted (a := 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) 1 n
  rw [row, monicRow_eq_perturbation]
  exact ⟨mul_ne_zero (C_ne_zero.mpr (by positivity)) h.1,
    (Splits.C _).mul h.2.1, h.2.2.C_mul (by positivity)⟩

private theorem scalar_ne_zero (n : ℕ) : (2 : ℝ)⁻¹ ^ n ≠ 0 := by positivity

/-- Scalar normalization does not change the roots of an arctangent row. -/
theorem row_isRoot_iff (n : ℕ) (r : ℝ) :
    (row n).IsRoot r ↔ (monicRow n).IsRoot r := by
  simp only [row, IsRoot.def, eval_mul, eval_C, mul_eq_zero, scalar_ne_zero, false_or]

/-- Every pair of consecutive arctangent monomial images strictly interlaces;
the explicit second conjunct rules out all shared roots. -/
theorem row_strictInterl (n : ℕ) :
    StrictInterl (row n) (row (n + 1)) ∧
      (∀ r, (row n).IsRoot r → ¬ (row (n + 1)).IsRoot r) := by
  have h : StrictInterl (monicRow n) (monicRow (n + 1)) ∧
      (∀ r, (monicRow n).IsRoot r → ¬ (monicRow (n + 1)).IsRoot r) := by
    simp only [monicRow_eq_perturbation]
    cases n with
    | zero =>
        refine ⟨(interlaces_one_linear ?_).toStrictInterl, ?_⟩
        · exact (perturbation_isMonicOfDegree 2 2 1 1 1).natDegree_eq
        · intro r hr
          simp only [perturbation, IsRoot.def, eval_one, one_ne_zero] at hr
    | succ n =>
        exact perturbation_strictInterl (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) 1 n
  refine ⟨(h.1.C_mul_left (by positivity)).C_mul_right (by positivity), ?_⟩
  intro r hr hs
  apply h.2 r
  · exact (row_isRoot_iff n r).mp hr
  · exact (row_isRoot_iff (n + 1) r).mp hs

/-- All roots of the `n`th arctangent monomial image exceed `-(n + 1)`. -/
theorem neg_index_sub_one_lt_root {n : ℕ} {r : ℝ} (hr : (row n).IsRoot r) :
    -((n : ℝ) + 1) < r := by
  cases n with
  | zero => simp only [row, monicRow, pow_zero, C_1, mul_one, IsRoot.def,
      eval_one, one_ne_zero] at hr
  | succ n =>
      have hr' : (perturbation 2 2 1 1 (n + 1)).IsRoot r := by
        rw [← monicRow_eq_perturbation]
        exact (row_isRoot_iff (n + 1) r).mp hr
      have h := lowerBound_lt_root (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by lia) hr'
      norm_num [lowerBound] at h
      push_cast
      linarith

/-- The normalized arctangent row is monic of degree equal to its index. -/
theorem monicRow_isMonicOfDegree (n : ℕ) : (monicRow n).IsMonicOfDegree n := by
  rw [monicRow_eq_perturbation]
  exact perturbation_isMonicOfDegree 2 2 1 1 n

private theorem monicRow_strictInterl (n : ℕ) :
    StrictInterl (monicRow n) (monicRow (n + 1)) ∧
      (∀ r, (monicRow n).IsRoot r → ¬ (monicRow (n + 1)).IsRoot r) := by
  have h := row_strictInterl n
  have hi := (h.1.C_mul_left (inv_ne_zero (scalar_ne_zero n))).C_mul_right
    (inv_ne_zero (scalar_ne_zero (n + 1)))
  simp only [row, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (scalar_ne_zero n),
    inv_mul_cancel₀ (scalar_ne_zero (n + 1)), C_1, one_mul] at hi
  exact ⟨hi, fun r hr hs => h.2 r ((row_isRoot_iff n r).mpr hr)
    ((row_isRoot_iff (n + 1) r).mpr hs)⟩

/-- Every monic pencil of consecutive normalized arctangent rows has simple
real roots, for an unrestricted real pencil parameter. -/
theorem monicRow_add_isSimpleRealRooted (n : ℕ) (t : ℝ) :
    IsSimpleRealRooted (monicRow (n + 1) + C t * monicRow n) := by
  let F := monicRow (n + 1) + C t * monicRow n
  have hm : F.IsMonicOfDegree (n + 1) :=
    (monicRow_isMonicOfDegree (n + 1)).add_right
      ((natDegree_C_mul_le _ _).trans_lt (by
        rw [(monicRow_isMonicOfDegree n).natDegree_eq]; lia))
  have h := monicRow_strictInterl n
  have hp := hasPosLeadingCoeff_of_monic (monicRow_isMonicOfDegree n).monic
  have hq := hasPosLeadingCoeff_of_monic (monicRow_isMonicOfDegree (n + 1)).monic
  have hs : F.Splits := by
    simpa only [C_1, one_mul, add_comm] using
      allComboRealRooted_of_strictInterl h.1 t 1
  have hsign : ∀ r, F.IsRoot r → 0 < (monicRow n).eval r * F.derivative.eval r := by
    intro r hr
    have he : (monicRow (n + 1)).eval r + t * (monicRow n).eval r = 0 := by
      simpa only [F, IsRoot.def, eval_add, eval_mul, eval_C] using hr
    have hw := wronskian_eval_pos_of_strictInterl hp hq h.1 h.2
      (by rw [(monicRow_isMonicOfDegree (n + 1)).natDegree_eq]; lia) r
    have hid : (monicRow n).eval r * F.derivative.eval r =
        (wronskian (monicRow n) (monicRow (n + 1))).eval r := by
      simp only [F, derivative_add, derivative_C_mul, eval_add, eval_mul,
        eval_C, wronskian, eval_sub]
      linear_combination (monicRow n).derivative.eval r * he
    rw [hid]
    exact hw
  have hi := (MaWang.interlaces_of_eval_mul_derivative_pos hs
    (hasPosLeadingCoeff_of_monic hm.monic) (by
      rw [hm.natDegree_eq, (monicRow_isMonicOfDegree n).natDegree_eq]; lia) hsign).toStrictInterl
  refine ⟨hm.monic.ne_zero, hs, (hi.hasSimpleRoots_of_no_common_root ?_).2⟩
  intro r hr
  have hh := hsign r hr.2
  simp only [hr.1.eq_zero, zero_mul, lt_self_iff_false] at hh

/-- Multiplication of a monomial by an arbitrary real linear factor has a
simply real-rooted arctangent image. -/
theorem transform_X_pow_mul_sub_isSimpleRealRooted (n : ℕ) (r : ℝ) :
    IsSimpleRealRooted (transform (X ^ n * (X - C r))) := by
  have he : transform (X ^ n * (X - C r)) =
      C ((2 : ℝ)⁻¹ ^ (n + 1)) * (monicRow (n + 1) + C (-2 * r) * monicRow n) := by
    rw [mul_sub, ← pow_succ, mul_comm (X ^ n) (C r), map_sub,
      linearMap_C_mul, transform_X_pow, transform_X_pow]
    have hc : C ((2 : ℝ)⁻¹ ^ n) = C ((2 : ℝ)⁻¹ ^ (n + 1)) * C 2 := by
      rw [← C_mul]
      congr 1
      rw [pow_succ]
      norm_num
      ring
    simp only [row, hc, C_mul, C_neg]
    ring
  rw [he]
  have h := monicRow_add_isSimpleRealRooted n (-2 * r)
  exact ⟨mul_ne_zero (C_ne_zero.mpr (scalar_ne_zero (n + 1))) h.1,
    (Splits.C _).mul h.2.1, h.2.2.C_mul (scalar_ne_zero (n + 1))⟩

/-- Every pencil of consecutive arctangent rows with a nonzero higher-degree
coefficient has simple real roots. -/
theorem linearCombination_isSimpleRealRooted (n : ℕ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    IsSimpleRealRooted (C α * row (n + 1) + C β * row n) := by
  have hscale : (2 : ℝ)⁻¹ ^ (n + 1) * 2 = (2 : ℝ)⁻¹ ^ n := by
    rw [pow_succ]
    norm_num
    ring
  have hcoef : α * (2 : ℝ)⁻¹ ^ (n + 1) * (2 * β / α) = β * (2 : ℝ)⁻¹ ^ n := by
    norm_num at hscale
    field_simp
    linear_combination β * hscale
  have he : C α * row (n + 1) + C β * row n =
      C (α * (2 : ℝ)⁻¹ ^ (n + 1)) *
        (monicRow (n + 1) + C (2 * β / α) * monicRow n) := by
    simp only [row, mul_add, ← mul_assoc, ← C_mul, hcoef]
  rw [he]
  have h := monicRow_add_isSimpleRealRooted n (2 * β / α)
  have hc := mul_ne_zero hα (scalar_ne_zero (n + 1))
  exact ⟨mul_ne_zero (C_ne_zero.mpr hc) h.1,
    (Splits.C _).mul h.2.1, h.2.2.C_mul hc⟩

end RealRooted.Arctangent
