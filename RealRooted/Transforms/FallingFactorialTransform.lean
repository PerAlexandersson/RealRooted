module

public import RealRooted.NarayanaTransformation.Basis
public import RealRooted.MultiplierSequence
public import RealRooted.PFPolynomial
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.Hadamard.SchurSzegoSigns
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Weighted falling-factorial transforms

We formalize Theorem 1 of the unpublished manuscript *A123382: a short proof*,
with the endpoint conditions made explicit as in its referee report. The inverse
is the Touchard transform followed by two reflections and a reciprocal
rising-factorial multiplier.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The weighted falling-factorial transform of order `n`, with weights
`(α)_(n-k) / s^k`. Its intended domain consists of polynomials of degree at most `n`. -/
def fallingFactorialTransform (α s : ℝ) (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  basisTransform fallingFactorialPolynomial
    (diagonalOperator (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p)

/-- Undoing the falling-factorial basis change leaves precisely the weighted coefficients. -/
theorem touchard_fallingFactorialTransform (α s : ℝ) (n : ℕ) (p : ℝ[X]) :
    basisTransform touchard (fallingFactorialTransform α s n p) =
      diagonalOperator (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p :=
  basisTransform_touchard_fallingFactorial_leftInverse _

/-- The transform commutes with addition. -/
theorem fallingFactorialTransform_add (α s : ℝ) (n : ℕ) (p q : ℝ[X]) :
    fallingFactorialTransform α s n (p + q) =
      fallingFactorialTransform α s n p + fallingFactorialTransform α s n q := by
  simp only [fallingFactorialTransform, diagonalOperator_add, basisTransform_add]

/-- The transform commutes with multiplication by a scalar. -/
theorem fallingFactorialTransform_C_mul (α s : ℝ) (n : ℕ) (a : ℝ) (p : ℝ[X]) :
    fallingFactorialTransform α s n (C a * p) = C a * fallingFactorialTransform α s n p := by
  rw [fallingFactorialTransform, diagonalOperator_C_mul,
    ← smul_eq_C_mul, basisTransform_smul]
  rfl

/-- The transform of a monomial is the corresponding weighted falling factorial. -/
theorem fallingFactorialTransform_monomial (α s : ℝ) (n k : ℕ) (a : ℝ) :
    fallingFactorialTransform α s n (monomial k a) =
      C ((ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k * a) *
        fallingFactorialPolynomial k := by
  rw [fallingFactorialTransform, diagonalOperator_monomial, basisTransform_monomial]

private theorem falling_degree (k : ℕ) : (fallingFactorialPolynomial k).natDegree ≤ k := by
  exact (natDegree_finsetProd_X_sub_C_eq_card (Finset.range k)
    (fun i => (i : ℝ))).le.trans (by simp)

/-- The weighted transform does not increase degree. -/
theorem natDegree_fallingFactorialTransform_le (α s : ℝ) (n : ℕ) (p : ℝ[X]) :
    (fallingFactorialTransform α s n p).natDegree ≤ p.natDegree :=
  (basisTransform_natDegree_le_of_natDegree_le falling_degree _).trans
    (natDegree_diagonalOperator_le _ _)

private theorem falling_coeff_zero (k : ℕ) :
    (fallingFactorialPolynomial k).coeff 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [fallingFactorialPolynomial, Finset.prod_range_succ']

/-- The constant coefficient of the transform is `(α)_n` times the input constant. -/
theorem coeff_zero_fallingFactorialTransform (α s : ℝ) (n : ℕ) (p : ℝ[X]) :
    (fallingFactorialTransform α s n p).coeff 0 =
      (ascPochhammer ℝ n).eval α * p.coeff 0 := by
  have hc (q : ℝ[X]) : (basisTransform fallingFactorialPolynomial q).coeff 0 =
      q.coeff 0 := by
    rw [coeff_basisTransform]
    simp only [falling_coeff_zero, mul_ite, mul_one, mul_zero, Polynomial.sum]
    by_cases h : q.coeff 0 = 0 <;> simp [h]
  rw [fallingFactorialTransform, hc, coeff_diagonalOperator]
  simp only [pow_zero, mul_one, Nat.sub_zero]

private theorem reflect_cancel_weights {α s : ℝ} (hα : 0 < α) (n : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ n) :
    reciprocalShift n (diagonalOperator (fun k => ((ascPochhammer ℝ k).eval α)⁻¹)
      (reciprocalShift n
        (diagonalOperator (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p))) =
      p.comp (C s⁻¹ * X) := by
  ext k
  simp only [coeff_reciprocalShift, coeff_diagonalOperator, revAt_invol,
    comp_C_mul_X_coeff]
  by_cases hk : k ≤ n
  · rw [revAt_le hk]
    have hne := (ascPochhammer_pos (n - k) α hα).ne'
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_ge hk))]
    simp

/-- The inverse weighted transform, expressed as a Touchard transform, two degree-`n`
reflections, and the reciprocal rising-factorial multiplier, recovers `p(X/s)`. -/
theorem fallingFactorialTransform_inverse {α s : ℝ} (hα : 0 < α) (n : ℕ)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    reciprocalShift n (diagonalOperator (fun k => ((ascPochhammer ℝ k).eval α)⁻¹)
      (reciprocalShift n (basisTransform touchard (fallingFactorialTransform α s n p)))) =
        p.comp (C s⁻¹ * X) := by
  rw [touchard_fallingFactorialTransform]
  exact reflect_cancel_weights hα n p hp

/-- If the weighted falling-factorial transform is PF, then the input is PF.
The degree bound allows either reflection to insert zero roots. -/
theorem isPFPolynomial_of_fallingFactorialTransform {α s : ℝ} (hα : 0 < α)
    (hs : 0 < s) {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hF : IsPFPolynomial (fallingFactorialTransform α s n p)) : IsPFPolynomial p := by
  have hq := touchardTransformPreservesPF hF
  rw [touchard_fallingFactorialTransform] at hq
  have hqdeg := (natDegree_diagonalOperator_le
    (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p).trans hp
  have hr := (isPFMultiplierSequence_inv_ascPochhammer hα).diagonalOperator_isPF
    (hq.reciprocalShift hqdeg)
  have hrdeg : (diagonalOperator (fun k => ((ascPochhammer ℝ k).eval α)⁻¹)
      (reciprocalShift n
        (diagonalOperator (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p))).natDegree
      ≤ n :=
    (natDegree_diagonalOperator_le _ _).trans
      (natDegree_reflect_le.trans (max_le le_rfl hqdeg))
  have hout := hr.reciprocalShift hrdeg
  rw [reflect_cancel_weights hα n p hp] at hout
  have hscale := hout.comp_C_mul_X_add_C hs (d := 0) le_rfl
  simpa only [C_0, add_zero, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc,
    ← C_mul, inv_mul_cancel₀ hs.ne', C_1, one_mul, comp_X] using hscale

/-- The weighted falling-factorial criterion: a degree-`n`, positive-leading transform
with strictly negative roots gives a degree-`n` input with positive constant and
strictly negative roots, for every `α > 0` and `s > 0`. -/
theorem fallingFactorialTransform_negative_roots {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hdeg : (fallingFactorialTransform α s n p).natDegree = n)
    (hlc : HasPosLeadingCoeff (fallingFactorialTransform α s n p))
    (hsp : (fallingFactorialTransform α s n p).Splits)
    (hroots : ∀ r ∈ (fallingFactorialTransform α s n p).roots, r < 0) :
    p.natDegree = n ∧ 0 < p.coeff 0 ∧ p.Splits ∧ ∀ r ∈ p.roots, r < 0 := by
  have hnn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hsp).mpr
    ⟨hlc, fun r hr => (hroots r hr).le⟩).1
  have hpf := isPFPolynomial_of_fallingFactorialTransform hα hs hp
    (IsPFPolynomial.of_realRooted_nonneg hnn hsp)
  have hconstant : 0 < (fallingFactorialTransform α s n p).coeff 0 :=
    (mul_pos_iff_of_pos_left hlc).mp
      (leadingCoeff_mul_coeff_pos_of_roots_neg hsp hlc.ne_zero hroots (Nat.zero_le _))
  rw [coeff_zero_fallingFactorialTransform] at hconstant
  have hpconstant := (mul_pos_iff_of_pos_left (ascPochhammer_pos n α hα)).mp hconstant
  exact ⟨le_antisymm hp (hdeg ▸ natDegree_fallingFactorialTransform_le α s n p),
    hpconstant, hpf.splits,
    roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne hpf.hasNonnegCoeffs hpconstant.ne'⟩

end RealRooted
