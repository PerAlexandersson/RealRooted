module

public import RealRooted.NarayanaTransformation.Coefficients
import RealRooted.BorceaBranden.Applications.GeneralDegreeBoxPolarization.CoefficientExtraction
import RealRooted.ClassicalHurwitzMatrix.Stability.HermiteBiehler
import RealRooted.HermiteBiehler.Basic
import RealRooted.MultivariateStability
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import RealRooted.Mathlib.Algebra.MvPolynomial.Equiv
import RealRooted.SameDegreeQuadraticRootCount
import Mathlib.Algebra.Polynomial.Splits
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Stable coefficients of mixtures of binomial-square polynomials

Theorem 1 of the unpublished manuscript `short-proofs/A143007/REPORT.md`,
with the boundary cases and multiplicities specified in its referee report.
The coefficient of a denominator-cleared double Joukowski substitution proves
real-rootedness of mixtures of shifted binomial-square Narayana polynomials.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted

/-- The mixture `∑ j ≤ n/2, b_j X^j N_(n-2j)`, where `N_m` has coefficients
`choose(m,k)^2`. The weight polynomial is used through its coefficients. -/
def binomialSquareTransform (n : ℕ) (B : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (n / 2 + 1), C (B.coeff j) * (X ^ j * narayanaPolynomial 0 (n - 2 * j))

/-- The mixture can be summed only through any degree bound for the weight,
provided twice that bound is at most the ambient degree. -/
theorem binomialSquareTransform_eq_sum {n d : ℕ} (B : ℝ[X])
    (hB : B.natDegree ≤ d) (hd : 2 * d ≤ n) :
    binomialSquareTransform n B = ∑ j ∈ range (d + 1),
      C (B.coeff j) * (X ^ j * narayanaPolynomial 0 (n - 2 * j)) := by
  unfold binomialSquareTransform
  symm
  apply sum_subset (range_subset_range.mpr (by lia))
  intro j hj hjout
  have hdj : d < j := by simp only [mem_range, not_lt] at hjout; lia
  rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt hdj), C_0, zero_mul]

/-- Constant weights recover scalar multiples of the binomial-square Narayana
rows, including the rows A008459 and A069466. -/
theorem binomialSquareTransform_C (n : ℕ) (c : ℝ) :
    binomialSquareTransform n (C c) = C c * narayanaPolynomial 0 n := by
  rw [binomialSquareTransform_eq_sum (d := 0) _ (by simp) (by lia)]
  simp only [zero_add, sum_range_one, coeff_C_zero, pow_zero, one_mul, mul_zero,
    Nat.sub_zero]

private def signedLift (n : ℕ) (B : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (n / 2 + 1), C ((-1) ^ j * B.coeff j) * X ^ (n - 2 * j)

private theorem signedLift_eq_reflect {n : ℕ} {B : ℝ[X]}
    (hdeg : B.natDegree ≤ n / 2) :
    signedLift n B = (B.comp (-(X ^ 2))).reflect n := by
  have hsum : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ[X],
      reflect n (∑ i ∈ s, f i) = ∑ i ∈ s, reflect n (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, reflect_zero]
    | @insert a s ha ih => simp only [sum_insert ha, reflect_add, ih]
  have h : reflect n (signedLift n B) = B.comp (-(X ^ 2)) := by
    rw [signedLift, hsum]
    conv_rhs => rw [B.as_sum_range_C_mul_X_pow' (by lia : B.natDegree < n / 2 + 1)]
    rw [Polynomial.sum_comp]
    apply sum_congr rfl
    intro j hj
    have hjn : 2 * j ≤ n := by simp only [mem_range] at hj; lia
    rw [reflect_C_mul_X_pow, revAt_le (by lia), show n - (n - 2 * j) = 2 * j by lia]
    have hpow : (-(X ^ 2) : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) * X ^ (2 * j) := by
      simp only [map_pow, map_neg, map_one]
      rw [neg_pow, pow_mul]
    rw [mul_comp, C_comp, pow_comp, X_comp, hpow, map_mul]
    ring
  simpa only [reflect_reflect] using congrArg (reflect n) h

private theorem signedLift_splits {n : ℕ} {B : ℝ[X]}
    (hs : B.Splits) (hr : ∀ r ∈ B.roots, r ≤ 0) (hdeg : B.natDegree ≤ n / 2) :
    (signedLift n B).Splits := by
  rw [signedLift_eq_reflect hdeg]
  apply (Polynomial.Splits.comp_neg_X_sq_of_roots_nonpos hs hr).reflect
  simp only [natDegree_comp, natDegree_neg, natDegree_X_pow]
  lia

private theorem signedLift_ne_zero {n : ℕ} {B : ℝ[X]} (h0 : B.coeff 0 ≠ 0) :
    signedLift n B ≠ 0 := by
  have ht : (signedLift n B).coeff n = B.coeff 0 := by
    rw [signedLift, finsetSum_coeff, sum_eq_single 0]
    · simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, coeff_C_mul_X_pow, ite_true]
    · intro j hj hj0
      rw [coeff_C_mul_X_pow, ite_eq_right (by simp only [mem_range] at hj; lia)]
    · simp only [mem_range, not_lt] at *
      lia
  intro h
  apply h0
  rw [← ht, h, coeff_zero]

private theorem coeff_binomial_product (m : ℕ) :
    (((C X + X) * (C X * X - 1)) ^ m : Polynomial ℝ[X]).coeff m =
      C ((-1 : ℝ) ^ m) * (narayanaPolynomial 0 m).comp (-(X ^ 2)) := by
  have he (k : ℕ) (hkm : k ≤ m) :
      ((C X * X - 1 : Polynomial ℝ[X]) ^ m).coeff k =
        X ^ k * C ((-1 : ℝ) ^ (m - k)) * (m.choose k : ℝ[X]) := by
    have hterm (j : ℕ) :
        (C X * X : Polynomial ℝ[X]) ^ j * C (-1 : ℝ[X]) ^ (m - j) *
            (m.choose j : Polynomial ℝ[X]) =
          C (X ^ j * C ((-1 : ℝ) ^ (m - j)) * (m.choose j : ℝ[X])) * X ^ j := by
      simp only [mul_pow, map_mul, map_pow, map_neg, map_one, C_eq_natCast]
      ring
    rw [sub_eq_add_neg, ← C_1, ← C_neg, add_pow, finsetSum_coeff]
    simp_rw [hterm, coeff_C_mul_X_pow]
    rw [sum_eq_single k]
    · simp only [ite_true]
    · intro j hj hjk
      exact ite_eq_right (Ne.symm hjk)
    · intro hk
      exact False.elim (hk (mem_range.mpr (by lia)))
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [narayanaPolynomial, Polynomial.sum_comp, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k =>
    ((C X + X : Polynomial ℝ[X]) ^ m).coeff k *
      ((C X * X - 1 : Polynomial ℝ[X]) ^ m).coeff (m - k)) (m + 1)]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by simp only [mem_range] at hk; lia
  rw [show m + 1 - 1 - k = m - k by lia,
    show m - (m - k) = k by lia, he k hkm,
    add_comm (C X) X, coeff_X_add_C_pow, Nat.choose_symm hkm,
    show m - (m - k) = k by lia]
  have hpow : (-(X ^ 2) : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) * X ^ (2 * k) := by
    simp only [map_pow, map_neg, map_one]
    rw [neg_pow, pow_mul]
  have hsign : (-1 : ℝ) ^ m * (-1) ^ k = (-1) ^ (m - k) := by
    have hm : (-1 : ℝ) ^ m = (-1) ^ (m - k) * (-1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hm, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  simp only [mul_comp, C_comp, pow_comp, X_comp, narayanaTransformCoeff,
    zero_add, add_zero, Nat.choose_self, Nat.cast_one, div_one]
  rw [hpow]
  simp only [map_mul]
  have hc := congrArg (C : ℝ →+* ℝ[X]) hsign
  simp only [map_mul] at hc
  simp only [C_eq_natCast]
  rw [pow_mul, pow_two]
  rw [← hc]
  ring

private def joukowskiPolynomial (n : ℕ) (B : ℝ[X]) : MvPolynomial (Option Unit) ℝ :=
  ∑ j ∈ range (n / 2 + 1),
    MvPolynomial.C ((-1) ^ j * B.coeff j) *
      (MvPolynomial.X (some ()) * MvPolynomial.X none) ^ (2 * j) *
      ((MvPolynomial.X (some ()) + MvPolynomial.X none) *
        (MvPolynomial.X (some ()) * MvPolynomial.X none - 1)) ^ (n - 2 * j)

private theorem joukowskiPolynomial_stable {n : ℕ} {B : ℝ[X]}
    (hs : B.Splits) (hr : ∀ r ∈ B.roots, r ≤ 0) (h0 : B.coeff 0 ≠ 0)
    (hdeg : B.natDegree ≤ n / 2) : MvRealStable (joukowskiPolynomial n B) := by
  intro z hz
  have hw : z (some ()) ≠ 0 := by
    intro h
    have hp : 0 < (z (some ())).im := hz (some ())
    rw [h, Complex.zero_im] at hp
    exact (lt_irrefl 0) hp
  have hv : z none ≠ 0 := by
    intro h
    have hp : 0 < (z none).im := hz none
    rw [h, Complex.zero_im] at hp
    exact (lt_irrefl 0) hp
  have him (w : ℂ) (h : 0 < w.im) : 0 < (w - 1 / w).im := by
    have hw0 : w ≠ 0 := by
      intro he
      rw [he, Complex.zero_im] at h
      exact (lt_irrefl 0) h
    rw [Complex.sub_im, one_div, Complex.inv_im]
    have hp : 0 ≤ w.im / Complex.normSq w :=
      div_nonneg h.le (Complex.normSq_pos.mpr hw0).le
    rw [neg_div, sub_neg_eq_add]
    exact add_pos_of_pos_of_nonneg h hp
  have he : MvPolynomial.eval z (complexifyMv (joukowskiPolynomial n B)) =
      (z (some ()) * z none) ^ n * (complexify (signedLift n B)).eval
        (z (some ()) - 1 / z (some ()) + (z none - 1 / z none)) := by
    simp only [joukowskiPolynomial, complexifyMv, map_sum, map_mul, map_pow,
      MvPolynomial.map_C, MvPolynomial.map_X, map_sub, map_one, map_add,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp only [signedLift, complexify, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjn : 2 * j ≤ n := by simp only [mem_range] at hj; lia
    have hid : (z (some ()) + z none) * (z (some ()) * z none - 1) =
        (z (some ()) * z none) *
          (z (some ()) - 1 / z (some ()) + (z none - 1 / z none)) := by
      field_simp
      ring
    rw [hid]
    have hexp : 2 * j + (n - 2 * j) = n := by lia
    have hp : (z (some ()) * z none) ^ (2 * j) *
        (z (some ()) * z none) ^ (n - 2 * j) = (z (some ()) * z none) ^ n := by
      rw [← pow_add, hexp]
    simp only [map_mul, map_pow] at *
    rw [← hp]
    simp only [mul_pow]
    ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero n (mul_ne_zero hw hv))
    (eval_complexify_ne_zero_of_splits_of_im_pos (signedLift_splits hs hr hdeg)
      (signedLift_ne_zero h0) (by
        rw [Complex.add_im]
        exact add_pos (him _ (hz (some ()))) (him _ (hz none))))

private theorem coeff_joukowskiPolynomial (n : ℕ) (B : ℝ[X]) :
    (MvPolynomial.uniqueAlgEquiv ℝ Unit)
        ((MvPolynomial.optionEquivLeft ℝ Unit (joukowskiPolynomial n B)).coeff n) =
      C ((-1 : ℝ) ^ n) * (binomialSquareTransform n B).comp (-(X ^ 2)) := by
  let E : MvPolynomial (Option Unit) ℝ →+* Polynomial ℝ[X] :=
    (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv ℝ Unit).toRingHom).comp
      (MvPolynomial.optionEquivLeft ℝ Unit).toRingHom
  have hcoeff : (E (joukowskiPolynomial n B)).coeff n =
      (MvPolynomial.uniqueAlgEquiv ℝ Unit)
        ((MvPolynomial.optionEquivLeft ℝ Unit (joukowskiPolynomial n B)).coeff n) := by
    exact Polynomial.coeff_map _ _
  rw [← hcoeff]
  have hE : E (joukowskiPolynomial n B) =
      ∑ j ∈ range (n / 2 + 1),
        C (C ((-1) ^ j * B.coeff j)) * (C X * X) ^ (2 * j) *
          ((C X + X) * (C X * X - 1)) ^ (n - 2 * j) := by
    simp [E, joukowskiPolynomial]
  rw [hE, finsetSum_coeff, binomialSquareTransform, Polynomial.sum_comp, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjn : 2 * j ≤ n := by simp only [mem_range] at hj; lia
  have hterm : C (C ((-1 : ℝ) ^ j * B.coeff j)) * (C X * X) ^ (2 * j) *
      ((C X + X) * (C X * X - 1)) ^ (n - 2 * j) =
      C (C ((-1 : ℝ) ^ j * B.coeff j) * X ^ (2 * j)) *
        (X ^ (2 * j) * ((C X + X) * (C X * X - 1)) ^ (n - 2 * j)) := by
    simp only [mul_pow, map_mul, map_pow]
    ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hjn, coeff_binomial_product]
  have hsign : (-1 : ℝ) ^ (n - 2 * j) = (-1) ^ n := by
    calc
      _ = (-1 : ℝ) ^ (n - 2 * j) * (-1) ^ (2 * j) := by
        rw [pow_mul, neg_one_sq, one_pow, mul_one]
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hsign]
  have hpow : (-(X ^ 2) : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) * X ^ (2 * j) := by
    simp only [map_pow, map_neg, map_one]
    rw [neg_pow, pow_mul]
  simp only [mul_comp, C_comp, pow_comp, X_comp]
  rw [hpow]
  simp only [map_mul]
  ring

private theorem splits_extracted_coefficient {P : MvPolynomial (Option Unit) ℝ}
    (hP : MvRealStable P) (k : ℕ) :
    ((MvPolynomial.uniqueAlgEquiv ℝ Unit)
      ((MvPolynomial.optionEquivLeft ℝ Unit P).coeff k)).Splits := by
  have hc := hP.optionEquivLeft_coeff_zero_or_of_finite k
  change MvUpperHalfPlaneStableOrZero
    ((MvPolynomial.optionEquivLeft ℂ Unit (MvPolynomial.map Complex.ofRealHom P)).coeff k) at hc
  rw [← MvPolynomial.map_optionEquivLeft_coeff] at hc
  rcases hc with hzero | hstable
  · have hreal : (MvPolynomial.optionEquivLeft ℝ Unit P).coeff k = 0 := by
      apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      simpa only [map_zero] using hzero
    rw [hreal, map_zero]
    exact Polynomial.Splits.zero
  · apply IsUpperHalfPlaneStable.splits_complexify
    intro z hz
    have h := hstable (fun _ => z) (fun _ => hz)
    rw [MvPolynomial.eval_map] at h
    rw [complexify, Polynomial.eval_map]
    exact (MvPolynomial.eval₂_uniqueAlgEquiv (a := fun _ : Unit => z)).trans_ne h

/-- The signed quadratic substitution of a binomial-square mixture splits.
This is the coefficient-extraction conclusion, before descending to the mixture. -/
theorem binomialSquareTransform_comp_neg_X_sq_splits {n : ℕ} {B : ℝ[X]}
    (hs : B.Splits) (hr : ∀ r ∈ B.roots, r ≤ 0) (h0 : B.coeff 0 ≠ 0)
    (hdeg : B.natDegree ≤ n / 2) :
    ((binomialSquareTransform n B).comp (-(X ^ 2))).Splits := by
  have h := splits_extracted_coefficient (joukowskiPolynomial_stable hs hr h0 hdeg) n
  rw [coeff_joukowskiPolynomial] at h
  exact (splits_C_mul_iff (by simp : (-1 : ℝ) ^ n ≠ 0) _).mp h

/-- A split weight polynomial with nonpositive roots and nonzero constant term,
supported through `n/2`, gives a real-rooted binomial-square mixture. -/
theorem binomialSquareTransform_splits {n : ℕ} {B : ℝ[X]}
    (hs : B.Splits) (hr : ∀ r ∈ B.roots, r ≤ 0) (h0 : B.coeff 0 ≠ 0)
    (hdeg : B.natDegree ≤ n / 2) : (binomialSquareTransform n B).Splits := by
  exact Polynomial.Splits.of_comp_neg_X_sq
    (binomialSquareTransform_comp_neg_X_sq_splits hs hr h0 hdeg)

/-- The constant term of the mixture is the constant term of its weight. -/
theorem coeff_zero_binomialSquareTransform (n : ℕ) (B : ℝ[X]) :
    (binomialSquareTransform n B).coeff 0 = B.coeff 0 := by
  rw [binomialSquareTransform, finsetSum_coeff, sum_eq_single 0]
  · simp only [pow_zero, one_mul, coeff_C_mul, mul_zero, Nat.sub_zero,
      coeff_narayanaPolynomial_of_le (Nat.zero_le n), narayanaTransformCoeff_zero_right,
      mul_one]
  · intro j hj hj0
    rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by lia), mul_zero]
  · simp only [mem_range, not_lt] at *
    lia

private theorem degree_mixture_term {n j : ℕ} (hj : 2 * j ≤ n) (b : ℝ) :
    (C b * (X ^ j * narayanaPolynomial 0 (n - 2 * j))).natDegree ≤ n - j := by
  apply le_trans (natDegree_C_mul_le _ _)
  apply le_trans natDegree_mul_le
  have hN := natDegree_narayanaPolynomial_le 0 (n - 2 * j)
  rw [natDegree_X_pow]
  lia

/-- The coefficient of `X^n` is the constant term of the weight polynomial. -/
theorem coeff_binomialSquareTransform_self (n : ℕ) (B : ℝ[X]) :
    (binomialSquareTransform n B).coeff n = B.coeff 0 := by
  rw [binomialSquareTransform, finsetSum_coeff, sum_eq_single 0]
  · simp only [pow_zero, one_mul, coeff_C_mul, mul_zero, Nat.sub_zero,
      coeff_narayanaPolynomial_of_le le_rfl, narayanaTransformCoeff, add_zero, zero_add,
      Nat.choose_self, Nat.cast_one, div_one, mul_one]
  · intro j hj hj0
    have hjn : 2 * j ≤ n := by simp only [mem_range] at hj; lia
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (degree_mixture_term hjn _)
        (by lia))
  · simp only [mem_range, not_lt] at *
    lia

/-- The mixture has degree at most its ambient degree. -/
theorem natDegree_binomialSquareTransform_le (n : ℕ) (B : ℝ[X]) :
    (binomialSquareTransform n B).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (degree_mixture_term (by simp only [mem_range] at hj; lia) _).trans (by lia)

/-- A mixture whose weight has nonzero constant term has exactly degree `n`. -/
theorem natDegree_binomialSquareTransform {n : ℕ} {B : ℝ[X]} (h0 : B.coeff 0 ≠ 0) :
    (binomialSquareTransform n B).natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_binomialSquareTransform_le n B)
    (by rwa [coeff_binomialSquareTransform_self])

/-- The leading coefficient of a mixture is the constant term of its weight. -/
theorem leadingCoeff_binomialSquareTransform {n : ℕ} {B : ℝ[X]} (h0 : B.coeff 0 ≠ 0) :
    (binomialSquareTransform n B).leadingCoeff = B.coeff 0 := by
  rw [leadingCoeff, natDegree_binomialSquareTransform h0, coeff_binomialSquareTransform_self]

/-- Theorem 1 of the manuscript: for any positive-constant weight polynomial with
negative real roots and `2 * degree B ≤ n`, the mixture has degree `n`, leading
coefficient `b₀`, and exactly `n` negative real roots, counted with multiplicity.
Positive constants, repeated weight roots, and `n = 0` are included. -/
theorem binomialSquareTransform_roots {n : ℕ} {B : ℝ[X]}
    (hs : B.Splits) (hr : ∀ r ∈ B.roots, r < 0) (h0 : 0 < B.coeff 0)
    (hdeg : 2 * B.natDegree ≤ n) :
    (binomialSquareTransform n B).Splits ∧
      (binomialSquareTransform n B).natDegree = n ∧
      (binomialSquareTransform n B).leadingCoeff = B.coeff 0 ∧
      (binomialSquareTransform n B).roots.card = n ∧
      ∀ r ∈ (binomialSquareTransform n B).roots, r < 0 := by
  have hc := binomialSquareTransform_comp_neg_X_sq_splits (n := n) hs
    (fun r h => (hr r h).le) h0.ne' (by lia)
  have hsR := Polynomial.Splits.of_comp_neg_X_sq hc
  refine ⟨hsR, natDegree_binomialSquareTransform h0.ne',
    leadingCoeff_binomialSquareTransform h0.ne', ?_, ?_⟩
  · rw [← hsR.natDegree_eq_card_roots, natDegree_binomialSquareTransform h0.ne']
  · intro r hrR
    apply lt_of_le_of_ne (roots_nonpos_of_splits_comp_neg_X_sq hc r hrR)
    intro he
    have heval := (mem_roots (ne_zero_of_mem_roots hrR)).mp hrR
    rw [IsRoot, he, ← coeff_zero_eq_eval_zero, coeff_zero_binomialSquareTransform] at heval
    exact h0.ne' heval

end RealRooted
