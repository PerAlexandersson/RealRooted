module

public import RealRooted.GeneralizedEulerian
public import RealRooted.SymmetricDecomposition.FPolynomial
public import RealRooted.Transforms.BrandenE.WeightedSum
import RealRooted.SymmetricDecomposition.FPolynomialRecurrence

/-!
# The even-binomial cone of Brändén's E transform

The even binomial sum of the ambient-degree basis images is real-rooted. We
also identify it as the f-polynomial transform of the average of the type-B
Eulerian polynomial and `(1 - X) ^ n`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The even indices in an ambient binomial basis. -/
def evenBinomialIndices (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Even

/-- The even binomial sum before applying Brändén's E transform. -/
def brandenEvenBinomialInput (n : ℕ) : ℝ[X] :=
  brandenBasisWeightedInput n (evenBinomialIndices n) fun k => n.choose k

/-- The E-image of the even binomial sum. -/
def brandenEvenBinomialImage (n : ℕ) : ℝ[X] :=
  brandenBasisWeightedSum n (evenBinomialIndices n) fun k => n.choose k

theorem brandenE_evenBinomialInput (n : ℕ) :
    brandenE (brandenEvenBinomialInput n) = brandenEvenBinomialImage n := by
  simpa [brandenEvenBinomialInput, brandenEvenBinomialImage] using
    (brandenE_basisWeightedInput (R := ℝ) n (evenBinomialIndices n)
      fun k => (n.choose k : ℝ))

private theorem zero_mem_evenBinomialIndices (n : ℕ) :
    0 ∈ evenBinomialIndices n := by
  simp [evenBinomialIndices]

private theorem mem_evenBinomialIndices_le {n k : ℕ}
    (hk : k ∈ evenBinomialIndices n) : k ≤ n := by
  simp [evenBinomialIndices] at hk
  lia

/-- The even binomial E-image is nonzero and split over the reals. -/
theorem brandenEvenBinomialImage_ne_zero_and_splits (n : ℕ) :
    brandenEvenBinomialImage n ≠ 0 ∧ (brandenEvenBinomialImage n).Splits := by
  rw [brandenEvenBinomialImage]
  apply brandenBasisWeightedSum_ne_zero_and_splits_of_nonneg_of_exists_pos
  · exact fun k hk => mem_evenBinomialIndices_le hk
  · intro k _
    positivity
  · refine ⟨0, zero_mem_evenBinomialIndices n, ?_⟩
    simp

private theorem fPolynomial_generalizedEulerian_two_succ (n : ℕ) :
    fPolynomial (n + 1) (generalizedEulerian 2 (n + 1)) =
      (1 + C 2 * X) * fPolynomial n (generalizedEulerian 2 n) +
        C 2 * X * (1 + X) *
          (fPolynomial n (generalizedEulerian 2 n)).derivative := by
  have hs : C 2 * X * (1 - X) * (generalizedEulerian 2 n).derivative +
      (1 + C (2 * (n : ℝ) + 1) * X) * generalizedEulerian 2 n =
        generalizedEulerian 2 (n + 1) := by
    rw [generalizedEulerian_succ, add_comm]
  have h := fPolynomial_derivativeRecurrence_step (a := C 2 * X * (1 - X))
    (b := 1 + C (2 * (n : ℝ) + 1) * X) (by compute_degree)
    (by compute_degree) (generalizedEulerian_degree_and_monic 2 n).1.le
    (by rw [hs]; exact (generalizedEulerian_degree_and_monic 2 (n + 1)).1.le)
  rw [hs] at h
  have ha : fPolynomial 2 (C 2 * X * (1 - X)) = C 2 * X := by
    simp [fPolynomial, Finset.sum_range_succ, mul_sub, coeff_X]
    ring
  have hb : fPolynomial 1 (1 + C (2 * (n : ℝ) + 1) * X) = X + 1 + C (2 * (n : ℝ) + 1) * X := by
    simp [fPolynomial, Finset.sum_range_succ, coeff_one]
  rw [h, ha, hb]
  simp only [map_add, map_mul, map_natCast, map_one, C_ofNat]
  ring

/-- The f-polynomial transform of the type-B Eulerian row is the E-image of
the doubled Pascal power. -/
theorem fPolynomial_generalizedEulerian_two (n : ℕ) :
    fPolynomial n (generalizedEulerian 2 n) =
      brandenE ((1 + C 2 * X) ^ n) := by
  induction n with
  | zero =>
      rw [show generalizedEulerian 2 0 = 1 by rfl]
      have hE : brandenE (1 : ℝ[X]) = 1 := by
        rw [show (1 : ℝ[X]) = X ^ 0 by simp, brandenE_X_pow]
        rfl
      simpa [fPolynomial] using hE.symm
  | succ n ih =>
      rw [fPolynomial_generalizedEulerian_two_succ, ih, pow_succ']
      exact (brandenE_one_add_C_mul_X 2 ((1 + C 2 * X) ^ n)).symm

theorem fPolynomial_one_sub_X_pow (n : ℕ) :
    fPolynomial n ((1 - X) ^ n) = 1 := by
  induction n with
  | zero => simp [fPolynomial]
  | succ n ih =>
      have hdeg : ((1 - X) ^ n : ℝ[X]).natDegree ≤ n := by
        have hlin : (1 - X : ℝ[X]).natDegree = 1 := by
          compute_degree
          norm_num
        simp_all
      rw [pow_succ']
      rw [show (1 - X) * (1 - X) ^ n =
          C (-1 : ℝ) * ((X - C 1) * (1 - X) ^ n) by grind]
      rw [fPolynomial_C_mul,
        fPolynomial_X_sub_C_mul_succ n 1 hdeg, ih]
      simp

private theorem two_mul_even_binomial_sum (a b : ℝ[X]) (n : ℕ) :
    C (2 : ℝ) *
        (∑ k ∈ (Finset.range (n + 1)).filter Even,
          C (n.choose k : ℝ) * a ^ k * b ^ (n - k)) =
      (a + b) ^ n + (-a + b) ^ n := by
  classical
  rw [Finset.sum_filter, Finset.mul_sum, add_pow, add_pow,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rcases Nat.even_or_odd k with heven | hodd
  · rw [ite_eq_left heven]
    have hneg : (-a) ^ k = a ^ k := by simp_all
    rw [hneg]
    norm_num [map_ofNat]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    have hneg : (-a) ^ k = -(a ^ k) := by
      rw [show -a = (-1 : ℝ[X]) * a by ring, mul_pow,
        hodd.neg_one_pow, neg_one_mul]
    simp_all

/-- Closed form for the even binomial input to Brändén's E transform. -/
theorem brandenEvenBinomialInput_eq (n : ℕ) :
    brandenEvenBinomialInput n =
      C (1 / 2 : ℝ) * (((1 + C 2 * X) ^ n + 1 : ℝ[X])) := by
  have h := two_mul_even_binomial_sum X (X + 1) n
  have ha : X + (X + 1) = (1 + C 2 * X : ℝ[X]) := by
    norm_num [map_ofNat]
    ring
  have hb : -X + (X + 1) = (1 : ℝ[X]) := by ring
  rw [ha, hb, one_pow] at h
  rw [brandenEvenBinomialInput, brandenBasisWeightedInput, evenBinomialIndices]
  simp only [brandenBinomialBasis]
  have hhalf : C (1 / 2 : ℝ) * C 2 = (1 : ℝ[X]) := by
    rw [← C_mul]
    norm_num
  grind

/-- The f-polynomial transform of the type-D average is the even binomial
E-image. -/
theorem fPolynomial_typeD_average_eq_evenBinomialImage (n : ℕ) :
    fPolynomial n
        (C (1 / 2 : ℝ) * (generalizedEulerian 2 n + (1 - X) ^ n)) =
      brandenEvenBinomialImage n := by
  rw [fPolynomial_C_mul, fPolynomial_add,
    fPolynomial_generalizedEulerian_two, fPolynomial_one_sub_X_pow]
  rw [← brandenE_evenBinomialInput, brandenEvenBinomialInput_eq,
    brandenE_C_mul, brandenE_add]
  have hEone : brandenE (1 : ℝ[X]) = 1 := by
    rw [show (1 : ℝ[X]) = X ^ 0 by simp, brandenE_X_pow]
    rfl
  simp_all

end RealRooted
