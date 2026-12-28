module

public import RealRooted.GeneralizedEulerian
public import RealRooted.SymmetricDecomposition.FPolynomial
public import RealRooted.Transforms.BrandenE.WeightedSum
public import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Basic
import RealRooted.BernsteinCone
import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Algebra
import RealRooted.Mathlib.Algebra.Polynomial.CayleyTransform.Bernstein
import RealRooted.SymmetricDecomposition.EulerFPolynomial
import RealRooted.SymmetricDecomposition.FPolynomialRecurrence
import RealRooted.Transforms.BrandenE.EvenBinomial
import RealRooted.Transforms.BrandenE.ProperPosition

/-!
# Eulerian polynomials with a Pascal perturbation

For real `c` let `E_{c,n}` be given by `E_{c,0} = 1` and
`E_{c,n+1} = (1 + (c (n + 1) - 1) X) E_{c,n} + c X (1 - X) E_{c,n}'`
(`pascalEulerian`), and put `H_{c,n,t} = E_{c,n} + t (1 - X) ^ n`
(`pascalPerturbedEulerian`).  At `c = 2` this is the type-B Eulerian row
`generalizedEulerian 2 n`; for other `c` the recurrence differs from
`generalizedEulerian c`.

Following RealRooted issue #2396 we prove:

* the Cayley transform of a nonnegative combination of Brändén basis images
  is PF (`isPFPolynomial_cayleyTransform_brandenBasisWeightedSum`);
* `F_n E_{c,n} = E((1 + c X) ^ n)` and the expansion
  `F_n H_{c,n,t} = ∑ₖ (n choose k) ((c - 1) ^ k + t (-1) ^ k) G_{n,k}`;
* the exact finite-rank region: the rows `n ≤ N` are all PF iff
  `0 ≤ (c - 1) ^ k + t (-1) ^ k` for every `k ≤ N`, with the explicit forms for
  `1 ≤ c ≤ 2` and `2 ≤ c`;
* Theorem 1: all rows are PF iff `(c, t) = (0, -1)`, or `1 ≤ c < 2` and
  `t = 0`, or `2 ≤ c` and `-1 ≤ t ≤ c - 1`;
* compatibility: at a fixed rank, nonnegative combinations of admissible rows
  are PF.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Eulerian polynomials with a Pascal perturbation parameter `c`:
`E₀ = 1`, `Eₙ₊₁ = (1 + (c (n + 1) - 1) X) Eₙ + c X (1 - X) Eₙ'`. -/
def pascalEulerian (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
      (1 + C (c * ((n : ℝ) + 1) - 1) * X) * pascalEulerian c n +
        C c * X * (1 - X) * (pascalEulerian c n).derivative

/-- The perturbed row `H_{c,n,t} = E_{c,n} + t (1 - X) ^ n`. -/
def pascalPerturbedEulerian (c : ℝ) (n : ℕ) (t : ℝ) : ℝ[X] :=
  pascalEulerian c n + C t * (1 - X) ^ n

/-- The basis weights `(n choose k) ((c - 1) ^ k + t (-1) ^ k)` of the
perturbed row. -/
def pascalEulerianWeight (c t : ℝ) (n k : ℕ) : ℝ :=
  n.choose k * ((c - 1) ^ k + t * (-1) ^ k)

/-- The initial row `E_{c,0} = 1`. -/
@[simp] theorem pascalEulerian_zero (c : ℝ) : pascalEulerian c 0 = 1 := rfl

/-- The defining recurrence (1). -/
theorem pascalEulerian_succ (c : ℝ) (n : ℕ) :
    pascalEulerian c (n + 1) =
      (1 + C (c * ((n : ℝ) + 1) - 1) * X) * pascalEulerian c n +
        C c * X * (1 - X) * (pascalEulerian c n).derivative := rfl

/-- At `c = 2` the recurrence is the type-B Eulerian recurrence. -/
theorem pascalEulerian_two (n : ℕ) :
    pascalEulerian 2 n = generalizedEulerian 2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pascalEulerian_succ, generalizedEulerian_succ, ih,
        show (2 : ℝ) * ((n : ℝ) + 1) - 1 = 2 * n + 1 by ring]

/-- At `c = 0` the rows are the powers `(1 - X) ^ n`. -/
theorem pascalEulerian_zero_param (n : ℕ) :
    pascalEulerian 0 n = (1 - X) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pascalEulerian_succ, ih, pow_succ]
      simp only [zero_mul, zero_sub, map_neg, map_one, map_zero]
      ring

/-- The row `E_{c,n}` has degree at most `n`. -/
theorem natDegree_pascalEulerian_le (c : ℝ) (n : ℕ) :
    (pascalEulerian c n).natDegree ≤ n :=
  natDegree_le_of_derivRec (Q := pascalEulerian c) (a := fun _ => C c * X * (1 - X))
    (b := fun k => 1 + C (c * ((k : ℝ) + 1) - 1) * X) (fun _ => by compute_degree)
    (fun _ => by compute_degree) (fun k => by rw [pascalEulerian_succ]; ring) (by simp) n

/-- The perturbed row `H_{c,n,t}` has degree at most `n`. -/
theorem natDegree_pascalPerturbedEulerian_le (c : ℝ) (n : ℕ) (t : ℝ) :
    (pascalPerturbedEulerian c n t).natDegree ≤ n := by
  refine natDegree_add_le_of_degree_le (natDegree_pascalEulerian_le c n) ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  simpa using natDegree_pow_le_of_le n (by compute_degree : (1 - X : ℝ[X]).natDegree ≤ 1)

/-- Constant coefficient of `E_{c,n}`. -/
@[simp] theorem coeff_zero_pascalEulerian (c : ℝ) (n : ℕ) :
    (pascalEulerian c n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pascalEulerian_succ, mul_coeff_zero, ih]

/-- The coefficient of `X ^ n` in `E_{c,n}` is `(c - 1) ^ n`, also when the
degree drops. -/
theorem coeff_pascalEulerian_self (c : ℝ) (n : ℕ) :
    (pascalEulerian c n).coeff n = (c - 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hz : (pascalEulerian c n).coeff (n + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by have := natDegree_pascalEulerian_le c n; lia)
      rcases n with _ | n
      · norm_num [pascalEulerian_succ, coeff_one, coeff_X]
      rw [pascalEulerian_succ, show ∀ p : ℝ[X],
          (1 + C (c * (((n + 1 : ℕ) : ℝ) + 1) - 1) * X) * p + C c * X * (1 - X) * p.derivative =
            p + C (c * (((n + 1 : ℕ) : ℝ) + 1) - 1) * (X * p) + C c * (X * p.derivative) -
              C c * (X ^ 2 * p.derivative) from fun p => by ring]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul', hz]
      simp only [show 2 ≤ n + 1 + 1 from by lia, ↓reduceIte, show n + 1 + 1 - 2 = n from by lia]
      simp only [coeff_derivative, ih, hz]
      push_cast
      ring

/-- Constant coefficient of the perturbed row, equation (7). -/
theorem coeff_zero_pascalPerturbedEulerian (c : ℝ) (n : ℕ) (t : ℝ) :
    (pascalPerturbedEulerian c n t).coeff 0 = 1 + t := by
  rw [pascalPerturbedEulerian, coeff_add, coeff_C_mul, coeff_zero_pascalEulerian,
    coeff_zero_eq_eval_zero ((1 - X) ^ n)]
  simp

/-- Coefficient of `X ^ n` in the perturbed row, equation (7). -/
theorem coeff_pascalPerturbedEulerian_self (c : ℝ) (n : ℕ) (t : ℝ) :
    (pascalPerturbedEulerian c n t).coeff n = (c - 1) ^ n + t * (-1) ^ n := by
  have h := coeff_pow_of_natDegree_le (m := n)
    (by compute_degree : (1 - X : ℝ[X]).natDegree ≤ 1)
  have h1 : (1 - X : ℝ[X]).coeff 1 = -1 := by
    rw [coeff_sub, coeff_one, coeff_X_one]
    norm_num
  rw [mul_one, h1] at h
  rw [pascalPerturbedEulerian, coeff_add, coeff_C_mul, h, coeff_pascalEulerian_self]

/-- The `F_n` image of the Pascal-perturbed Eulerian row, equation (5). -/
theorem fPolynomial_pascalEulerian (c : ℝ) (n : ℕ) :
    fPolynomial n (pascalEulerian c n) = brandenE ((1 + C c * X) ^ n) := by
  induction n with
  | zero =>
      have hE : brandenE (1 : ℝ[X]) = 1 := by
        rw [show (1 : ℝ[X]) = X ^ 0 by simp, brandenE_X_pow]
        rfl
      simpa [fPolynomial] using hE.symm
  | succ n ih =>
      have hs : C c * X * (1 - X) * (pascalEulerian c n).derivative +
          (1 + C (c * ((n : ℝ) + 1) - 1) * X) * pascalEulerian c n =
            pascalEulerian c (n + 1) := by
        rw [pascalEulerian_succ, add_comm]
      have h := fPolynomial_derivativeRecurrence_step (a := C c * X * (1 - X))
        (b := 1 + C (c * ((n : ℝ) + 1) - 1) * X) (by compute_degree)
        (by compute_degree) (natDegree_pascalEulerian_le c n)
        (by rw [hs]; exact natDegree_pascalEulerian_le c (n + 1))
      rw [hs] at h
      have ha : fPolynomial 2 (C c * X * (1 - X)) = C c * X := by
        simp [fPolynomial, Finset.sum_range_succ, mul_sub, coeff_X]
        ring
      have hb : fPolynomial 1 (1 + C (c * ((n : ℝ) + 1) - 1) * X) =
          X + 1 + C (c * ((n : ℝ) + 1) - 1) * X := by
        simp [fPolynomial, Finset.sum_range_succ, coeff_one]
      rw [h, ha, hb, ih, pow_succ', brandenE_one_add_C_mul_X]
      simp only [map_sub, map_mul, map_add, map_natCast, map_one]
      ring

/-- The input `(1 + c X) ^ n + t` written in the ambient binomial basis. -/
theorem brandenBasisWeightedInput_pascalEulerianWeight (c t : ℝ) (n : ℕ) :
    brandenBasisWeightedInput n (Finset.range (n + 1)) (pascalEulerianWeight c t n) =
      (1 + C c * X) ^ n + C t := by
  have h1 := add_pow (C (c - 1) * X) (X + 1 : ℝ[X]) n
  have h2 := add_pow (C (-1) * X) (X + 1 : ℝ[X]) n
  rw [show C (c - 1) * X + (X + 1) = (1 + C c * X : ℝ[X]) by
    simp only [map_sub, map_one]
    ring] at h1
  rw [show C (-1) * X + (X + 1) = (1 : ℝ[X]) by simp only [map_neg, map_one]; ring,
    one_pow] at h2
  have h3 := congrArg (C t * ·) h2
  simp only [mul_one] at h3
  rw [h1, h3, Finset.mul_sum, ← Finset.sum_add_distrib,
    brandenBasisWeightedInput]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pascalEulerianWeight, brandenBinomialBasis, map_mul, map_add, map_pow, map_natCast,
    mul_pow]
  ring

/-- The basis expansion (6) of the perturbed row after `F_n`. -/
theorem fPolynomial_pascalPerturbedEulerian (c : ℝ) (n : ℕ) (t : ℝ) :
    fPolynomial n (pascalPerturbedEulerian c n t) =
      brandenBasisWeightedSum n (Finset.range (n + 1)) (pascalEulerianWeight c t n) := by
  have hE : brandenE (1 : ℝ[X]) = 1 := by
    rw [show (1 : ℝ[X]) = X ^ 0 by simp, brandenE_X_pow]
    rfl
  rw [← brandenE_basisWeightedInput, brandenBasisWeightedInput_pascalEulerianWeight,
    pascalPerturbedEulerian, fPolynomial_add, fPolynomial_C_mul, fPolynomial_pascalEulerian,
    fPolynomial_one_sub_X_pow, brandenE_add, show C t = C t * (1 : ℝ[X]) by ring,
    brandenE_C_mul, hE]
  ring

/-- The perturbed row is the Cayley transform of its weighted basis-image sum. -/
theorem pascalPerturbedEulerian_eq_cayleyTransform (c : ℝ) (n : ℕ) (t : ℝ) :
    pascalPerturbedEulerian c n t =
      (brandenBasisWeightedSum n (Finset.range (n + 1))
        (pascalEulerianWeight c t n)).cayleyTransform n := by
  rw [← fPolynomial_pascalPerturbedEulerian, fPolynomial_eq_bernsteinExpansion,
    cayleyTransform_bernsteinExpansion (natDegree_pascalPerturbedEulerian_le c n t)]

/-- Lemma (4) of issue #2396: the Cayley transform of a nonnegative combination
of in-range Brändén basis images is PF. -/
theorem isPFPolynomial_cayleyTransform_brandenBasisWeightedSum
    (n : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hkn : ∀ k ∈ s, k ≤ n) (ha : ∀ k ∈ s, 0 ≤ a k) :
    IsPFPolynomial ((brandenBasisWeightedSum n s a).cayleyTransform n) := by
  have hnonneg : HasNonnegCoeffs ((brandenBasisWeightedSum n s a).cayleyTransform n) := by
    rw [brandenBasisWeightedSum, cayleyTransform_finset_sum]
    refine hasNonnegCoeffs_finsetSum _ _ fun k hk => ?_
    have hdp := brandenBasisImage_degree_pos n k (hkn k hk)
    rw [cayleyTransform_C_mul]
    exact hasNonnegCoeffs_C_mul (ha k hk)
      (hasNonnegCoeffs_cayleyTransform_of_roots_mem_Icc
        (brandenBasisImage_splits n k (hkn k hk)) hdp.1 hdp.2.le fun r hr =>
          ⟨brandenBasisImage_roots_ge_neg_one n k (hkn k hk) r hr,
            brandenBasisImage_roots_nonpos n k r hr⟩)
  rcases (brandenBasisWeightedSum_isPFPolynomial_of_le n s a hkn ha).2.1 with h0 | hsplit
  · rw [h0, show (0 : ℝ[X]) = C 0 * 0 by simp, cayleyTransform_C_mul]
    simpa using IsPFPolynomial.zero
  · refine IsPFPolynomial.of_realRooted_nonneg hnonneg (hsplit.cayleyTransform ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
    exact (brandenBasisImage_degree_pos n k (hkn k hk)).1.le

/-- If all basis weights of rank `n` are nonnegative, the perturbed row is PF. -/
theorem isPFPolynomial_pascalPerturbedEulerian_of_weight
    {c t : ℝ} {n : ℕ} (hw : ∀ k ≤ n, 0 ≤ (c - 1) ^ k + t * (-1) ^ k) :
    IsPFPolynomial (pascalPerturbedEulerian c n t) := by
  rw [pascalPerturbedEulerian_eq_cayleyTransform]
  refine isPFPolynomial_cayleyTransform_brandenBasisWeightedSum n _ _
    (fun k hk => by have := Finset.mem_range.1 hk; lia) fun k hk => ?_
  exact mul_nonneg (by positivity) (hw k (by have := Finset.mem_range.1 hk; lia))

/-- Exact finite-rank region (8): the rows `n ≤ N` are PF iff every top
coefficient `(c - 1) ^ k + t (-1) ^ k`, `k ≤ N`, is nonnegative. -/
theorem pascalPerturbedEulerian_isPF_le_iff (c t : ℝ) (N : ℕ) :
    (∀ n ≤ N, IsPFPolynomial (pascalPerturbedEulerian c n t)) ↔
      ∀ k ≤ N, 0 ≤ (c - 1) ^ k + t * (-1) ^ k := by
  refine ⟨fun h k hk => ?_, fun h n hn =>
    isPFPolynomial_pascalPerturbedEulerian_of_weight fun k hk => h k (by lia)⟩
  rw [← coeff_pascalPerturbedEulerian_self]
  exact (h k hk).hasNonnegCoeffs k

/-- All rows are PF iff every top coefficient `(c - 1) ^ k + t (-1) ^ k` is
nonnegative. -/
theorem pascalPerturbedEulerian_isPF_iff_weight (c t : ℝ) :
    (∀ n, IsPFPolynomial (pascalPerturbedEulerian c n t)) ↔
      ∀ k, 0 ≤ (c - 1) ^ k + t * (-1) ^ k := by
  refine ⟨fun h k => ?_, fun h n =>
    isPFPolynomial_pascalPerturbedEulerian_of_weight fun k _ => h k⟩
  rw [← coeff_pascalPerturbedEulerian_self]
  exact (h k).hasNonnegCoeffs k

/-- Even/odd form of (8): the even top coefficients bound `t` from below and
the odd ones from above. -/
theorem pascalPerturbedEulerian_isPF_le_iff_even_odd (c t : ℝ) (N : ℕ) :
    (∀ n ≤ N, IsPFPolynomial (pascalPerturbedEulerian c n t)) ↔
      (∀ k ≤ N, Even k → -(c - 1) ^ k ≤ t) ∧
        (∀ k ≤ N, Odd k → t ≤ (c - 1) ^ k) := by
  rw [pascalPerturbedEulerian_isPF_le_iff]
  refine ⟨fun h => ⟨fun k hk he => ?_, fun k hk ho => ?_⟩, fun h k hk => ?_⟩
  · have := h k hk
    rw [he.neg_one_pow] at this
    linarith
  · have := h k hk
    rw [ho.neg_one_pow] at this
    linarith
  · rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow]
      linarith [h.1 k hk he]
    · rw [ho.neg_one_pow]
      linarith [h.2 k hk ho]

/-- Explicit finite-rank region for `1 ≤ c ≤ 2` and `1 ≤ N`. -/
theorem pascalPerturbedEulerian_isPF_le_iff_of_le_two {c : ℝ} (t : ℝ) {N : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (hN : 1 ≤ N) :
    (∀ n ≤ N, IsPFPolynomial (pascalPerturbedEulerian c n t)) ↔
      -(c - 1) ^ (2 * (N / 2)) ≤ t ∧ t ≤ (c - 1) ^ (2 * ((N - 1) / 2) + 1) := by
  have hs0 : 0 ≤ c - 1 := by linarith
  have hs1 : c - 1 ≤ 1 := by linarith
  rw [pascalPerturbedEulerian_isPF_le_iff_even_odd]
  refine ⟨fun h => ⟨h.1 _ (by lia) (by simp), h.2 _ (by lia) (by simp)⟩,
    fun h => ⟨fun k hk he => ?_, fun k hk ho => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := he
    linarith [h.1, pow_le_pow_of_le_one hs0 hs1 (show j + j ≤ 2 * (N / 2) by lia)]
  · obtain ⟨j, rfl⟩ := ho
    linarith [h.2, pow_le_pow_of_le_one hs0 hs1
      (show 2 * j + 1 ≤ 2 * ((N - 1) / 2) + 1 by lia)]

/-- Explicit finite-rank region for `2 ≤ c` and `1 ≤ N`. -/
theorem pascalPerturbedEulerian_isPF_le_iff_of_two_le {c : ℝ} (t : ℝ) {N : ℕ}
    (hc : 2 ≤ c) (hN : 1 ≤ N) :
    (∀ n ≤ N, IsPFPolynomial (pascalPerturbedEulerian c n t)) ↔ -1 ≤ t ∧ t ≤ c - 1 := by
  have hs : 1 ≤ c - 1 := by linarith
  rw [pascalPerturbedEulerian_isPF_le_iff_even_odd]
  refine ⟨fun h => ⟨by simpa using h.1 0 (by lia) (by simp),
    by simpa using h.2 1 hN (by simp)⟩, fun h => ⟨fun k _ _ => ?_, fun k _ ho => ?_⟩⟩
  · linarith [h.1, one_le_pow₀ (n := k) hs]
  · linarith [h.2, le_self_pow₀ hs (Nat.pos_of_ne_zero ho.pos.ne').ne']

/-- Worked instance of (8): at `c = 3 / 2`, `N = 3`, the exact region is
`-1 / 4 ≤ t ≤ 1 / 8`. -/
theorem pascalPerturbedEulerian_isPF_le_three_iff (t : ℝ) :
    (∀ n ≤ 3, IsPFPolynomial (pascalPerturbedEulerian (3 / 2) n t)) ↔
      -1 / 4 ≤ t ∧ t ≤ 1 / 8 := by
  rw [pascalPerturbedEulerian_isPF_le_iff_of_le_two t (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The scalar half of Theorem 1: the top-coefficient inequalities for all
ranks hold exactly on the region (3). -/
theorem pascalEulerianWeight_nonneg_iff (c t : ℝ) :
    (∀ k : ℕ, 0 ≤ (c - 1) ^ k + t * (-1) ^ k) ↔
      (c = 0 ∧ t = -1) ∨ (1 ≤ c ∧ c < 2 ∧ t = 0) ∨
        (2 ≤ c ∧ -1 ≤ t ∧ t ≤ c - 1) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [pow_zero, mul_one, pow_one, mul_neg] at h0 h1
    by_cases hs1 : 1 ≤ c - 1
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    by_cases hsm : c - 1 ≤ -1
    · exact Or.inl ⟨by linarith, by linarith⟩
    push Not at hs1 hsm
    have hsq0 : 0 ≤ (c - 1) ^ 2 := sq_nonneg _
    have hsq1 : (c - 1) ^ 2 < 1 := by nlinarith
    have ht0 : 0 ≤ t := by
      by_contra ht
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < -t by linarith) hsq1
      have := h (2 * m)
      rw [pow_mul, pow_mul, neg_one_sq, one_pow] at this
      linarith
    have ht0' : t ≤ 0 := by
      by_contra ht
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < t by linarith) hsq1
      have := h (2 * m + 1)
      rw [show (c - 1) ^ (2 * m + 1) = ((c - 1) ^ 2) ^ m * (c - 1) by rw [pow_succ, pow_mul],
        (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow] at this
      have hle : ((c - 1) ^ 2) ^ m * (c - 1) ≤ ((c - 1) ^ 2) ^ m :=
        mul_le_of_le_one_right (pow_nonneg hsq0 m) hs1.le
      linarith
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hc1, -, rfl⟩ | ⟨hc, ht1, ht2⟩) k
    · norm_num
    · simpa using pow_nonneg (show (0 : ℝ) ≤ c - 1 by linarith) k
    · have hs : 1 ≤ c - 1 := by linarith
      rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow]
        linarith [one_le_pow₀ (n := k) hs]
      · rw [ho.neg_one_pow]
        linarith [le_self_pow₀ hs (Nat.pos_of_ne_zero ho.pos.ne').ne']

/-- Theorem 1 of issue #2396: every row `H_{c,n,t}` is PF iff `(c, t) = (0, -1)`,
or `1 ≤ c < 2` and `t = 0`, or `2 ≤ c` and `-1 ≤ t ≤ c - 1`. -/
theorem pascalPerturbedEulerian_isPF_iff (c t : ℝ) :
    (∀ n, IsPFPolynomial (pascalPerturbedEulerian c n t)) ↔
      (c = 0 ∧ t = -1) ∨ (1 ≤ c ∧ c < 2 ∧ t = 0) ∨
        (2 ≤ c ∧ -1 ≤ t ∧ t ≤ c - 1) := by
  rw [pascalPerturbedEulerian_isPF_iff_weight, pascalEulerianWeight_nonneg_iff]

/-- A linear combination of weighted basis-image sums is the weighted sum of
the combined weights. -/
theorem sum_C_mul_brandenBasisWeightedSum {ι : Type*} (n : ℕ) (s : Finset ℕ) (u : Finset ι)
    (b : ι → ℝ) (a : ι → ℕ → ℝ) :
    ∑ i ∈ u, C (b i) * brandenBasisWeightedSum n s (a i) =
      brandenBasisWeightedSum n s fun k => ∑ i ∈ u, b i * a i k := by
  simp only [brandenBasisWeightedSum, Finset.mul_sum, map_sum, Finset.sum_mul, ← mul_assoc,
    ← C_mul]
  exact Finset.sum_comm

/-- Fixed-rank compatibility: a nonnegative combination of rank-`n` rows whose
basis weights are nonnegative is PF. -/
theorem isPFPolynomial_sum_pascalPerturbedEulerian_of_weight {ι : Type*} (n : ℕ)
    (u : Finset ι) (b c t : ι → ℝ) (hb : ∀ i ∈ u, 0 ≤ b i)
    (hw : ∀ i ∈ u, ∀ k ≤ n, 0 ≤ (c i - 1) ^ k + t i * (-1) ^ k) :
    IsPFPolynomial (∑ i ∈ u, C (b i) * pascalPerturbedEulerian (c i) n (t i)) := by
  simp only [pascalPerturbedEulerian_eq_cayleyTransform, ← cayleyTransform_C_mul,
    ← cayleyTransform_finset_sum, sum_C_mul_brandenBasisWeightedSum]
  refine isPFPolynomial_cayleyTransform_brandenBasisWeightedSum n _ _
    (fun k hk => by have := Finset.mem_range.1 hk; lia) fun k hk => ?_
  refine Finset.sum_nonneg fun i hi => mul_nonneg (hb i hi) (mul_nonneg (by positivity) ?_)
  exact hw i hi k (by have := Finset.mem_range.1 hk; lia)

/-- Compatibility in Theorem 1: at a fixed rank, every finite nonnegative
combination of rows with parameters in the region (3) is PF. -/
theorem isPFPolynomial_sum_pascalPerturbedEulerian {ι : Type*} (n : ℕ)
    (u : Finset ι) (b c t : ι → ℝ) (hb : ∀ i ∈ u, 0 ≤ b i)
    (hreg : ∀ i ∈ u, (c i = 0 ∧ t i = -1) ∨ (1 ≤ c i ∧ c i < 2 ∧ t i = 0) ∨
      (2 ≤ c i ∧ -1 ≤ t i ∧ t i ≤ c i - 1)) :
    IsPFPolynomial (∑ i ∈ u, C (b i) * pascalPerturbedEulerian (c i) n (t i)) :=
  isPFPolynomial_sum_pascalPerturbedEulerian_of_weight n u b c t hb fun i hi k _ =>
    (pascalEulerianWeight_nonneg_iff (c i) (t i)).2 (hreg i hi) k

end RealRooted
