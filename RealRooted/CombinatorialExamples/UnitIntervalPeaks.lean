module

public import RealRooted.Basic.ProperPosition
public import RealRooted.CombinatorialExamples.EvenBinom
public import RealRooted.CombinatorialExamples.Motzkin
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Real.Sqrt
import RealRooted.VeroneseSectionPair
import RealRooted.Wagner.LeftSum
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.SequenceClosure
import RealRooted.ThreeTermRecurrence.Interlacing
import RealRooted.ThreeTermRecurrence.Degree

/-!
# Peak polynomials of unit interval graphs

We define the Abelian peak and peak-nesting polynomials by binomial sums,
the 2-nested peak polynomials by their three-term recurrence, and the reduced
peak polynomials by reversed Motzkin rows. No graph model is needed here.

The source is Alexandersson–Leite, *Peaks and peak-nestings on unit interval
graphs*, arXiv:2609.38084v1 (2026), Theorems 4.3, 4.9, 5.6, 6.10 and
Corollaries 4.5, 4.10, 5.7, 6.11 and Lemma 6.9. Indices count vertices; empty rows are one.
The Sturm predicates allow shared roots, in particular the common root zero.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.UnitIntervalPeaks

/-- Abelian peak-nesting polynomial: for `n > 0`, `∑ᵢ choose n (2i + 1) X^(i + 1)`. -/
def abelianNesting : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * BigDescents.oddBinomPolyReal (n + 1)

/-- Abelian peak polynomial: for `n > 0`, `∑ᵢ choose n (2i) X^(i + 1)`. -/
def abelianPeak : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * BigDescents.evenBinomPolyReal (n + 1)

/-- The coefficients identify the positive rows of the Abelian nesting family. -/
theorem coeff_abelianNesting_succ (n k : ℕ) :
    (abelianNesting (n + 1)).coeff (k + 1) = ((n + 1).choose (2 * k + 1) : ℝ) := by
  rw [abelianNesting, coeff_X_mul, BigDescents.coeff_oddBinomPolyReal]

/-- The coefficients identify the positive rows of the Abelian peak family. -/
theorem coeff_abelianPeak_succ (n k : ℕ) :
    (abelianPeak (n + 1)).coeff (k + 1) = ((n + 1).choose (2 * k) : ℝ) := by
  rw [abelianPeak, coeff_X_mul, BigDescents.coeff_evenBinomPolyReal]

private theorem odd_nonneg (n : ℕ) : HasNonnegCoeffs (BigDescents.oddBinomPolyReal n) := by
  intro k
  rw [BigDescents.coeff_oddBinomPolyReal]
  positivity

private theorem even_nonneg (n : ℕ) : HasNonnegCoeffs (BigDescents.evenBinomPolyReal n) := by
  intro k
  rw [BigDescents.coeff_evenBinomPolyReal]
  positivity

private theorem odd_eq_section (n : ℕ) :
    veroneseSectionPolynomial 2 1 ((1 + X : ℝ[X]) ^ n) =
      BigDescents.oddBinomPolyReal n := by
  ext k
  rw [coeff_veroneseSectionPolynomial (by norm_num),
    Polynomial.coeff_one_add_X_pow, BigDescents.coeff_oddBinomPolyReal]
  congr 2
  lia

private theorem even_eq_section (n : ℕ) :
    veroneseSectionPolynomial 2 0 ((1 + X : ℝ[X]) ^ n) =
      BigDescents.evenBinomPolyReal n := by
  ext k
  rw [coeff_veroneseSectionPolynomial (by norm_num),
    Polynomial.coeff_one_add_X_pow, BigDescents.coeff_evenBinomPolyReal]
  simp only [zero_add]

private theorem odd_strictInterl_even (n : ℕ) (hn : 0 < n) :
    StrictInterl (BigDescents.oddBinomPolyReal n) (BigDescents.evenBinomPolyReal n) := by
  have hpnn : HasNonnegCoeffs ((1 + X : ℝ[X]) ^ n) :=
    (hasNonnegCoeffs_one.add hasNonnegCoeffs_X).pow n
  have hp0 : (1 + X : ℝ[X]) ^ n ≠ 0 := by
    apply pow_ne_zero
    intro h
    have := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num at this
  have hps : ((1 + X : ℝ[X]) ^ n).Splits := by
    simpa only [add_comm, C_1] using (Splits.X_add_C (1 : ℝ)).pow n
  rw [← odd_eq_section n, ← even_eq_section n]
  exact strictInterl_veroneseSectionPolynomial_of_residue_lt
    (by norm_num) (by norm_num) (by norm_num) hpnn hp0 hps
    (by rw [even_eq_section]; exact (BigDescents.evenBinomPolyReal_ne_zero_and_splits n).1)
    (by rw [odd_eq_section]; exact BigDescents.oddBinomPolyReal_ne_zero n hn)

private theorem odd_succ (n : ℕ) :
    BigDescents.oddBinomPolyReal (n + 1) =
      BigDescents.oddBinomPolyReal n + BigDescents.evenBinomPolyReal n := by
  ext k
  simp only [coeff_add, BigDescents.coeff_oddBinomPolyReal,
    BigDescents.coeff_evenBinomPolyReal, Nat.choose_succ_succ, Nat.cast_add]
  ring

private theorem even_succ (n : ℕ) :
    BigDescents.evenBinomPolyReal (n + 1) =
      BigDescents.evenBinomPolyReal n + X * BigDescents.oddBinomPolyReal n := by
  ext k
  cases k with
  | zero => simp [BigDescents.coeff_evenBinomPolyReal]
  | succ k =>
      rw [coeff_add, coeff_X_mul, BigDescents.coeff_evenBinomPolyReal,
        BigDescents.coeff_evenBinomPolyReal, BigDescents.coeff_oddBinomPolyReal,
        show 2 * (k + 1) = (2 * k + 1) + 1 by lia, Nat.choose_succ_succ, Nat.cast_add]
      ring

private theorem odd_strictInterl_succ (n : ℕ) (hn : 0 < n) :
    StrictInterl (BigDescents.oddBinomPolyReal n) (BigDescents.oddBinomPolyReal (n + 1)) := by
  have h := odd_strictInterl_even n hn
  rw [odd_succ]
  exact StrictInterl.add_of_left (StrictInterl.refl h.1.1 h.1.2) h
    ((odd_nonneg n).pos_leadingCoeff h.1.1) ((even_nonneg n).pos_leadingCoeff h.2.1.1)

private theorem even_strictInterl_succ (n : ℕ) (hn : 0 < n) :
    StrictInterl (BigDescents.evenBinomPolyReal n) (BigDescents.evenBinomPolyReal (n + 1)) := by
  have h := odd_strictInterl_even n hn
  rw [even_succ]
  exact StrictInterl.add_of_left (StrictInterl.refl h.2.1.1 h.2.1.2)
    (strictInterl_mul_X_of_strictInterl_of_nonneg h (odd_nonneg n) (even_nonneg n))
    ((even_nonneg n).pos_leadingCoeff h.2.1.1) ((odd_nonneg n).pos_leadingCoeff h.1.1).X_mul

/-- Consecutive Abelian nesting polynomials are in proper position, including the empty row. -/
theorem strictInterl_abelianNesting_succ (n : ℕ) :
    StrictInterl (abelianNesting n) (abelianNesting (n + 1)) := by
  cases n with
  | zero =>
      have h : BigDescents.oddBinomPolyReal 1 = 1 := by
        simp [BigDescents.oddBinomPolyReal]
      simpa only [abelianNesting, h, mul_one] using
        (interlaces_one_linear (p := (X : ℝ[X])) natDegree_X).toStrictInterl
  | succ n =>
      simpa only [abelianNesting, C_0, sub_zero] using
        (odd_strictInterl_succ (n + 1) (by lia)).mul_X_sub_C_both 0

/-- Consecutive Abelian peak polynomials are in proper position, including the empty row. -/
theorem strictInterl_abelianPeak_succ (n : ℕ) :
    StrictInterl (abelianPeak n) (abelianPeak (n + 1)) := by
  cases n with
  | zero =>
      have h : BigDescents.evenBinomPolyReal 1 = 1 := by
        simp [BigDescents.evenBinomPolyReal]
      simpa only [abelianPeak, h, mul_one] using
        (interlaces_one_linear (p := (X : ℝ[X])) natDegree_X).toStrictInterl
  | succ n =>
      simpa only [abelianPeak, C_0, sub_zero] using
        (even_strictInterl_succ (n + 1) (by lia)).mul_X_sub_C_both 0

/-- Every Abelian nesting polynomial is nonzero and real-rooted. -/
theorem isRealRooted_abelianNesting (n : ℕ) :
    abelianNesting n ≠ 0 ∧ (abelianNesting n).Splits :=
  (strictInterl_abelianNesting_succ n).1

/-- Every Abelian peak polynomial is nonzero and real-rooted. -/
theorem isRealRooted_abelianPeak (n : ℕ) :
    abelianPeak n ≠ 0 ∧ (abelianPeak n).Splits :=
  (strictInterl_abelianPeak_succ n).1

/-- The peak polynomial divided by `X` for a 2-nested graph on `n + 1` vertices.
This is the recurrence in Alexandersson–Leite, Corollary 5.7. -/
def nestedCore : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => 2 * (1 + X) * nestedCore (n + 1) - (1 + X + X ^ 2) * nestedCore n

/-- The peak polynomial of 2-nested graphs, with empty row one. -/
def nestedPeak : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * nestedCore n

/-- The 2-nested peak family satisfies the source recurrence from its first positive row. -/
theorem nestedPeak_add_three (n : ℕ) :
    nestedPeak (n + 3) = 2 * (1 + X) * nestedPeak (n + 2) -
      (1 + X + X ^ 2) * nestedPeak (n + 1) := by
  change X * nestedCore (n + 2) = _
  rw [nestedCore]
  simp only [nestedPeak]
  ring

/-- Evaluation of the normalized 2-nested row gives the radical closed form of Theorem 5.6. -/
theorem eval_nestedCore (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (nestedCore n).eval t =
      ((1 + t + Real.sqrt t) ^ n + (1 + t - Real.sqrt t) ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [nestedCore]
  | one => simp only [nestedCore, eval_add, eval_one, eval_X, pow_one]; ring
  | more n ih0 ih1 =>
      rw [nestedCore]
      simp only [eval_sub, eval_mul, eval_add, eval_ofNat, eval_one, eval_X, eval_pow]
      rw [ih0, ih1]
      simp only [pow_succ]
      have hs := Real.sq_sqrt ht
      linear_combination
        -((1 + t + Real.sqrt t) ^ n + (1 + t - Real.sqrt t) ^ n) / 2 * hs

/-- The peak polynomial has the radical closed form in Alexandersson–Leite, Theorem 5.6. -/
theorem eval_nestedPeak_succ (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (nestedPeak (n + 1)).eval t =
      t / 2 * ((1 + t + Real.sqrt t) ^ n + (1 + t - Real.sqrt t) ^ n) := by
  rw [nestedPeak, eval_mul, eval_X, eval_nestedCore n ht]
  ring

private theorem nestedCore_rec (n : ℕ) :
    nestedCore (n + 2) = 2 * (1 + X) * nestedCore (n + 1) +
      (-(1 + X + X ^ 2)) * nestedCore n := by
  rw [nestedCore]
  ring

/-- The normalized 2-nested row has degree equal to its index and positive leading coefficient. -/
theorem natDegree_nestedCore_and_leadingCoeff_pos (n : ℕ) :
    (nestedCore n).natDegree = n ∧ 0 < (nestedCore n).leadingCoeff := by
  simpa only [zero_add, one_mul] using
    threeTermRatio_natDegree_eq_and_leadingCoeff_pos
      (P := nestedCore) (a := fun _ => 2 * (1 + X)) (b := fun _ => -(1 + X + X ^ 2))
      (D₀ := 0) (d := 1) (ρ := 1) nestedCore_rec
      (fun _ => by compute_degree) (fun _ => by compute_degree)
      (by simp [nestedCore]) (by simp [nestedCore]) (by norm_num [nestedCore])
      (by norm_num) (by norm_num [nestedCore, coeff_one, coeff_X])
      (fun _ => by norm_num [coeff_one, coeff_X])
      (fun _ => by norm_num [coeff_one, coeff_X]) n

/-- Consecutive normalized 2-nested rows interlace. -/
theorem interlaces_nestedCore_succ (n : ℕ) :
    Interlaces (nestedCore n) (nestedCore (n + 1)) := by
  refine threeTerm_interlaces_of_eval_nonpos
    (P := nestedCore) (a := fun _ => 2 * (1 + X)) (b := fun _ => -(1 + X + X ^ 2))
    nestedCore_rec
    (D₀ := 0) (fun n => by simpa using (natDegree_nestedCore_and_leadingCoeff_pos n).1)
    (fun n => (natDegree_nestedCore_and_leadingCoeff_pos n).2) ?_ ?_ n
  · intro _ r
    simp only [eval_neg, eval_add, eval_one, eval_X, eval_pow]
    nlinarith [sq_nonneg (r + 1 / 2)]
  · exact interlaces_of_natDegree_eq_zero_of_natDegree_eq_one
      (g := nestedCore 0) (f := nestedCore 1)
      (by simp [nestedCore]) (by simp [nestedCore])
      (by simpa using (natDegree_nestedCore_and_leadingCoeff_pos 1).1)

/-- Consecutive 2-nested peak polynomials interlace, including the empty row. -/
theorem interlaces_nestedPeak_succ (n : ℕ) :
    Interlaces (nestedPeak n) (nestedPeak (n + 1)) := by
  cases n with
  | zero =>
      simpa only [nestedPeak, nestedCore, mul_one] using
        interlaces_one_linear (p := (X : ℝ[X])) natDegree_X
  | succ n =>
      apply StrictInterl.toInterlaces
        (by simpa only [nestedPeak, C_0, sub_zero] using
          (interlaces_nestedCore_succ n).toStrictInterl.mul_X_sub_C_both 0)
      simp only [nestedPeak, natDegree_X_mul
        (interlaces_nestedCore_succ n).1.1,
        natDegree_X_mul (interlaces_nestedCore_succ n).2.1.1]
      have h0 := (natDegree_nestedCore_and_leadingCoeff_pos n).1
      have h1 := (natDegree_nestedCore_and_leadingCoeff_pos (n + 1)).1
      lia

/-- Every 2-nested peak polynomial is nonzero and real-rooted. -/
theorem isRealRooted_nestedPeak (n : ℕ) :
    nestedPeak n ≠ 0 ∧ (nestedPeak n).Splits :=
  (interlaces_nestedPeak_succ n).2.1

/-- Motzkin rows with length indexing, extending the existing shifted family by `M₀ = 1`. -/
def motzkinRow : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => motzkin n

/-- The length-indexed Motzkin rows have the binomial–Catalan coefficients of Theorem 6.10. -/
theorem coeff_motzkinRow (n k : ℕ) :
    (motzkinRow n).coeff k = (n.choose (2 * k) : ℝ) * (catalan k : ℝ) := by
  cases n with
  | zero =>
      cases k with
      | zero => simp [motzkinRow]
      | succ k => simp [motzkinRow, coeff_one, Nat.choose_eq_zero_of_lt (by lia : 0 < 2 * (k + 1))]
  | succ n => exact coeff_motzkin n k

/-- Reduced peak polynomial `X^n M_(n-1)(1/X)`, with empty row one. -/
def reducedPeak (n : ℕ) : ℝ[X] := reflect n (motzkinRow (n - 1))

/-- Reversing the binomial–Catalan coefficients gives the reduced peak coefficients. -/
theorem coeff_reducedPeak (n k : ℕ) (hk : k ≤ n) :
    (reducedPeak n).coeff k =
      ((n - 1).choose (2 * (n - k)) : ℝ) * (catalan (n - k) : ℝ) := by
  rw [reducedPeak, coeff_reflect, revAt_le hk, coeff_motzkinRow]

/-- The reversal defining the reduced peak polynomial preserves nonzero real-rootedness. -/
theorem isRealRooted_reducedPeak (n : ℕ) :
    reducedPeak n ≠ 0 ∧ (reducedPeak n).Splits := by
  apply reflect_isRealRooted
  · cases h : n - 1 with
    | zero => simp [motzkinRow]
    | succ k => simpa only [motzkinRow] using isRealRooted_motzkin k
  · cases h : n - 1 with
    | zero => simp [motzkinRow]
    | succ k =>
        simp only [motzkinRow, natDegree_motzkin]
        lia

private theorem generalized_prefix {P : ℕ → ℝ[X]}
    (h : ∀ n, StrictInterl (P n) (P (n + 1))) (n : ℕ) :
    IsGeneralizedSturmSeq ((List.range (n + 1)).reverse.map P) := by
  induction n with
  | zero => simp [IsGeneralizedSturmSeq]
  | succ n ih =>
      cases n with
      | zero => simpa [List.range_succ, IsGeneralizedSturmSeq] using h 0
      | succ n =>
          simpa [List.range_succ, IsGeneralizedSturmSeq] using And.intro (h (n + 1)) ih

/-- Every finite reversed prefix of the Abelian nesting family is a generalized Sturm sequence. -/
theorem isGeneralizedSturmSeq_abelianNesting (n : ℕ) :
    IsGeneralizedSturmSeq ((List.range (n + 1)).reverse.map abelianNesting) :=
  generalized_prefix strictInterl_abelianNesting_succ n

/-- Every finite reversed prefix of the Abelian peak family is a generalized Sturm sequence. -/
theorem isGeneralizedSturmSeq_abelianPeak (n : ℕ) :
    IsGeneralizedSturmSeq ((List.range (n + 1)).reverse.map abelianPeak) :=
  generalized_prefix strictInterl_abelianPeak_succ n

/-- Every finite reversed prefix of the 2-nested peak family is a Sturm sequence. -/
theorem isSturmSeq_nestedPeak (n : ℕ) :
    IsSturmSeq ((List.range (n + 1)).reverse.map nestedPeak) := by
  induction n with
  | zero => simp [IsSturmSeq]
  | succ n ih =>
      cases n with
      | zero => simpa [List.range_succ, IsSturmSeq] using interlaces_nestedPeak_succ 0
      | succ n =>
          simpa [List.range_succ, IsSturmSeq] using
            And.intro (interlaces_nestedPeak_succ (n + 1)) ih

end RealRooted.UnitIntervalPeaks
