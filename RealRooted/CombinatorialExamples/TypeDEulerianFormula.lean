module

public import RealRooted.CombinatorialExamples.TypeDEulerianInterlacing
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic

/-!
# A convolution formula for the type D Eulerian polynomials

The refined rows of `RealRooted.CombinatorialExamples.TypeDEulerianInterlacing` have a closed
form: in rank `m`, the entry `i < m` counted from the left is
`∑ l ≤ i, (i choose l) (X - 1) ^ l D (m - 1 - l)`, and the entry `i < m` counted from the right is
`X ∑ l ≤ i, (i choose l) (1 - X) ^ l E (m - 1 - l)`. Here `D` is `TypeDEulerian.polynomial`
(with `D 0 = D 1 = 1`), and `E` agrees with `D` except for `E 1 = X`.

Summing a row gives, for every `m ≥ 2`, the identity

`∑ l ≤ m, (m choose l) (X - 1) ^ l D (m - l) = X ∑ l ≤ m, (m choose l) (1 - X) ^ l E (m - l)`,

which determines `D m` from the earlier rows. In terms of exponential generating functions it
says `(X - w ^ 2) ∑ D n z ^ n / n! = (X - 1) (w - X z)` with `w = exp ((X - 1) z)`. This is
Brenti's generating function of the type D Eulerian polynomials (F. Brenti, *q-Eulerian
polynomials arising from Coxeter groups*, European J. Combin. 15 (1994), Theorem 4.10), so
`TypeDEulerian.polynomial n` is the descent polynomial of the Coxeter group `D n` for `n ≥ 2`
(OEIS A066094).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.TypeDEulerian

/-- The binomial transform `∑ l ≤ i, (i choose l) a ^ l Q (m - l)` that describes the refined
rows. -/
def binomialShiftSum (a : ℝ[X]) (Q : ℕ → ℝ[X]) (m i : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (i + 1), C (i.choose l : ℝ) * a ^ l * Q (m - l)

/-- One step of the refined recurrence: adding `a` times the partial sums of the transforms in
rank `m - 1` to `Q m` gives the transform in rank `m`. -/
theorem binomialShiftSum_step (a : ℝ[X]) (Q : ℕ → ℝ[X]) (m j : ℕ) :
    Q m + a * ∑ i ∈ Finset.range j, binomialShiftSum a Q (m - 1) i =
      binomialShiftSum a Q m j := by
  induction j with
  | zero => simp [binomialShiftSum]
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih]
    have hA : ∑ l ∈ Finset.range (j + 2), C (j.choose l : ℝ) * a ^ l * Q (m - l) =
        binomialShiftSum a Q m j := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self]
      simp [binomialShiftSum]
    have hB : ∑ l ∈ Finset.range (j + 2), C (j.choose l : ℝ) * a ^ l * Q (m - l) =
        ∑ l ∈ Finset.range (j + 1), C (j.choose (l + 1) : ℝ) * a ^ (l + 1) * Q (m - (l + 1)) +
          Q m := by
      rw [Finset.sum_range_succ']
      simp
    have hC : a * binomialShiftSum a Q (m - 1) j =
        ∑ l ∈ Finset.range (j + 1), C (j.choose l : ℝ) * a ^ (l + 1) * Q (m - (l + 1)) := by
      simp only [binomialShiftSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.sub_sub, add_comm 1 l]
      ring
    have hD : binomialShiftSum a Q m (j + 1) =
        ∑ l ∈ Finset.range (j + 1),
          C ((j + 1).choose (l + 1) : ℝ) * a ^ (l + 1) * Q (m - (l + 1)) + Q m := by
      simp only [binomialShiftSum]
      rw [Finset.sum_range_succ']
      simp
    rw [hD, hC, ← hA, hB]
    simp only [Nat.choose_succ_succ', Nat.cast_add, C_add, add_mul, Finset.sum_add_distrib]
    ring

/-- The sequence `E` of the right halves: `D` with the exceptional value `E 1 = X`. -/
def upperPolynomial (n : ℕ) : ℝ[X] :=
  if n = 1 then X else polynomial n

@[simp] lemma upperPolynomial_zero : upperPolynomial 0 = 1 := by
  simp [upperPolynomial, polynomial]

@[simp] lemma upperPolynomial_one : upperPolynomial 1 = X := by
  simp [upperPolynomial]

lemma upperPolynomial_add_two (k : ℕ) : upperPolynomial (k + 2) = polynomial (k + 2) := by
  simp [upperPolynomial]

/-! ## Sums of list entries -/

private lemma sum_take_eq (fs : List ℝ[X]) (c : ℕ) :
    (fs.take c).sum = ∑ i ∈ Finset.range c, fs.getD i 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.take_add_one, List.sum_append, ih, Finset.sum_range_succ, List.getD_eq_getElem?_getD]
    cases fs[c]? <;> simp

private lemma sum_drop_eq (fs : List ℝ[X]) {i : ℕ} (hi : i ≤ fs.length) :
    (fs.drop (fs.length - i)).sum = ∑ t ∈ Finset.range i, fs.getD (fs.length - 1 - t) 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt : fs.length - (i + 1) < fs.length := by lia
    rw [List.drop_eq_getElem_cons hlt, List.sum_cons, show fs.length - (i + 1) + 1 =
      fs.length - i by lia, ih (by lia), Finset.sum_range_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by lia : fs.length - 1 - i < fs.length), Option.getD_some]
    have h : fs.length - 1 - i = fs.length - (i + 1) := by lia
    simp only [h]
    ring

private lemma staircaseSum_eq_lower (fs : List ℝ[X]) (c : ℕ) :
    staircaseSum fs c = fs.sum + (X - 1) * ∑ i ∈ Finset.range c, fs.getD i 0 := by
  have hs : fs.sum = (fs.take c).sum + (fs.drop c).sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [← sum_take_eq, staircaseSum, hs]
  ring

private lemma staircaseSum_eq_upper (fs : List ℝ[X]) {i : ℕ} (hi : i ≤ fs.length) :
    staircaseSum fs (fs.length - i) =
      X * fs.sum + (1 - X) * ∑ t ∈ Finset.range i, fs.getD (fs.length - 1 - t) 0 := by
  have hs : fs.sum = (fs.take (fs.length - i)).sum + (fs.drop (fs.length - i)).sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [← sum_drop_eq fs hi, staircaseSum, hs]
  ring

private lemma getElem_cutoffs_lower {m j : ℕ} (hj : j ≤ m) :
    (cutoffs m)[j]'(by simp [cutoffs]; lia) = j := by
  simp only [cutoffs]
  rw [List.getElem_append_left (by simp; lia)]
  simp

private lemma getElem_cutoffs_upper {m j : ℕ} (hj : m + 1 ≤ j) (hj' : j ≤ 2 * m + 1) :
    (cutoffs m)[j]'(by simp [cutoffs]; lia) = j - 1 := by
  simp only [cutoffs]
  rw [List.getElem_append_right (by simp; lia)]
  simp only [List.length_range, List.getElem_map, List.getElem_range]
  lia

private lemma getD_row_succ (k j : ℕ) (hj : j < 2 * (k + 3)) (c : ℕ)
    (hc : (cutoffs (k + 2))[j]'(by simp [cutoffs]; lia) = c) :
    (row (k + 1)).getD j 0 = staircaseSum (row k) c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_row]; lia),
    Option.getD_some]
  simp only [row, List.getElem_map, hc]

/-! ## The refined rows -/

/-- The left half of the refined row of rank `k + 2`. -/
theorem getD_row_lower (k : ℕ) {i : ℕ} (hi : i < k + 2) :
    (row k).getD i 0 = binomialShiftSum (X - 1) polynomial (k + 1) i := by
  induction k generalizing i with
  | zero =>
    interval_cases i <;>
      simp [row, binomialShiftSum, Finset.sum_range_succ, polynomial]
  | succ k ih =>
    rw [getD_row_succ k i (by lia) i (getElem_cutoffs_lower (by lia)),
      staircaseSum_eq_lower, ← binomialShiftSum_step]
    have hs : ∑ t ∈ Finset.range i, (row k).getD t 0 =
        ∑ t ∈ Finset.range i, binomialShiftSum (X - 1) polynomial (k + 1) t :=
      Finset.sum_congr rfl fun t ht => ih (by simp only [Finset.mem_range] at ht; lia)
    rw [hs, show k + 1 + 1 - 1 = k + 1 by lia]
    rfl

/-- The right half of the refined row of rank `k + 2`, counted from the right end. -/
theorem getD_row_upper (k : ℕ) {i : ℕ} (hi : i < k + 2) :
    (row k).getD (2 * (k + 2) - 1 - i) 0 =
      X * binomialShiftSum (1 - X) upperPolynomial (k + 1) i := by
  induction k generalizing i with
  | zero =>
    interval_cases i
    · simp [row, binomialShiftSum, sq]
    · simp [row, binomialShiftSum, Finset.sum_range_succ]
  | succ k ih =>
    have hc := getElem_cutoffs_upper (m := k + 2) (j := 2 * (k + 1 + 2) - 1 - i)
      (by lia) (by lia)
    rw [getD_row_succ k _ (by lia) _ hc]
    have hlen := length_row k
    rw [show 2 * (k + 1 + 2) - 1 - i - 1 = (row k).length - i by lia,
      staircaseSum_eq_upper _ (by lia), ← binomialShiftSum_step, hlen]
    have hs : ∑ t ∈ Finset.range i, (row k).getD (2 * (k + 2) - 1 - t) 0 =
        ∑ t ∈ Finset.range i, X * binomialShiftSum (1 - X) upperPolynomial (k + 1) t :=
      Finset.sum_congr rfl fun t ht => ih (by simp only [Finset.mem_range] at ht; lia)
    rw [hs, show k + 1 + 1 = k + 2 by lia, upperPolynomial_add_two,
      show k + 2 - 1 = k + 1 by lia, show (row k).sum = polynomial (k + 2) from rfl,
      ← Finset.mul_sum]
    ring

/-! ## The convolution formula -/

private lemma sum_eq_sum_getD (fs : List ℝ[X]) :
    fs.sum = ∑ i ∈ Finset.range fs.length, fs.getD i 0 := by
  rw [← sum_take_eq, List.take_length]

/-- The type D Eulerian polynomial of rank `k + 2` as the sum of the two halves of its
refined row. -/
theorem polynomial_eq_sum_halves (k : ℕ) :
    polynomial (k + 2) =
      ∑ i ∈ Finset.range (k + 2), (binomialShiftSum (X - 1) polynomial (k + 1) i +
        X * binomialShiftSum (1 - X) upperPolynomial (k + 1) i) := by
  rw [polynomial, sum_eq_sum_getD, length_row, show 2 * (k + 2) = (k + 2) + (k + 2) by lia,
    Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => getD_row_lower k (by simpa using hi)
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [show k + 2 + (k + 2 - 1 - i) = 2 * (k + 2) - 1 - i by lia]
    exact getD_row_upper k hi

/-- **Convolution formula.** For every rank `m ≥ 2`,
`∑ l ≤ m, (m choose l) (X - 1) ^ l D (m - l) = X ∑ l ≤ m, (m choose l) (1 - X) ^ l E (m - l)`. -/
theorem binomialShiftSum_polynomial_eq {m : ℕ} (hm : 2 ≤ m) :
    binomialShiftSum (X - 1) polynomial m m =
      X * binomialShiftSum (1 - X) upperPolynomial m m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← binomialShiftSum_step, ← binomialShiftSum_step, upperPolynomial_add_two,
    show k + 2 - 1 = k + 1 by lia]
  have h := polynomial_eq_sum_halves k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linear_combination (1 - X) * h

/-! ## The exponential generating function -/

/-- The exponential generating function `∑ D n z ^ n / n!`, a power series over `ℝ[X]`. -/
def egf : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n => C ((n.factorial : ℝ)⁻¹) * polynomial n

/-- The exponential generating function of the sequence `E`. -/
private def upperEgf : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n => C ((n.factorial : ℝ)⁻¹) * upperPolynomial n

/-- Multiplying by `exp (a z)` is the binomial transform of the coefficients. -/
private lemma coeff_rescale_exp_mul (a : ℝ[X]) (Q : ℕ → ℝ[X]) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.rescale a (PowerSeries.exp ℝ[X]) *
        PowerSeries.mk fun n => C ((n.factorial : ℝ)⁻¹) * Q n) =
      C ((m.factorial : ℝ)⁻¹) * binomialShiftSum a Q m m := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, binomialShiftSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mk,
    Polynomial.algebraMap_apply]
  have key : algebraMap ℚ ℝ (1 / (l.factorial : ℚ)) * ((m - l).factorial : ℝ)⁻¹ =
      (m.factorial : ℝ)⁻¹ * (m.choose l : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hlm
    have hl : (l.factorial : ℝ) ≠ 0 := by positivity
    have hml : ((m - l).factorial : ℝ) ≠ 0 := by positivity
    have hc : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hlm).ne'
    rw [map_div₀, map_one, map_natCast, ← h]
    push_cast
    field_simp
  calc a ^ l * C (algebraMap ℚ ℝ (1 / (l.factorial : ℚ))) *
        (C ((m - l).factorial : ℝ)⁻¹ * Q (m - l)) =
      C (algebraMap ℚ ℝ (1 / (l.factorial : ℚ)) * ((m - l).factorial : ℝ)⁻¹) *
        (a ^ l * Q (m - l)) := by rw [C_mul]; ring
    _ = _ := by rw [key, C_mul]; ring

private lemma upperEgf_eq :
    upperEgf = egf + PowerSeries.C (X - 1) * PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  simp only [upperEgf, egf, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases eq_or_ne n 1 with rfl | hn
  · simp [polynomial]
  · simp [upperPolynomial, hn]

private lemma rescale_exp_mul_rescale_exp (a b : ℝ[X]) :
    PowerSeries.rescale a (PowerSeries.exp ℝ[X]) * PowerSeries.rescale b (PowerSeries.exp ℝ[X]) =
      PowerSeries.rescale (a + b) (PowerSeries.exp ℝ[X]) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

private lemma rescale_exp_zero :
    PowerSeries.rescale (0 : ℝ[X]) (PowerSeries.exp ℝ[X]) = 1 := by
  rw [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]

/-- The convolution formula and the two exceptional ranks, as one identity of power series. -/
private lemma egf_convolution :
    PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X]) * egf -
        PowerSeries.C X * (PowerSeries.rescale (1 - X) (PowerSeries.exp ℝ[X]) * upperEgf) =
      PowerSeries.C (1 - X) := by
  refine PowerSeries.ext fun m => ?_
  rw [map_sub, PowerSeries.coeff_C_mul, egf, upperEgf, coeff_rescale_exp_mul,
    coeff_rescale_exp_mul, PowerSeries.coeff_C]
  rcases m with _ | _ | m
  · simp [binomialShiftSum, polynomial]
  · simp [binomialShiftSum, Finset.sum_range_succ, polynomial]
  · have h0 : m + 1 + 1 ≠ 0 := by lia
    rw [binomialShiftSum_polynomial_eq (by lia)]
    simp only [h0, ↓reduceIte]
    ring

/-- **Brenti's exponential generating function.** With `w = exp ((X - 1) z)`,
`(X - w ^ 2) ∑ D n z ^ n / n! = (X - 1) (w - X z)`. -/
theorem egf_mul :
    (PowerSeries.C X - PowerSeries.rescale (2 * (X - 1)) (PowerSeries.exp ℝ[X])) * egf =
      PowerSeries.C (X - 1) *
        (PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X]) - PowerSeries.C X * PowerSeries.X) := by
  set w := PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X])
  set v := PowerSeries.rescale (1 - X) (PowerSeries.exp ℝ[X])
  have hS := egf_convolution
  have hE := upperEgf_eq
  have hwv : w * v = 1 := by
    rw [rescale_exp_mul_rescale_exp, show X - 1 + (1 - X) = (0 : ℝ[X]) by ring,
      rescale_exp_zero]
  have hww : w * w = PowerSeries.rescale (2 * (X - 1)) (PowerSeries.exp ℝ[X]) := by
    rw [rescale_exp_mul_rescale_exp, two_mul]
  rw [map_sub, map_one] at hS hE ⊢
  rw [← hww]
  linear_combination (-w) * hS + (-(PowerSeries.C X) * upperEgf) * hwv + (-(PowerSeries.C X)) * hE

/-- The series `exp (a z)` has constant coefficient `1`. -/
lemma constantCoeff_rescale_exp (a : ℝ[X]) :
    PowerSeries.constantCoeff (PowerSeries.rescale a (PowerSeries.exp ℝ[X])) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]

private lemma X_sub_one_ne_zero : (X - 1 : ℝ[X]) ≠ 0 := by
  simpa using X_sub_C_ne_zero (1 : ℝ)

/-- The identity `egf_mul` determines the exponential generating function. -/
theorem eq_egf_of_mul_eq {G : PowerSeries ℝ[X]}
    (hG : (PowerSeries.C X - PowerSeries.rescale (2 * (X - 1)) (PowerSeries.exp ℝ[X])) * G =
      PowerSeries.C (X - 1) *
        (PowerSeries.rescale (X - 1) (PowerSeries.exp ℝ[X]) - PowerSeries.C X * PowerSeries.X)) :
    G = egf := by
  refine mul_left_cancel₀ (fun h => X_sub_one_ne_zero ?_) (hG.trans egf_mul.symm)
  have := congrArg PowerSeries.constantCoeff h
  rw [map_sub, PowerSeries.constantCoeff_C, constantCoeff_rescale_exp, map_zero] at this
  exact this

/-- Every type D Eulerian polynomial has only real roots (ranks `0` and `1` are constant). -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> exact Splits.one
  · exact (interlaces_succ n hn).2.1.2

lemma natDegree_polynomial_le (n : ℕ) : (polynomial n).natDegree ≤ n := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [polynomial]
  · exact (natDegree_polynomial n hn).le

end RealRooted.TypeDEulerian
