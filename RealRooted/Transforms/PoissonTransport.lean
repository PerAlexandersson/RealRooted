module

public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.Recurrence.Transform
import RealRooted.BorceaBranden.Applications.PoissonStarGeneral
import RealRooted.BorceaBranden.Applications.PoissonStarRecognition

/-!
# Poisson recurrence transport

Fixed Poisson multiplication intertwines every scalar affine combination of
the raising operator `N_c p = X * (p + C c * p.derivative)` and the identity.
Recurrence certificates therefore identify independently defined sequences,
including their exceptional prefix, under a fixed Poisson transform.

A finite differential update is recognized by its factorial coefficient
identities and an explicit degree bound on the proposed Poisson factor.
This gives PF closure for independently defined rows even when the factor
and nonnegative parameter vary with the recurrence index. Zero factors and
zero rows are allowed throughout; no interlacing conclusion is asserted.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace RealRooted

namespace Poisson

/-- Fixed Poisson multiplication commutes with a scalar affine combination
of the raising operator `N_c` and the identity. -/
theorem starC_affine_raising (c a b : ℝ) (F p : ℝ[X]) :
    starC c F (C a * (X * (p + C c * p.derivative)) + C b * p) =
      C a * (X * (starC c F p + C c * (starC c F p).derivative)) +
        C b * starC c F p := by
  rw [starC_add_right, starC_C_mul_right, starC_C_mul_right, starC_raising]

/-- Identify independently defined sequences under fixed Poisson
multiplication. The initial window includes every exceptional prefix row
and the seed at `start`. The functions `a` and `b` use the relative
recurrence index displayed in the hypotheses. -/
theorem eq_starC_of_raising_recurrence
    {P Q : ℕ → ℝ[X]} (c : ℝ) (F : ℝ[X]) (start : ℕ) (a b : ℕ → ℝ)
    (hinit : ∀ i < start + 1, Q i = starC c F (P i))
    (hsource : ∀ n, P (start + n + 1) =
      C (a n) * (X * (P (start + n) + C c * (P (start + n)).derivative)) +
        C (b n) * P (start + n))
    (htarget : ∀ n, Q (start + n + 1) =
      C (a n) * (X * (Q (start + n) + C c * (Q (start + n)).derivative)) +
        C (b n) * Q (start + n))
    (n : ℕ) : Q n = starC c F (P n) := by
  let update : ℕ → (Fin 1 → ℝ[X]) → ℝ[X] := fun m w =>
    C (a m) * (X * (w 0 + C c * (w 0).derivative)) + C (b m) * w 0
  have hcert : RecurrenceTransformCertificate (starC c F) P Q start 1 update update := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      simpa [update, Nat.add_assoc] using hsource m
    · intro m
      simpa [update, Nat.add_assoc] using htarget m
    · intro i hi
      exact hinit (start + i) (by lia)
    · intro m w
      exact starC_affine_raising c (a m) (b m) F (w 0)
  exact hcert.eq_transform_of_prefix (fun i hi => hinit i (by lia)) n

/-- Cancel the nonzero factorial in a differential coefficient identity. -/
private theorem coefficient_eq_of_factorial_mul_eq
    {c : ℝ} {F A : ℝ[X]} {j : ℕ}
    (h : C (j.factorial : ℝ) * A = C (c ^ j) * X ^ j * (derivative^[j]) F) :
    A = C (c ^ j / (j.factorial : ℝ)) * X ^ j * (derivative^[j]) F := by
  have hscalar :
      (C (j.factorial : ℝ) : ℝ[X]) * C (c ^ j / (j.factorial : ℝ)) = C (c ^ j) := by
    rw [← C_mul]
    congr 1
    field_simp
  apply mul_left_cancel₀
    (show (C (j.factorial : ℝ) : ℝ[X]) ≠ 0 by simp [Nat.factorial_ne_zero])
  rw [h]
  simp only [← mul_assoc, hscalar]

/-- A finite differential update is Poisson multiplication when the
factorial identities hold through its order and the proposed factor has
degree at most that order. The degree bound certifies the entire omitted
tail, including when the factor is zero. -/
theorem sum_mul_iterate_derivative_eq_starC
    {c : ℝ} {F : ℝ[X]} {A : ℕ → ℝ[X]} {r : ℕ}
    (hcoeff : ∀ j ≤ r,
      C (j.factorial : ℝ) * A j = C (c ^ j) * X ^ j * (derivative^[j]) F)
    (hdegree : F.natDegree ≤ r) (p : ℝ[X]) :
    (∑ j ∈ Finset.range (r + 1), A j * (derivative^[j]) p) = starC c F p := by
  rw [starC_eq_sum_range (Nat.lt_succ_of_le hdegree) p]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficient_eq_of_factorial_mul_eq (hcoeff j (by
    have := Finset.mem_range.mp hj
    lia))]

/-- Checked finite differential coefficients transfer PF from the factor
and input without requiring either polynomial to be nonzero. -/
theorem isPFPolynomial_sum_mul_iterate_derivative
    {c : ℝ} (hc : 0 ≤ c) {F : ℝ[X]} (hF : IsPFPolynomial F)
    {A : ℕ → ℝ[X]} {r : ℕ}
    (hcoeff : ∀ j ≤ r,
      C (j.factorial : ℝ) * A j = C (c ^ j) * X ^ j * (derivative^[j]) F)
    (hdegree : F.natDegree ≤ r) {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (∑ j ∈ Finset.range (r + 1), A j * (derivative^[j]) p) := by
  rw [sum_mul_iterate_derivative_eq_starC hcoeff hdegree]
  exact IsPFPolynomial.preservesPF hc hF p hp

/-- PF closure for a row family satisfying independently supplied Poisson
updates. Both the parameter and factor may vary at each relative recurrence
index. Every prefix row through `start` remains an explicit PF obligation. -/
theorem isPFPolynomial_of_starC_recurrence
    {P F : ℕ → ℝ[X]} {c : ℕ → ℝ} (start : ℕ)
    (hc : ∀ n, 0 ≤ c n) (hF : ∀ n, IsPFPolynomial (F n))
    (hinit : ∀ i ≤ start, IsPFPolynomial (P i))
    (hrec : ∀ n,
      P (start + n + 1) = starC (c n) (F n) (P (start + n)))
    (n : ℕ) : IsPFPolynomial (P n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n ≤ start
      · exact hinit n hn
      · obtain ⟨m, rfl⟩ : ∃ m, n = start + m + 1 := ⟨n - start - 1, by lia⟩
        rw [hrec m]
        exact IsPFPolynomial.preservesPF (hc m) (hF m) _ (ih (start + m) (by lia))

/-- PF closure for finite differential recurrences with checked Poisson
coefficient identities at every relative index. This applies to an existing
row definition through its independently proved recurrence. -/
theorem isPFPolynomial_of_finite_differential_recurrence
    {P F : ℕ → ℝ[X]} {c : ℕ → ℝ} {A : ℕ → ℕ → ℝ[X]} {r : ℕ}
    (start : ℕ) (hc : ∀ n, 0 ≤ c n) (hF : ∀ n, IsPFPolynomial (F n))
    (hcoeff : ∀ n j, j ≤ r →
      C (j.factorial : ℝ) * A n j = C ((c n) ^ j) * X ^ j * (derivative^[j]) (F n))
    (hdegree : ∀ n, (F n).natDegree ≤ r)
    (hinit : ∀ i ≤ start, IsPFPolynomial (P i))
    (hrec : ∀ n, P (start + n + 1) =
      ∑ j ∈ Finset.range (r + 1), A n j * (derivative^[j]) (P (start + n)))
    (n : ℕ) : IsPFPolynomial (P n) := by
  apply isPFPolynomial_of_starC_recurrence start hc hF hinit ?_ n
  intro m
  rw [hrec m, sum_mul_iterate_derivative_eq_starC (hcoeff m) (hdegree m)]

/-- Finite differential recurrence transport gives zero-aware splitting
without an extra nonvanishing hypothesis. -/
theorem eq_zero_or_splits_of_finite_differential_recurrence
    {P F : ℕ → ℝ[X]} {c : ℕ → ℝ} {A : ℕ → ℕ → ℝ[X]} {r : ℕ}
    (start : ℕ) (hc : ∀ n, 0 ≤ c n) (hF : ∀ n, IsPFPolynomial (F n))
    (hcoeff : ∀ n j, j ≤ r →
      C (j.factorial : ℝ) * A n j = C ((c n) ^ j) * X ^ j * (derivative^[j]) (F n))
    (hdegree : ∀ n, (F n).natDegree ≤ r)
    (hinit : ∀ i ≤ start, IsPFPolynomial (P i))
    (hrec : ∀ n, P (start + n + 1) =
      ∑ j ∈ Finset.range (r + 1), A n j * (derivative^[j]) (P (start + n)))
    (n : ℕ) : P n = 0 ∨ (P n).Splits :=
  (isPFPolynomial_of_finite_differential_recurrence
    start hc hF hcoeff hdegree hinit hrec n).eq_zero_or_splits

/-- Splitting endpoint for row tactics consuming checked finite differential
recurrences. The zero polynomial is included. -/
theorem splits_of_finite_differential_recurrence
    {P F : ℕ → ℝ[X]} {c : ℕ → ℝ} {A : ℕ → ℕ → ℝ[X]} {r : ℕ}
    (start : ℕ) (hc : ∀ n, 0 ≤ c n) (hF : ∀ n, IsPFPolynomial (F n))
    (hcoeff : ∀ n j, j ≤ r →
      C (j.factorial : ℝ) * A n j = C ((c n) ^ j) * X ^ j * (derivative^[j]) (F n))
    (hdegree : ∀ n, (F n).natDegree ≤ r)
    (hinit : ∀ i ≤ start, IsPFPolynomial (P i))
    (hrec : ∀ n, P (start + n + 1) =
      ∑ j ∈ Finset.range (r + 1), A n j * (derivative^[j]) (P (start + n)))
    (n : ℕ) : (P n).Splits :=
  (isPFPolynomial_of_finite_differential_recurrence
    start hc hF hcoeff hdegree hinit hrec n).splits

/-- Explicit Poisson update data for an independently defined row family.
The certificate carries factor and seed PF proofs and an update identity;
its fields do not assume PF or splitting of the entire row family. -/
structure RecurrenceCertificate (P : ℕ → ℝ[X]) where
  /-- Index of the seed immediately preceding the recurrence outputs. -/
  start : ℕ
  /-- Poisson parameter at each relative recurrence index. -/
  parameter : ℕ → ℝ
  /-- Left Poisson factor at each relative recurrence index. -/
  factor : ℕ → ℝ[X]
  /-- The Poisson parameter is nonnegative at every update. -/
  nonneg_parameter : ∀ n, 0 ≤ parameter n
  /-- Every update factor is PF, with zero factors permitted. -/
  factor_isPFPolynomial : ∀ n, IsPFPolynomial (factor n)
  /-- Every seed and exceptional prefix row is PF. -/
  seeds_isPFPolynomial : ∀ i ≤ start, IsPFPolynomial (P i)
  /-- The independently defined rows satisfy the stated Poisson updates. -/
  recurrence : ∀ n,
    P (start + n + 1) = starC (parameter n) (factor n) (P (start + n))

namespace RecurrenceCertificate

variable {P : ℕ → ℝ[X]}

/-- A Poisson recurrence certificate proves PF for every row, including its
certified prefix. -/
theorem isPFPolynomial (cert : RecurrenceCertificate P) (n : ℕ) :
    IsPFPolynomial (P n) :=
  isPFPolynomial_of_starC_recurrence cert.start cert.nonneg_parameter
    cert.factor_isPFPolynomial cert.seeds_isPFPolynomial cert.recurrence n

/-- A Poisson recurrence certificate gives zero-aware splitting. -/
theorem eq_zero_or_splits (cert : RecurrenceCertificate P) (n : ℕ) :
    P n = 0 ∨ (P n).Splits :=
  (cert.isPFPolynomial n).eq_zero_or_splits

/-- A Poisson recurrence certificate supplies the splitting endpoint used by
row tactics. -/
theorem splits (cert : RecurrenceCertificate P) (n : ℕ) : (P n).Splits :=
  (cert.isPFPolynomial n).splits

end RecurrenceCertificate

end Poisson

namespace RecurrenceTransformCertificate

variable {c : ℝ} {F : ℝ[X]} {P Q : ℕ → ℝ[X]} {start order : ℕ}
variable {source target : ℕ → (Fin order → ℝ[X]) → ℝ[X]}

/-- A fixed Poisson recurrence certificate transfers PF from its source
tail when the parameter is nonnegative and its left factor is PF. A zero
left factor is allowed. -/
theorem isPFPolynomial_of_starC
    (cert : RecurrenceTransformCertificate (Poisson.starC c F) P Q start order source target)
    (hc : 0 ≤ c) (hF : IsPFPolynomial F)
    (hsource : ∀ n, IsPFPolynomial (P (start + n))) (n : ℕ) :
    IsPFPolynomial (Q (start + n)) :=
  cert.isPFPolynomial hsource (fun p hp => Poisson.IsPFPolynomial.preservesPF hc hF p hp) n

/-- Fixed Poisson recurrence transport yields zero-aware splitting without
requiring the factor or source rows to be nonzero. -/
theorem eq_zero_or_splits_of_starC
    (cert : RecurrenceTransformCertificate (Poisson.starC c F) P Q start order source target)
    (hc : 0 ≤ c) (hF : IsPFPolynomial F)
    (hsource : ∀ n, IsPFPolynomial (P (start + n))) (n : ℕ) :
    Q (start + n) = 0 ∨ (Q (start + n)).Splits :=
  (cert.isPFPolynomial_of_starC hc hF hsource n).eq_zero_or_splits

/-- Fixed Poisson recurrence transport supplies a splitting endpoint for
row tactics, including zero transformed rows. -/
theorem splits_of_starC
    (cert : RecurrenceTransformCertificate (Poisson.starC c F) P Q start order source target)
    (hc : 0 ≤ c) (hF : IsPFPolynomial F)
    (hsource : ∀ n, IsPFPolynomial (P (start + n))) (n : ℕ) :
    (Q (start + n)).Splits :=
  (cert.isPFPolynomial_of_starC hc hF hsource n).splits

end RecurrenceTransformCertificate

end RealRooted
