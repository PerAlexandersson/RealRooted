module

public import RealRooted.Transforms.BrandenE.PascalEulerian

/-!
# Pólya-frequency rows of OEIS A262226

The row polynomials of A262226 are defined by the second-order differential recurrence of the
downstream OEIS proofs repository (`polynomial`, with seeds `1, 1`).  They are half of the
Pascal-perturbed type-B Eulerian rows `H_{2,n,1} = E_{2,n} + (1 - X) ^ n` of RealRooted issue
#2396 (`two_mul_polynomial`), so Theorem 1 of that issue at `(c, t) = (2, 1)` makes every row a
Pólya-frequency polynomial (`isPFPolynomial_polynomial`).

The recurrence is the first-order Eulerian step `Lₙ f = (1 + (2n + 1) X) f + 2 X (1 - X) f'`
in disguise: for all `f`, `g` it equals `Lₙ₊₁ f + (1 - X) (f - Lₙ g)`.  The Eulerian rows satisfy
`E_{2,n+1} = Lₙ E_{2,n}` and the powers satisfy `Lₙ (1 - X) ^ n = (1 + X) (1 - X) ^ n`, which gives
the recurrence for `H_{2,n,1}`.  The companion result of issue #2397 is in `A156654`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A262226

/-- The second-order update of the A262226 rows at output rank `n + 2`. -/
def step (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  (C 2 * X + C (-2) * X ^ 2) * f.derivative +
    (C (-2) * X + C 4 * X ^ 2 + C (-2) * X ^ 3) * g.derivative +
    (C 2 + C (2 + 2 * (n : ℝ)) * X) * f +
    (C (-1) + C (-2 * (n : ℝ)) * X + C (1 + 2 * (n : ℝ)) * X ^ 2) * g

/-- The row polynomials of A262226, by the downstream second-order recurrence. -/
def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => step n (polynomial (n + 1)) (polynomial n)

/-- The defining recurrence of the A262226 rows. -/
theorem polynomial_succ_succ (n : ℕ) :
    polynomial (n + 2) = step n (polynomial (n + 1)) (polynomial n) := rfl

/-- The update is homogeneous: it commutes with scalar multiples. -/
theorem step_C_mul (n : ℕ) (a : ℝ) (f g : ℝ[X]) :
    step n (C a * f) (C a * g) = C a * step n f g := by
  simp only [step, derivative_C_mul]
  ring

/-- `X (1 - X) ((1 - X) ^ n)' = -n X (1 - X) ^ n`. -/
private theorem X_mul_one_sub_X_mul_derivative_pow (n : ℕ) :
    X * (1 - X) * ((1 - X : ℝ[X]) ^ n).derivative = -(C (n : ℝ) * X * (1 - X) ^ n) := by
  cases n with
  | zero => simp
  | succ n =>
      rw [derivative_pow, derivative_sub, derivative_one, derivative_X, pow_succ _ n]
      simp only [Nat.add_sub_cancel]
      ring

/-- The Pascal-perturbed type-B Eulerian rows satisfy the A262226 recurrence. -/
theorem pascalPerturbedEulerian_two_succ_succ (n : ℕ) :
    pascalPerturbedEulerian 2 (n + 2) 1 =
      step n (pascalPerturbedEulerian 2 (n + 1) 1) (pascalPerturbedEulerian 2 n 1) := by
  have he1 := pascalEulerian_succ 2 n
  have he2 := pascalEulerian_succ 2 (n + 1)
  have hp0 := X_mul_one_sub_X_mul_derivative_pow n
  have hp1 := X_mul_one_sub_X_mul_derivative_pow (n + 1)
  rw [pascalPerturbedEulerian, pascalPerturbedEulerian, pascalPerturbedEulerian, he2, step]
  simp only [derivative_add, C_1, one_mul] at hp0 hp1 ⊢
  push_cast at he1 hp1 ⊢
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, map_natCast] at he1 hp0 hp1 ⊢
  linear_combination (X - 1) * he1 + 2 * (1 - X) * hp0 - 2 * hp1

/-- **A262226 from issue #2396.**  Twice the `n`-th A262226 row is the Pascal-perturbed
type-B Eulerian row `H_{2,n,1} = E_{2,n} + (1 - X) ^ n`. -/
theorem two_mul_polynomial (n : ℕ) :
    C 2 * polynomial n = pascalPerturbedEulerian 2 n 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
        simp only [polynomial, pascalPerturbedEulerian, pascalEulerian_zero, pow_zero, C_1,
          map_ofNat]
        norm_num
    | 1, _ =>
        simp only [polynomial, pascalPerturbedEulerian, pascalEulerian_succ,
          pascalEulerian_zero, derivative_one, C_1, map_ofNat]
        norm_num
    | n + 2, ih =>
        rw [polynomial_succ_succ, ← step_C_mul, ih (n + 1) (by lia), ih n (by lia),
          pascalPerturbedEulerian_two_succ_succ]

/-- The A262226 rows are half of the rows `H_{2,n,1}`. -/
theorem polynomial_eq (n : ℕ) :
    polynomial n = C (1 / 2) * pascalPerturbedEulerian 2 n 1 := by
  rw [← two_mul_polynomial, ← mul_assoc, ← C_mul]
  norm_num

/-- **A262226 from issue #2396.**  Every A262226 row is a Pólya-frequency polynomial: it is a
positive multiple of `H_{2,n,1}`, and `(c, t) = (2, 1)` lies in the PF region of Theorem 1. -/
theorem isPFPolynomial_polynomial (n : ℕ) : IsPFPolynomial (polynomial n) := by
  rw [polynomial_eq]
  exact IsPFPolynomial.const_mul (by norm_num) ((pascalPerturbedEulerian_isPF_iff 2 1).2
    (.inr (.inr ⟨le_rfl, by norm_num, by norm_num⟩)) n)

/-- Every A262226 row splits over the reals. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits :=
  (isPFPolynomial_polynomial n).splits

end RealRooted.Applications.OEIS.A262226
