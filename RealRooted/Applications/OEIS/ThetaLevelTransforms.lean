module

public import RealRooted.Applications.OEIS.ThetaLevelReductions
import all RealRooted.Applications.OEIS.ThetaLevelReductions
public import RealRooted.Transforms.RationalSubstitution
import all RealRooted.Transforms.RationalSubstitutionDerivative

/-!
# Möbius transforms of the A157012 and A366159 rows

This file continues RealRooted issue #2515 after `ThetaLevelReductions`. The Möbius
substitution `t = u / (1 + u)` with denominators cleared is
`homogenizedSubstitution n X (1 + X) p = (1 + X)^n p (X / (1 + X))`. We first transport the
Euler step through it (`homogenizedSubstitution_eulerStep`): for `deg p ≤ n`,
`(a + b t) p + t (1 - t) p'` becomes `(a + (a + b - n) u) Q + u (1 + u) Q'`, where `Q` is the
transform of `p`.

**A366159.** The OEIS rows are `R_n = (1 + t)^n Q_n(t / (1 + t))`, where
`Q_n = A_{n+2}(u) - u^(n+1)` is `A366159.eulerianRow`. We define `A366159.row` as this
transform and prove the first-order recurrence
`R_{n+1} = (1 + 3t) R_n + t (1 + t) R_n' + (n + 2) t^(n+1)` (`A366159.row_succ`), the
two-step recurrence of the downstream definition (`A366159.row_succ_succ`), and the
identification of every solution of that recurrence with `row` (`A366159.row_eq_of_recurrence`).
Since the substitution preserves real-rootedness in both directions, `R_n` splits iff `Q_n`
does, iff `A_{n+2}(ξ) ≥ 1` at every positive local maximum `ξ` of `A_{n+2}`
(`A366159.row_splits_iff_critical`). The reversal of `Q_n` is the deflated anchored Euler row
with boundary weight `1` (`A366159.reflect_eulerianRow`): A366159 is the boundary case `c = 1`
of the anchored Euler family whose cases `c ≥ 2` are `EulerForcing.row_splits`.

**A157012.** The rows in the variable `u` are `Q_N = (1 + u)^N P_N(u / (1 + u))`
(`A157012.uRow`), and they satisfy `Q_N = [2 + 3u + (u + 1) θ] Q_{N-1} - (1 + u)^N` with
`θ = u d/du` (`A157012.uRow_succ`). They are real-rooted (`A157012.uRow_splits`).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The Möbius substitution `t = u / (1 + u)` is real-rootedness neutral: for nonzero `p`, the
cleared transform splits iff `p` does. -/
theorem homogenizedSubstitution_X_one_add_X_splits_iff {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hn : p.natDegree ≤ n) :
    (homogenizedSubstitution n X (1 + X) p).Splits ↔ p.Splits := by
  have hB : (1 + X : ℝ[X]) ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  have hcop : IsCoprime (X : ℝ[X]) (1 + X) := ⟨-1, 1, by ring⟩
  have hratio : HasNonconstantRatio (X : ℝ[X]) (1 + X) := by
    rw [hasNonconstantRatio_iff]
    intro z hz
    have h0 := congrArg (eval 0) hz
    have h1 := congrArg (eval 1) hz
    simp only [Polynomial.map_X, Polynomial.map_add, Polynomial.map_one, eval_sub, eval_X,
      eval_mul, eval_C, eval_add, eval_one, eval_zero] at h0 h1
    have : z = 0 := by linear_combination -h0
    subst this
    norm_num at h1
  rw [homogenizedSubstitution_eq_pow_mul hn,
    splits_mul_iff_right (pow_ne_zero _ hB) ((by rw [add_comm, ← C_1]; exact Splits.X_add_C 1 :
      (1 + X : ℝ[X]).Splits).pow _), rationalSubstitution_splits_iff hp hB hcop hratio]
  exact ⟨fun h => h.1, fun h => ⟨h, fun r _ =>
    Splits.of_natDegree_le_one (by compute_degree)⟩⟩

/-- Derivative transport through the Möbius substitution. -/
private lemma derivative_transport (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (1 + X) ^ 2 * (homogenizedSubstitution n X (1 + X) p).derivative =
      C (n : ℝ) * (1 + X) * homogenizedSubstitution n X (1 + X) p +
        homogenizedSubstitution n X (1 + X) p.derivative := by
  have h := homogenizedSubstitution_firstDerivative (A := (X : ℝ[X])) (B := 1 + X) hp
  simpa [substitutionWronskian] using h

/-- The Möbius transform of the Euler derivative term `t (1 - t) p'`. -/
private lemma eulerTerm_transport (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    homogenizedSubstitution (n + 1) X (1 + X) (X * (1 - X) * p.derivative) =
      X * (1 + X) * (homogenizedSubstitution n X (1 + X) p).derivative -
        C (n : ℝ) * X * homogenizedSubstitution n X (1 + X) p := by
  have hB : (1 + X : ℝ[X]) ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  have hdeg : (X * (1 - X) * p.derivative).natDegree ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
    · simp [derivative_of_natDegree_zero h0]
    · have h2 : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
      exact natDegree_mul_le.trans (by have := natDegree_derivative_le p; lia)
  have hq : (X - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have h2 : homogenizedSubstitution 2 X (1 + X) (X - X ^ 2 : ℝ[X]) = X := by
    rw [homogenizedSubstitution_eq_sum hq]
    simp [Finset.sum_range_succ, coeff_X, coeff_X_pow]
    ring
  have hmul := homogenizedSubstitution_mul (A := (X : ℝ[X])) (B := 1 + X) hq
    ((natDegree_derivative_le p).trans (by lia) : p.derivative.natDegree ≤ n)
  rw [h2, add_comm, show (X - X ^ 2) * p.derivative = X * (1 - X) * p.derivative by ring,
    homogenizedSubstitution_succ hdeg] at hmul
  apply mul_left_cancel₀ hB
  linear_combination hmul - X * derivative_transport n hp

/-- **Euler step through the Möbius substitution.** For `deg p ≤ n`, the transform of
`(a + b t) p + t (1 - t) p'` is `(a + (a + b - n) u) Q + u (1 + u) Q'`, where `Q` is the
transform of `p` in ambient degree `n`. -/
theorem homogenizedSubstitution_eulerStep (n : ℕ) (a b : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    homogenizedSubstitution (n + 1) X (1 + X)
        ((C a + C b * X) * p + X * (1 - X) * p.derivative) =
      (C a + C (a + b - n) * X) * homogenizedSubstitution n X (1 + X) p +
        X * (1 + X) * (homogenizedSubstitution n X (1 + X) p).derivative := by
  have hp1 : p.natDegree ≤ n + 1 := hp.trans (Nat.le_succ n)
  have hXp : (X * p).natDegree ≤ n + 1 := natDegree_mul_le.trans (by rw [natDegree_X]; lia)
  have hE : (X * (1 - X) * p.derivative).natDegree ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
    · simp [derivative_of_natDegree_zero h0]
    · have h2 : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
      exact natDegree_mul_le.trans (by have := natDegree_derivative_le p; lia)
  have hlin : (C a + C b * X) * p = C a * p + C b * (X * p) := by ring
  have hA : ((C a + C b * X) * p).natDegree ≤ n + 1 := by
    rw [hlin]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp1)
      ((natDegree_C_mul_le _ _).trans hXp))
  rw [homogenizedSubstitution_add hA hE, eulerTerm_transport n hp, hlin,
    homogenizedSubstitution_add ((natDegree_C_mul_le _ _).trans hp1)
      ((natDegree_C_mul_le _ _).trans hXp),
    homogenizedSubstitution_C_mul _ hp1, homogenizedSubstitution_C_mul _ hXp,
    homogenizedSubstitution_succ hp, homogenizedSubstitution_X_mul hp]
  simp only [map_sub, map_add, map_natCast]
  ring

/-- The anchored Euler rows with boundary weight `1` are the Eulerian polynomials. -/
theorem EulerForcing.row_one_eq_generalizedEulerian (n : ℕ) :
    EulerForcing.row (fun _ => 1) n = generalizedEulerian 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [EulerForcing.row, ih, eulerInsertionStep_eq, generalizedEulerian_succ]
    simp only [sub_self, map_zero, add_zero, one_mul, C_1]
    ring

end RealRooted

namespace RealRooted.Applications.OEIS.A366159

/-- The Möbius transforms `F_{n+1} = (1 + t)^n A_{n+1}(t / (1 + t))` of the Eulerian polynomials
(the ordered Bell polynomials). -/
private def bellRow (n : ℕ) : ℝ[X] :=
  homogenizedSubstitution n X (1 + X) (generalizedEulerian 1 n)

private lemma bellRow_succ (n : ℕ) :
    bellRow (n + 1) = (1 + C 2 * X) * bellRow n + X * (1 + X) * (bellRow n).derivative := by
  have h := homogenizedSubstitution_eulerStep n 1 ((n : ℝ) + 1)
    (generalizedEulerian_natDegree 1 n).le
  have hE : generalizedEulerian 1 (n + 1) = (C 1 + C ((n : ℝ) + 1) * X) *
      generalizedEulerian 1 n + X * (1 - X) * (generalizedEulerian 1 n).derivative := by
    rw [generalizedEulerian_succ]
    simp only [C_1, one_mul]
  unfold bellRow
  rw [hE, h, C_1, show (1 : ℝ) + ((n : ℝ) + 1) - n = 2 by ring]

/-- **The OEIS rows of A366159**, as the Möbius transform `(1 + t)^n Q_n(t / (1 + t))` of the
Eulerian-variable rows `Q_n = A_{n+2}(u) - u^(n+1)`. -/
def row (n : ℕ) : ℝ[X] := homogenizedSubstitution n X (1 + X) (eulerianRow n)

/-- **The link between the OEIS rows and `Q_n`:** `R_n = (1 + t)^n Q_n(t / (1 + t))`, written
as the cleared Möbius substitution of `Q_n = A_{n+2}(u) - u^(n+1)`. -/
theorem row_eq_homogenizedSubstitution (n : ℕ) :
    row n = homogenizedSubstitution n X (1 + X)
      (generalizedEulerian 1 (n + 1) - X ^ (n + 1)) := by
  rw [row, eulerianRow]

/-- The rows are the top-deleted ordered Bell polynomials: `(1 + t) R_n = F_{n+2} - t^(n+1)`. -/
private lemma one_add_X_mul_row (n : ℕ) :
    (1 + X) * row n = bellRow (n + 1) - X ^ (n + 1) := by
  have hE := (generalizedEulerian_natDegree 1 (n + 1)).le
  have hP : (C (-1 : ℝ) * X ^ (n + 1)).natDegree ≤ n + 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  rw [row, ← homogenizedSubstitution_succ (natDegree_eulerianRow_le n), eulerianRow,
    sub_eq_add_neg, show -(X : ℝ[X]) ^ (n + 1) = C (-1) * X ^ (n + 1) by simp,
    homogenizedSubstitution_add hE hP, homogenizedSubstitution_C_mul_X_pow _ _ _ le_rfl, bellRow]
  simp [sub_eq_add_neg]

/-- **First-order recurrence of the A366159 rows:**
`R_{n+1} = (1 + 3t) R_n + t (1 + t) R_n' + (n + 2) t^(n+1)`. -/
theorem row_succ (n : ℕ) :
    row (n + 1) = (1 + C 3 * X) * row n + X * (1 + X) * (row n).derivative +
      C ((n : ℝ) + 2) * X ^ (n + 1) := by
  have hB : (1 + X : ℝ[X]) ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  have h1 := one_add_X_mul_row n
  have h2 := one_add_X_mul_row (n + 1)
  have hG : bellRow (n + 1) = (1 + X) * row n + X ^ (n + 1) := by rw [h1]; ring
  have hd := congrArg derivative hG
  simp only [derivative_mul, derivative_add, derivative_one, derivative_X, derivative_X_pow,
    zero_add, one_mul, add_tsub_cancel_right] at hd
  rw [bellRow_succ (n + 1)] at h2
  apply mul_left_cancel₀ hB
  rw [h2, hd, hG]
  simp only [map_add, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one, C_1]
  ring

/-- The first row is `1`. -/
theorem row_zero : row 0 = 1 := by
  have h : eulerianRow 0 = C 1 * X ^ 0 := by
    rw [eulerianRow, generalizedEulerian_succ, show generalizedEulerian 1 0 = 1 from rfl]
    norm_num
  rw [row, h, homogenizedSubstitution_C_mul_X_pow _ _ _ le_rfl]
  simp

/-- The second row is `1 + 5t`. -/
theorem row_one : row 1 = 1 + 5 * X := by
  rw [row_succ, row_zero, derivative_one]
  simp only [CharP.cast_eq_zero, zero_add, map_ofNat, mul_zero, add_zero, mul_one, pow_one]
  ring

/-- The third row is `1 + 13t + 23t^2`, matching the OEIS data. -/
theorem row_two : row 2 = 1 + 13 * X + 23 * X ^ 2 := by
  rw [row_succ, row_one, show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num]
  simp only [ derivative_add, derivative_one, derivative_mul, derivative_X,
    derivative_ofNat, map_ofNat]
  ring

/-- **The downstream two-step recurrence** of the A366159 rows, in the exact shape of the
OEIS proofs repository definition. -/
theorem row_succ_succ (n : ℕ) :
    row (n + 2) = (C 1 * X + C 1 * X ^ 2) * (row (n + 1)).derivative +
      (C ((1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X ^ 2 +
        C ((1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X ^ 3) * (row n).derivative +
      (C 1 + C ((1 / (-2 + -1 * (n : ℝ))) * (-9 + -4 * (n : ℝ))) * X) * row (n + 1) +
      (C ((1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X +
        C (3 * (1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X ^ 2) * row n := by
  have hn : (-2 + -1 * (n : ℝ)) ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    intro h
    linarith
  have hk : (n : ℝ) + 2 ≠ 0 := by positivity
  have hd : (1 : ℝ) / (-2 + -1 * (n : ℝ)) = -1 / ((n : ℝ) + 2) := by
    rw [div_eq_div_iff hn hk]
    ring
  set c : ℝ := (1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ)) with hc
  have e1 : (1 / (-2 + -1 * (n : ℝ))) * (-9 + -4 * (n : ℝ)) = 3 - c := by
    rw [hc, hd]
    field_simp
    ring
  have e2 : 3 * (1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ)) = 3 * c := by rw [hc]; ring
  have e3 : c * ((n : ℝ) + 2) = -((n : ℝ) + 3) := by
    rw [hc, hd]
    field_simp
    ring
  have hC : C c * C ((n : ℝ) + 2) = -C ((n : ℝ) + 3) := by
    rw [← map_mul, e3, map_neg]
  have h1 := row_succ n
  have h2 := row_succ (n + 1)
  rw [e1, e2]
  simp only [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring] at h2
  simp only [map_sub, map_mul, map_one, map_ofNat]
  simp only [map_ofNat] at h1 h2
  linear_combination h2 + C c * X * h1 + X ^ (n + 2) * hC

/-- Any sequence satisfying the downstream two-step recurrence with the OEIS seeds is the
Möbius transform of `Q_n`. -/
theorem row_eq_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1 + 5 * X)
    (hrec : ∀ n, P (n + 2) = (C 1 * X + C 1 * X ^ 2) * (P (n + 1)).derivative +
      (C ((1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X ^ 2 +
        C ((1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X ^ 3) * (P n).derivative +
      (C 1 + C ((1 / (-2 + -1 * (n : ℝ))) * (-9 + -4 * (n : ℝ))) * X) * P (n + 1) +
      (C ((1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X +
        C (3 * (1 / (-2 + -1 * (n : ℝ))) * (3 + (n : ℝ))) * X ^ 2) * P n) :
    ∀ n, P n = row n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [h0, row_zero]
  | one => rw [h1, row_one]
  | more n ih ih' => rw [hrec, ih, ih', row_succ_succ]

/-- The Eulerian-variable rows are nonzero: their constant term is `1`. -/
theorem eulerianRow_ne_zero (n : ℕ) : eulerianRow n ≠ 0 := by
  intro h
  have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) h
  simp [eulerianRow, coeff_X_pow] at h0

/-- The OEIS rows of A366159 split iff the Eulerian-variable rows `Q_n` do. -/
theorem row_splits_iff (n : ℕ) : (row n).Splits ↔ (eulerianRow n).Splits :=
  homogenizedSubstitution_X_one_add_X_splits_iff (eulerianRow_ne_zero n)
    (natDegree_eulerianRow_le n)

/-- **Real-rootedness of the OEIS rows of A366159, reduced to the critical-value estimate.**
The row `R_n` splits iff `A_{n+2}(ξ) ≥ 1` at every positive local maximum `ξ` of `A_{n+2}`. -/
theorem row_splits_iff_critical (n : ℕ) :
    (row n).Splits ↔ ∀ ξ, (generalizedEulerian 1 (n + 1)).derivative.IsRoot ξ →
      0 < (generalizedEulerian 1 (n + 1)).eval ξ →
        1 ≤ (generalizedEulerian 1 (n + 1)).eval ξ :=
  (row_splits_iff n).trans (eulerianRow_splits_iff_critical n)

/-- **The anchored Euler boundary case.** The reversal of `Q_n` is the deflated anchored Euler
row with boundary weight `1`, i.e. `(A_{n+2} - 1) / u`. -/
theorem reflect_eulerianRow (n : ℕ) :
    reflect n (eulerianRow n) = EulerForcing.deflatedRow (fun _ => 1) (n + 1) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  rw [X_mul_reflect_eulerianRow, ← EulerForcing.row_one_eq_generalizedEulerian,
    EulerForcing.row_eq_one_add_X_mul, C_1]
  ring

/-- `Q_n` splits iff the deflated anchored Euler row with boundary weight `1` does. -/
theorem eulerianRow_splits_iff_deflatedRow (n : ℕ) :
    (eulerianRow n).Splits ↔ (EulerForcing.deflatedRow (fun _ => 1) (n + 1)).Splits := by
  rw [← reflect_eulerianRow, splits_reflect_iff (natDegree_eulerianRow_le n)]

end RealRooted.Applications.OEIS.A366159

namespace RealRooted.Applications.OEIS.A157012

/-- The A157012 rows in the variable `u`: `Q_n = (1 + u)^n P_n(u / (1 + u))`. -/
def uRow (n : ℕ) : ℝ[X] := homogenizedSubstitution n X (1 + X) (row n)

/-- Unfolding of `uRow`: the cleared Möbius substitution `t = u / (1 + u)` of `P_n`. -/
theorem uRow_eq_homogenizedSubstitution (n : ℕ) :
    uRow n = homogenizedSubstitution n X (1 + X) (EulerForcing.row (fun _ => 2) n) := by
  rw [uRow, row]

/-- The first `u`-row is `1`. -/
theorem uRow_zero : uRow 0 = 1 := by
  rw [uRow, show row 0 = C 1 * X ^ 0 by simp [row, EulerForcing.row],
    homogenizedSubstitution_C_mul_X_pow _ _ _ le_rfl]
  simp

/-- **The A157012 recurrence in `u`** (#2515): with `θ = u d/du`,
`Q_{n+1} = [2 + 3u + (u + 1) θ] Q_n - (1 + u)^(n+1)`. -/
theorem uRow_succ (n : ℕ) :
    uRow (n + 1) = (C 2 + C 3 * X) * uRow n + (X + 1) * (X * (uRow n).derivative) -
      (1 + X) ^ (n + 1) := by
  have hp : (row n).natDegree ≤ n := (EulerForcing.row_degree_pos (fun _ => (2 : ℝ)) n).1.le
  have hS : ((C 2 + C ((n : ℝ) + 1) * X) * row n +
      X * (1 - X) * (row n).derivative).natDegree ≤ n + 1 := by
    rw [show (C 2 + C ((n : ℝ) + 1) * X) * row n + X * (1 - X) * (row n).derivative =
      levelStep n by rw [levelStep]; ring, levelStep_eq_eulerInsertionStep]
    exact (natDegree_eulerInsertionStep_le _ _ _).trans (by lia)
  have hrow : row (n + 1) = ((C 2 + C ((n : ℝ) + 1) * X) * row n +
      X * (1 - X) * (row n).derivative) + C (-1) * X ^ 0 := by
    rw [row_succ]
    simp
    ring
  rw [uRow, hrow, homogenizedSubstitution_add hS ((natDegree_C_mul_le _ _).trans (by simp)),
    homogenizedSubstitution_eulerStep n 2 ((n : ℝ) + 1) hp,
    homogenizedSubstitution_C_mul_X_pow _ _ _ (Nat.zero_le _),
    show (2 : ℝ) + ((n : ℝ) + 1) - n = 3 by ring, ← uRow]
  simp only [map_neg, map_one, pow_zero, mul_one, Nat.sub_zero]
  ring

/-- Every A157012 `u`-row is real-rooted. -/
theorem uRow_splits (n : ℕ) : (uRow n).Splits := by
  have hne : row n ≠ 0 := (EulerForcing.row_degree_pos _ n).2.ne_zero
  exact (homogenizedSubstitution_X_one_add_X_splits_iff hne
    (EulerForcing.row_degree_pos _ n).1.le).2 (row_splits n)

end RealRooted.Applications.OEIS.A157012
