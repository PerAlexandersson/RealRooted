module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import RealRooted.Recurrence.CubicTransition
import RealRooted.Recurrence.PFTripleMatrix

/-!
# Ordered Pólya-frequency triples with a varying scale

For `P (n + 3) = (a n + b n Y) P (n + 2) + e n Y P (n + 1) + d n Y² P n` with `Y = X - r`, the rows
`P (n + 1)`, `P (n + 1) + κ n Y P n` and `P (n + 2)` form an ordered Pólya-frequency triple in
`Y` whenever `a n κ (n + 1) κ n + d n ≤ e n κ n`.  Each step is the matrix step
`PreservesScaledPFTriple.of_nonneg` at the scale `κ (n + 1)`.  Compared with
`isOrderedPFTriple_of_recurrence_scaled`, the scale may depend on the row, the recurrence is
centred at an arbitrary point `r`, and the first three rows are general up to the displayed
identities (`splits_of_recurrence_varying_scale`).  More generally, the conditions are only
needed from a row `t` on, starting from an explicit ordered triple at that row
(`splits_of_ordered_triple_tail`).  The two-term analogue starts from an interlacing pair of
Pólya-frequency rows (`splits_of_ordered_pair_tail`).

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowOrderedTriple.lean`).
-/

public section

open Polynomial

namespace RealRooted

/-- One step of the triple for a recurrence in the variable `X`. -/
private theorem step {Q : ℕ → ℝ[X]} {a b e d k k' : ℝ} {n : ℕ}
    (hrec : Q (n + 3) = (C a + C b * X) * Q (n + 2) + C e * X * Q (n + 1) + C d * X ^ 2 * Q n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : 0 < k) (hk' : 0 < k')
    (hq : a * k' * k + d ≤ e * k)
    (ih : IsOrderedPFTriple (Q (n + 1)) (Q (n + 1) + C k * (X * Q n)) (Q (n + 2))) :
    IsOrderedPFTriple (Q (n + 2)) (Q (n + 2) + C k' * (X * Q (n + 1))) (Q (n + 3)) := by
  have h := PreservesScaledPFTriple.of_nonneg (l := k') (c := e - d / k)
    (d := d / k) hk' ha hb (div_nonneg hd hk.le)
    (by
      rw [le_sub_iff_add_le, ← sub_nonneg]
      have : 0 ≤ (e * k - (a * k' * k + d)) / k := div_nonneg (by linarith) hk.le
      convert this using 1
      field_simp) _ _ _ ih
  convert h using 1
  rw [hrec, C_sub]
  have hc : (C (d / k) * C k : ℝ[X]) = C d := by rw [← C_mul, div_mul_cancel₀ _ hk.ne']
  linear_combination (-(X ^ 2 * Q n)) * hc

private theorem splits_of_centered {p : ℝ[X]} {r : ℝ} (h : (p.comp (X + C r)).Splits) :
    p.Splits := by
  have : p = (p.comp (X + C r)).comp (X - C r) := by
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [this]
  exact h.comp_X_sub_C r

/-- **Ordered triple from a later row.** For
`P (n + t + 3) = (a n + b n Y) P (n + t + 2) + e n Y P (n + t + 1) + d n Y² P (n + t)` with
`Y = X - r`, suppose that the rows below `t + 1` split and that, after centring at `r`, the rows
`P (t + 1)`, `P (t + 1) + κ 0 Y P t` and `P (t + 2)` form an ordered Pólya-frequency triple.
If `a n κ (n + 1) κ n + d n ≤ e n κ n` for all `n`, then every row splits.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowOrderedTriple.lean`). -/
theorem splits_of_ordered_triple_tail {P : ℕ → ℝ[X]} {r : ℝ} {a b e d κ : ℕ → ℝ} (t : ℕ)
    {p u q s : ℝ[X]}
    (hrec : ∀ n, P (n + t + 3) = (C (a n) + C (b n) * (X - C r)) * P (n + t + 2) +
      C (e n) * (X - C r) * P (n + t + 1) + C (d n) * (X - C r) ^ 2 * P (n + t))
    (hp : (P t).comp (X + C r) = p) (hq' : (P (t + 1)).comp (X + C r) = q)
    (hs : (P (t + 2)).comp (X + C r) = s) (hu : u = q + C (κ 0) * (X * p))
    (start : IsOrderedPFTriple q u s) (hinit : ∀ n < t + 1, (P n).Splits)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 ≤ d n)
    (hκ : ∀ n, 0 < κ n) (hq : ∀ n, a n * κ (n + 1) * κ n + d n ≤ e n * κ n) (n : ℕ) :
    (P n).Splits := by
  let Q : ℕ → ℝ[X] := fun n => (P (n + t)).comp (X + C r)
  have hrec' (n) : Q (n + 3) = (C (a n) + C (b n) * X) * Q (n + 2) +
      C (e n) * X * Q (n + 1) + C (d n) * X ^ 2 * Q n := by
    simp only [Q, show n + 3 + t = n + t + 3 by lia, show n + 2 + t = n + t + 2 by lia,
      show n + 1 + t = n + t + 1 by lia, hrec, add_comp, mul_comp, C_comp, sub_comp, X_comp,
      pow_comp, add_sub_cancel_right]
  have all (n) :
      IsOrderedPFTriple (Q (n + 1)) (Q (n + 1) + C (κ n) * (X * Q n)) (Q (n + 2)) := by
    induction n with
    | zero =>
      have h0 : Q 0 = p := by simpa only [Q, Nat.zero_add] using hp
      have h1 : Q 1 = q := by simpa only [Q, Nat.add_comm 1 t] using hq'
      have h2 : Q 2 = s := by simpa only [Q, Nat.add_comm 2 t] using hs
      simpa only [Nat.zero_add, h0, h1, h2, ← hu] using start
    | succ n ih => exact step (hrec' n) (ha n) (hb n) (hd n) (hκ n) (hκ (n + 1)) (hq n) ih
  rcases Nat.lt_or_ge n (t + 1) with h | h
  · exact hinit n h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine splits_of_centered (r := r) ?_
  simpa only [Q, show m + 1 + t = t + 1 + m by lia] using (all m).1.splits

/-- **Ordered pair from a later row.** For
`P (n + t + 2) = (a n + b n Y) P (n + t + 1) + e n Y P (n + t)` with `Y = X - r` and
nonnegative `a, b, e`, suppose that the rows below `t` split and that, after centring at `r`,
`P t` and `P (t + 1)` are Pólya-frequency polynomials with `P t` interlacing `P (t + 1)`.
Then every row splits.  Zero coefficients are allowed.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowOrderedTriple.lean`). -/
theorem splits_of_ordered_pair_tail {P : ℕ → ℝ[X]} {r : ℝ} {a b e : ℕ → ℝ} (t : ℕ)
    {p q : ℝ[X]}
    (hrec : ∀ n, P (n + t + 2) = (C (a n) + C (b n) * (X - C r)) * P (n + t + 1) +
      C (e n) * (X - C r) * P (n + t))
    (hp : (P t).comp (X + C r) = p) (hq : (P (t + 1)).comp (X + C r) = q)
    (hpPF : IsPFPolynomial p) (hqPF : IsPFPolynomial q) (hpq : Interl p q)
    (hinit : ∀ n < t, (P n).Splits)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (he : ∀ n, 0 ≤ e n) (n : ℕ) : (P n).Splits := by
  let Q : ℕ → ℝ[X] := fun n => (P (n + t)).comp (X + C r)
  have hrec' (n) : Q (n + 2) = (C (a n) + C (b n) * X) * Q (n + 1) + C (e n) * X * Q n := by
    simp only [Q, show n + 2 + t = n + t + 2 by lia, show n + 1 + t = n + t + 1 by lia, hrec,
      add_comp, mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right]
  -- A pair is the ordered triple whose first two members agree.
  have all (n) : IsOrderedPFTriple (Q n) (Q n) (Q (n + 1)) := by
    induction n with
    | zero =>
      have h0 : Q 0 = p := by simpa only [Q, Nat.zero_add] using hp
      have h1 : Q 1 = q := by simpa only [Q, Nat.add_comm 1 t] using hq
      rw [Nat.zero_add, h0, h1]
      exact ⟨hpPF, hpPF, hqPF, hpPF.interl_self, hpq, hpq⟩
    | succ n ih =>
      obtain ⟨h0, -, h1, -, h01, -⟩ := ih
      have hX : Interl (Q (n + 1)) (X * Q n) :=
        interl_mul_X_of_interl h01 h0.hasNonnegCoeffs h1.hasNonnegCoeffs
      have hself : Interl (Q (n + 1)) (X * Q (n + 1)) :=
        interl_mul_X_of_interl h1.interl_self h1.hasNonnegCoeffs h1.hasNonnegCoeffs
      have first := interl_nonneg_combo_right_of_common_left_of_nonneg h1.interl_self hself
        h1.hasNonnegCoeffs h1.X_mul.hasNonnegCoeffs (ha n) (hb n)
      have hfirst := (hasNonnegCoeffs_C_mul (ha n) h1.hasNonnegCoeffs).add
        (hasNonnegCoeffs_C_mul (hb n) h1.X_mul.hasNonnegCoeffs)
      have hlast := hasNonnegCoeffs_C_mul (he n) h0.X_mul.hasNonnegCoeffs
      have total := interl_add_right_of_common_left_of_nonneg first
        (hX.C_mul_right_of_nonneg (he n)) hfirst hlast
      have hsum : C (a n) * Q (n + 1) + C (b n) * (X * Q (n + 1)) + C (e n) * (X * Q n) =
          Q (n + 2) := by rw [hrec']; ring
      rw [hsum] at total
      have hPF : IsPFPolynomial (Q (n + 2)) := by
        rcases eq_or_ne (Q (n + 1)) 0 with hzero | hne
        · rw [hrec', hzero, mul_zero, zero_add, mul_assoc]
          exact (IsPFPolynomial.of_C_nonneg (he n)).mul h0.X_mul
        · refine IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits (hsum ▸ hfirst.add hlast) ?_
          rcases total with h | h | h
          · exact absurd h hne
          · exact Or.inl h
          · exact Or.inr h.2.1.2
      exact ⟨h1, h1, hPF, h1.interl_self, total, total⟩
  rcases Nat.lt_or_ge n t with h | h
  · exact hinit n h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine splits_of_centered (r := r) ?_
  simpa only [Q, Nat.add_comm m t] using (all m).1.splits

/-- Three-term lag recurrences whose older coefficients vanish to orders one and two at `r`
have real-rooted rows.  The scale `κ` may depend on the row.  The first rows are arbitrary up to
the displayed identities, which determine `a₀, b₀, a₁, b₁, e₁`. -/
theorem splits_of_recurrence_varying_scale {P : ℕ → ℝ[X]} {r p a₀ b₀ a₁ b₁ e₁ : ℝ}
    {a b e d κ : ℕ → ℝ}
    (hrec : ∀ n, P (n + 3) = (C (a n) + C (b n) * (X - C r)) * P (n + 2) +
      C (e n) * (X - C r) * P (n + 1) + C (d n) * (X - C r) ^ 2 * P n)
    (h0 : P 0 = C p) (h1 : P 1 = (C a₀ + C b₀ * (X - C r)) * C p)
    (h2 : P 2 = (C a₁ + C b₁ * (X - C r)) * P 1 + C e₁ * (X - C r) * C p)
    (hp : 0 ≤ p) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (he₁ : a₁ * κ 0 ≤ e₁) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 ≤ d n)
    (hκ : ∀ n, 0 < κ n) (hq : ∀ n, a n * κ (n + 1) * κ n + d n ≤ e n * κ n) (n : ℕ) :
    (P n).Splits := by
  let Q : ℕ → ℝ[X] := fun n => (P n).comp (X + C r)
  have h0' : Q 0 = C p := by simp only [Q, h0, C_comp]
  have h1' : Q 1 = (C a₀ + C b₀ * X) * C p := by
    simp only [Q, h1, add_comp, mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right]
  have h2' : Q 2 = (C a₁ + C b₁ * X) * Q 1 + C e₁ * X * Q 0 := by
    simp only [Q, h0, h2, add_comp, mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right]
  have start : IsOrderedPFTriple (0 : ℝ[X]) 0 (Q 0) := by
    rw [h0']
    exact ⟨IsPFPolynomial.zero, IsPFPolynomial.zero, IsPFPolynomial.of_C_nonneg hp,
      interl_zero_left _, interl_zero_left _, interl_zero_left _⟩
  have first : IsOrderedPFTriple (Q 0) (Q 0) (Q 1) := by
    have h := PreservesScaledPFTriple.of_nonneg (l := 1) (c := a₀) (d := 0) one_pos ha₀ hb₀
      le_rfl (by simp) _ _ _ start
    convert h using 1
    · simp
    · rw [h1', h0']
      simp
  have second : IsOrderedPFTriple (Q 1) (Q 1 + C (κ 0) * (X * Q 0)) (Q 2) := by
    have h := PreservesScaledPFTriple.of_nonneg (l := κ 0) (c := e₁) (d := 0) (hκ 0) ha₁ hb₁
      le_rfl he₁ _ _ _ first
    convert h using 1
    rw [h2']
    simp only [C_0]
    ring
  refine splits_of_ordered_triple_tail 0 hrec rfl rfl rfl rfl second (fun n hn => ?_) ha hb hd hκ
    hq n
  rw [Nat.lt_one_iff.mp hn, h0]
  exact Splits.C p

end RealRooted
