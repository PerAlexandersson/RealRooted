module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import RealRooted.LiuWang.SequenceCore
import RealRooted.LiuWang.Criterion
import RealRooted.EulerBidiagonal.GeneralRows

/-!
# Recurrences whose characteristic polynomial is a square

Let `P` satisfy the recurrence with characteristic polynomial `(z ^ 2 - p z + q) ^ 2`, where `p`
and `q` are linear in `X`, and let the generating function have a numerator of degree one.  Then
`P (n + 1) = c G (n + 1) + L G n` (`eq_squareCharKernel_of_rec`), where `L` is linear and
`G = squareCharKernel p q` is the Gegenbauer-type family of coefficients of
`1 / (1 - p z + q z ^ 2) ^ 2`, with `(n + 2) G (n + 2) = (n + 3) p G (n + 1) - (n + 4) q G n`.

The polynomial `q` may change sign.  Where it is negative, `p` does not vanish and all terms of
the recurrence have the same sign, so no row vanishes there
(`ne_zero_of_squareCharKernel_rec_of_neg`).  Hence `q` is nonnegative at every root, which is
what the Liu–Wang interlacing induction needs.  The main results are
`splits_of_squareChar_rec_of_pos` and its normalization `splits_of_squareChar_rec`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowSquareCharacteristic.lean`).
-/

public section

open Polynomial

namespace RealRooted

/-- Coefficients of `1 / (1 - p z + q z ^ 2) ^ 2`. -/
@[expose] noncomputable def squareCharKernel (p q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * p
  | n + 2 => C (((n : ℝ) + 3) / (n + 2)) * p * squareCharKernel p q (n + 1) -
      C (((n : ℝ) + 4) / (n + 2)) * q * squareCharKernel p q n

/-- A real sequence with the kernel recurrence at a point where `p ≠ 0` and `q < 0` has terms of
one sign, or of alternating signs, so it has no zero. -/
theorem ne_zero_of_squareCharKernel_rec_of_neg {g : ℕ → ℝ} {p q : ℝ} (h0 : g 0 = 1)
    (h1 : g 1 = 2 * p)
    (hg : ∀ n : ℕ, g (n + 2) = ((n : ℝ) + 3) / (n + 2) * p * g (n + 1) -
      ((n : ℝ) + 4) / (n + 2) * q * g n)
    (hp : p ≠ 0) (hq : q < 0) (n : ℕ) : g n ≠ 0 := by
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * p := by
    rcases lt_or_gt_of_ne hp with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have key : ∀ n, 0 < s ^ n * g n ∧ 0 < s ^ (n + 1) * g (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [h0], by rw [zero_add, pow_one, h1]; linarith⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : s ^ (n + 1 + 1) * g (n + 1 + 1) =
          ((n : ℝ) + 3) / (n + 2) * (s * p) * (s ^ (n + 1) * g (n + 1)) +
            ((n : ℝ) + 4) / (n + 2) * (-q) * (s * s) * (s ^ n * g n) := by
        rw [hg n]
        ring
      rw [hstep, hs]
      have hq' : 0 < -q := by linarith
      have := ih.1
      have := ih.2
      positivity
  intro h
  have := (key n).1
  rw [h, mul_zero] at this
  exact this.false

/-- For linear `p = p₁ X + p₀` and `q`, the `n`th kernel polynomial has degree at most `n` and
coefficient `(n + 1) p₁ ^ n` at `X ^ n`. -/
theorem natDegree_squareCharKernel_le {p0 p1 q0 q1 : ℝ} (n : ℕ) :
    (squareCharKernel (C p1 * X + C p0) (C q1 * X + C q0) n).natDegree ≤ n ∧
      (squareCharKernel (C p1 * X + C p0) (C q1 * X + C q0) n).coeff n =
        ((n : ℝ) + 1) * p1 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [squareCharKernel]
  | one =>
    constructor
    · simp only [squareCharKernel]
      compute_degree
    · simp only [squareCharKernel, coeff_ofNat_mul, coeff_add, coeff_C_mul, coeff_X_one,
        coeff_C_succ]
      norm_num
  | more n ih0 ih1 =>
    set G := squareCharKernel (C p1 * X + C p0) (C q1 * X + C q0)
    have hstep : G (n + 2) = C (((n : ℝ) + 3) / (n + 2)) * (C p1 * X + C p0) * G (n + 1) -
        C (((n : ℝ) + 4) / (n + 2)) * (C q1 * X + C q0) * G n := rfl
    have hz1 : (G (n + 1)).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    have hz2 : (G n).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    have hz3 : (G n).coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    refine ⟨?_, ?_⟩
    · rw [hstep]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have : (C (((n : ℝ) + 3) / (n + 2)) * (C p1 * X + C p0)).natDegree ≤ 1 := by
          compute_degree
        lia
      · refine natDegree_mul_le.trans ?_
        have : (C (((n : ℝ) + 4) / (n + 2)) * (C q1 * X + C q0)).natDegree ≤ 1 := by
          compute_degree
        lia
    · rw [hstep]
      simp only [coeff_sub, mul_assoc, coeff_C_mul, add_mul, coeff_add, coeff_X_mul, hz1, hz2,
        hz3, ih1.2]
      push_cast
      field_simp
      ring

/-- The kernel satisfies the recurrence with the squared characteristic polynomial. -/
theorem squareCharKernel_add_four (p q : ℝ[X]) (n : ℕ) :
    squareCharKernel p q (n + 4) = 2 * p * squareCharKernel p q (n + 3) -
      (p ^ 2 + 2 * q) * squareCharKernel p q (n + 2) +
      2 * p * q * squareCharKernel p q (n + 1) - q ^ 2 * squareCharKernel p q n := by
  apply Polynomial.funext
  intro x
  have h (m : ℕ) : (squareCharKernel p q (m + 2)).eval x =
      ((m : ℝ) + 3) / (m + 2) * p.eval x * (squareCharKernel p q (m + 1)).eval x -
        ((m : ℝ) + 4) / (m + 2) * q.eval x * (squareCharKernel p q m).eval x := by
    simp [squareCharKernel]
  have h2 := h n
  have h3 := h (n + 1)
  have h4 := h (n + 2)
  push_cast at h2 h3 h4
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat]
  rw [show n + 4 = n + 2 + 2 from rfl, h4, show n + 2 + 1 = n + 1 + 2 from rfl,
    show n + 3 = n + 1 + 2 from rfl, h3, show n + 1 + 1 = n + 2 from rfl, h2]
  field_simp
  ring

/-- Rows with the squared characteristic polynomial `(z ^ 2 - p z + q) ^ 2` and a numerator of
degree one are `c G (n + 1) + L G n` in terms of the kernel `G`. -/
theorem eq_squareCharKernel_of_rec {P : ℕ → ℝ[X]} {p q L : ℝ[X]} {c : ℝ}
    (h0 : P 0 = C c) (h1 : P 1 = 2 * C c * p + L)
    (h2 : P 2 = 2 * p * P 1 - (p ^ 2 + 2 * q) * P 0)
    (h3 : P 3 = 2 * p * P 2 - (p ^ 2 + 2 * q) * P 1 + 2 * p * q * P 0)
    (hP : ∀ n, P (n + 4) = 2 * p * P (n + 3) - (p ^ 2 + 2 * q) * P (n + 2) +
      2 * p * q * P (n + 1) - q ^ 2 * P n) (n : ℕ) :
    P (n + 1) = C c * squareCharKernel p q (n + 1) + L * squareCharKernel p q n := by
  have g2 : squareCharKernel p q 2 = 3 * p ^ 2 - 2 * q := by
    apply Polynomial.funext
    intro x
    simp [squareCharKernel]
    ring
  have g3 : squareCharKernel p q 3 = 4 * p ^ 3 - 6 * p * q := by
    apply Polynomial.funext
    intro x
    simp [squareCharKernel]
    ring
  have g4 : squareCharKernel p q 4 = 5 * p ^ 4 - 12 * p ^ 2 * q + 3 * q ^ 2 := by
    rw [squareCharKernel_add_four, g3, g2]
    simp only [squareCharKernel]
    ring
  have e1 : P 1 = C c * squareCharKernel p q 1 + L * squareCharKernel p q 0 := by
    rw [h1]
    simp only [squareCharKernel]
    ring
  have e2 : P 2 = C c * squareCharKernel p q 2 + L * squareCharKernel p q 1 := by
    rw [h2, h1, h0, g2]
    simp only [squareCharKernel]
    ring
  have e3 : P 3 = C c * squareCharKernel p q 3 + L * squareCharKernel p q 2 := by
    rw [h3, h2, h1, h0, g3, g2]
    ring
  have e4 : P 4 = C c * squareCharKernel p q 4 + L * squareCharKernel p q 3 := by
    rw [hP 0, h3, h2, h1, h0, g4, g3]
    ring
  have key : ∀ n, P (n + 1) = C c * squareCharKernel p q (n + 1) + L * squareCharKernel p q n ∧
      P (n + 2) = C c * squareCharKernel p q (n + 2) + L * squareCharKernel p q (n + 1) ∧
      P (n + 3) = C c * squareCharKernel p q (n + 3) + L * squareCharKernel p q (n + 2) ∧
      P (n + 4) = C c * squareCharKernel p q (n + 4) + L * squareCharKernel p q (n + 3) := by
    intro n
    induction n with
    | zero => exact ⟨e1, e2, e3, e4⟩
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
      rw [hP (n + 1), show n + 1 + 3 = n + 4 from rfl, show n + 1 + 2 = n + 3 from rfl,
        show n + 1 + 1 = n + 2 from rfl, ih.2.2.2, ih.2.2.1, ih.2.1, ih.1,
        squareCharKernel_add_four p q (n + 1), show n + 1 + 3 = n + 4 from rfl,
        show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl,
        squareCharKernel_add_four p q n]
      ring
  exact (key n).1

/-- Real-rootedness for a squared quadratic characteristic polynomial `(z ^ 2 - p z + q) ^ 2`
with `p = p₁ X + p₀`, `q = q₁ X + q₀`, in the case of positive leading coefficients: `c, p₁ > 0`,
`c p₁ ≤ a₁` and `p₀ q₁ ≤ p₁ q₀`. -/
theorem splits_of_squareChar_rec_of_pos {P : ℕ → ℝ[X]} {p q : ℝ[X]}
    (c a0 a1 p0 p1 q0 q1 : ℝ)
    (hp : p = C p1 * X + C p0) (hq : q = C q1 * X + C q0)
    (hc : 0 < c) (hp1 : 0 < p1) (ha : c * p1 ≤ a1) (hpq : p0 * q1 ≤ p1 * q0)
    (h0 : P 0 = C c) (h1 : P 1 = C a1 * X + C a0)
    (h2 : P 2 = 2 * p * P 1 - (p ^ 2 + 2 * q) * P 0)
    (h3 : P 3 = 2 * p * P 2 - (p ^ 2 + 2 * q) * P 1 + 2 * p * q * P 0)
    (hP : ∀ n, P (n + 4) = 2 * p * P (n + 3) - (p ^ 2 + 2 * q) * P (n + 2) +
      2 * p * q * P (n + 1) - q ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  set G := squareCharKernel p q with hG
  have hdeg : ∀ n, (G n).natDegree = n ∧ HasPosLeadingCoeff (G n) := by
    intro n
    have h := natDegree_squareCharKernel_le (p0 := p0) (p1 := p1) (q0 := q0) (q1 := q1) n
    rw [← hp, ← hq] at h
    have hpos : 0 < (G n).coeff n := by
      rw [h.2]
      positivity
    have hd : (G n).natDegree = n := le_antisymm h.1 (le_natDegree_of_ne_zero hpos.ne')
    exact ⟨hd, by rw [HasPosLeadingCoeff, leadingCoeff, hd]; exact hpos⟩
  have hroot : ∀ n x, (G n).IsRoot x → 0 ≤ q.eval x := by
    intro n x hx
    by_contra hneg
    rw [not_le] at hneg
    have hpx : p.eval x ≠ 0 := by
      intro hz
      rw [hp] at hz
      rw [hq] at hneg
      simp only [eval_add, eval_mul, eval_C, eval_X] at hz hneg
      have hneg' := mul_neg_of_pos_of_neg hp1 hneg
      have hz' : q1 * (p1 * x + p0) = 0 := by rw [hz, mul_zero]
      linarith
    refine ne_zero_of_squareCharKernel_rec_of_neg (g := fun n => (G n).eval x) (p := p.eval x)
      (q := q.eval x) ?_ ?_ (fun m => ?_) hpx hneg n hx
    · simp [hG, squareCharKernel]
    · simp [hG, squareCharKernel]
    · simp [hG, squareCharKernel]
  have hstep : ∀ n : ℕ, G (n + 2) = C (((n : ℝ) + 3) / (n + 2)) * p * G (n + 1) +
      -(C (((n : ℝ) + 4) / (n + 2)) * q) * G n := by
    intro n
    simp only [hG, squareCharKernel]
    ring
  have hlag : ∀ n x, (G (n + 1)).IsRoot x →
      (-(C (((n : ℝ) + 4) / (n + 2)) * q)).eval x ≤ 0 := by
    intro n x hx
    have := hroot _ x hx
    simp only [eval_neg, eval_mul, eval_C]
    have : 0 ≤ ((n : ℝ) + 4) / (n + 2) * q.eval x := by positivity
    linarith
  have hinter : ∀ n, StrictInterl (G n) (G (n + 1)) := by
    refine LiuWang.strictInterl_succ_of_recurrence_of_eval_nonpos ?_ (fun n => (hdeg n).2)
      hstep (fun n => by rw [(hdeg _).1, (hdeg _).1]; lia)
      (fun n => by rw [(hdeg _).1, (hdeg _).1]) hlag
    have h1' := (hdeg 1).1
    simpa [hG, squareCharKernel] using EulerBidiagonal.strictInterl_one_of_natDegree_eq_one
      (hdeg 1).2.ne_zero (Splits.of_natDegree_le_one h1'.le) h1'
  match n with
  | 0 =>
    rw [h0]
    exact Splits.C _
  | 1 =>
    rw [h1]
    exact Splits.of_natDegree_le_one (by compute_degree)
  | n + 2 =>
    have hsum := eq_squareCharKernel_of_rec (L := C a1 * X + C a0 - 2 * C c * p) h0
      (by rw [h1]; ring) h2 h3 hP (n + 1)
    have hform : P (n + 2) =
        (C c * (C (((n : ℝ) + 3) / (n + 2)) * p) + (C a1 * X + C a0 - 2 * C c * p)) *
            G (n + 1) +
          (C c * -(C (((n : ℝ) + 4) / (n + 2)) * q)) * G n := by
      rw [show n + 2 = n + 1 + 1 from rfl, hsum, show n + 1 + 1 = n + 2 from rfl, ← hG, hstep]
      ring
    have hz1 : (G (n + 1)).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [(hdeg _).1]; lia)
    have hz2 : (G n).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [(hdeg _).1]; lia)
    have hz3 : (G n).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [(hdeg _).1]; lia)
    have hcoeff : (P (n + 2)).coeff (n + 2) =
        (c * (((n : ℝ) + 3) / (n + 2)) * p1 + (a1 - 2 * c * p1)) *
          (G (n + 1)).coeff (n + 1) := by
      rw [hform, hp, hq]
      rw [show (C c * (C (((n : ℝ) + 3) / (n + 2)) * (C p1 * X + C p0)) +
            (C a1 * X + C a0 - 2 * C c * (C p1 * X + C p0))) =
          C (c * (((n : ℝ) + 3) / (n + 2)) * p1 + (a1 - 2 * c * p1)) * X +
            C (c * (((n : ℝ) + 3) / (n + 2)) * p0 + (a0 - 2 * c * p0)) by
          simp only [map_add, map_sub, map_mul, map_ofNat]; ring,
        show (C c * -(C (((n : ℝ) + 4) / (n + 2)) * (C q1 * X + C q0))) =
          C (-(c * (((n : ℝ) + 4) / (n + 2)) * q1)) * X +
            C (-(c * (((n : ℝ) + 4) / (n + 2)) * q0)) by
          simp only [map_neg, map_mul]; ring]
      simp only [coeff_add, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul, hz1, hz2, hz3]
      ring
    have hupper : (P (n + 2)).natDegree ≤ n + 2 := by
      rw [hform, hp, hq]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have : (C c * (C (((n : ℝ) + 3) / (n + 2)) * (C p1 * X + C p0)) +
            (C a1 * X + C a0 - 2 * C c * (C p1 * X + C p0))).natDegree ≤ 1 := by
          compute_degree
        rw [(hdeg _).1]
        lia
      · refine natDegree_mul_le.trans ?_
        have : (C c * -(C (((n : ℝ) + 4) / (n + 2)) * (C q1 * X + C q0))).natDegree ≤ 1 := by
          compute_degree
        rw [(hdeg _).1]
        lia
    have hfirst : 0 < c * (((n : ℝ) + 3) / (n + 2)) * p1 + (a1 - 2 * c * p1) := by
      have h : ((n : ℝ) + 3) / (n + 2) = 1 + 1 / (n + 2) := by
        field_simp
        ring
      have h' : 0 < c * p1 * (1 / ((n : ℝ) + 2)) := by positivity
      rw [h]
      nlinarith
    have hlead : 0 < (P (n + 2)).coeff (n + 2) := by
      rw [hcoeff]
      have h := (hdeg (n + 1)).2
      rw [HasPosLeadingCoeff, leadingCoeff, (hdeg _).1] at h
      exact mul_pos hfirst h
    have hnat : (P (n + 2)).natDegree = n + 2 :=
      le_antisymm hupper (le_natDegree_of_ne_zero hlead.ne')
    have hfinal := LiuWang.strictInterl_mul_add_mul_of_eval_nonpos (hinter n) (hdeg n).2
      (a := C c * (C (((n : ℝ) + 3) / (n + 2)) * p) + (C a1 * X + C a0 - 2 * C c * p))
      (b := C c * -(C (((n : ℝ) + 4) / (n + 2)) * q))
      (by rw [← hform, HasPosLeadingCoeff, leadingCoeff, hnat]; exact hlead)
      (by rw [← hform, hnat, (hdeg _).1]; lia)
      (by rw [← hform, hnat, (hdeg _).1])
      (fun x hx => by
        have := hlag n x hx
        rw [eval_mul, eval_C]
        exact mul_nonpos_of_nonneg_of_nonpos hc.le this)
    rw [← hform] at hfinal
    exact hfinal.2.1.2

/-- Real-rootedness for a squared quadratic characteristic polynomial `(z ^ 2 - p z + q) ^ 2`
with `p = p₁ X + p₀`, `q = q₁ X + q₀` and `c, p₁ ≠ 0`.  The numerator condition
`1 ≤ a₁ / (c p₁)` compares the leading coefficient of the second row with that of `c p`. -/
theorem splits_of_squareChar_rec {P : ℕ → ℝ[X]} {p q : ℝ[X]} (c a0 a1 p0 p1 q0 q1 : ℝ)
    (hp : p = C p1 * X + C p0) (hq : q = C q1 * X + C q0)
    (hc : c ≠ 0) (hp1 : p1 ≠ 0) (ha : 1 ≤ a1 / (c * p1)) (hpq : p0 * q1 / p1 ≤ q0)
    (h0 : P 0 = C c) (h1 : P 1 = C a1 * X + C a0)
    (h2 : P 2 = 2 * p * P 1 - (p ^ 2 + 2 * q) * P 0)
    (h3 : P 3 = 2 * p * P 2 - (p ^ 2 + 2 * q) * P 1 + 2 * p * q * P 0)
    (hP : ∀ n, P (n + 4) = 2 * p * P (n + 3) - (p ^ 2 + 2 * q) * P (n + 2) +
      2 * p * q * P (n + 1) - q ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  let R : ℕ → ℝ[X] := fun n => C c⁻¹ * (P n).comp (C p1⁻¹ * X)
  have hR : ∀ n, (R n).Splits := by
    refine splits_of_squareChar_rec_of_pos (p := p.comp (C p1⁻¹ * X))
      (q := q.comp (C p1⁻¹ * X)) 1 (a0 / c) (a1 / (c * p1)) p0 1 q0 (q1 / p1) ?_ ?_ one_pos
      one_pos (by simpa using ha) (by rw [one_mul, ← mul_div_assoc]; exact hpq) ?_ ?_ ?_ ?_
      (fun n => ?_)
    · apply Polynomial.funext
      intro x
      simp [hp, hp1]
    · apply Polynomial.funext
      intro x
      simp [hq]
      ring
    · simp only [R, h0, C_comp, ← C_mul, inv_mul_cancel₀ hc]
    · apply Polynomial.funext
      intro x
      simp [R, h1]
      field_simp
    · simp only [R, h2, sub_comp, mul_comp, add_comp, pow_comp, ofNat_comp]
      ring
    · simp only [R, h3, sub_comp, mul_comp, add_comp, pow_comp, ofNat_comp]
      ring
    · simp only [R, hP n, sub_comp, mul_comp, add_comp, pow_comp, ofNat_comp]
      ring
  have hback : P n = C c * (R n).comp (C p1 * X) := by
    apply Polynomial.funext
    intro x
    simp only [R, eval_mul, eval_C, eval_comp, eval_X]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← mul_assoc, inv_mul_cancel₀ hp1, one_mul]
  rw [hback]
  exact ((hR n).comp_of_natDegree_le_one (by compute_degree)).C_mul _

end RealRooted
