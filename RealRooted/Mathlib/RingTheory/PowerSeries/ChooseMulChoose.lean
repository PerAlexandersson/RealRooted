/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# The double hockey-stick identity

For all `k` and `l`, as formal power series,
`(∑_s C(s+k, k) C(s+l, l) X^s) (1 - X)^(k+l+1) = ∑_i C(k, i) C(l, i) X^i`
(`PowerSeries.mk_choose_mul_choose_mul_one_sub_pow`). The case `k = l` is the double
hockey-stick identity `∑_s C(s+k, k)^2 t^s = B_k(t)/(1-t)^(2k+1)` with
`B_k(t) = ∑_i C(k, i)^2 t^i` (Ferroni, Lemma A.3), used for the wheel end of Cao–Fu,
*Real-rooted Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*,
arXiv:2610.40496v1 (RealRooted issue #2189); see `PowerSeries.mk_choose_sq_mul_one_sub_pow`.

The proof is a double induction on `k` and `l`. Pascal's rule in both binomials gives
`E(k+1, l+1, s) + E(k, l, s) = E(k, l+1, s) + E(k+1, l, s) + E(k+1, l+1, s-1)` for
`E(k, l, s) = C(s+k, k) C(s+l, l)`, and the numerators satisfy the matching recurrence.
-/

public section

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- The series `∑_s C(s+k, k) C(s+l, l) X^s`. -/
private def chooseMulChoose (k l : ℕ) : R⟦X⟧ :=
  mk fun s => ((s + k).choose k * (s + l).choose l : R)

/-- The numerator `∑_i C(k, i) C(l, i) X^i`. -/
private def chooseMulChooseNum (k l : ℕ) : R⟦X⟧ :=
  mk fun i => (k.choose i * l.choose i : R)

/-- The negative power `(1 - X)^(-(d+1))`, with the binomial in the order used here. -/
private theorem mk_choose_mul_one_sub_pow (d : ℕ) :
    (mk fun s => ((s + d).choose d : R)) * (1 - X) ^ (d + 1) = 1 := by
  convert mk_add_choose_mul_one_sub_pow_eq_one R d using 3
  funext s
  rw [add_comm]

/-- Pascal's rule in both binomial coefficients of `E(k, l, s) = C(s+k, k) C(s+l, l)`. -/
private theorem chooseMulChoose_rec (k l : ℕ) :
    chooseMulChoose R (k + 1) (l + 1) + chooseMulChoose R k l =
      chooseMulChoose R k (l + 1) + chooseMulChoose R (k + 1) l +
        X * chooseMulChoose R (k + 1) (l + 1) := by
  ext s
  cases s with
  | zero => simp [chooseMulChoose]
  | succ s =>
    simp only [chooseMulChoose, map_add, coeff_mk, coeff_succ_X_mul]
    rw [show s + 1 + (k + 1) = (s + 1 + k) + 1 by ring,
      show s + 1 + (l + 1) = (s + 1 + l) + 1 by ring, Nat.choose_succ_succ',
      Nat.choose_succ_succ', show s + (k + 1) = s + 1 + k by ring,
      show s + (l + 1) = s + 1 + l by ring]
    push_cast
    ring

/-- The recurrence of the numerators matching `chooseMulChoose_rec`. -/
private theorem chooseMulChooseNum_rec (k l : ℕ) :
    chooseMulChooseNum R (k + 1) (l + 1) + chooseMulChooseNum R k l =
      chooseMulChooseNum R k (l + 1) + chooseMulChooseNum R (k + 1) l +
        X * chooseMulChooseNum R k l := by
  ext i
  cases i with
  | zero => simp [chooseMulChooseNum]
  | succ i =>
    simp only [chooseMulChooseNum, map_add, coeff_mk, coeff_succ_X_mul,
      Nat.choose_succ_succ']
    push_cast
    ring

/-- The series in the case `k = 0`. -/
private theorem chooseMulChoose_zero_left (l : ℕ) :
    chooseMulChoose R 0 l * (1 - X) ^ (0 + l + 1) = chooseMulChooseNum R 0 l := by
  have h : chooseMulChooseNum R 0 l = 1 := by
    ext i
    cases i <;> simp [chooseMulChooseNum, coeff_one]
  rw [h]
  simpa [chooseMulChoose] using mk_choose_mul_one_sub_pow R l

/-- The series in the case `l = 0`. -/
private theorem chooseMulChoose_zero_right (k : ℕ) :
    chooseMulChoose R k 0 * (1 - X) ^ (k + 0 + 1) = chooseMulChooseNum R k 0 := by
  have h : chooseMulChooseNum R k 0 = 1 := by
    ext i
    cases i <;> simp [chooseMulChooseNum, coeff_one]
  rw [h]
  simpa [chooseMulChoose] using mk_choose_mul_one_sub_pow R k

/-- The two-parameter double hockey-stick identity:
`(∑_s C(s+k, k) C(s+l, l) X^s) (1 - X)^(k+l+1) = ∑_i C(k, i) C(l, i) X^i`. -/
theorem mk_choose_mul_choose_mul_one_sub_pow (k l : ℕ) :
    (mk fun s => ((s + k).choose k * (s + l).choose l : R)) * (1 - X) ^ (k + l + 1) =
      mk fun i => (k.choose i * l.choose i : R) := by
  change chooseMulChoose R k l * _ = chooseMulChooseNum R k l
  induction k generalizing l with
  | zero => exact chooseMulChoose_zero_left R l
  | succ k ihk =>
    induction l with
    | zero => exact chooseMulChoose_zero_right R (k + 1)
    | succ l ihl =>
      linear_combination (1 - X) ^ (k + l + 2) * chooseMulChoose_rec R k l + ihk (l + 1) +
        ihl - (1 - X) * ihk l - chooseMulChooseNum_rec R k l

/-- The double hockey-stick identity (Ferroni, Lemma A.3):
`(∑_s C(s+k, k)^2 X^s) (1 - X)^(2k+1) = ∑_i C(k, i)^2 X^i`. -/
theorem mk_choose_sq_mul_one_sub_pow (k : ℕ) :
    (mk fun s => ((s + k).choose k : R) ^ 2) * (1 - X) ^ (2 * k + 1) =
      mk fun i => (k.choose i : R) ^ 2 := by
  simpa only [← sq, two_mul] using mk_choose_mul_choose_mul_one_sub_pow R k k

end PowerSeries
