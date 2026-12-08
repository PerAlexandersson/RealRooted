module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
import RealRooted.RootCounting.SignChanges
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Tactic

/-!
# Simple negative roots from phase signs

The root-counting step of the cubic perturbation criterion, using the existing
sign-change and leading-term endpoint APIs.
-/

public section

namespace RealRooted.CubicRecurrence

open Polynomial

private theorem opposite_signs {a b : ℝ} {k : ℕ}
    (ha : 0 < (-1 : ℝ) ^ k * a) (hb : 0 < (-1 : ℝ) ^ (k + 1) * b) :
    a * b < 0 := by
  rcases neg_one_pow_eq_or ℝ k with h | h <;>
    simp only [pow_succ, h, one_mul, neg_one_mul] at ha hb <;> nlinarith

private theorem roots_of_ordered_signs {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree = n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.Splits ∧ p.roots.Nodup ∧ ∀ z ∈ p.roots, z < 0 := by
  have h := splits_nodup_roots_of_strict_sign_changes hp hdegree.le x hx hsign
  exact ⟨h.2.1, h.2.2.1, fun z hz => (h.2.2.2 z hz).2.trans_le (hneg _)⟩

/-- Alternating signs at decreasing nonpositive points, starting with a positive
value, give exactly `n` simple negative roots; the leading term supplies the last interval. -/
theorem roots_of_phase_signs {p : ℝ[X]} {n : ℕ} (hn : 0 < n)
    (hdegree : p.natDegree = n) (hlc : 0 < p.leadingCoeff)
    (x : Fin n → ℝ) (hx : StrictAnti x) (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (i : ℕ) * p.eval (x i)) :
    p.Splits ∧ p.roots.Nodup ∧ ∀ z ∈ p.roots, z < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  let n := m + 1
  have hp : p ≠ 0 := by intro h; simp [h] at hlc
  obtain ⟨R, hRlt, hRsign⟩ := exists_left_endpoint_sign hdegree hlc (x (Fin.last m))
  let r : Fin (n + 1) → ℝ := Fin.cases R (fun i => x i.rev)
  have hr0 : r 0 = R := rfl
  have hrsucc (i : Fin n) : r i.succ = x i.rev := rfl
  have hr : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    cases i using Fin.cases with
    | zero =>
        simpa only [r, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ,
          Fin.rev_zero] using hRlt
    | succ i =>
        simpa only [r, Fin.castSucc_succ, Fin.cases_succ] using
          hx (Fin.rev_lt_rev.mpr i.castSucc_lt_succ)
  apply roots_of_ordered_signs hp hdegree r hr
  · intro i
    cases i using Fin.cases with
    | zero => exact hRlt.le.trans (hneg _)
    | succ i => exact hneg _
  · intro i
    cases i using Fin.cases with
    | zero =>
        have hlast := hsign (Fin.last m)
        have hs := opposite_signs hlast hRsign
        simpa only [r, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ,
          Fin.rev_zero, mul_comm] using hs
    | succ i =>
        have h₁ := hsign i.succ.rev
        have h₂ := hsign i.castSucc.rev
        have he : (i.castSucc.rev : ℕ) = (i.succ.rev : ℕ) + 1 := by
          simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
          lia
        rw [he] at h₂
        simpa only [r, Fin.castSucc_succ, Fin.cases_succ, mul_comm] using
          opposite_signs h₁ h₂

end RealRooted.CubicRecurrence
