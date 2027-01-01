module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.EffectiveBKW.ZeroCount
import RealRooted.RootCounting.SignChanges

/-!
# Exterior sign changes

An exterior sign witness adds one more open gap to an interior grid. The left-escape
corollary obtains that witness from positive leading coefficient and the degree law.
-/

public section

namespace RealRooted.EffectiveBKW

/-- An exterior point to the left closes one missing sign change. -/
theorem splits_nodup_of_left_sign {p : Polynomial ℝ} {K : ℕ}
    (hdegree : p.natDegree ≤ K + 1) (x : Fin (K + 1) → ℝ) (hx : StrictMono x)
    (hchange : ∀ i : Fin K, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    {a : ℝ} (ha : a < x 0) (hsign : p.eval a * p.eval (x 0) < 0) :
    p.Splits ∧ p.roots.Nodup :=
  (Polynomial.splits_nodup_roots_of_strict_sign_changes_cons hdegree x hx hchange ha
    hsign).2.imp_right And.left

/-- An exterior point to the right closes one missing sign change. -/
theorem splits_nodup_of_right_sign {p : Polynomial ℝ} {K : ℕ}
    (hdegree : p.natDegree ≤ K + 1) (x : Fin (K + 1) → ℝ) (hx : StrictMono x)
    (hchange : ∀ i : Fin K, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    {b : ℝ} (hb : x (Fin.last K) < b)
    (hsign : p.eval (x (Fin.last K)) * p.eval b < 0) :
    p.Splits ∧ p.roots.Nodup :=
  (Polynomial.splits_nodup_roots_of_strict_sign_changes_snoc hdegree x hx hchange hb
    hsign).2.imp_right And.left

/-- Positive leading coefficient and the degree law supply a missing leftmost
sign change at a finite point, yielding both splitting and simple roots. -/
theorem splits_nodup_of_sign_changes_with_leftEscape {p : Polynomial ℝ} {K : ℕ}
    (hdegree : p.natDegree = K + 1) (hlc : 0 < p.leadingCoeff)
    (x : Fin (K + 1) → ℝ) (hx : StrictMono x)
    (hfirst : (-1 : ℝ) ^ (K + 1) * p.eval (x 0) < 0)
    (hchange : ∀ i : Fin K, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.Splits ∧ p.roots.Nodup :=
  (splits_nodup_roots_of_sign_changes_of_left_escape hdegree hlc x hx hfirst
    hchange).imp_right And.left

/-- Decreasing alternating phase samples, positive leading coefficient, and the
opposite sign at the leftmost sample close one additional escaping root. -/
theorem splits_nodup_of_strictAnti_alternating_of_leftEscape {p : Polynomial ℝ}
    {K : ℕ} {L : ℤ} (hdegree : p.natDegree = K + 1) (hlc : 0 < p.leadingCoeff)
    (s : Fin (K + 1) → ℝ) (hs : StrictAnti s)
    (hsign : ∀ j, 0 < (-1 : ℝ) ^ (L + (j.val : ℤ)) * p.eval (s j))
    (hleft : (-1 : ℝ) ^ (K + 1) * p.eval (s (Fin.last K)) < 0) :
    p.Splits ∧ p.roots.Nodup := by
  apply splits_nodup_of_sign_changes_with_leftEscape hdegree hlc
    (fun i ↦ s i.rev) (fun _ _ hij ↦ hs (Fin.rev_strictAnti hij))
  · simpa using hleft
  · exact eval_mul_eval_rev_neg s hsign

/-- Positive leading coefficient supplies a positive far-right sign. Together with
a negative rightmost sample this closes one additional escaping root. -/
theorem splits_nodup_of_sign_changes_with_rightEscape {p : Polynomial ℝ} {K : ℕ}
    (hdegree : p.natDegree ≤ K + 1) (hlc : 0 < p.leadingCoeff)
    (x : Fin (K + 1) → ℝ) (hx : StrictMono x)
    (hlast : p.eval (x (Fin.last K)) < 0)
    (hchange : ∀ i : Fin K, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.Splits ∧ p.roots.Nodup :=
  (splits_nodup_roots_of_sign_changes_of_right_escape hdegree hlc x hx hlast
    hchange).imp_right And.left

end RealRooted.EffectiveBKW
