module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Polynomial.Basic
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges

/-!
# Splitness from sign changes

Criteria proving that a real polynomial splits from alternating signs at an
ordered family of test points. The finite-grid kernel is
`RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges`; here a positive leading
coefficient supplies one more sign change beyond the left or right end of the grid.
-/

public section

open Polynomial
open Filter Asymptotics

noncomputable section

namespace RealRooted

theorem splits_of_strict_sign_changes {p : ℝ[X]} {rs : List ℝ}
    (hp : p ≠ 0)
    (hrs : rs.Pairwise (· < ·))
    (hlen : rs.length = p.natDegree + 1)
    (hsign :
      ∀ (pre : List ℝ) {r₁ r₂ : ℝ} {rest : List ℝ},
        rs = pre ++ r₁ :: r₂ :: rest →
        p.eval r₁ * p.eval r₂ < 0) :
    p.Splits := by
  obtain ⟨us, hus_len, _, hus_roots, hus_strict⟩ :=
    RealRooted.exists_roots_strictly_interlacing_of_consecutive_signs
      (F := p) (hrs.imp le_of_lt) hsign
  exact (coe_eq_roots_of_pairwise_lt hp hus_strict hus_roots (by lia)).2.1

/-- Finite-index form of `splits_of_strict_sign_changes`. -/
theorem splits_of_strict_sign_changes_fin {p : ℝ[X]} {d : ℕ}
    (hp : p ≠ 0)
    (hdegree : p.natDegree = d)
    (r : Fin (d + 1) → ℝ)
    (hr : ∀ i j, i < j → r i < r j)
    (hsign :
      ∀ i : Fin d,
        p.eval (r i.castSucc) * p.eval (r i.succ) < 0) :
    p.Splits :=
  (Polynomial.splits_nodup_roots_of_strict_sign_changes hp hdegree.le r (fun _ _ h => hr _ _ h)
    hsign).2.1

/-- A positive-leading degree-`d` polynomial has the sign `(-1)^d`
sufficiently far to the left. -/
theorem exists_left_endpoint_sign {p : ℝ[X]} {d : ℕ}
    (hdeg : p.natDegree = d) (hlc : 0 < p.leadingCoeff)
    (a : ℝ) :
    ∃ R < a, 0 < (-1 : ℝ) ^ d * p.eval R := by
  have hev := ((Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ (-1 : ℝ) ^ d)).mul
    p.isEquivalent_atBot_lead).eventually_pos
    (by
      filter_upwards [eventually_lt_atBot 0] with x hx
      simp only [Pi.mul_apply, hdeg, mul_left_comm _ p.leadingCoeff, ← neg_pow]
      simpa using mul_pos hlc (pow_pos (neg_pos.2 hx) d))
  obtain ⟨R, hRa, hR⟩ := ((eventually_lt_atBot a).and hev).exists
  exact ⟨R, hRa, hR⟩

/-- A positive-leading polynomial of degree `n + 1` has simple real roots, all left of the
grid's last point, if it strictly alternates on an increasing grid of `n + 1` points and its
first grid value has the sign opposite to its far-left sign `(-1) ^ (n + 1)`. -/
theorem splits_nodup_roots_of_sign_changes_of_left_escape {p : ℝ[X]} {n : ℕ}
    (hdegree : p.natDegree = n + 1) (hlc : 0 < p.leadingCoeff)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hfirst : (-1 : ℝ) ^ (n + 1) * p.eval (x 0) < 0)
    (hchange : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.Splits ∧ p.roots.Nodup ∧ ∀ z ∈ p.roots, z < x (Fin.last n) := by
  obtain ⟨a, ha, hsign⟩ := exists_left_endpoint_sign hdegree hlc (x 0)
  have hprod := mul_neg_of_pos_of_neg hsign hfirst
  obtain ⟨-, h⟩ := Polynomial.splits_nodup_roots_of_strict_sign_changes_cons hdegree.le x hx
    hchange ha (by rcases neg_one_pow_eq_or ℝ (n + 1) with h | h <;> rw [h] at hprod <;> linarith)
  exact ⟨h.1, h.2.1, fun z hz => (h.2.2 z hz).2⟩

/-- A positive-leading polynomial of degree at most `n + 1` has simple real roots, all right
of the grid's first point, if it strictly alternates on an increasing grid of `n + 1` points
and is negative at the last grid point. -/
theorem splits_nodup_roots_of_sign_changes_of_right_escape {p : ℝ[X]} {n : ℕ}
    (hdegree : p.natDegree ≤ n + 1) (hlc : 0 < p.leadingCoeff)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hlast : p.eval (x (Fin.last n)) < 0)
    (hchange : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.Splits ∧ p.roots.Nodup ∧ ∀ z ∈ p.roots, x 0 < z := by
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < p.eval t :=
    p.isEquivalent_atTop_lead.eventually_pos <| (eventually_gt_atTop (0 : ℝ)).mono
      fun t ht => mul_pos hlc (pow_pos ht _)
  obtain ⟨b, hb, hsign⟩ := ((eventually_gt_atTop (x (Fin.last n))).and hpos).exists
  obtain ⟨-, h⟩ := Polynomial.splits_nodup_roots_of_strict_sign_changes_snoc hdegree x hx
    hchange hb (mul_neg_of_neg_of_pos hlast hsign)
  exact ⟨h.1, h.2.1, fun z hz => (h.2.2 z hz).1⟩

/-- A degree-`d` positive-leading polynomial splits if it strictly alternates
at `d` increasing finite points and the first finite value has the sign
opposite to its far-left leading-term sign.  The missing far-left test point
is supplied by `exists_left_endpoint_sign`. -/
theorem splits_of_sign_changes_with_left_endpoint {p : ℝ[X]} {d : ℕ}
    (hd : 0 < d) (hp : p ≠ 0) (hdegree : p.natDegree = d)
    (hlc : 0 < p.leadingCoeff)
    (r : Fin d → ℝ)
    (hr : ∀ i j, i < j → r i < r j)
    (hfirst : (-1 : ℝ) ^ d * p.eval (r ⟨0, hd⟩) < 0)
    (hsign : ∀ (k : ℕ) (hk : k + 1 < d),
      p.eval (r ⟨k, by lia⟩) *
        p.eval (r ⟨k + 1, hk⟩) < 0) :
    p.Splits := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by lia⟩
  obtain ⟨R, hRlt, hRsign⟩ := exists_left_endpoint_sign hdegree hlc (r 0)
  have hmono : StrictMono (Fin.cons R r : Fin (m + 2) → ℝ) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hRlt
    · simpa using hr _ _ j.castSucc_lt_succ
  refine splits_of_strict_sign_changes_fin hp hdegree _ (fun i j h => hmono h) fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · have hfirst' : (-1 : ℝ) ^ (m + 1) * p.eval (r 0) < 0 := hfirst
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h] at hRsign hfirst' <;> nlinarith
  · simp only [← Fin.succ_castSucc, Fin.cons_succ]
    exact hsign j (Nat.succ_lt_succ j.2)

private theorem positive_signed_eval_of_approx {p : ℝ[X]} {d : ℕ}
    {x A : Fin d → ℝ} (hA : ∀ i, 0 < A i)
    (happrox : ∀ i : Fin d,
      |(-1 : ℝ) ^ (d + 1 + (i : ℕ)) * p.eval (x i) / A i - 1| < 1)
    (i : Fin d) :
    0 < (-1 : ℝ) ^ (d + 1 + (i : ℕ)) * p.eval (x i) := by
  have hquot : 0 < (-1 : ℝ) ^ (d + 1 + (i : ℕ)) * p.eval (x i) / A i := by
    have := (abs_lt.mp (happrox i)).1
    linarith
  rcases (div_pos_iff.mp hquot) with h | h
  · exact h.1
  · exact (lt_asymm h.2 (hA i)).elim

/-- A positive-leading degree-`d` polynomial splits if it approximates, to relative error
less than one, a normalized alternating sign pattern at `d` strictly decreasing points. -/
theorem splits_of_normalized_alternating_approx
    (p : ℝ[X]) (d : ℕ) (x A : Fin d → ℝ)
    (hd : 0 < d) (hdeg : p.natDegree = d) (hlc : 0 < p.leadingCoeff)
    (hx : StrictAnti x) (hA : ∀ i, 0 < A i)
    (happrox : ∀ i : Fin d,
      |(-1 : ℝ) ^ (d + 1 + (i : ℕ)) * p.eval (x i) / A i - 1| < 1) :
    p.Splits := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by lia⟩
  have hsign (i : Fin (m + 1)) : 0 < (-1 : ℝ) ^ (0 + i.val) * p.eval (x i.rev) := by
    have h := positive_signed_eval_of_approx hA happrox i.rev
    have hi := i.isLt
    rw [show m + 1 + 1 + (i.rev : ℕ) = 2 * (m + 1 - i) + (0 + i) by simp only [Fin.val_rev]; lia,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact h
  have hy : StrictMono fun i : Fin (m + 1) => x i.rev := hx.comp Fin.rev_strictAnti
  have hch := Polynomial.eval_mul_eval_neg_of_alternating hsign
  rcases Nat.even_or_odd m with hm | hm
  · refine (splits_nodup_roots_of_sign_changes_of_left_escape hdeg hlc _ hy ?_ hch).1
    have h0 := hsign 0
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul] at h0
    rw [pow_succ, hm.neg_one_pow]
    linarith
  · refine (splits_nodup_roots_of_sign_changes_of_right_escape hdeg.le hlc _ hy ?_ hch).1
    have h0 := hsign (Fin.last m)
    simp only [Fin.val_last, zero_add, hm.neg_one_pow] at h0
    linarith

example : (X : ℝ[X]).Splits := by
  apply splits_of_normalized_alternating_approx (d := 1)
    (x := fun _ => 1) (A := fun _ => 1)
  · norm_num
  · simp
  · simp
  · intro i j hij
    fin_cases i
    fin_cases j
    simp at hij
  · norm_num
  · intro i
    fin_cases i
    norm_num

end RealRooted
