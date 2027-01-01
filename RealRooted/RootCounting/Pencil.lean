module

import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.DegreeDropReversal
import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Splits

/-!+# Sign comparison for a polynomial pencil and its reflection

We formalize the sign-counting argument in Y. Cao and H. Fu,
*Real-rooted Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*,
arXiv:2610.40496v1, Lemma 4.1. Two sign grids on `[-1, 0]`, one for a polynomial
and one for its reflection, exhibit disjoint families of roots on either side of `-1`.
The degree bound then proves splitting and simplicity.
-/

public section

open Polynomial Finset

namespace RealRooted.RootCounting

/-- Strict sign changes for a polynomial and its degree-`2n` reflection on
`[-1, 0]` force exactly `2n` distinct negative roots. -/
theorem splits_nodup_neg_of_reflect_sign_changes {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ 2 * n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hleft : x 0 = -1) (hright : x (Fin.last n) = 0)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    (hreflect : ∀ i : Fin n,
      (p.reflect (2 * n)).eval (x i.castSucc) *
        (p.reflect (2 * n)).eval (x i.succ) < 0) :
    p.natDegree = 2 * n ∧ p.Splits ∧ p.roots.Nodup ∧ ∀ z ∈ p.roots, z < 0 := by
  classical
  obtain ⟨s, hs, hsr⟩ := exists_finset_roots_of_strict_sign_changes x hx hsign
  obtain ⟨t, ht, htr⟩ := exists_finset_roots_of_strict_sign_changes x hx hreflect
  rw [hleft, hright] at hsr htr
  have hinv (z : ℝ) (hz : z ∈ t) : z⁻¹ < -1 := by
    simpa using (inv_lt_inv_of_neg (htr z hz).2.2 (by norm_num : (-1 : ℝ) < 0)).mpr
      (htr z hz).2.1
  have hroot (z : ℝ) (hz : z ∈ s ∪ t.image (·⁻¹)) : p.IsRoot z ∧ z < 0 := by
    rcases Finset.mem_union.1 hz with hz | hz
    · exact ⟨(hsr z hz).1, (hsr z hz).2.2⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨(DegreeDropReversal.isRoot_reflect_inv_iff (inv_ne_zero (htr w hw).2.2.ne)
        hdegree).mp (by simpa using (htr w hw).1), (hinv w hw).trans (by norm_num)⟩
  have hdisj : Disjoint s (t.image (·⁻¹)) := Finset.disjoint_left.2 fun z hzs hzt => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzt
    exact (hinv w hw).not_gt (hsr _ hzs).2.1
  have hcard : (s ∪ t.image (·⁻¹)).card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ inv_injective, hs,
      ht, two_mul]
  obtain ⟨h₁, h₂, h₃⟩ := splits_nodup_of_natDegree_le_card hp _ (fun z hz => (hroot z hz).1)
    (by rw [hcard]; exact hdegree)
  refine ⟨?_, h₁, h₂, fun z hz => (hroot z (h₃ ▸ Multiset.mem_toFinset.2 hz)).2⟩
  rw [← splits_iff_card_roots.mp h₁, ← Multiset.toFinset_card_of_nodup h₂, h₃, hcard]

private theorem signed_sub_pos {a b lam : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (h : |b| < (-1 : ℝ) ^ k * a) :
    0 < (-1 : ℝ) ^ k * (a - lam * b) := by
  have hb : |(-1 : ℝ) ^ k * (lam * b)| ≤ |b| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_nonneg hlam]
    exact mul_le_of_le_one_left (abs_nonneg b) hlam₁
  have := le_abs_self ((-1 : ℝ) ^ k * (lam * b))
  nlinarith

private theorem sign_changes_of_signed_pos {p : ℝ[X]} {n : ℕ}
    {x : Fin (n + 1) → ℝ}
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (n - i.val) * p.eval (x i))
    (i : Fin n) : p.eval (x i.castSucc) * p.eval (x i.succ) < 0 := by
  have hidx : n - i.val = (n - (i.val + 1)) + 1 := by have := i.isLt; lia
  have ha := hs i.castSucc
  rw [Fin.val_castSucc, hidx] at ha
  exact (mul_comm _ _).trans_lt (mul_neg_of_neg_one_pow_mul_pos (hs i.succ) ha)

/-- A reciprocal polynomial that strictly dominates a correction on a half grid
gives simple negative roots throughout the pencil, provided its reflected
correction has no larger modulus. This is Cao–Fu, Lemma 4.1, with arbitrary
correction polynomials and an upper bound on the degree. -/
theorem splits_nodup_neg_of_pencil_sign_domination {H Q : ℝ[X]} {n : ℕ}
    (hH : H.natDegree ≤ 2 * n) (hQ : Q.natDegree ≤ 2 * n)
    (hzero : 0 < H.eval 0) (hQzero : Q.eval 0 = 0)
    (hrec : H.reflect (2 * n) = H)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hleft : x 0 = -1) (hright : x (Fin.last n) = 0)
    (hdom : ∀ i, |Q.eval (x i)| < (-1 : ℝ) ^ (n - i.val) * H.eval (x i))
    (hbound : ∀ i, |(Q.reflect (2 * n)).eval (x i)| ≤ |Q.eval (x i)|)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (H - C lam * Q).natDegree = 2 * n ∧ (H - C lam * Q).Splits ∧
      (H - C lam * Q).roots.Nodup ∧ ∀ z ∈ (H - C lam * Q).roots, z < 0 := by
  have hp : H - C lam * Q ≠ 0 := fun h =>
    hzero.ne' (by simpa [hQzero] using congrArg (eval 0) h)
  have hdeg : (H - C lam * Q).natDegree ≤ 2 * n :=
    (natDegree_sub_le _ _).trans (max_le hH ((natDegree_C_mul_le _ _).trans hQ))
  refine splits_nodup_neg_of_reflect_sign_changes hp hdeg x hx hleft hright
    (sign_changes_of_signed_pos fun i => ?_) (sign_changes_of_signed_pos fun i => ?_)
  · simpa using signed_sub_pos hlam hlam₁ (hdom i)
  · simpa [reflect_sub, reflect_C_mul, hrec] using
      signed_sub_pos hlam hlam₁ ((hbound i).trans_lt (hdom i))

end RealRooted.RootCounting
