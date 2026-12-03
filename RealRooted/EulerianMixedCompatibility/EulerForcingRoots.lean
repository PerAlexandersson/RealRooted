module

public import RealRooted.EulerianMixedCompatibility.EulerForcingRows
import RealRooted.Interlacing.EulerForcing
public import RealRooted.SimpleRoots
import RealRooted.MaWang.ForcingBudget
import RealRooted.Interlacing.NegativeRoots
import RealRooted.Linear

/-!
# Simple negative roots of deflated anchored Euler rows

The seed estimates and the application of Theorem 1 in the unpublished
A157012 short-proof manuscript. Every sequence of real boundary weights
`cₙ ≥ 2` is allowed. No adjacent interlacing of the original anchored rows
is asserted.
-/

public section

open Polynomial

namespace RealRooted.EulerForcing

/-- The seed Wronskian is independent of the second boundary parameter. -/
private theorem deflatedRow_seed_wronskian (c : ℕ → ℝ) (x : ℝ) :
    (deflatedRow c 3).derivative.eval x * (deflatedRow c 2).eval x -
      (deflatedRow c 3).eval x * (deflatedRow c 2).derivative.eval x =
        (x + (c 1 + 3)) ^ 2 + (c 1 + 3) * (c 1 + 4) - 3 := by
  have hrec := deflatedRow_succ c 2
  rw [hrec, deflatedRow_two]
  simp only [derivative_add, derivative_mul, derivative_X, derivative_C,
    derivative_sub, derivative_one, eval_add, eval_mul, eval_C, eval_X,
    eval_sub, eval_one, eval_zero]
  norm_num
  ring

/-- The first nonconstant deflated pair is coprime and interlaces. -/
private theorem deflatedRow_seed_interlacing {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) :
    StrictInterl (deflatedRow c 2) (deflatedRow c 3) ∧
      IsCoprime (deflatedRow c 2) (deflatedRow c 3) := by
  apply (strictInterl_isCoprime_iff_eval_mul_derivative_neg
    (deflatedRow_hasPosLeadingCoeff c (by decide))
    (by rw [deflatedRow_two]; exact Splits.X_add_C _)
    (by rw [deflatedRow_two, roots_X_add_C]; exact Multiset.nodup_singleton _)
    (deflatedRow_hasPosLeadingCoeff c (by decide))
    (by simp only [deflatedRow_natDegree]; norm_num)
    (by norm_num only [deflatedRow_natDegree])).mpr
  intro r hr
  have hrval : r = -(c 1 + 3) := by
    have he := hr.eq_zero
    rw [deflatedRow_two, eval_add, eval_X, eval_C] at he
    linarith
  subst r
  have hrec := deflatedRow_succ c 2
  rw [hrec, deflatedRow_two]
  simp only [derivative_add, derivative_X, derivative_C, eval_add, eval_mul,
    eval_sub, eval_one, eval_X, eval_C, eval_zero]
  norm_num
  nlinarith [hc 1]

/-- The initial pair satisfies the amplitude alternative with budget five. -/
private theorem deflatedRow_seed_bound {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) :
    EulerForcingBound (deflatedRow c 2) (deflatedRow c 3) 5 := by
  intro t ht
  rw [deflatedRow_seed_wronskian, deflatedRow_two, eval_add, eval_X, eval_C]
  have hC : 5 ≤ c 1 + 3 := by linarith [hc 1]
  by_cases ht1 : t ≤ 1
  · left
    nlinarith [mul_pos ht (by linarith : 0 < c 1 + 2 - t)]
  · right
    have hW : 27 ≤ (-t + (c 1 + 3)) ^ 2 + (c 1 + 3) * (c 1 + 4) - 3 := by
      nlinarith [sq_nonneg (-t + (c 1 + 3))]
    have hfac : 4 ≤ t * (1 + t) ^ 2 := by
      have ht' : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
      nlinarith [sq_nonneg (t - 1), mul_nonneg (sub_nonneg.mpr ht')
        (sq_nonneg (1 + t))]
    have h := mul_le_mul hfac hW (by norm_num) (by nlinarith)
    nlinarith only [h]

/-- The complete strict-root package for every positive-rank deflated row.
In particular, rank `n` has `n - 1` distinct negative roots, and consecutive
rows strictly alternate without shared roots. -/
theorem deflatedRow_strict_package {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n)
    {n : ℕ} (hn : n ≠ 0) :
    StrictInterl (deflatedRow c n) (deflatedRow c (n + 1)) ∧
      IsCoprime (deflatedRow c n) (deflatedRow c (n + 1)) ∧
      HasSimpleRoots (deflatedRow c n) ∧ HasSimpleRoots (deflatedRow c (n + 1)) ∧
      (∀ r, (deflatedRow c n).IsRoot r → r < 0) ∧
      (∀ r, (deflatedRow c (n + 1)).IsRoot r → r < 0) := by
  have hc0 : ∀ k, 0 ≤ c k := fun k => by linarith [hc k]
  have hneg2 : ∀ r, (deflatedRow c 2).IsRoot r → r < 0 := by
    intro r hr
    have he := hr.eq_zero
    rw [deflatedRow_two, eval_add, eval_X, eval_C] at he
    linarith [hc 1]
  have hseed := deflatedRow_seed_interlacing hc
  have hneg3 := roots_neg_of_interlaces_of_eval_zero_pos
    (hseed.1.toInterlaces (by norm_num only [deflatedRow_natDegree]))
    (deflatedRow_hasPosLeadingCoeff c (by decide))
    (deflatedRow_eval_zero_pos hc0 (by decide)) hneg2
  by_cases hn1 : n = 1
  · subst n
    have hpair : StrictInterl (deflatedRow c 1) (deflatedRow c 2) := by
      rw [deflatedRow_one]
      exact (interlaces_one_linear (by rw [deflatedRow_natDegree])).toStrictInterl
    have hcop : IsCoprime (deflatedRow c 1) (deflatedRow c 2) := by
      rw [deflatedRow_one]
      exact isCoprime_one_left
    obtain ⟨hs, hs'⟩ := hpair.hasSimpleRoots_of_isCoprime hcop
    refine ⟨hpair, hcop, hs, hs', ?_, hneg2⟩
    intro r hr
    simp only [deflatedRow_one, IsRoot.def, eval_one, one_ne_zero] at hr
  · have hresult := strictInterl_of_euler_forcing (deflatedRow c)
      (fun k => C (c (k + 1) + 1) + C ((k + 1 : ℕ) : ℝ) * X)
      (fun k => (k : ℝ) + 2) (fun k => (k : ℝ) + 3) 2
      (fun k hk => deflatedRow_hasPosLeadingCoeff c (by lia))
      (fun k hk => deflatedRow_eval_zero_pos hc0 (by lia))
      (fun k hk => by simp only [deflatedRow_natDegree]; lia)
      (fun k _ => by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using deflatedRow_succ c (k + 1))
      (fun k _ => by positivity)
      (fun k _ => by rw [abs_of_nonneg (by positivity)]; linarith)
      (fun k hk => by
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith [sq_nonneg (k : ℝ)])
      (fun k _ => deflatedRow_eval_zero_growth hc k) hseed.1 hseed.2 hneg2 hneg3
      (by norm_num; exact deflatedRow_seed_bound hc)
    obtain ⟨hi, hcop, hs, hs', hneg, hneg', -⟩ := hresult n (by lia)
    exact ⟨hi, hcop, hs, hs', hneg, hneg'⟩

/-- The deflated row has the exact number of distinct negative roots. -/
theorem deflatedRow_roots {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ c n) {n : ℕ} (hn : n ≠ 0) :
    (deflatedRow c n).roots.card = n - 1 ∧ (deflatedRow c n).roots.Nodup ∧
      ∀ r ∈ (deflatedRow c n).roots, r < 0 := by
  obtain ⟨hi, -, hs, -, hneg, -⟩ := deflatedRow_strict_package hc hn
  exact ⟨(splits_iff_card_roots.mp hi.1.2).trans (deflatedRow_natDegree c n), hs.roots_nodup,
    fun r hr => hneg r (isRoot_of_mem_roots hr)⟩

end RealRooted.EulerForcing
