/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.MonotoneHurwitz.OnePoint
public import RealRooted.Legendre.IteratedDerivative
import RealRooted.MonotoneHurwitz.ClosedForms
import RealRooted.MaWang.StrictSigns.Assembly
import Mathlib.Tactic

/-!
# Genus two: real roots and strict interlacing of `H^t_{2,1}(d)`

We prove Conjectures 3.13 and 3.14 of Coulter--Do--Moskovsky (arXiv:2308.04015) for the
one-point genus-two deformed monotone Hurwitz polynomials `H^t_{2,1}(d)`, `d ≥ 2`, as
`onePointHurwitz 2 d` (defined from their Theorem 3.12 recursion, see
`RealRooted.MonotoneHurwitz.OnePoint`):

* `onePointHurwitz_two_isRealRootedIn`: `H^t_{2,1}(d)` is real-rooted with nonpositive roots;
* `onePointHurwitzReduced_two_isRealRootedIn`, `onePointHurwitzReduced_two_hasSimpleRoots`:
  `H^t_{2,1}(d) / t` has simple negative roots;
* `onePointHurwitzReduced_two_strictInterl_succ` and
  `onePointHurwitzReduced_two_not_isRoot_succ`: the nonzero roots of `H^t_{2,1}(d)` and
  `H^t_{2,1}(d + 1)` strictly interlace.

The proof follows Khaled Abdelli.  With `F = P''_{m+3} = 3 J_{1,m+1}`, the closed form of
`J_{2,m}` and the Legendre differential equation give, at every root `r` of `F`,
`540 (1 - r²) J_{2,m}(r) J'_{1,m+1}(r) = ((5m² + 23m + 12)(1 - r²) - 24 r²) F'(r)²`.
The bracket is positive by a chain-sequence bound on the largest root of `F`
(`onePointTransformed_one_root_bound`), so the Ma--Wang sign criterion gives the cross-genus
interlacing `J_{2,m} ≪ J_{1,m+1}`, and the uniform cross-to-consecutive theorem of
`RealRooted.MonotoneHurwitz.OnePoint` gives `J_{2,m} ≪ J_{2,m+1}`.

This module ports `F_root_bound`, `J2_theta_eq`, `J2_interlaces_J1`, `J2_strict_interlacing`
and `CDM25_Conj_3_13_genus2`, `CDM25_Conj_3_14_genus2` of Khaled Abdelli's MIT-licensed
formalization 1khvled/symcat-open-problems @ 4c14afa (`MonotoneHurwitzG2.lean`).  Changes:
the chain argument runs directly on the values of `P''_{k+2}` instead of monic Gegenbauer
polynomials; sign alternation at sorted roots is replaced by the Ma--Wang criterion
`interlaces_of_eval_mul_derivative_pos`; the conclusions are stated with `IsRealRootedIn`,
`HasSimpleRoots` and `StrictInterl` instead of explicit factorizations.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.MonotoneHurwitz

local notation "P" => legendreReal
local notation "J" => onePointTransformed

/-- Push `C` through ring operations and casts, normalise indices, then close by `ring1`. -/
local macro "ring_C" : tactic =>
  `(tactic| ((try simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, map_ofNat,
    map_one, map_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, add_assoc,
    Nat.reduceAdd, Function.iterate_one]); ring1))

/-- The reduced form `180 J_{2,n} = (5n² + 23n + 12) P'''_{n+3} - 4 x P^{(4)}_{n+3}`. -/
theorem onePointTransformed_two_eq_reduced (n : ℕ) :
    C 180 * J 2 n = C (5 * (n : ℝ) ^ 2 + 23 * n + 12) * derivative^[3] (P (n + 3)) -
      C 4 * X * derivative^[4] (P (n + 3)) := by
  linear_combination (norm := ring_C) onePointTransformed_two_eq n -
    4 * iterate_derivative_legendreReal_succ_sub_X_mul 3 (n + 3)

/-! ### A bound on the roots of `P''_{m+3}` -/

/-- The weights `L_k = (k + 1)(m + 2 - k)` of Abdelli's chain-sequence argument. -/
private def chainWeight (m k : ℕ) : ℝ := ((k : ℝ) + 1) * ((m : ℝ) + 2 - k)

private theorem chainWeight_pos {m k : ℕ} (hk : k ≤ m + 1) : 0 < chainWeight m k := by
  have : (k : ℝ) ≤ m + 1 := by exact_mod_cast hk
  exact mul_pos (by positivity) (by linarith)

private theorem chainWeight_concave (m k : ℕ) :
    2 * chainWeight m (k + 1) - chainWeight m k - 2 = chainWeight m (k + 2) := by
  simp only [chainWeight]
  push_cast
  ring

/-- The chain step: for `x ≥ M`, the values `f_k` of a solution of the three-term recursion of
`P''_{k+2}` stay positive with controlled ratios. -/
private theorem chain_step {m : ℕ} {M x : ℝ} {f : ℕ → ℝ} (hM : 0 < M) (hMx : M ≤ x)
    (h0 : f 0 = 3) (h1 : f 1 = 15 * x)
    (hrec : ∀ k : ℕ, ((k : ℝ) + 2) * f (k + 2) = (2 * k + 7) * x * f (k + 1) - (k + 5) * f k)
    (hkey : ∀ k : ℕ, k + 1 ≤ m → 4 * ((k : ℝ) + 1) * (k + 5) * chainWeight m k ≤
      (2 * k + 5) * (2 * k + 7) * M ^ 2 * (chainWeight m k + 2)) :
    ∀ k ≤ m, 0 < f k ∧ M * (2 * k + 5) * chainWeight m (k + 1) * f k ≤
      2 * (k + 1) * chainWeight m k * f (k + 1) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, h0, h1, chainWeight]
    refine ⟨by norm_num, ?_⟩
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hMx (by linarith : (0 : ℝ) ≤ m + 1)]
  | succ k ih =>
    obtain ⟨hfk, hrat⟩ := ih (by lia)
    have hLk := chainWeight_pos (m := m) (k := k) (by lia)
    have hLk1 := chainWeight_pos (m := m) (k := k + 1) (by lia)
    have hLk2 := chainWeight_pos (m := m) (k := k + 2) (by lia)
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hfk1 : 0 < f (k + 1) := by
      have h : 0 < 2 * ((k : ℝ) + 1) * chainWeight m k * f (k + 1) :=
        lt_of_lt_of_le (by positivity) hrat
      exact pos_of_mul_pos_right h (by positivity)
    refine ⟨hfk1, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl]
    push_cast
    have hA : 0 ≤ M * chainWeight m (k + 1) * f (k + 1) * ((2 * k + 5) * (2 * k + 7)) *
        (x - M) := by
      have := sub_nonneg.2 hMx
      positivity
    have hB : 0 ≤ 2 * ((k : ℝ) + 5) * (2 * (k + 1) * chainWeight m k * f (k + 1) -
        M * (2 * k + 5) * chainWeight m (k + 1) * f k) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hrat)
    have hC : 0 ≤ f (k + 1) * ((2 * k + 5) * (2 * k + 7) * M ^ 2 * (chainWeight m k + 2) -
        4 * ((k : ℝ) + 1) * (k + 5) * chainWeight m k) :=
      mul_nonneg hfk1.le (sub_nonneg.2 (hkey k (by lia)))
    have hid : M * (2 * k + 5) * (2 * ((k : ℝ) + 1 + 1) * chainWeight m (k + 1) * f (k + 2)) -
        M * (2 * k + 5) * (M * (2 * ((k : ℝ) + 1) + 5) * chainWeight m (k + 2) * f (k + 1)) =
        2 * (M * chainWeight m (k + 1) * f (k + 1) * ((2 * k + 5) * (2 * k + 7)) * (x - M)) +
          2 * ((k : ℝ) + 5) * (2 * (k + 1) * chainWeight m k * f (k + 1) -
            M * (2 * k + 5) * chainWeight m (k + 1) * f k) +
          f (k + 1) * ((2 * k + 5) * (2 * k + 7) * M ^ 2 * (chainWeight m k + 2) -
            4 * ((k : ℝ) + 1) * (k + 5) * chainWeight m k) := by
      linear_combination (2 * M * (2 * k + 5) * chainWeight m (k + 1)) * hrec k +
        ((2 * k + 5) * (2 * k + 7) * M ^ 2 * f (k + 1)) * chainWeight_concave m k
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < M * (2 * (k : ℝ) + 5))
    linarith

/-- The values `f_k = P''_{k+2}(x)` satisfy the hypotheses of `chain_step`. -/
private theorem eval_iterate_derivative_two_legendreReal_recursion (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 2) * (derivative^[2] (P (k + 2 + 2))).eval x =
      (2 * k + 7) * x * (derivative^[2] (P (k + 1 + 2))).eval x -
        (k + 5) * (derivative^[2] (P (k + 2))).eval x := by
  have h := congrArg (eval x) (iterate_derivative_legendreReal_add_two 2 (k + 2))
  simp only [eval_mul, eval_sub, eval_C, eval_X, Nat.cast_add, Nat.cast_ofNat] at h
  rw [show k + 2 + 1 = k + 1 + 2 by lia] at h
  linear_combination h

/-- **Root bound** (Abdelli): every root `r` of `J_{1,m+1} = P''_{m+3} / 3` satisfies
`24 r² < (5m² + 23m + 12)(1 - r²)`. -/
theorem onePointTransformed_one_root_bound {m : ℕ} {r : ℝ} (hr : (J 1 (m + 1)).IsRoot r) :
    24 * r ^ 2 < (5 * (m : ℝ) ^ 2 + 23 * m + 12) * (1 - r ^ 2) := by
  set c : ℝ := 5 * (m : ℝ) ^ 2 + 23 * m + 12 with hc
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hc0 : 0 < c := by positivity
  set M := Real.sqrt (c / (c + 24))
  have hM2 : M ^ 2 = c / (c + 24) := Real.sq_sqrt (by positivity)
  have hM : 0 < M := Real.sqrt_pos.2 (by positivity)
  have hF (x : ℝ) : (derivative^[2] (P (m + 1 + 2))).eval x = 3 * (J 1 (m + 1)).eval x := by
    have h := congrArg (eval x) (onePointTransformed_one_eq (m + 1))
    simp only [eval_mul, eval_C] at h
    exact h.symm
  have hkey : ∀ k : ℕ, k + 1 ≤ m → 4 * ((k : ℝ) + 1) * (k + 5) * chainWeight m k ≤
      (2 * k + 5) * (2 * k + 7) * M ^ 2 * (chainWeight m k + 2) := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hL0 : 0 ≤ chainWeight m k := (chainWeight_pos (by lia)).le
    have h12 : 12 * chainWeight m k ≤ c := by
      rcases (show m = 1 ∨ 2 ≤ m by lia) with hm | hm
      · have hk' : k = 0 := by lia
        simp only [chainWeight, hc, hm, hk']
        norm_num
      · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        simp only [chainWeight, hc]
        nlinarith [sq_nonneg ((m : ℝ) + 1 - 2 * k)]
    have hL : chainWeight m k ≤ M ^ 2 * (chainWeight m k + 2) := by
      rw [hM2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ (2 * k + 5) * (2 * k + 7))]
  have hpos : ∀ x, M ≤ x → 0 < (J 1 (m + 1)).eval x := by
    intro x hx
    have h := chain_step (f := fun k => (derivative^[2] (P (k + 2))).eval x) hM hx
      (by
        simp only [zero_add, iterate_derivative_legendreReal_self, Finset.prod_range_succ,
          Finset.prod_range_zero, eval_C]
        norm_num)
      (by
        simp only [Nat.reduceAdd, iterate_derivative_legendreReal_succ_self,
          Finset.prod_range_succ, Finset.prod_range_zero, eval_mul, eval_C, eval_X]
        norm_num)
      (eval_iterate_derivative_two_legendreReal_recursion x) hkey m le_rfl
    obtain ⟨hfm, hrat⟩ := h
    have hLm := chainWeight_pos (m := m) (k := m) (by lia)
    have hLm1 := chainWeight_pos (m := m) (k := m + 1) le_rfl
    have h3 : 0 < 2 * ((m : ℝ) + 1) * chainWeight m m * (derivative^[2] (P (m + 1 + 2))).eval x :=
      lt_of_lt_of_le (by positivity) hrat
    have h4 := pos_of_mul_pos_right h3 (by positivity)
    rw [hF] at h4
    linarith
  have hroot : (J 1 (m + 1)).eval r = 0 := hr
  have hlt : r < M := by
    by_contra hge
    exact (hpos r (not_lt.1 hge)).ne' hroot
  have hgt : -M < r := by
    by_contra hle
    have h := hpos (-r) (by linarith [not_lt.1 hle])
    rw [onePointTransformed_eval_neg, hroot, mul_zero] at h
    exact lt_irrefl 0 h
  have hr2 : r ^ 2 < c / (c + 24) := by
    rw [← hM2]
    nlinarith
  rw [lt_div_iff₀ (by positivity)] at hr2
  linarith

/-! ### Cross-genus and consecutive interlacing of `J_{2,n}` -/

/-- `J_{1,m+1} = P''_{m+3} / 3`. -/
private theorem onePointTransformed_one_succ_eq (m : ℕ) :
    J 1 (m + 1) = C (1 / 3) * derivative^[2] (P (m + 3)) := by
  rw [← onePointTransformed_one_eq (m + 1), ← mul_assoc, ← C_mul]
  norm_num

/-- `J_{1,m+1}` is real-rooted with all roots in `(-1, 1)`. -/
theorem onePointTransformed_one_succ_isRealRootedIn (m : ℕ) :
    IsRealRootedIn (Set.Ioo (-1) 1) (J 1 (m + 1)) := by
  rw [onePointTransformed_one_succ_eq]
  exact (iterate_derivative_legendreReal_isRealRootedIn (by lia)).C_mul (by norm_num)

/-- The sign condition at the roots of `J_{1,m+1}`. -/
private theorem eval_two_mul_derivative_one_succ_pos (m : ℕ) {r : ℝ}
    (hr : (J 1 (m + 1)).IsRoot r) :
    0 < (J 2 m).eval r * (J 1 (m + 1)).derivative.eval r := by
  have hD := iterate_derivative_legendreReal_isRealRootedIn (k := 2) (n := m + 3) (by lia)
  have hS := iterate_derivative_legendreReal_hasSimpleRoots (k := 2) (n := m + 3) (by lia)
  have hFr : (derivative^[2] (P (m + 3))).IsRoot r := by
    rw [onePointTransformed_one_succ_eq] at hr
    simpa using hr
  have hr1 := hD.mem_of_isRoot hFr
  have hd3 : (derivative^[3] (P (m + 3))).eval r ≠ 0 := by
    have h := hS.eval_derivative_ne_zero hFr
    rwa [← Function.iterate_succ_apply' derivative] at h
  have hder : (J 1 (m + 1)).derivative.eval r = (derivative^[3] (P (m + 3))).eval r / 3 := by
    rw [onePointTransformed_one_succ_eq, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative, eval_mul, eval_C]
    ring
  have hbound := onePointTransformed_one_root_bound hr
  have hred := congrArg (eval r) (onePointTransformed_two_eq_reduced m)
  have hode := congrArg (eval r) (iterate_derivative_legendreReal_differential_equation 2 (m + 3))
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow, eval_one, eval_zero,
    Nat.cast_add, Nat.cast_ofNat, Nat.reduceAdd] at hred hode
  rw [IsRoot.def.1 hFr, mul_zero, add_zero] at hode
  rw [hder]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr1.1, hr1.2]
  have hkey : 540 * (1 - r ^ 2) * ((J 2 m).eval r * ((derivative^[3] (P (m + 3))).eval r / 3)) =
      ((5 * (m : ℝ) ^ 2 + 23 * m + 12) * (1 - r ^ 2) - 24 * r ^ 2) *
        (derivative^[3] (P (m + 3))).eval r ^ 2 := by
    linear_combination ((1 - r ^ 2) * (derivative^[3] (P (m + 3))).eval r) * hred -
      (4 * r * (derivative^[3] (P (m + 3))).eval r) * hode
  have hpos : 0 < 540 * (1 - r ^ 2) *
      ((J 2 m).eval r * ((derivative^[3] (P (m + 3))).eval r / 3)) := by
    rw [hkey]
    exact mul_pos (by linarith) (by positivity)
  exact pos_of_mul_pos_right hpos (by positivity)

/-- **Cross-genus interlacing** (Abdelli): `J_{2,m}` interlaces `J_{1,m+1}`. -/
theorem onePointTransformed_two_interlaces_one_succ (m : ℕ) :
    Interlaces (J 2 m) (J 1 (m + 1)) :=
  interlaces_of_eval_mul_derivative_pos
    (onePointTransformed_one_succ_isRealRootedIn m).splits
    (onePointTransformed_hasPosLeadingCoeff 1 (m + 1))
    (by rw [natDegree_onePointTransformed, natDegree_onePointTransformed]; lia)
    fun _ hr => eval_two_mul_derivative_one_succ_pos m hr

/-- `J_{2,m}` and `J_{1,m+1}` have no common root. -/
theorem onePointTransformed_two_not_isRoot_one_succ (m : ℕ) {x : ℝ} (hx : (J 2 m).IsRoot x) :
    ¬ (J 1 (m + 1)).IsRoot x := fun h1 => by
  have h := eval_two_mul_derivative_one_succ_pos m h1
  rw [IsRoot.def.1 hx, zero_mul] at h
  exact lt_irrefl 0 h

/-- **Strict consecutive interlacing in genus two** (Abdelli): `J_{2,m} ≪ J_{2,m+1}` with no
common root. -/
theorem onePointTransformed_two_strictInterl_succ (m : ℕ) :
    StrictInterl (J 2 m) (J 2 (m + 1)) ∧
      ∀ x, (J 2 m).IsRoot x → ¬ (J 2 (m + 1)).IsRoot x :=
  onePointTransformed_strictInterl_succ_of_cross 1
    (fun m => ⟨(onePointTransformed_two_interlaces_one_succ m).toStrictInterl,
      fun _ hx => onePointTransformed_two_not_isRoot_one_succ m hx⟩) m

/-- `J_{2,n}` is real-rooted with all roots in `(-1, 1)`. -/
theorem onePointTransformed_two_isRealRootedIn (n : ℕ) :
    IsRealRootedIn (Set.Ioo (-1) 1) (J 2 n) :=
  onePointTransformed_isRealRootedIn_of_strictInterl
    (fun m => (onePointTransformed_two_strictInterl_succ m).1) n

/-- `J_{2,n}` has simple roots. -/
theorem onePointTransformed_two_hasSimpleRoots (n : ℕ) : HasSimpleRoots (J 2 n) :=
  ((onePointTransformed_two_strictInterl_succ n).1.hasSimpleRoots_of_no_common_root
    fun _ h => (onePointTransformed_two_strictInterl_succ n).2 _ h.1 h.2).1

/-! ### Genus two: the Hurwitz polynomials -/

/-- **Coulter--Do--Moskovsky, Conjecture 3.13 for `(g, n) = (2, 1)`** (Abdelli): for `d ≥ 2`,
`H^t_{2,1}(d)` is real-rooted with all roots nonpositive. -/
theorem onePointHurwitz_two_isRealRootedIn (n : ℕ) :
    IsRealRootedIn (Set.Iic 0) (onePointHurwitz 2 (n + 2)) :=
  onePointHurwitz_isRealRootedIn (onePointTransformed_two_isRealRootedIn n)

/-- For `d ≥ 2`, the roots of `H^t_{2,1}(d) / t` are real and negative. -/
theorem onePointHurwitzReduced_two_isRealRootedIn (n : ℕ) :
    IsRealRootedIn (Set.Iio 0) (onePointHurwitzReduced 2 (n + 2)) :=
  onePointHurwitzReduced_isRealRootedIn (onePointTransformed_two_isRealRootedIn n)

/-- For `d ≥ 2`, `H^t_{2,1}(d) / t` has simple roots. -/
theorem onePointHurwitzReduced_two_hasSimpleRoots (n : ℕ) :
    HasSimpleRoots (onePointHurwitzReduced 2 (n + 2)) :=
  onePointHurwitzReduced_hasSimpleRoots (onePointTransformed_two_isRealRootedIn n)
    (onePointTransformed_two_hasSimpleRoots n)

/-- `H^t_{2,1}(n + 2) / t` has degree `n`. -/
theorem natDegree_onePointHurwitzReduced_two (n : ℕ) :
    (onePointHurwitzReduced 2 (n + 2)).natDegree = n :=
  natDegree_onePointHurwitzReduced (onePointTransformed_two_isRealRootedIn n)

/-- **Coulter--Do--Moskovsky, Conjecture 3.14 for `(g, n) = (2, 1)`** (Abdelli): for `d ≥ 2`,
the nonzero roots of `H^t_{2,1}(d)` and `H^t_{2,1}(d + 1)` interlace. -/
theorem onePointHurwitzReduced_two_strictInterl_succ (n : ℕ) :
    StrictInterl (onePointHurwitzReduced 2 (n + 2)) (onePointHurwitzReduced 2 (n + 3)) :=
  onePointHurwitzReduced_strictInterl (onePointTransformed_two_strictInterl_succ n).1
    (onePointTransformed_two_isRealRootedIn n) (onePointTransformed_two_isRealRootedIn (n + 1))

/-- The interlacing of `onePointHurwitzReduced_two_strictInterl_succ` is strict: the two
polynomials have no common root. -/
theorem onePointHurwitzReduced_two_not_isRoot_succ (n : ℕ) {t : ℝ}
    (ht : (onePointHurwitzReduced 2 (n + 2)).IsRoot t) :
    ¬ (onePointHurwitzReduced 2 (n + 3)).IsRoot t :=
  onePointHurwitzReduced_not_isRoot (n' := n + 1) (onePointTransformed_two_isRealRootedIn n)
    (onePointTransformed_two_strictInterl_succ n).2 ht

/-- Cross-genus interlacing of the Hurwitz polynomials: for `d ≥ 2`, the nonzero roots of
`H^t_{2,1}(d)` and `H^t_{1,1}(d + 1)` strictly interlace. -/
theorem onePointHurwitzReduced_two_strictInterl_one_succ (n : ℕ) :
    StrictInterl (onePointHurwitzReduced 2 (n + 2)) (onePointHurwitzReduced 1 (n + 3)) :=
  onePointHurwitzReduced_strictInterl (onePointTransformed_two_interlaces_one_succ n).toStrictInterl
    (onePointTransformed_two_isRealRootedIn n) (onePointTransformed_one_succ_isRealRootedIn n)

/-- The cross-genus interlacing is strict: no common root. -/
theorem onePointHurwitzReduced_two_not_isRoot_one_succ (n : ℕ) {t : ℝ}
    (ht : (onePointHurwitzReduced 2 (n + 2)).IsRoot t) :
    ¬ (onePointHurwitzReduced 1 (n + 3)).IsRoot t :=
  onePointHurwitzReduced_not_isRoot (n' := n + 1) (onePointTransformed_two_isRealRootedIn n)
    (fun _ hx => onePointTransformed_two_not_isRoot_one_succ n hx) ht

end RealRooted.MonotoneHurwitz
