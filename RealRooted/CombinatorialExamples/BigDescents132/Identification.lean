/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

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

public import RealRooted.CombinatorialExamples.BigDescents132.Basic
public import RealRooted.CombinatorialExamples.BigDescents132.Enumeration
public import RealRooted.CombinatorialExamples.BigDescents132.GeneratingFunction
public import RealRooted.CombinatorialExamples.BigDescents132.Quartic
/-!
Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.

# Identification for big-descent polynomials
-/

@[expose] public section

open Finset _root_.Polynomial

namespace RealRooted.BigDescents132.Lee

/-- Linear part `P_lin(z, s) = 1 - 2sz + s(2s - 1)z^2` of the `[ERZ26]` Thm 2.1 algebraic GF. -/
def plin (z s : ℂ) : ℂ :=
  1 - 2 * s * z + s * (2 * s - 1) * z ^ 2

/-- Quartic discriminant `Δ(z, s) = 1 - 4z + 6sz^2 - 4s^2 z^3 + s^2 z^4` (`[ERZ26]` Thm 2.1). -/
def delta (z s : ℂ) : ℂ :=
  1 - 4 * z + 6 * s * z ^ 2 - 4 * s ^ 2 * z ^ 3 + s ^ 2 * z ^ 4

/-- Exact rationalization polynomial identity for the `{132}` quartic discriminant. -/
theorem delta_sub_plin_sq (z s : ℂ) :
    delta z s - (plin z s) ^ 2 = 4 * (s - 1) * z * (1 - s * z) * (s ^ 2 * z ^ 2 - s * z + 1) := by
  unfold delta plin; ring


/-- Reindex the convolution from positive indices to a range starting at zero. -/
private theorem sum_convolution (n : ℕ) :
    ∑ k ∈ Ico 1 (n + 1), b132 k * b132 (n + 1 - k) =
      ∑ i ∈ range n, b132 (i + 1) * b132 (n - i) := by
  symm
  refine sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Ico]
    lia
  · intro i _ j _ hij
    lia
  · intro k hk
    simp only [mem_Ico] at hk
    exact ⟨k - 1, mem_range.mpr (by lia), by lia⟩
  · intro i hi
    congr 2
    have := mem_range.mp hi
    lia

/-- Eliminate the start-at-maximum refinement by summing its recurrence. -/
private theorem bbar132_eq_sum (n : ℕ) :
    bbar132 (n + 2) = 1 + X * ∑ i ∈ range n, b132 (i + 1) +
      X ^ 2 * ∑ k ∈ range n, ∑ i ∈ range k, b132 (i + 1) * b132 (k - i) := by
  induction n with
  | zero =>
    rw [bbar132_succ_succ, bbar132_one, bnot132_one]
    simp
  | succ n ih =>
    rw [bbar132_succ_succ,
      show n + 1 + 1 = n + 2 by lia, ih, bnot132_succ_succ, sum_convolution,
      sum_range_succ, sum_range_succ]
    ring

/-- The literal permutation enumerator satisfies the existing positive recurrence. -/
theorem b132_add_two (n : ℕ) :
    b132 (n + 2) =
      1 + b132 (n + 1) + X * ∑ i ∈ range n, b132 (i + 1) +
      X * ∑ i ∈ range n, b132 (i + 1) * b132 (n - i) +
      X ^ 2 * ∑ k ∈ range n, ∑ i ∈ range k, b132 (i + 1) * b132 (k - i) := by
  rw [b132_succ_succ, bbar132_eq_sum, sum_convolution]
  ring

/-- Lee's permutation enumerator equals the canonical recurrence family. -/
theorem b132_eq_bigDescentPoly (n : ℕ) :
    b132 n = (RealRooted.BigDescents132.bigDescentPoly n : ℝ[X]) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [b132_zero, RealRooted.BigDescents132.bigDescentPoly_zero]
    | 1 => simp only [b132_one, RealRooted.BigDescents132.bigDescentPoly_one]
    | n + 2 =>
      rw [b132_add_two, RealRooted.BigDescents132.bigDescentPoly_add_two,
        ih (n + 1) (by lia)]
      congr 2
      · congr 2
        exact sum_congr rfl fun i hi ↦ ih (i + 1) (by have := mem_range.mp hi; lia)
      · congr 1
        refine sum_congr rfl fun i hi ↦ ?_
        have := mem_range.mp hi
        rw [ih (i + 1) (by lia), ih (n - i) (by lia)]
      · refine sum_congr rfl fun k hk ↦ sum_congr rfl fun i hi ↦ ?_
        have := mem_range.mp hk
        have := mem_range.mp hi
        rw [ih (i + 1) (by lia), ih (k - i) (by lia)]

end RealRooted.BigDescents132.Lee

namespace RealRooted.BigDescents132

/-- The existing family counts big descents in actual 132-avoiding permutations. -/
theorem bigDescentPoly_eq_enumerator (n : ℕ) :
    (bigDescentPoly n : ℝ[X]) = Lee.bigDescentPoly n {Lee.pat132} :=
  (Lee.b132_eq_bigDescentPoly n).symm

/-- The existing quadratic generating series has the literal enumerators as coefficients. -/
theorem nonemptySeries_eq_enumeratorSeries :
    nonemptySeries (R := ℝ) = PowerSeries.mk (fun
      | 0 => 0
      | n + 1 => Lee.b132 (n + 1)) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero => exact coeff_nonemptySeries_zero
  | succ n => exact (coeff_nonemptySeries_succ n).trans (Lee.b132_eq_bigDescentPoly _).symm

/-- The discriminant in Lee's analytic proof is the reciprocal of the existing quartic. -/
theorem eval_quartic_eq_delta (s : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ((Quartic.polynomial s).map (algebraMap ℝ ℂ)).eval w =
      w ^ 4 * Lee.delta w⁻¹ (s : ℂ) := by
  simp only [Quartic.polynomial, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Lee.delta, map_mul, map_pow, map_ofNat, RCLike.algebraMap_eq_ofReal]
  field_simp [hw]
  ring_nf
  rfl

end RealRooted.BigDescents132
