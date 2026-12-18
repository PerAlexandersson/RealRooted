/-
Copyright (c) 2026 Bowen Zuo and Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bowen Zuo, Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificate
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K3
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K4
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K5
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K6
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K7
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K8
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K9
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K10
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K11
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificates.K12
import RealRooted.IntervalDifferential.ConvolutionBounds
import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.MixtureTransfer
import Mathlib.Tactic

/-!
# Uniform bounds from short-cutoff certificates

The checked short-cutoff anchors bound every later row through the Euler tail estimate.
Together with the long-cutoff estimate, this covers all ranks from eighteen.

Adapted from Bowen Zuo, cycle-minimum-descent-real-roots v1.0.0 (Apache-2.0).
-/

public noncomputable section

open Finset

namespace RealRooted.LongCycleDescents.Structural

open IntervalDifferential

/-- Every short cutoff has both checked prefix margins and a tail anchor. -/
theorem exists_shortCertificates {k : ℕ} (hk : 3 ≤ k) (hk12 : k ≤ 12) :
    ∃ H ≤ 31, shortTailCertificate k H = true ∧ shortPrefixCertificate k H = true := by
  interval_cases k
  · exact ⟨18, by decide, checked3, checked3_prefix⟩
  · exact ⟨23, by decide, checked4, checked4_prefix⟩
  · exact ⟨24, by decide, checked5, checked5_prefix⟩
  · exact ⟨25, by decide, checked6, checked6_prefix⟩
  · exact ⟨25, by decide, checked7, checked7_prefix⟩
  · exact ⟨27, by decide, checked8, checked8_prefix⟩
  · exact ⟨27, by decide, checked9, checked9_prefix⟩
  · exact ⟨29, by decide, checked10, checked10_prefix⟩
  · exact ⟨29, by decide, checked11, checked11_prefix⟩
  · exact ⟨31, by decide, checked12, checked12_prefix⟩

/-- Every short cutoff has a checked anchor at rank at most thirty-one. -/
theorem exists_shortTailCertificate {k : ℕ} (hk : 3 ≤ k) (hk12 : k ≤ 12) :
    ∃ H ≤ 31, shortTailCertificate k H = true := by
  obtain ⟨H, hH, hc, _⟩ := exists_shortCertificates hk hk12
  exact ⟨H, hH, hc⟩

end RealRooted.LongCycleDescents.Structural

open Polynomial Finset

namespace RealRooted.LongCycleDescents.Structural

open IntervalDifferential

/-- A finite tail check proves strict coefficient dominance at every subsequent rank. -/
theorem coefficientNorm_lt_of_shortTailCertificate {k H n : ℕ} (hk : k ≤ 66)
    (hH : H ≤ 64) (hn : H ≤ n) (hc : shortTailCertificate k H = true) :
    coefficientNorm (4 / 5 : ℚ) (lossRow k n - C ((lossRow k n).coeff 0)) <
      (lossRow k n).coeff 0 := by
  have hchecked := shortTailCertificate_sound hk hc
  let e i := coefficientNorm (4 / 5 : ℚ) (differenceRow k i)
  have he i : 0 ≤ e i := coefficientNorm_nonneg (by norm_num) _
  have hrec (i : ℕ) (hi : i ≠ 0) : (i : ℚ) * e i ≤
      ∑ j ∈ range i, shortKernelNorm k (i - j) * e j := by
    have hh := coefficientNorm_eulerCoeff_equation (by norm_num : (0 : ℚ) ≤ 4 / 5)
      (-shortKernel k) hi
    simpa only [e, differenceRow, Pi.neg_apply, coefficientNorm_neg, shortKernelNorm_eq] using hh
  have htail := sum_euler_tail_bound (shortKernelNorm k) e (shortTailBound k) he hrec
    (by lia : 0 < H + 1) (by lia : H + 1 ≤ n + 1) (by
      exact fun l _ hl B => sum_shortKernelNorm_le (by lia : l ≤ 65) k B)
  have hpos : (0 : ℚ) < ((H + 1 : ℕ) : ℚ) - shortTailBound k 1 :=
    sub_pos.mpr hchecked.1
  have hb : (∑ i ∈ Ico (H + 1) (n + 1), e i) < (lossRow k H).coeff 0 -
      coefficientNorm (4 / 5 : ℚ) (lossRow k H - C ((lossRow k H).coeff 0)) := by
    apply (mul_lt_mul_iff_right₀ hpos).mp
    convert htail.trans_lt hchecked.2 using 1
  let R := ∑ i ∈ Ico (H + 1) (n + 1), differenceRow k i
  have hR : coefficientNorm (4 / 5 : ℚ) R < (lossRow k H).coeff 0 -
      coefficientNorm (4 / 5 : ℚ) (lossRow k H - C ((lossRow k H).coeff 0)) :=
    (coefficientNorm_sum_le (by norm_num) _ _).trans_lt hb
  have hrow : lossRow k n = lossRow k H + R := by
    rw [lossRow_eq_sum_differenceRow k n, lossRow_eq_sum_differenceRow k H,
      ← sum_range_add_sum_Ico (differenceRow k) (by lia : H + 1 ≤ n + 1)]
  rw [hrow]
  exact coefficientNorm_add_sub_constant_lt (by norm_num) _ _ hR

end RealRooted.LongCycleDescents.Structural

open Polynomial Finset

namespace RealRooted.LongCycleDescents.Structural

/-- Every genuine long-cutoff alphabet is strictly coefficient-dominant from rank 18. -/
theorem coefficientNorm_lossRow_sub_constant_lt_of_rank {n k : ℕ}
    (hn : 18 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    coefficientNorm (4 / 5 : ℚ) (lossRow k n - C ((lossRow k n).coeff 0)) <
      (lossRow k n).coeff 0 := by
  by_cases h13 : 13 ≤ k
  · exact coefficientNorm_lossRow_sub_constant_lt h13 hkn
  · obtain ⟨H, hH, hc, hp⟩ := exists_shortCertificates hk (by lia)
    by_cases hHn : H ≤ n
    · exact coefficientNorm_lt_of_shortTailCertificate (by lia) (by lia) hHn hc
    · exact coefficientNorm_lt_of_shortPrefixCertificate hn (by lia) hp

/-- Coefficient dominance for every actual alphabet from rank 18. -/
theorem descentAlphabetPolynomial_coefficientNorm_lt_of_rank {n k : ℕ}
    (hn : 18 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    coefficientNorm (4 / 5 : ℝ) (reflect n (descentAlphabetPolynomial n k) -
      C ((descentAlphabetPolynomial n k).coeff n)) <
      (descentAlphabetPolynomial n k).coeff n :=
  descentAlphabetPolynomial_coefficientNorm_lt_of_lossRow (by lia)
    (coefficientNorm_lossRow_sub_constant_lt_of_rank hn hk hkn)

/-- The strict `5/4` disk holds for every nonzero nonnegative alphabet mixture from rank 18. -/
theorem norm_root_sum_descentAlphabetPolynomial_lt_of_rank {n : ℕ} (hn : 18 ≤ n)
    {s : Finset ℕ} (hs : ∀ k ∈ s, 3 ≤ k ∧ k ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hp : ∃ k ∈ s, 0 < w k) {z : ℂ}
    (hz : (((∑ k ∈ s, C (w k) * descentAlphabetPolynomial n k).map
      (algebraMap ℝ ℂ)).eval z) = 0) : ‖z‖ < 5 / 4 :=
  norm_root_sum_descentAlphabetPolynomial_lt_of_dominance
    (fun k hk => descentAlphabetPolynomial_coefficientNorm_lt_of_rank hn
      (hs k hk).1 (hs k hk).2) hw hp hz

/-- All long-cutoff descent mixtures have simple nonpositive roots from rank 18. -/
theorem mixture_roots_of_rank {n : ℕ} (hn : 18 ≤ n) {s : Finset ℕ}
    (hs : ∀ k ∈ s, 3 ≤ k ∧ k ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hp : ∃ k ∈ s, 0 < w k) :
    let p := ∑ k ∈ s, C (w k) * realDescentPolynomial n k
    p ≠ 0 ∧ p.Splits ∧ p.roots.Nodup ∧ 0 ∈ p.roots ∧
      p.natDegree = n - 2 ∧ ∀ r ∈ p.roots, r ≤ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by lia⟩
  simpa only [show m + 3 - 2 = m + 1 by lia] using
    mixture_roots_of_coefficientNorm_lt (by lia : 15 ≤ m) hs
      (fun k hk => descentAlphabetPolynomial_coefficientNorm_lt_of_rank hn
        (hs k hk).1 (hs k hk).2) hw hp

/-- Every actual long-cutoff row has the structural simple-root conclusion from rank 18. -/
theorem realDescentPolynomial_roots_of_rank {n k : ℕ} (hn : 18 ≤ n)
    (hk : 3 ≤ k) (hkn : k ≤ n) :
    let p := realDescentPolynomial n k
    p ≠ 0 ∧ p.Splits ∧ p.roots.Nodup ∧ 0 ∈ p.roots ∧
      p.natDegree = n - 2 ∧ ∀ r ∈ p.roots, r ≤ 0 := by
  simpa using mixture_roots_of_rank hn (s := {k}) (w := fun _ => 1)
    (by simpa using And.intro hk hkn) (by simp) (by simp)

end RealRooted.LongCycleDescents.Structural
