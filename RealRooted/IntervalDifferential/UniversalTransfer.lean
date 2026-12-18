/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.IntervalDifferential.FactorShapes
import RealRooted.IntervalDifferential.QuarticBounds
import RealRooted.IntervalDifferential.LinearInsertion
import RealRooted.IntervalDifferential.QuadraticInsertion
import RealRooted.IntervalDifferential.ParityQuarticFactor
import RealRooted.Mathlib.Algebra.Polynomial.RealQuadraticFactor
import RealRooted.IntervalDifferential.Degree
import RealRooted.IntervalDifferential.CubicDisk
public import RealRooted.IntervalDifferential.Basic
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Universal transfer for the centered zigzag operator

Appendix C.4 of `alternating_eulerian_shorter_proof.md`: a cubic or quartic
seed, followed by real linear and conjugate-pair insertions, transfers a
complex root disk for a parity polynomial to simple roots in `(-1,1)`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.IntervalDifferential

private def intervalSimple (F : ℝ[X]) : Prop :=
  F.Splits ∧ F.roots.Nodup ∧ ∀ r ∈ F.roots, -1 < r ∧ r < 1

private theorem intervalSimple_of_monic_remainder (S R : ℝ[X])
    (hS0 : S ≠ 0) (hSdeg : 4 ≤ S.natDegree)
    (hSgood : intervalSimple (zigzagTransform S))
    (hRmonic : R.Monic)
    (hRdisk : ∀ c : ℂ, (R.map (algebraMap ℝ ℂ)).eval c = 0 →
      Complex.normSq c ≤ 13 / 3) :
    intervalSimple (zigzagTransform (R * S)) := by
  have hF (U : ℝ[X]) (hU : U.Monic) : zigzagTransform (U * S) ≠ 0 ∧
      4 ≤ (zigzagTransform (U * S)).natDegree :=
    ⟨zigzagTransform_ne_zero _ (mul_ne_zero hU.ne_zero hS0),
      by rw [zigzagTransform_natDegree, hU.natDegree_mul' hS0]; lia⟩
  have lin (a : ℝ) (V : ℝ[X]) (hV : V.Monic) (h : intervalSimple (zigzagTransform (V * S)))
      (ha : a ^ 2 ≤ 13 / 3) : intervalSimple (zigzagTransform ((X - C a) * V * S)) := by
    rw [mul_assoc, zigzagTransform_linear_mul]
    exact zigzagLinearFactor_roots _ a h.1 (hF V hV).1 h.2.1 h.2.2 (by nlinarith) (by nlinarith)
  induction hn : R.natDegree using Nat.strong_induction_on generalizing R with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa [eq_one_of_monic_natDegree_zero hRmonic hn] using hSgood
  obtain ⟨A, U, hA, rfl⟩ :=
    (show IsMonicOfDegree R (n - 1 + 1) from ⟨by lia, hRmonic⟩).eq_isMonicOfDegree_one_or_two_mul
  have hU := hA.elim (·.monic) (·.monic) |>.of_mul_monic_left hRmonic
  have hUdeg : U.natDegree < n := by
    have := (hA.elim (·.monic) (·.monic)).natDegree_mul hU
    rcases hA with hA | hA <;> rw [hA.natDegree_eq] at this <;> lia
  have hAdisk := root_normSq_le_of_dvd (dvd_mul_right A U) hRdisk
  have hUgood := ih _ hUdeg U hU (root_normSq_le_of_dvd (dvd_mul_left U A) hRdisk) rfl
  rcases hA with hA | hA
  · obtain ⟨a, rfl⟩ : ∃ a, A = X - C a :=
      ⟨-A.coeff 0, by rw [hA.monic.eq_X_add_C hA.natDegree_eq]; simp⟩
    exact lin a U hU hUgood (real_linear_sq_le_of_disk a hAdisk)
  rcases hA.monic.eq_mul_X_sub_C_or_sq_add_C_sq hA.natDegree_eq with
    ⟨a, t, rfl⟩ | ⟨a, b, _, rfl⟩
  · rw [mul_assoc (X - C a)]
    exact lin a _ ((monic_X_sub_C t).mul hU) (lin t U hU hUgood (real_linear_sq_le_of_disk t
      (root_normSq_le_of_dvd (dvd_mul_left _ _) hAdisk)))
      (real_linear_sq_le_of_disk a (root_normSq_le_of_dvd (dvd_mul_right _ _) hAdisk))
  · rw [mul_assoc, zigzagTransform_quadratic_mul]
    exact zigzagQuadraticFactor_roots _ a b hUgood.1 hUgood.2.1 (hF U hU).2 hUgood.2.2
      (real_pair_sq_le_of_disk a b hAdisk)

private theorem quartic_seed_monic_natDegree (k p : ℝ) :
    (X ^ 4 + C k * X ^ 2 + C p : ℝ[X]).Monic ∧
      (X ^ 4 + C k * X ^ 2 + C p : ℝ[X]).natDegree = 4 := by
  have hlow : (C k * X ^ 2 + C p : ℝ[X]).natDegree ≤ 2 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le k (X ^ 2)).trans (by simp)
    · simp
  have hdegree : (C k * X ^ 2 + C p : ℝ[X]).degree < 4 :=
    lt_of_le_of_lt (degree_le_of_natDegree_le hlow) (by norm_num)
  constructor
  · simpa only [add_assoc] using (monic_X_pow_add hdegree)
  · have hlt : (C k * X ^ 2 + C p : ℝ[X]).natDegree <
        (X ^ 4 : ℝ[X]).natDegree := by
        rw [natDegree_X_pow]
        lia
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt]
    simp

/-- Universal centered transfer, Appendix C.4: a real parity polynomial of
degree at least three with every complex root in the closed squared-radius
`13/3` disk transforms to a polynomial with simple roots in `(-1,1)`. -/
theorem zigzagTransform_parity_roots_of_disk (Q : ℝ[X]) (hQ0 : Q ≠ 0)
    (hdeg : 3 ≤ Q.natDegree)
    (hparity : Q.comp (-X) = Q ∨ Q.comp (-X) = -Q)
    (hroot : ∀ c : ℂ, (Q.map (algebraMap ℝ ℂ)).eval c = 0 →
      Complex.normSq c ≤ 13 / 3) :
    (zigzagTransform Q).Splits ∧ (zigzagTransform Q).roots.Nodup ∧
      ∀ r ∈ (zigzagTransform Q).roots, -1 < r ∧ r < 1 := by
  let M := normalize Q
  have hMmonic : M.Monic := monic_normalize hQ0
  have hMdeg : M.natDegree = Q.natDegree := natDegree_normalize
  have hMroot : ∀ c : ℂ, (M.map (algebraMap ℝ ℂ)).eval c = 0 →
      Complex.normSq c ≤ 13 / 3 :=
    root_normSq_le_of_dvd (normalize_dvd_iff.mpr dvd_rfl) hroot
  have hMform : M = C Q.leadingCoeff⁻¹ * Q := by
    rw [show M = normalize Q by rfl, normalize_apply,
      coe_normUnit_of_ne_zero hQ0, mul_comm]
  have hMparity : M.comp (-X) = M ∨ M.comp (-X) = -M := by
    rcases hparity with heven | hodd
    · left
      rw [hMform, mul_comp, C_comp, heven]
    · right
      rw [hMform, mul_comp, C_comp, hodd]
      ring
  have hMgood : intervalSimple (zigzagTransform M) := by
    by_cases hthree : M.natDegree = 3
    · obtain ⟨k, hshape⟩ := monic_parity_cubic_shape hMmonic hthree hMparity
      rw [hshape] at hMroot ⊢
      exact zigzagTransform_cubic_roots_of_disk k hMroot
    · have hfour : 4 ≤ M.natDegree := by lia
      obtain ⟨k, p, hfactor⟩ :=
        exists_even_quartic_divisor_of_parity M hfour hMparity
      let S : ℝ[X] := X ^ 4 + C k * X ^ 2 + C p
      have hSmonic : S.Monic := (quartic_seed_monic_natDegree k p).1
      have hSdegree : S.natDegree = 4 := (quartic_seed_monic_natDegree k p).2
      have hS0 : S ≠ 0 := hSmonic.ne_zero
      have hSdvd : S ∣ M := hfactor
      obtain ⟨R, hMR⟩ := hSdvd
      have hSdvd : S ∣ M := ⟨R, hMR⟩
      have hSRmonic : (S * R).Monic := hMR ▸ hMmonic
      have hRmonic : R.Monic := hSmonic.of_mul_monic_left hSRmonic
      have hSdisk : ∀ c : ℂ, (S.map (algebraMap ℝ ℂ)).eval c = 0 →
          Complex.normSq c ≤ 13 / 3 := root_normSq_le_of_dvd hSdvd hMroot
      have hRdisk : ∀ c : ℂ, (R.map (algebraMap ℝ ℂ)).eval c = 0 →
          Complex.normSq c ≤ 13 / 3 :=
        root_normSq_le_of_dvd (P := R) (Q := M)
          ⟨S, by rw [hMR]; ring⟩ hMroot
      have hSgood : intervalSimple (zigzagTransform S) :=
        zigzagTransform_quartic_roots_of_disk k p hSdisk
      have hresult := intervalSimple_of_monic_remainder S R hS0
        (by rw [hSdegree]) hSgood hRmonic hRdisk
      simpa only [hMR, mul_comm] using hresult
  have hQlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
  have hQform : Q = C Q.leadingCoeff * M := by
    rw [hMform, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hQlc, map_one, one_mul]
  rw [hQform, zigzagTransform_C_mul]
  refine ⟨hMgood.1.C_mul _, ?_, ?_⟩
  · simpa only [roots_C_mul _ hQlc] using hMgood.2.1
  · intro r hr
    rw [roots_C_mul _ hQlc] at hr
    exact hMgood.2.2 r hr

end RealRooted.IntervalDifferential
