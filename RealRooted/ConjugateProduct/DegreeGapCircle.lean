/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.DegreeGapBounds
import RealRooted.ConjugateProduct.Basic
import RealRooted.ConjugateProduct.DegreeGapContinuity
import RealRooted.ConjugateProduct.DegreeGapQuotient
import RealRooted.ConjugateProduct.DegreeGapRouche
import RealRooted.ConjugateProduct.DegreeGapWinding
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dominant ties on large level circles

For pole order `k = deg A - deg B ≥ 2`, a hypothetical unique dominant value
on a level circle supplies a continuous, nonzero outer root loop. The code's
quarter-tail inequalities give a continuous logarithm of its normalized
leading rational quotient. The winding obstruction then contradicts `1 = k n`.
Rouché supplies the outer root. No coprimality is needed.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

private theorem exists_continuous_dominant_loop {F : AddCircle (1 : ℝ) → ℂ[X]} {d : ℕ}
    (hd : d ≠ 0) (hdeg : ∀ u, (F u).degree = d)
    (hcoeff : ∀ i, Continuous (fun u => (F u).coeff i))
    (huniq : ∀ u, ∀ z ∈ (F u).roots, ∀ w ∈ (F u).roots,
      ‖z‖ = (F u).rootRadius → ‖w‖ = (F u).rootRadius → z = w) :
    ∃ g : AddCircle (1 : ℝ) → ℂ, Continuous g ∧
      ∀ u, g u ∈ (F u).roots ∧ ‖g u‖ = (F u).rootRadius := by
  have hex (u : AddCircle (1 : ℝ)) :
      ∃ z ∈ (F u).roots, ‖z‖ = (F u).rootRadius := by
    apply exists_norm_eq_rootRadius
    rwa [natDegree_eq_of_degree_eq_some (hdeg u)]
  choose g hroot hnorm using hex
  have hmax (u) (z) (hz : z ∈ (F u).roots) : ‖z‖ ≤ ‖g u‖ := by
    rw [hnorm u]
    exact norm_le_rootRadius hz
  refine ⟨g, continuous_iff_continuousAt.mpr (fun u => ?_), fun u => ⟨hroot u, hnorm u⟩⟩
  apply continuousAt_of_isRoot_of_unique_dominant
    (fun i _ => (hcoeff i).continuousAt) hdeg hroot hmax
  intro z hz hne
  apply lt_of_le_of_ne (hmax u z hz)
  intro he
  exact hne (huniq u z hz (g u) (hroot u) (he.trans (hnorm u)) (hnorm u))

private theorem not_continuous_outer_root_loop {A B : ℂ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hgap : 2 ≤ A.natDegree - B.natDegree) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hAtail : 4 * coefficientMagnitudeBound A.eraseLead r <
      ‖A.leadingCoeff‖ * r ^ A.natDegree)
    (hBtail : 4 * coefficientMagnitudeBound B.eraseLead r <
      ‖B.leadingCoeff‖ * r ^ B.natDegree)
    {g : AddCircle (1 : ℝ) → ℂ} (hg : Continuous g) (hout : ∀ u, r < ‖g u‖)
    (hroot : ∀ u, A.eval (g u) = ((T : ℂ) * fourier 1 u) * B.eval (g u)) : False := by
  let k := A.natDegree - B.natDegree
  let c := A.leadingCoeff / B.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hA) (leadingCoeff_ne_zero.mpr hB)
  have hT₀ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hfourier (u : AddCircle (1 : ℝ)) : fourier 1 u ≠ 0 := by
    rw [fourier_apply]
    exact Circle.coe_ne_zero _
  have hclose (u : AddCircle (1 : ℝ)) :
      ‖(c * g u ^ k) / ((T : ℂ) * fourier 1 u) - 1‖ < 1 :=
    norm_leading_quotient_sub_one_lt hA hB (by lia) hr (hout u).le
      (mul_ne_zero hT₀ (hfourier u)) hAtail hBtail (hroot u)
  have hlog : TauCeti.HasContinuousLogOn
      (fun u => (c * g u ^ k) / ((T : ℂ) * fourier 1 u)) Set.univ := by
    apply TauCeti.hasContinuousLogOn_of_mapsTo_slitPlane
    · exact ((continuous_const.mul (hg.pow k)).div
        (continuous_const.mul (fourier 1).continuous)
        (fun u => mul_ne_zero hT₀ (hfourier u))).continuousOn
    · intro u _
      have h := Complex.mem_slitPlane_of_norm_lt_one (hclose u)
      convert h using 1; ring
  have hlog' : TauCeti.HasContinuousLogOn (fun u => g u ^ k / fourier 1 u) Set.univ := by
    apply (hlog.mul (TauCeti.hasContinuousLogOn_const (div_ne_zero hT₀ hc))).congr
    intro u _
    dsimp only
    field_simp [hc, hT₀, hfourier u]
  exact not_hasContinuousLogOn_pow_div_fourier one_ne_zero hg
    (fun u => norm_pos_iff.mp (hr.trans (hout u))) hgap hlog'

/-- The code's quantitative certificate forces two distinct dominant values
at some level on every sufficiently large circle, for every degree gap at least two. -/
theorem exists_distinct_dominant_on_level_circle {A B : ℂ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hgap : 2 ≤ A.natDegree - B.natDegree) {r T : ℝ} (hr : 0 < r)
    (hAtail : 4 * coefficientMagnitudeBound A.eraseLead r <
      ‖A.leadingCoeff‖ * r ^ A.natDegree)
    (hBtail : 4 * coefficientMagnitudeBound B.eraseLead r <
      ‖B.leadingCoeff‖ * r ^ B.natDegree)
    (hT : coefficientMagnitudeBound A r /
      (‖B.leadingCoeff‖ * r ^ B.natDegree - coefficientMagnitudeBound B.eraseLead r) < T) :
    ∃ y : ℂ, ‖y‖ = T ∧ ∃ z ∈ (A - C y * B).roots, ∃ w ∈ (A - C y * B).roots,
      z ≠ w ∧ ‖z‖ = ‖w‖ ∧ ∀ v ∈ (A - C y * B).roots, ‖v‖ ≤ ‖z‖ := by
  classical
  have hdeg : B.natDegree < A.natDegree := by lia
  have hden : 0 < ‖B.leadingCoeff‖ * r ^ B.natDegree -
      coefficientMagnitudeBound B.eraseLead r := by
    linarith [coefficientMagnitudeBound_nonneg B.eraseLead hr.le]
  have hTpos : 0 < T := lt_of_le_of_lt
    (div_nonneg (coefficientMagnitudeBound_nonneg A hr.le) hden.le) hT
  let F : AddCircle (1 : ℝ) → ℂ[X] := fun u => A - C ((T : ℂ) * fourier 1 u) * B
  have hnat (u) : (F u).natDegree = A.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ B).trans_lt hdeg)
  have hFne (u) : F u ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [hnat]
    lia
  have hFdeg (u) : (F u).degree = A.natDegree := by rw [degree_eq_natDegree (hFne u), hnat]
  have hcoeff (i) : Continuous (fun u => (F u).coeff i) := by
    dsimp only [F]
    simp only [coeff_sub, coeff_C_mul]
    exact continuous_const.sub ((continuous_const.mul (fourier 1).continuous).mul continuous_const)
  have hnorm (u : AddCircle (1 : ℝ)) : ‖(T : ℂ) * fourier 1 u‖ = T := by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hTpos]
  by_contra hnot
  have huniq (u) (z) (hz : z ∈ (F u).roots) (w) (hw : w ∈ (F u).roots)
      (hzn : ‖z‖ = (F u).rootRadius) (hwn : ‖w‖ = (F u).rootRadius) : z = w := by
    by_contra hne
    exact hnot ⟨(T : ℂ) * fourier 1 u, hnorm u, z, hz, w, hw, hne,
      hzn.trans hwn.symm, fun v hv => hzn ▸ norm_le_rootRadius hv⟩
  obtain ⟨g, hg, hgr⟩ := exists_continuous_dominant_loop (by lia : A.natDegree ≠ 0)
    hFdeg hcoeff huniq
  have hout (u) : r < ‖g u‖ := by
    have hy : (T : ℂ) * fourier 1 u ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hTpos)
    obtain ⟨z, hz, hzr⟩ := exists_root_norm_gt_sub_C_mul hB hdeg hy
      (fun z hz => norm_eval_lt_level_mul_of_quotient_bound hr.le hBtail hT (hnorm u) hz)
    exact hzr.trans_le ((hgr u).2 ▸ norm_le_rootRadius hz)
  apply not_continuous_outer_root_loop hA hB hgap hr hTpos hAtail hBtail hg hout
  intro u
  have he := (isRoot_of_mem_roots (hgr u).1).eq_zero
  simpa only [F, eval_sub, eval_mul, eval_C, sub_eq_zero] using he

end Polynomial
