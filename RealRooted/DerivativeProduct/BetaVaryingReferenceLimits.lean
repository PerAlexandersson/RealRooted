module

import RealRooted.DerivativeProduct.BetaVaryingMean
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Mathlib.Topology.Defs.Filter
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.OrderedBellTransport
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic

/-!
# Varying-parameter geometric means and concentration at zero

The reference means tend to `-1/2` precisely when `β / N` tends to zero.
The empirical measures approach the point mass at zero in Wasserstein distance
precisely when `β / N` tends to infinity. These are genuine limit equivalences
deduced from the exact finite mean; no limiting-density theorem is used.

Source: the unpublished root-distribution note in RealRooted #2370, equation (6)
and the point-mass criterion following Theorem 2.
-/

public section

open Polynomial Filter Topology MeasureTheory

namespace RealRooted

private theorem geometric_mean_normalized {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n ≠ 0) :
    (generalizedGeometricPolynomial β n).roots.sum / n =
      -(1 - 1 / (n : ℝ)) / (2 * (1 + β / n - 1 / n)) := by
  rw [roots_sum_generalizedGeometricPolynomial_div hβ hn]
  have hr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

private theorem parameter_eq_geometric_mean {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) :
    β / n = -(1 - 1 / (n : ℝ)) /
      (2 * ((generalizedGeometricPolynomial β n).roots.sum / n)) - 1 + 1 / n := by
  rw [roots_sum_generalizedGeometricPolynomial_div hβ (by lia)]
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < β + n - 1 := by linarith
  have hpred : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hpred]
  ring

/-- The varying reference means tend to `-1/2` exactly in the sublinear parameter regime.
This establishes the mean obstruction in the necessity part of Theorem 2. -/
theorem tendsto_geometric_mean_iff {β : ℕ → ℝ} {N : ℕ → ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (generalizedGeometricPolynomial (β n) (N n)).roots.sum / N n)
      atTop (𝓝 (-(1 / 2 : ℝ))) ↔
      Tendsto (fun n => β n / N n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  constructor
  · intro hm
    have hc := (((h1.sub hi).neg.div (hm.const_mul 2)
      (by norm_num : (2 : ℝ) * -(1 / 2) ≠ 0)).sub h1).add hi
    apply Tendsto.congr' ((hN.eventually (eventually_ge_atTop 2)).mono
      (fun n hn => (parameter_eq_geometric_mean (hβ n) hn).symm))
    convert hc using 1
    norm_num
  · intro hb
    have hc := (h1.sub hi).neg.div
      (((tendsto_const_nhds.add hb).sub hi).const_mul 2)
      (by norm_num : (2 : ℝ) * (1 + 0 - 0) ≠ 0)
    apply Tendsto.congr' ((hN.eventually (eventually_ge_atTop 1)).mono
      (fun n hn => (geometric_mean_normalized (hβ n) (by lia)).symm))
    convert hc using 1
    norm_num

/-- Convergence to the parameter-one reference in Wasserstein distance forces a sublinear
parameter. This is the necessity direction of Theorem 2, without a density hypothesis. -/
theorem tendsto_parameter_div_of_geometric_reference {β : ℕ → ℝ} {N : ℕ → ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop)
    (hw : Tendsto (fun n => (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (generalizedGeometricPolynomial (β n) (N n)))
      (empiricalRootMeasure (generalizedGeometricPolynomial 1 (N n)))).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n => β n / N n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  have hm := (tendsto_geometric_mean_iff (fun _ => one_pos) hN).mpr hi
  have ha : Tendsto (fun n =>
      |(generalizedGeometricPolynomial (β n) (N n)).roots.sum / N n -
        (generalizedGeometricPolynomial 1 (N n)).roots.sum / N n|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) ?_ hw
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    have hd := natDegree_generalizedGeometricPolynomial (hβ n) (N n)
    rw [wassersteinEDist_empiricalRootMeasure_toReal
      (isRealRootedIn_generalizedGeometricPolynomial (hβ n) _).splits
      (isRealRootedIn_generalizedGeometricPolynomial one_pos _).splits
      (hd.trans (natDegree_generalizedGeometricPolynomial one_pos _).symm)
      (hd.trans_ne (by lia)), hd]
    exact abs_geometric_mean_sub_le_rootDistance (hβ n) one_pos _
  have hs := (tendsto_zero_iff_abs_tendsto_zero _).mpr ha
  apply (tendsto_geometric_mean_iff hβ hN).mp
  convert hs.add hm using 1
  · funext n
    ring
  · norm_num
private theorem geometric_dirac_normalized {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (generalizedGeometricPolynomial β n))
      (Measure.dirac (0 : ℝ))).toReal =
      (1 - 1 / (n : ℝ)) / (2 * (1 + β / n - 1 / n)) := by
  rw [wasserstein_generalizedGeometricPolynomial_dirac hβ hn]
  have hr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

private theorem parameter_eq_geometric_dirac {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) :
    β / n = ((1 - 1 / (n : ℝ)) / 2) *
      ((TauCeti.wassersteinEDist 1
        (empiricalRootMeasure (generalizedGeometricPolynomial β n))
        (Measure.dirac (0 : ℝ))).toReal)⁻¹ - 1 + 1 / n := by
  rw [wasserstein_generalizedGeometricPolynomial_dirac hβ (by lia)]
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < β + n - 1 := by linarith
  have hpred : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hpred]
  ring

/-- The generalized geometric empirical measures concentrate at zero if and only if
the positive parameter grows faster than the degree. This is the exact point-mass
criterion stated after Theorem 2, for any degree sequence tending to infinity. -/
theorem tendsto_wasserstein_geometric_dirac_iff {β : ℕ → ℝ} {N : ℕ → ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure (generalizedGeometricPolynomial (β n) (N n)))
      (Measure.dirac (0 : ℝ))).toReal) atTop (𝓝 0) ↔
      Tendsto (fun n => β n / N n) atTop atTop := by
  have hi : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hN).const_div_atTop 1
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  constructor
  · intro hw
    have hp : ∀ᶠ n in atTop, 0 < (TauCeti.wassersteinEDist 1
        (empiricalRootMeasure (generalizedGeometricPolynomial (β n) (N n)))
        (Measure.dirac (0 : ℝ))).toReal := by
      filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
      rw [wasserstein_generalizedGeometricPolynomial_dirac (hβ n) (by lia)]
      have hnr : (2 : ℝ) ≤ N n := by exact_mod_cast hn
      exact div_pos (by linarith) (by nlinarith [hβ n])
    have hw' := (tendsto_nhdsWithin_iff.mpr ⟨hw, hp⟩).inv_tendsto_nhdsGT_zero
    have hf : Tendsto (fun n => (1 - 1 / (N n : ℝ)) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
      convert (tendsto_const_nhds.sub hi).div_const 2 using 1
      norm_num
    have hc := (hf.pos_mul_atTop (by norm_num) hw').atTop_add
      ((tendsto_const_nhds (x := (-1 : ℝ))).add hi)
    apply Tendsto.congr' ((hN.eventually (eventually_ge_atTop 2)).mono
      (fun n hn => (parameter_eq_geometric_dirac (hβ n) hn).symm))
    convert hc using 1
    funext n
    simp only [Pi.inv_apply]
    ring
  · intro hb
    have hd := hb.atTop_add (h1.sub hi)
    have hd' := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).pos_mul_atTop
      (by norm_num) hd
    have hc := (h1.sub hi).div_atTop hd'
    apply Tendsto.congr' ((hN.eventually (eventually_ge_atTop 1)).mono
      (fun n hn => (geometric_dirac_normalized (hβ n) (by lia)).symm))
    convert hc using 1
    funext n
    congr 2
    ring

end RealRooted
