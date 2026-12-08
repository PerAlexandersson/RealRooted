module

public import RealRooted.BasisTransform.TranslationLahCoefficientLimits
public import RealRooted.BasisTransform.TranslationLahPositiveMeasure
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Basic
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import RealRooted.Mathlib.RingTheory.PowerSeries.ExponentialSubstitution
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic

/-!
# Logarithmic coordinates for translation--Lah limits

The formal logarithm of the row EGF separates the translation moments from
the Lah parameter. This supplies their limits directly from row coefficients
in issue #2185. The logarithm/exponential cancellation uses Mathlib's formal
substitution identities; the same argument appears in Tau Ceti's
`RingTheory/PowerSeries/Log.lean` (Apache-2.0).
-/

public section

open Polynomial Filter Topology
open scoped PowerSeries.WithPiTopology

namespace RealRooted

noncomputable section

/-- The formal logarithm of a translation--Lah EGF separates its two parameters. -/
theorem logOf_translationLahEGFSeries (β : ℝ) {L : PowerSeries ℝ}
    (hL : PowerSeries.constantCoeff L = 0) :
    PowerSeries.logOf (translationLahEGFSeries β L) =
      L.map C + PowerSeries.C X * (translationLahSubstitutionSeries β).map C := by
  have hLm : PowerSeries.constantCoeff (L.map C) = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.map, MvPowerSeries.constantCoeff_map,
      ← PowerSeries.constantCoeff_eq, hL, map_zero]
  have hB : PowerSeries.constantCoeff
      (PowerSeries.C X * (translationLahSubstitutionSeries β).map C) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_eq,
      PowerSeries.map, MvPowerSeries.constantCoeff_map, ← PowerSeries.constantCoeff_eq,
      constantCoeff_translationLahSubstitutionSeries, map_zero, mul_zero]
  have hmap : ((PowerSeries.exp ℝ).subst L).map C =
      (PowerSeries.exp ℝ[X]).subst (L.map C) := by
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hL),
      PowerSeries.map_exp]
    rfl
  rw [translationLahEGFSeries, hmap, ← PowerSeries.subst_exp_add hLm hB]
  let G := L.map C + PowerSeries.C X * (translationLahSubstitutionSeries β).map C
  have hG : PowerSeries.constantCoeff G = 0 := by
    rw [map_add, hLm, hB, add_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hG
  have hsub : (PowerSeries.exp ℝ[X]).subst G - 1 =
      (PowerSeries.exp ℝ[X] - 1).subst G := by
    have hone : (1 : PowerSeries ℝ[X]).subst G = 1 := by
      rw [← PowerSeries.coe_substAlgHom hs, map_one]
    rw [PowerSeries.subst_sub hs, hone]
  change PowerSeries.logOf ((PowerSeries.exp ℝ[X]).subst G) = G
  rw [PowerSeries.logOf_eq, hsub,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hs,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hs]

/-- The constant polynomial coefficient of the logarithmic EGF recovers
its prefactor logarithm. -/
theorem coeff_zero_logOf_translationLahEGFSeries (β : ℝ) {L : PowerSeries ℝ}
    (hL : PowerSeries.constantCoeff L = 0) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.logOf (translationLahEGFSeries β L))).coeff 0 =
      PowerSeries.coeff n L := by
  rw [logOf_translationLahEGFSeries β hL, map_add, coeff_add]
  change (C (PowerSeries.coeff n L)).coeff 0 +
    (PowerSeries.coeff n
      (PowerSeries.C X * (translationLahSubstitutionSeries β).map C)).coeff 0 = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, coeff_C_zero,
    coeff_X_mul_zero, add_zero]

/-- The linear polynomial coefficient of the logarithmic EGF recovers
the Lah substitution series. -/
theorem coeff_one_logOf_translationLahEGFSeries (β : ℝ) {L : PowerSeries ℝ}
    (hL : PowerSeries.constantCoeff L = 0) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.logOf (translationLahEGFSeries β L))).coeff 1 =
      PowerSeries.coeff n (translationLahSubstitutionSeries β) := by
  rw [logOf_translationLahEGFSeries β hL, map_add, coeff_add]
  change (C (PowerSeries.coeff n L)).coeff 1 +
    (PowerSeries.coeff n
      (PowerSeries.C X * (translationLahSubstitutionSeries β).map C)).coeff 1 = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, coeff_C, ite_eq_right one_ne_zero,
    coeff_X_mul, coeff_C_zero, zero_add]

/-- Translation--Lah EGFs are normalized at degree zero. -/
theorem constantCoeff_translationLahEGFSeries (β : ℝ) {L : PowerSeries ℝ}
    (hL : PowerSeries.constantCoeff L = 0) :
    PowerSeries.constantCoeff (translationLahEGFSeries β L) = 1 := by
  have hc : PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst L) = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hL,
      PowerSeries.constantCoeff_exp, map_one]
  have hb : PowerSeries.constantCoeff
      (PowerSeries.C X * (translationLahSubstitutionSeries β).map C) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_eq,
      PowerSeries.map, MvPowerSeries.constantCoeff_map, ← PowerSeries.constantCoeff_eq,
      constantCoeff_translationLahSubstitutionSeries, map_zero, mul_zero]
  simp only [PowerSeries.map] at hb
  rw [translationLahEGFSeries, map_mul, PowerSeries.constantCoeff_eq,
    PowerSeries.map, MvPowerSeries.constantCoeff_map, ← PowerSeries.constantCoeff_eq, hc,
    map_one, one_mul, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero hb,
    PowerSeries.constantCoeff_exp, map_one]

/-- Formal logarithms of normalized polynomial-valued series are continuous
in each of their two coefficient indices. -/
theorem tendsto_coeff_coeff_logOf
    {ι : Type*} {l : Filter ι} {Fs : ι → PowerSeries ℝ[X]} {F : PowerSeries ℝ[X]}
    (hFs : ∀ i, PowerSeries.constantCoeff (Fs i) = 1)
    (hF : PowerSeries.constantCoeff F = 1)
    (ht : ∀ n k, Tendsto (fun i => (PowerSeries.coeff n (Fs i)).coeff k)
      l (𝓝 ((PowerSeries.coeff n F).coeff k))) (n k : ℕ) :
    Tendsto (fun i => (PowerSeries.coeff n (PowerSeries.logOf (Fs i))).coeff k)
      l (𝓝 ((PowerSeries.coeff n (PowerSeries.logOf F)).coeff k)) := by
  let e : ℝ[X] →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom
  have he (f : PowerSeries ℝ[X]) (j d : ℕ) :
      PowerSeries.coeff d (PowerSeries.coeff j ((MvPowerSeries.map e) f)) =
        (PowerSeries.coeff j f).coeff d := by
    change PowerSeries.coeff d (e (PowerSeries.coeff j f)) = _
    dsimp only [e]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  have hmap : ∀ j, Tendsto (fun i => PowerSeries.coeff j ((Fs i).map e))
      l (𝓝 (PowerSeries.coeff j (F.map e))) := by
    intro j
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
    intro d
    simpa only [PowerSeries.map, he] using ht j d
  have hz (f : PowerSeries ℝ[X]) (hf : PowerSeries.constantCoeff f = 1) :
      PowerSeries.constantCoeff (f.map e - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_eq,
      PowerSeries.map, MvPowerSeries.constantCoeff_map, ← PowerSeries.constantCoeff_eq,
      hf, map_one, sub_self]
  have hh := PowerSeries.WithPiTopology.tendsto_coeff_subst_of_constantCoeff_zero
    (fun i => hz (Fs i) (hFs i)) (hz F hF)
    (F := fun _ => PowerSeries.log (PowerSeries ℝ)) (fun _ => tendsto_const_nhds)
    (fun j => by simpa only [map_sub] using (hmap j).sub tendsto_const_nhds) n
  have hc := (PowerSeries.WithPiTopology.continuous_coeff _ k).continuousAt.tendsto.comp hh
  have hm (f : PowerSeries ℝ[X]) (hf : PowerSeries.constantCoeff f = 1) :
      ((PowerSeries.logOf f).map e) = PowerSeries.logOf (f.map e) := by
    exact PowerSeries.map_logOf e f hf
  simp only [← PowerSeries.logOf_eq] at hc
  rw [← hm F hF] at hc
  simp_rw [← hm _ (hFs _)] at hc
  simpa only [Function.comp_def, PowerSeries.map, he] using hc

end
end RealRooted
