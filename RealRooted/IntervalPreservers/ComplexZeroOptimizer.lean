module

public import RealRooted.IntervalPreservers.ComplexMoveZero

/-!
# A nonzero output witness on a prescribed zero slice

We choose one nonzero output coefficient and maximize its real pairing
with the original coefficient. Its value at the original input is a
positive squared modulus (`lem:moveZero`).
-/

open Polynomial RealRooted Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The compact optimizer retains a nonzero complex output through a
positive real linear functional (`lem:moveZero`). -/
theorem exists_complex_zero_optimizer (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X])
    (p : ℝ[X]) (hpm : p.Monic) (hpd : p.natDegree = n)
    (hpr : IsRealRootedIn (Icc (0 : ℝ) 1) p) (z : ℂ)
    (hne : U p ≠ 0) (hz : (U p).IsRoot z) :
    ∃ (L : ℝ[X] →ₗ[ℝ] ℝ) (a : ℝ[X]),
      (∀ b : ℝ[X], U b = 0 → L b = 0) ∧
      a.Monic ∧ a.natDegree = n ∧ IsRealRootedIn (Icc (0 : ℝ) 1) a ∧
      (U a).IsRoot z ∧ 0 < L a ∧ ComplexOptimalInput n U L a z := by
  let k := (U p).natDegree
  let c := (U p).coeff k
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hne
  let L := outputWitnessFunctional U k c
  have hL : Continuous (fun u : Fin n → ℝ => L (tupleInput u)) := by
    change Continuous (fun u : Fin n → ℝ => (star c * (U (tupleInput u)).coeff k).re)
    exact Complex.continuous_re.comp
      (continuous_const.mul (continuous_complex_map_tupleInput_coeff n k U))
  have hpos : 0 < L p := by
    change 0 < (star c * c).re
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hc
  obtain ⟨a, ham, had, har, haz, hapos, haopt⟩ :=
    exists_complex_optimal_input n U L hL p hpm hpd hpr z hz hpos
  refine ⟨L, a, ?_, ham, had, har, haz, hapos, haopt⟩
  intro b hb
  change (star c * (U b).coeff k).re = 0
  simp only [hb, coeff_zero, mul_zero, Complex.zero_re]

/-- The same zero can be realized on a nonzero output with at most two
distinct interior input roots (`lem:moveZero`, part i). -/
theorem exists_complex_zero_two_interior (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X])
    (p : ℝ[X]) (hpm : p.Monic) (hpd : p.natDegree = n)
    (hpr : IsRealRootedIn (Icc (0 : ℝ) 1) p) (z : ℂ)
    (hne : U p ≠ 0) (hz : (U p).IsRoot z) :
    ∃ a : ℝ[X], a.Monic ∧ a.natDegree = n ∧ IsRealRootedIn (Icc (0 : ℝ) 1) a ∧
      U a ≠ 0 ∧ (U a).IsRoot z ∧ (interiorRoots a).card ≤ 2 := by
  obtain ⟨L, a, hkill, ham, had, har, haz, hpos, hopt⟩ :=
    exists_complex_zero_optimizer n U p hpm hpd hpr z hne hz
  obtain ⟨q, g, hqm, hqr, hgm, hgr, hgs, heq, hgcard⟩ := exists_interior_factor a har ham
  have ha0 : U a ≠ 0 := by intro h; exact (ne_of_gt hpos) (hkill a h)
  exact ⟨a, ham, had, har, ha0, haz, hgcard ▸
    hopt.interior_degree_le_two had haz heq hqm hqr hgm hgr hgs⟩

/-- If one interior input value never realizes the prescribed zero,
all nearby complex points are realized by nonzero outputs. The output
zero is allowed to be multiple (`lem:moveZero`, part ii). -/
theorem eventually_complex_zero_realized (n : ℕ) (U : ℝ[X] →ₗ[ℝ] ℂ[X])
    (p : ℝ[X]) (hpm : p.Monic) (hpd : p.natDegree = n)
    (hpr : IsRealRootedIn (Icc (0 : ℝ) 1) p) (z : ℂ)
    (hne : U p ≠ 0) (hz : (U p).IsRoot z)
    (hno : ∀ a : ℝ[X], a.Monic → a.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) a →
      U a ≠ 0 → (U a).IsRoot z → ¬ (interiorRoots a).card ≤ 1) :
    ∀ᶠ ζ in 𝓝 z, ∃ a : ℝ[X], a.Monic ∧ a.natDegree = n ∧
      IsRealRootedIn (Icc (0 : ℝ) 1) a ∧ U a ≠ 0 ∧ (U a).IsRoot ζ := by
  obtain ⟨L, a, hkill, ham, had, har, haz, hpos, hopt⟩ :=
    exists_complex_zero_optimizer n U p hpm hpd hpr z hne hz
  have ha0 : U a ≠ 0 := by intro h; exact (ne_of_gt hpos) (hkill a h)
  obtain ⟨q, g, hqm, hqr, hgm, hgr, hgs, heq, hgcard⟩ := exists_interior_factor a har ham
  have hgle := hopt.interior_degree_le_two had haz heq hqm hqr hgm hgr hgs
  have hg2 : g.natDegree = 2 := by
    have hnot := hno a ham had har ha0 haz
    rw [← hgcard] at hnot
    lia
  have hinj := hopt.complexFactorEvaluation_injective had haz heq hqm hqr hgm hgr hgs
  filter_upwards [move_complex_output_zero U L a q g z had heq hqm hqr hgm hgr hgs hg2
    haz hpos hinj] with ζ hζ
  obtain ⟨b, hbm, hbd, hbr, hbpos, hbζ⟩ := hζ
  exact ⟨b, hbm, hbd, hbr, fun h => (ne_of_gt hbpos) (hkill b h), hbζ⟩

end

end

end RealRooted.IntervalPreservers
