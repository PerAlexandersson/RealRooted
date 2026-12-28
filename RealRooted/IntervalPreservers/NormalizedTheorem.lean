module

public import RealRooted.IntervalPreservers.MoveZero
public import RealRooted.IntervalPreservers.RealExclusion
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex

/-!
# The exact-degree theorem after normalization

We complete the extremal argument in `t:main` of the interval-preserver manuscript.
The output may have multiple zeros or vanish on other interval inputs.
-/

open Polynomial Set RealRooted Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem exists_higher_near (z : ℂ) {P : ℂ → Prop} (h : ∀ᶠ ζ in 𝓝 z, P ζ) :
    ∃ ζ : ℂ, z.im < ζ.im ∧ P ζ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨z + (ε : ℂ) * Complex.I, ?_, hball ?_⟩
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    linarith
  · have hd : dist (z + (ε : ℂ) * Complex.I) z = ε := by
      rw [dist_eq_norm]
      simp [abs_of_pos hε]
    rw [hd]
    dsimp [ε]
    linarith

/-- No surviving output has an upper-half-plane zero after normalization
(`t:main`, AlexanderssonFormalizations issue 284). -/
theorem NormalizedColumns.no_upper_root {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hne : S (tupleInput u) ≠ 0)
    (z : ℂ) (hz : (complexify (S (tupleInput u))).IsRoot z) : ¬ 0 < z.im := by
  intro him
  obtain ⟨v, hv, hvne, ζ, hζ, hζim, hmax⟩ :=
    hS.exists_extreme_root J htest u hu hne z hz him
  obtain ⟨w, hw, hwroot, hwL, hwmaxL, hwmaxQ⟩ :=
    hS.exists_extreme_input ζ v hv hvne hζ
  let p := tupleInput w
  have hpm : p.Monic := tupleInput_monic w
  have hpdeg : p.natDegree = n := tupleInput_natDegree w
  have hpr : IsRealRootedIn (Icc (0 : ℝ) 1) p :=
    input_rooted _ (List.ofFn w) (by simpa using hw)
  have hopt := optimalInput_of_tuple S w ζ hwmaxL hwmaxQ
  obtain ⟨q, g, hqm, hqr, hgm, hgr, hgs, heq, hgcard⟩ :=
    exists_interior_factor p hpr hpm
  have hinj := hopt.factorEvaluation_injective hpdeg hwroot heq hqm hqr hgm hgr hgs
  have hr := hopt.interior_degree_le_two hpdeg hwroot heq hqm hqr hgm hgr hgs
  have hrone : g.natDegree ≤ 1 := by
    by_contra h
    have hr2 : g.natDegree = 2 := by lia
    have hnear := move_output_zero S p q g ζ hpdeg heq hqm hqr hgm hgr hgs hr2
      hwroot hwL hinj
    obtain ⟨ξ, hξim, a, ham, hadeg, har, haL, haξ⟩ := exists_higher_near ζ hnear
    obtain ⟨v', hv', hv'I⟩ := exists_tupleInput n a har ham hadeg
    have hane : S (tupleInput v') ≠ 0 := by
      rw [hv']
      intro hzero
      simp [hzero] at haL
    have hle := hmax v' hv'I hane ξ (hv'.symm ▸ haξ)
    linarith
  obtain ⟨i, j, m, hsum, t, ht, htestp⟩ :=
    eq_test_of_interior_card_le_one p hpr hpm (by lia)
  have hptest : S p = 0 ∨ IsRealRootedIn J (S p) := by
    rw [htestp]
    exact htest i j m (hsum.trans hpdeg) t ht
  have hpne : S p ≠ 0 := by intro hzero; simp [p, hzero] at hwL
  have hpout := hptest.resolve_left hpne
  have hadm := (admissible_complexify_iff J (S p)).mpr (Or.inr hpout)
  have hmapne : complexify (S p) ≠ 0 := by simpa [complexify] using hpne
  obtain ⟨x, _, hx⟩ := (hadm.resolve_left hmapne) ζ hwroot
  have : ζ.im = 0 := by rw [← hx]; simp
  linarith

/-- The normalized exact-degree implication in `t:main`, allowing zero
outputs and arbitrary compact-target gaps. -/
theorem NormalizedColumns.tuple_output_rooted {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    S (tupleInput u) = 0 ∨ IsRealRootedIn J (S (tupleInput u)) := by
  by_cases hne : S (tupleInput u) = 0
  · exact Or.inl hne
  right
  apply IsRealRootedIn.of_rootsIn hne
  · refine Polynomial.splits_of_all_roots_real fun z hz => ?_
    by_contra him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hconj : (complexify (S (tupleInput u))).IsRoot (starRingEnd ℂ z) := by
        change ((S (tupleInput u)).map Complex.ofRealHom).eval (starRingEnd ℂ z) = 0
        simpa [eval_eq_sum_range] using congrArg Star.star hz
      exact hS.no_upper_root J htest u hu hne _ hconj (by simpa using hneg)
    · exact hS.no_upper_root J htest u hu hne z hz hpos
  · intro x hx
    exact hS.real_root_mem J htest u hu hne x hx

/-- Monic exact-degree inputs pass once their one-parameter tests pass,
for a real operator already normalized by AlexanderssonFormalizations issue 283 (`t:main`). -/
theorem NormalizedColumns.exact_degree {n d : ℕ} {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : NormalizedColumns n d S) (J : Set ℝ) (htest : PassesRealTests n J S)
    (p : ℝ[X]) (hp : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hm : p.Monic)
    (hdeg : p.natDegree = n) : S p = 0 ∨ IsRealRootedIn J (S p) := by
  obtain ⟨u, hu, huI⟩ := exists_tupleInput n p hp hm hdeg
  exact hu ▸ hS.tuple_output_rooted J htest u huI

end

end

end RealRooted.IntervalPreservers
