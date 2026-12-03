/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.HessenbergSeries
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import RealRooted.Toeplitz.HessenbergLimits
import RealRooted.Toeplitz.HessenbergCollisions
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Smallest-modulus ties for Hessenberg inverse roots

The multiplicity-sensitive tie condition for `Q(z) - t z` includes a multiple smallest root.
This is the normalized Hessenberg tie locus in RealRooted issue #2529.
The target is the normalized Hessenberg case of P. Schmidt and F. Spitzer,
*The Toeplitz matrices of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960),
15–38, Theorem 1 (p. 20).

-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology Metric Set

namespace RealRooted.Toeplitz

/-- The two smallest inverse roots have the same modulus, counted with multiplicity.
A vanishing derivative records a repeated smallest root. -/
def HessenbergModulusTie (Q : ℂ[X]) (t : ℂ) : Prop :=
  ∃ w : ℂ, Q.eval w = t * w ∧
    (∀ z : ℂ, Q.eval z = t * z → ‖w‖ ≤ ‖z‖) ∧
    ((Q - C t * X).derivative.eval w = 0 ∨
      ∃ v : ℂ, Q.eval v = t * v ∧ v ≠ w ∧ ‖v‖ = ‖w‖)

/-- Every genuine normalized Hessenberg denominator has a smallest inverse root. -/
theorem exists_hessenberg_minimal_root (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hdeg : 2 ≤ Q.natDegree) (t : ℂ) :
    ∃ w : ℂ, Q.eval w = t * w ∧ ∀ z, Q.eval z = t * z → ‖w‖ ≤ ‖z‖ := by
  classical
  let p := Q - C t * X
  have hpn : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 0) h
    simp [p, hQ] at he
  have hd : 0 < p.natDegree := by
    rw [natDegree_hessenberg_denominator Q hdeg]
    lia
  obtain ⟨z, hz⟩ := Complex.exists_root (by exact_mod_cast
    (show (0 : WithBot ℕ) < p.degree by rw [degree_eq_natDegree hpn]; exact_mod_cast hd))
  have hs : p.roots.toFinset.Nonempty :=
    ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hpn).mpr hz)⟩
  obtain ⟨w, hw, hmin⟩ := p.roots.toFinset.exists_min_image norm hs
  refine ⟨w, ?_, ?_⟩
  · have he := ((mem_roots hpn).mp (Multiset.mem_toFinset.mp hw)).eq_zero
    simpa only [p, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using he
  · intro z hz
    apply hmin z
    rw [Multiset.mem_toFinset, mem_roots hpn]
    simpa only [IsRoot.def, p, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hz

/-- Away from the tie locus, the smallest inverse root is unique and simple. -/
theorem exists_hessenberg_isolated_root (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hdeg : 2 ≤ Q.natDegree) {t : ℂ} (ht : ¬HessenbergModulusTie Q t) :
    ∃ w : ℂ, Q.eval w = t * w ∧ (Q - C t * X).derivative.eval w ≠ 0 ∧
      ∀ z, Q.eval z = t * z → z ≠ w → ‖w‖ < ‖z‖ := by
  obtain ⟨w, hw, hmin⟩ := exists_hessenberg_minimal_root Q hQ hdeg t
  refine ⟨w, hw, fun hd => ht ⟨w, hw, hmin, Or.inl hd⟩, ?_⟩
  intro z hz hzw
  apply lt_of_le_of_ne (hmin z hz)
  exact fun he => ht ⟨w, hw, hmin, Or.inr ⟨z, hz, hzw, he.symm⟩⟩

/-- On an open tie-free set, the smallest inverse root is a single analytic branch. -/
private theorem exists_analyticOnNhd_minimal_root (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hdeg : 2 ≤ Q.natDegree) {U : Set ℂ}
    (htie : ∀ t ∈ U, ¬HessenbergModulusTie Q t) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u U ∧
      ∀ t ∈ U, Q.eval (u t) = t * u t ∧
        ∀ z, Q.eval z = t * z → ‖u t‖ ≤ ‖z‖ := by
  classical
  choose u hroot hmin using exists_hessenberg_minimal_root Q hQ hdeg
  refine ⟨u, ?_, fun t _ => ⟨hroot t, hmin t⟩⟩
  intro t ht
  obtain ⟨w, hw, hd, hgap⟩ := exists_hessenberg_isolated_root Q hQ hdeg (htie t ht)
  obtain ⟨v, hva, hv0, hvroot⟩ := exists_analyticAt_hessenberg_root Q hQ hw hd
  have hvgap := eventually_hessenberg_root_gap Q hdeg hva hvroot
    (by simpa only [hv0] using hd) (by
      intro z hz hzw
      rw [hv0]
      apply hgap z
      · simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hz
      · simpa only [hv0] using hzw)
  apply hva.congr
  filter_upwards [hvgap, hvroot] with s hgs hrs
  by_contra hne
  have hlt : ‖v s‖ < ‖u s‖ := hgs (u s) (by
    simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hroot s) (Ne.symm hne)
  exact (not_lt_of_ge (hmin s (v s) hrs)) hlt

/-- Nearby denominators have uniformly bounded inverse roots, including at collisions. -/
private theorem eventually_hessenberg_roots_bounded (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hdeg : 2 ≤ Q.natDegree) (t₀ : ℂ) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ z, Q.eval z = t * z → ‖z‖ ≤ M := by
  have hpn (t : ℂ) : Q - C t * X ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 0) h
    simp [hQ] at he
  have hrel := Polynomial.eventually_rel_roots_norm_sub_lt
    (F := fun t : ℂ => Q - C t * X) (x₀ := t₀) (d := Q.natDegree)
    (fun i _ => by
      simp only [coeff_sub, coeff_C_mul]
      exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
    (Eventually.of_forall fun t => by
      rw [degree_eq_natDegree (hpn t), natDegree_hessenberg_denominator Q hdeg])
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨(Q - C t₀ * X).cauchyBound + 1, ?_⟩
  filter_upwards [hrel] with t ht z hz
  have hzt : z ∈ (Q - C t * X).roots := (mem_roots (hpn t)).mpr (by
    simpa only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hz)
  obtain ⟨w, hw, hwz⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr ht) hzt
  have hwB := ((mem_roots (hpn t₀)).mp hw).norm_lt_cauchyBound (hpn t₀)
  have hwB' : ‖w‖ < ((Q - C t₀ * X).cauchyBound : ℝ) := by exact_mod_cast hwB
  change ‖w - z‖ < 1 at hwz
  have he := norm_sub_le_norm_sub_add_norm_sub z w (0 : ℂ)
  simp only [sub_zero, norm_sub_rev z w] at he
  exact (by linarith : ‖z‖ < (Q - C t₀ * X).cauchyBound + 1).le

/-- The minimal branch on a punctured tie-free disc extends analytically across its center. -/
private theorem exists_analyticOnNhd_minimal_root_extension (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (htie : ∀ t ∈ ball t₀ r \ {t₀}, ¬HessenbergModulusTie Q t) :
    ∃ R > 0, ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball t₀ R) ∧
      (∀ t ∈ ball t₀ R, Q.eval (u t) = t * u t) ∧
      ∀ t ∈ ball t₀ R \ {t₀}, ∀ z, Q.eval z = t * z → ‖u t‖ ≤ ‖z‖ := by
  classical
  obtain ⟨u, hua, huroot⟩ := exists_analyticOnNhd_minimal_root Q hQ hdeg
    htie
  obtain ⟨M, hM⟩ := eventually_hessenberg_roots_bounded Q hQ hdeg t₀
  obtain ⟨ρ, hρ, hρM⟩ := Metric.mem_nhds_iff.mp hM
  let R := min r ρ
  have hR : 0 < R := lt_min hr hρ
  have hsub : ball t₀ R \ {t₀} ⊆ ball t₀ r \ {t₀} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left r ρ))
  have hb : BddAbove (norm ∘ u '' (ball t₀ R \ {t₀})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hρM (ball_subset_ball (min_le_right r ρ) ht.1) (u t) (huroot t (hsub ht)).1
  let v := Function.update u t₀ (limUnder (𝓝[≠] t₀) u)
  have hv : DifferentiableOn ℂ v (ball t₀ R) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds t₀ hR)
      ((hua.mono hsub).differentiableOn) hb
  have hveq : ∀ t ∈ ball t₀ R \ {t₀}, v t = u t := by
    intro t ht
    exact Function.update_of_ne ht.2 _ _
  refine ⟨R, hR, v, hv.analyticOnNhd isOpen_ball, ?_, ?_⟩
  · intro t ht
    by_cases htc : t = t₀
    · subst t
      have hc : ContinuousAt (fun t => Q.eval (v t) - t * v t) t₀ :=
        (Q.continuousAt.comp (hv.differentiableAt
          (ball_mem_nhds t₀ hR)).continuousAt).sub
          (continuousAt_id.mul (hv.differentiableAt (ball_mem_nhds t₀ hR)).continuousAt)
      have he : (fun t => Q.eval (v t) - t * v t) =ᶠ[𝓝[≠] t₀] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (ball_mem_nhds t₀ hR)] with s hsc hs
        rw [hveq s ⟨hs, hsc⟩, (huroot s (hsub ⟨hs, hsc⟩)).1, sub_self]
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' he.symm))
    · rw [hveq t ⟨ht, htc⟩]
      exact (huroot t (hsub ⟨ht, htc⟩)).1
  · intro t ht z hz
    rw [hveq t ht]
    exact (huroot t (hsub ht)).2 z hz

/-- A continued minimal branch cannot have a critical inverse root at the center. -/
private theorem hessenberg_root_derivative_ne_zero (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    {u : ℂ → ℂ} {t₀ : ℂ} (hu : AnalyticAt ℂ u t₀)
    (hroot : ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t) :
    (Q - C t₀ * X).derivative.eval (u t₀) ≠ 0 := by
  have hn : u t₀ ≠ 0 := by
    intro he
    have hw : Q.eval (u t₀) = t₀ * u t₀ := mem_of_mem_nhds hroot
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hw
    exact one_ne_zero hw
  have hleft := (Q.hasDerivAt (u t₀)).comp t₀ hu.differentiableAt.hasDerivAt
  have hright := (hasDerivAt_id t₀).mul hu.differentiableAt.hasDerivAt
  have hre : (fun t => Q.eval (u t)) =ᶠ[𝓝 t₀] (fun t => t * u t) := hroot
  have he := (hleft.congr_of_eventuallyEq hre.symm).unique hright
  intro hd
  have hde : Q.derivative.eval (u t₀) = t₀ := by
    simpa only [derivative_sub, derivative_C_mul_X, eval_sub, eval_C, sub_eq_zero] using hd
  apply hn
  rw [hde] at he
  simp only [one_mul, id_eq] at he
  linear_combination -he

/-- The inverse-root ratio has a local minimum at every central smallest root. -/
private theorem eventually_eq_hessenberg_minimal_ratio (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) {t₀ w : ℂ} {R : ℝ} (hR : 0 < R)
    {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (ball t₀ R))
    (hroot : ∀ t ∈ ball t₀ R, Q.eval (u t) = t * u t)
    (hminu : ∀ t ∈ ball t₀ R \ {t₀}, ∀ z, Q.eval z = t * z → ‖u t‖ ≤ ‖z‖)
    (hw : Q.eval w = t₀ * w)
    (hminw : ∀ z, Q.eval z = t₀ * z → ‖w‖ ≤ ‖z‖) :
    ∀ᶠ z in 𝓝 w, z / u (Q.eval z / z) = w / u t₀ := by
  have hwn : w ≠ 0 := by
    intro he
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hw
    exact one_ne_zero hw
  have hun : u t₀ ≠ 0 := by
    intro he
    have hr := hroot t₀ (mem_ball_self hR)
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hr
    exact one_ne_zero hr
  let b (z : ℂ) := Q.eval z / z
  have hbw : b w = t₀ := by
    simp only [b, hw, mul_div_cancel_right₀ _ hwn]
  have hb : AnalyticAt ℂ b w :=
    ((AnalyticOnNhd.eval_polynomial Q) w (mem_univ _)).div analyticAt_id hwn
  have huc : AnalyticAt ℂ (fun z => u (b z)) w := by
    apply AnalyticAt.comp ?_ hb
    rw [hbw]
    exact hu t₀ (mem_ball_self hR)
  have hucn : u (b w) ≠ 0 := by rwa [hbw]
  let f (z : ℂ) := z / u (b z)
  have hf : AnalyticAt ℂ f w := analyticAt_id.div huc hucn
  have hf0 : f w ≠ 0 := div_ne_zero hwn hucn
  have hfsmall : ‖f w‖ ≤ 1 := by
    rw [show f w = w / u t₀ by simp only [f, hbw], norm_div]
    exact (div_le_one (norm_pos_iff.mpr hun)).mpr
      (hminw (u t₀) (hroot t₀ (mem_ball_self hR)))
  have hlocal : IsLocalMin (norm ∘ f) w := by
    filter_upwards [hb.continuousAt.eventually (by rw [hbw]; exact ball_mem_nhds t₀ hR),
      huc.continuousAt.eventually_ne hucn,
      (continuousAt_id : ContinuousAt (fun z : ℂ => z) w).eventually_ne hwn]
      with z hz hzn hz0
    change ‖f w‖ ≤ ‖f z‖
    have heval : Q.eval z = b z * z := (div_eq_iff hz0).mp rfl
    by_cases hbt : b z = t₀
    · have hnorm := hminw z (by simpa only [hbt] using heval)
      simp only [f, hbt, hbw, norm_div]
      exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hun)).mpr hnorm
    · apply hfsmall.trans
      change 1 ≤ ‖z / u (b z)‖
      rw [norm_div]
      exact (one_le_div (norm_pos_iff.mpr hzn)).mpr (hminu (b z) ⟨hz, hbt⟩ z heval)
  have hc := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    (hf.eventually_analyticAt.mono fun _ h => h.differentiableAt) hlocal).resolve_right hf0
  simpa only [f, hbw] using hc

/-- A constant inverse-root ratio forces the central roots to coincide by the constant
coefficient of the Hessenberg denominator. -/
private theorem eq_of_eventually_eq_hessenberg_ratio (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    {t₀ w : ℂ} {R : ℝ} (hR : 0 < R) {u : ℂ → ℂ}
    (hu : ContinuousAt u t₀) (hroot : ∀ t ∈ ball t₀ R, Q.eval (u t) = t * u t)
    (hw : Q.eval w = t₀ * w)
    (heq : ∀ᶠ z in 𝓝 w, z / u (Q.eval z / z) = w / u t₀) : w = u t₀ := by
  have hwn : w ≠ 0 := by
    intro he
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hw
    exact one_ne_zero hw
  have hun : u t₀ ≠ 0 := by
    intro he
    have hr := hroot t₀ (mem_ball_self hR)
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hr
    exact one_ne_zero hr
  let c := u t₀ / w
  let b (z : ℂ) := Q.eval z / z
  have hbw : b w = t₀ := by simp only [b, hw, mul_div_cancel_right₀ _ hwn]
  have hb : ContinuousAt b w := Q.continuousAt.div continuousAt_id hwn
  have hnear : ∀ᶠ z in 𝓝 w, b z ∈ ball t₀ R ∧ u (b z) ≠ 0 ∧ z ≠ 0 := by
    have hu' : ContinuousAt u (b w) := by rwa [hbw]
    have hcomp := hu'.comp hb
    have hcompn : (u ∘ b) w ≠ 0 := by change u (b w) ≠ 0; rwa [hbw]
    exact (hb.eventually (by rw [hbw]; exact ball_mem_nhds t₀ hR)).and
      ((hcomp.eventually_ne hcompn).and
        ((continuousAt_id : ContinuousAt (fun z : ℂ => z) w).eventually_ne hwn))
  let p := Q.comp (C c * X) - C c * Q
  have hzero : ∀ᶠ z in 𝓝 w, p.IsRoot z := by
    filter_upwards [heq, hnear] with z he hz
    have hscale : u (b z) = c * z := by
      change z / u (b z) = w / u t₀ at he
      dsimp only [c]
      field_simp [hz.2.1, hun, hwn] at he ⊢
      linear_combination -he
    have hv := hroot (b z) hz.1
    have hzroot : Q.eval z = b z * z := (div_eq_iff hz.2.2).mp rfl
    change p.eval z = 0
    simp only [p, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
    rw [← hscale, hv, hzroot, hscale]
    ring
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    (infinite_of_mem_nhds w hzero)
  have hc := congrArg (fun q : ℂ[X] => q.eval 0) hp
  simp only [p, eval_sub, eval_comp, eval_mul, eval_C, eval_X, mul_zero,
    ← coeff_zero_eq_eval_zero, hQ, mul_one, eval_zero, sub_eq_zero] at hc
  have hc1 : c = 1 := hc.symm
  exact ((div_eq_one_iff_eq hwn).mp hc1).symm

/-- A smallest-modulus tie cannot be isolated, even when some inverse roots collide. -/
theorem HessenbergModulusTie.frequently (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (hdeg : 2 ≤ Q.natDegree) {t₀ : ℂ} (htie : HessenbergModulusTie Q t₀) :
    ∃ᶠ t in 𝓝[≠] t₀, HessenbergModulusTie Q t := by
  by_contra hn
  have hnot : ∀ᶠ t in 𝓝[≠] t₀, ¬HessenbergModulusTie Q t := not_frequently.mp hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnot)
  obtain ⟨R, hR, u, hua, hroot, hminu⟩ :=
    exists_analyticOnNhd_minimal_root_extension Q hQ hdeg hr
      (fun t ht => hball ht.1 ht.2)
  have heq (w : ℂ) (hw : Q.eval w = t₀ * w)
      (hminw : ∀ z, Q.eval z = t₀ * z → ‖w‖ ≤ ‖z‖) : w = u t₀ :=
    eq_of_eventually_eq_hessenberg_ratio Q hQ hR
      (hua t₀ (mem_ball_self hR)).continuousAt hroot hw
      (eventually_eq_hessenberg_minimal_ratio Q hQ hR hua hroot hminu hw hminw)
  obtain ⟨w, hw, hminw, hwtie⟩ := htie
  have hwu := heq w hw hminw
  rcases hwtie with hd | ⟨v, hv, hvw, hvnorm⟩
  · have hdn := hessenberg_root_derivative_ne_zero Q hQ (hua t₀ (mem_ball_self hR))
      (mem_of_superset (ball_mem_nhds t₀ hR) hroot)
    exact hdn (hwu ▸ hd)
  · have hveq := heq v hv (fun z hz => by rw [hvnorm]; exact hminw z hz)
    exact hvw (hveq.trans hwu.symm)

/-- At a simple-root parameter, the multiplicity-sensitive tie predicate supplies the
complete simple-root BKW theorem without extra branch hypotheses. -/
theorem HessenbergModulusTie.isLimitOfZeros_of_no_collision (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ : ℂ}
    (htie : HessenbergModulusTie Q t₀)
    (hsep : ¬∃ w, (Q - C t₀ * X).eval w = 0 ∧
      (Q - C t₀ * X).derivative.eval w = 0) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ := by
  classical
  obtain ⟨w, hw, hmin, hwtie⟩ := htie
  have hpn : Q - C t₀ * X ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 0) h
    simp [hQ] at he
  have hm (z : ℂ) (hz : Q.eval z = t₀ * z) :
      z ∈ (Q - C t₀ * X).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hpn]
    simpa only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using hz
  have hdn : (Q - C t₀ * X).derivative.eval w ≠ 0 := by
    intro hd
    exact hsep ⟨w, by simp [eval_sub, hw], hd⟩
  obtain ⟨v, hv, hvw, hvnorm⟩ := hwtie.resolve_left hdn
  apply isLimitOfZeros_hessenbergSymbol_of_simple_roots Q hQ hdeg
    (Q - C t₀ * X).roots.toFinset id t₀ (Q - C t₀ * X).leadingCoeff
    (fun _ _ _ _ h => h) (hessenberg_nodal_of_no_collision Q hQ hsep)
    (hm w hw) (hm v hv) hvw.symm
  · intro z hz
    exact hmin z (by
      have he := ((mem_roots hpn).mp (Multiset.mem_toFinset.mp hz)).eq_zero
      simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using he)
  · intro z hz
    rw [id_eq, hvnorm]
    exact hmin z (by
      have he := ((mem_roots hpn).mp (Multiset.mem_toFinset.mp hz)).eq_zero
      simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using he)

/-- Every smallest-modulus tie is a limit of simple-root ties. This includes repeated
smallest roots and collisions among any of the outer inverse roots. -/
theorem HessenbergModulusTie.frequently_no_collision (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ : ℂ}
    (htie : HessenbergModulusTie Q t₀) :
    ∃ᶠ t in 𝓝[≠] t₀, HessenbergModulusTie Q t ∧
      ¬∃ w, (Q - C t * X).eval w = 0 ∧ (Q - C t * X).derivative.eval w = 0 := by
  have hfinite := finite_hessenberg_multipleRoot_parameters Q hQ
  have he : ∀ᶠ t in 𝓝[≠] t₀,
      ¬∃ w, (Q - C t * X).eval w = 0 ∧ (Q - C t * X).derivative.eval w = 0 :=
    nhdsNE_le_cofinite t₀ (Filter.mem_cofinite.mpr (by
      simpa only [Set.compl_ofPred, not_not] using hfinite))
  exact (HessenbergModulusTie.frequently Q hQ hdeg htie).and_eventually he

/-- A smallest-modulus tie of a normalized Hessenberg denominator is a liminf limit of
zeros, including at every root collision. Approximation by simple-root ties and closedness
of the limit-of-zeros set supply the collision parameters. -/
theorem HessenbergModulusTie.isLimitOfZeros (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ : ℂ}
    (htie : HessenbergModulusTie Q t₀) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ := by
  apply (Complex.isClosed_isLimitOfZeros _).mem_of_frequently_of_tendsto
    (f := fun t : ℂ => t) (b := 𝓝[≠] t₀) ?_ continuousWithinAt_id.tendsto
  exact (HessenbergModulusTie.frequently_no_collision Q hQ hdeg htie).mono
    (fun t ht => HessenbergModulusTie.isLimitOfZeros_of_no_collision Q hQ hdeg ht.1 ht.2)

end RealRooted.Toeplitz
