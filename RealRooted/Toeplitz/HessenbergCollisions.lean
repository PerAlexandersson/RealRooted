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
import TauCeti.Analysis.Polynomial.Division
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

/-!
# Hessenberg inverse roots at collision parameters

We isolate a simple smallest inverse root without imposing simplicity on the remaining roots.
This continues the normalized Hessenberg case of RealRooted issue #2529.
The target is the normalized Hessenberg case of P. Schmidt and F. Spitzer,
*The Toeplitz matrices of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960),
15–38, Theorem 1 (p. 20).

-/

public section

noncomputable section

open Polynomial Filter Topology Metric Set

namespace RealRooted.Toeplitz

/-- Uniform smallness on the boundary controls the analytic remainder inside a disc. -/
private theorem tendstoUniformlyOn_closedBall_of_sphere {F : ℕ → ℂ → ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall c r))
    (hlim : TendstoUniformlyOn F (fun _ => 0) atTop (sphere c r)) :
    TendstoUniformlyOn F (fun _ => 0) atTop (closedBall c r) := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (ε / 2) (half_pos hε)] with n hn z hz
  have hbound : ‖F n z‖ ≤ ε / 2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := c) (r := r))
      (((hF n).differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) ?_ ?_
    · intro w hw
      have hw' := frontier_ball_subset_sphere hw
      have hwNorm : ‖F n w‖ < ε / 2 := by
        simpa only [dist_zero_left] using hn w hw'
      exact hwNorm.le
    · rwa [_root_.closure_ball c hr.ne']
  simpa only [dist_zero_left] using hbound.trans_lt (half_lt_self hε)

/-- The nonzero fibers of the Hessenberg denominator have fixed degree. -/
theorem natDegree_hessenberg_denominator (Q : ℂ[X]) (hdeg : 2 ≤ Q.natDegree)
    (t : ℂ) : (Q - C t * X).natDegree = Q.natDegree := by
  have hsmall : (C t * X : ℂ[X]).natDegree ≤ 1 := by
    simpa only [natDegree_X] using natDegree_C_mul_le t (X : ℂ[X])
  exact natDegree_sub_eq_left_of_natDegree_lt (by lia)


/-- Simple inverse roots admit a complete factorization indexed by the roots themselves. -/
theorem hessenberg_nodal_of_no_collision (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    {t : ℂ} (ht : ¬∃ w, (Q - C t * X).eval w = 0 ∧
      (Q - C t * X).derivative.eval w = 0) :
    Q - C t * X = C (Q - C t * X).leadingCoeff *
      Lagrange.nodal (Q - C t * X).roots.toFinset id := by
  classical
  let p := Q - C t * X
  have hpn : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 0) h
    simp [p, hQ] at he
  have hsep : p.Separable := (Polynomial.separable_def p).mpr <|
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p p.derivative).mpr (by
      intro w
      simp only [Polynomial.aeval_def]
      exact not_and_or.mp (fun h => ht ⟨w, h⟩))
  have he := (IsAlgClosed.splits p).eq_prod_roots
  change p = C p.leadingCoeff * Lagrange.nodal p.roots.toFinset id
  simpa only [Lagrange.nodal, id_eq, Finset.prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)] using he

/-- The cofactor of a continuous simple inverse branch varies continuously in both variables. -/
private theorem continuousAt_hessenberg_cofactor_eval (Q : ℂ[X])
    (hdeg : 2 ≤ Q.natDegree) {u : ℂ → ℂ} {t₀ z : ℂ} (hu : AnalyticAt ℂ u t₀) :
    ContinuousAt (fun v : ℂ × ℂ =>
      ((Q - C v.1 * X) /ₘ (X - C (u v.1))).eval v.2) (t₀, z) := by
  have hcoeff (k : ℕ) : AnalyticAt ℂ
      (fun t => ((Q - C t * X) /ₘ (X - C (u t))).coeff k) t₀ := by
    apply TauCeti.analyticAt_coeff_divByMonic (𝕜 := ℂ) (A := ℂ)
      (F := fun t : ℂ => Q - C t * X) (G := fun t => X - C (u t))
      (m := Q.natDegree) (d := 1)
    · intro i _
      simp only [coeff_sub, coeff_C_mul]
      exact analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
    · intro i hi
      have hi0 : i = 0 := by lia
      subst i
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
      exact hu.neg
    · exact Eventually.of_forall fun t => (natDegree_hessenberg_denominator Q hdeg t).le
    · exact Eventually.of_forall fun t => ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  have he (v : ℂ × ℂ) : ((Q - C v.1 * X) /ₘ (X - C (u v.1))).eval v.2 =
      ∑ k ∈ Finset.range (Q.natDegree - 1 + 1),
        ((Q - C v.1 * X) /ₘ (X - C (u v.1))).coeff k * v.2 ^ k := by
    rw [Polynomial.eval_eq_sum_range, natDegree_divByMonic _ (monic_X_sub_C _),
      natDegree_X_sub_C, natDegree_hessenberg_denominator Q hdeg]
  simp_rw [he]
  apply tendsto_finsetSum
  intro k _
  exact ((hcoeff k).continuousAt.comp (x := (t₀, z)) continuousAt_fst).mul
    (continuousAt_snd.pow k)

/-- A nonzero cofactor on a compact root disc stays nonzero for nearby parameters. -/
private theorem eventually_hessenberg_cofactor_ne_zero (Q : ℂ[X])
    (hdeg : 2 ≤ Q.natDegree) {u : ℂ → ℂ} {t₀ : ℂ} (hu : AnalyticAt ℂ u t₀)
    {R : ℝ} (hR : ∀ z ∈ closedBall (0 : ℂ) R,
      ((Q - C t₀ * X) /ₘ (X - C (u t₀))).eval z ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, ∀ z ∈ closedBall (0 : ℂ) R,
      ((Q - C t * X) /ₘ (X - C (u t))).eval z ≠ 0 := by
  apply (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually
  intro z hz
  exact (continuousAt_hessenberg_cofactor_eval Q hdeg hu).eventually_ne (hR z hz)

/-- An isolated simple smallest inverse root remains the unique smallest root locally.
No simplicity is required for the cofactor roots. -/
theorem eventually_hessenberg_root_gap (Q : ℂ[X]) (hdeg : 2 ≤ Q.natDegree)
    {u : ℂ → ℂ} {t₀ : ℂ} (hu : AnalyticAt ℂ u t₀)
    (hroot : ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t)
    (hd : (Q - C t₀ * X).derivative.eval (u t₀) ≠ 0)
    (hmin : ∀ z, (Q - C t₀ * X).eval z = 0 →
      z ≠ u t₀ → ‖u t₀‖ < ‖z‖) :
    ∀ᶠ t in 𝓝 t₀, ∀ z, (Q - C t * X).eval z = 0 →
      z ≠ u t → ‖u t‖ < ‖z‖ := by
  classical
  let G (t : ℂ) := (Q - C t * X) /ₘ (X - C (u t))
  have hfac : (X - C (u t₀)) * G t₀ = Q - C t₀ * X := by
    apply mul_divByMonic_eq_iff_isRoot.mpr
    simpa only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero]
      using hroot.self_of_nhds
  have hGder : (G t₀).eval (u t₀) = (Q - C t₀ * X).derivative.eval (u t₀) := by
    rw [← hfac, derivative_mul]
    simp
  have hGn : G t₀ ≠ 0 := by
    intro h
    apply hd
    rw [← hGder, h, eval_zero]
  have hgap (z : ℂ) (hz : z ∈ (G t₀).roots.toFinset) : ‖u t₀‖ < ‖z‖ := by
    have hz0 := (mem_roots hGn).mp (Multiset.mem_toFinset.mp hz)
    apply hmin z
    · rw [← hfac]
      simp only [eval_mul, hz0.eq_zero, mul_zero]
    · intro he
      subst z
      exact hd (hGder.symm.trans hz0.eq_zero)
  obtain ⟨R, hR, hRroots⟩ : ∃ R, ‖u t₀‖ < R ∧
      ∀ z ∈ (G t₀).roots.toFinset, R < ‖z‖ := by
    by_cases hs : (G t₀).roots.toFinset.Nonempty
    · obtain ⟨z, hz, hzm⟩ := (G t₀).roots.toFinset.exists_min_image norm hs
      obtain ⟨R, hR, hRz⟩ := exists_between (hgap z hz)
      exact ⟨R, hR, fun w hw => hRz.trans_le (hzm w hw)⟩
    · exact ⟨‖u t₀‖ + 1, by linarith, fun z hz => (hs ⟨z, hz⟩).elim⟩
  have hRne (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : (G t₀).eval z ≠ 0 := by
    intro h
    have hm := hRroots z (Multiset.mem_toFinset.mpr ((mem_roots hGn).mpr h))
    have hb : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    linarith
  filter_upwards [eventually_hessenberg_cofactor_ne_zero Q hdeg hu hRne,
    hu.continuousAt.norm.eventually (gt_mem_nhds hR), hroot] with t ht huR hzr z hz hzu
  have hzG : (G t).eval z = 0 := by
    have hf : (X - C (u t)) * G t = Q - C t * X :=
      mul_divByMonic_eq_iff_isRoot.mpr (by simpa [IsRoot.def] using sub_eq_zero.mpr hzr)
    have hv := congrArg (fun p : ℂ[X] => p.eval z) hf
    simp only [eval_mul, eval_sub, eval_X, eval_C, hz] at hv
    exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hzu)
  have hzR : R < ‖z‖ := by
    by_contra hn
    exact ht z (mem_closedBall_zero_iff.mpr (not_lt.mp hn)) hzG
  exact huR.trans hzR

/-- Off the finite collision set, a locally unique smallest branch has the residue asymptotic. -/
private theorem tendstoLocallyUniformlyOn_hessenberg_residue (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    {u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hu : AnalyticOnNhd ℂ u U)
    (hroot : ∀ t ∈ U, Q.eval (u t) = t * u t)
    (hmin : ∀ t ∈ U, ∀ z, (Q - C t * X).eval z = 0 →
      z ≠ u t → ‖u t‖ < ‖z‖)
    (hsep : ∀ t ∈ U, ¬∃ w, (Q - C t * X).eval w = 0 ∧
      (Q - C t * X).derivative.eval w = 0) :
    TendstoLocallyUniformlyOn
      (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t * u t ^ n +
        (u t * (Q - C t * X).derivative.eval (u t))⁻¹)
      (fun _ => (0 : ℂ)) atTop U := by
  classical
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro t ht
  let p := Q - C t * X
  have hpn : p ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 0) h
    simp [p, hQ] at he
  have hui : u t ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hpn]
    simpa only [IsRoot.def, p, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero]
      using hroot t ht
  obtain ⟨δ, hδ, hlim⟩ := exists_ball_tendstoUniformlyOn_hessenberg_residue
    Q hQ hdeg p.roots.toFinset id t p.leadingCoeff (fun _ _ _ _ h => h)
    (hessenberg_nodal_of_no_collision Q hQ (hsep t ht)) hui
    (fun z hz hzu => hmin t ht z
      ((mem_roots hpn).mp (Multiset.mem_toFinset.mp hz)).eq_zero hzu)
    u (hu t ht).continuousAt rfl
    (Filter.mem_of_superset (hU.mem_nhds ht) (fun w hw => hroot w hw))
  exact ⟨ball t δ, nhdsWithin_le_nhds (ball_mem_nhds t hδ), hlim⟩

/-- The isolated-residue asymptotic persists when outer inverse roots collide. A contour in
parameter space and the maximum modulus principle extend the simple-root remainder estimate
across the isolated exceptional parameter. -/
theorem exists_ball_tendstoUniformlyOn_isolated_residue (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ w : ℂ}
    (hw : Q.eval w = t₀ * w) (hd : (Q - C t₀ * X).derivative.eval w ≠ 0)
    (hmin : ∀ z, (Q - C t₀ * X).eval z = 0 → z ≠ w → ‖w‖ < ‖z‖) :
    ∃ r > 0, ∃ u : ℂ → ℂ, u t₀ = w ∧
      AnalyticOnNhd ℂ u (closedBall t₀ r) ∧
      TendstoUniformlyOn
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t * u t ^ n +
          (u t * (Q - C t * X).derivative.eval (u t))⁻¹)
        (fun _ => (0 : ℂ)) atTop (closedBall t₀ r) := by
  classical
  obtain ⟨u, hu, hu0, hroot⟩ := exists_analyticAt_hessenberg_root Q hQ hw hd
  have hdn : (Q - C t₀ * X).derivative.eval (u t₀) ≠ 0 := hu0 ▸ hd
  have hun : u t₀ ≠ 0 := by
    rw [hu0]
    intro he
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hw
    exact one_ne_zero hw
  have hder : AnalyticAt ℂ (fun t => (Q - C t * X).derivative.eval (u t)) t₀ := by
    simp only [derivative_sub, derivative_C_mul_X, eval_sub, eval_C]
    have he : AnalyticAt ℂ (fun t => Q.derivative.eval (u t)) t₀ :=
      ((AnalyticOnNhd.eval_polynomial Q.derivative) _ (mem_univ _)).comp hu
    exact he.sub analyticAt_id
  let E := {t : ℂ | ∃ z, (Q - C t * X).eval z = 0 ∧
    (Q - C t * X).derivative.eval z = 0}
  have hE : E.Finite := finite_hessenberg_multipleRoot_parameters Q hQ
  have hgood : (E \ {t₀})ᶜ ∈ 𝓝 t₀ :=
    (hE.sdiff (t := {t₀})).isClosed.isOpen_compl.mem_nhds (by simp)
  have hgap := eventually_hessenberg_root_gap Q hdeg hu hroot hdn
    (by simpa only [hu0] using hmin)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (hu.eventually_analyticAt.and (hroot.and (hgap.and
      (hu.continuousAt.eventually_ne hun |>.and
        (hder.continuousAt.eventually_ne hdn |>.and hgood)))))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hsub : closedBall t₀ r ⊆ ball t₀ R := closedBall_subset_ball hrR
  let F (n : ℕ) (t : ℂ) :=
    (laurentSection (hessenbergSymbol Q) n).charpoly.eval t * u t ^ n +
      (u t * (Q - C t * X).derivative.eval (u t))⁻¹
  have hFa : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall t₀ r) := by
    intro n t ht
    have hb := hball (hsub ht)
    have hdA : AnalyticAt ℂ (fun t => (Q - C t * X).derivative.eval (u t)) t := by
      simp only [derivative_sub, derivative_C_mul_X, eval_sub, eval_C]
      have he : AnalyticAt ℂ (fun t => Q.derivative.eval (u t)) t :=
        ((AnalyticOnNhd.eval_polynomial Q.derivative) _ (mem_univ _)).comp hb.1
      exact he.sub analyticAt_id
    exact (((AnalyticOnNhd.eval_polynomial _) t (mem_univ _)).mul
      (hb.1.pow n)).add ((hb.1.mul hdA).inv (mul_ne_zero hb.2.2.2.1 hb.2.2.2.2.1))
  have hloc := tendstoLocallyUniformlyOn_hessenberg_residue Q hQ hdeg
    (U := ball t₀ R \ {t₀}) (isOpen_ball.sdiff isClosed_singleton)
    (fun t ht => (hball ht.1).1)
    (fun t ht => (hball ht.1).2.1)
    (fun t ht => (hball ht.1).2.2.1)
    (fun t ht he => (hball ht.1).2.2.2.2.2 ⟨he, ht.2⟩)
  have hsp : sphere t₀ r ⊆ ball t₀ R \ {t₀} := by
    intro t ht
    refine ⟨hsub (sphere_subset_closedBall ht), ?_⟩
    intro he
    have heq : t = t₀ := he
    have he : (0 : ℝ) = r := by simpa only [heq, mem_sphere, dist_self] using ht
    exact hr.ne' he.symm
  have hlim : TendstoUniformlyOn F (fun _ => 0) atTop (sphere t₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere t₀ r)).mp (hloc.mono hsp)
  exact ⟨r, hr, u, hu0, fun t ht => (hball (hsub ht)).1,
    tendstoUniformlyOn_closedBall_of_sphere hr hFa hlim⟩

/-- A unique simple smallest inverse root gives a fixed eventually zero-free neighborhood,
including at parameters where any of the larger roots collide. This proves the upper
Schmidt--Spitzer inclusion in this case for both liminf and subsequential zero limits. -/
theorem eventually_ne_zero_hessenbergSymbol_of_isolated_root (Q : ℂ[X])
    (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree) {t₀ w : ℂ}
    (hw : Q.eval w = t₀ * w) (hd : (Q - C t₀ * X).derivative.eval w ≠ 0)
    (hmin : ∀ z, (Q - C t₀ * X).eval z = 0 → z ≠ w → ‖w‖ < ‖z‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (hessenbergSymbol Q) n).charpoly.eval t ≠ 0 := by
  obtain ⟨r, hr, u, hu0, hua, hlim⟩ :=
    exists_ball_tendstoUniformlyOn_isolated_residue Q hQ hdeg hw hd hmin
  have hwn : w ≠ 0 := by
    intro he
    simp only [he, ← coeff_zero_eq_eval_zero, hQ, mul_zero] at hw
    exact one_ne_zero hw
  let A (t : ℂ) := (u t * (Q - C t * X).derivative.eval (u t))⁻¹
  have hAn : A t₀ ≠ 0 := by
    dsimp only [A]
    rw [hu0]
    exact inv_ne_zero (mul_ne_zero hwn hd)
  have hA : ContinuousAt A t₀ := by
    have hu := hua t₀ (mem_closedBall_self hr.le)
    have he : AnalyticAt ℂ (fun t => (Q - C t * X).derivative.eval (u t)) t₀ := by
      simp only [derivative_sub, derivative_C_mul_X, eval_sub, eval_C]
      have hp : AnalyticAt ℂ (fun t => Q.derivative.eval (u t)) t₀ :=
        ((AnalyticOnNhd.eval_polynomial Q.derivative) _ (mem_univ _)).comp hu
      exact hp.sub analyticAt_id
    have hn : (u t₀ * (Q - C t₀ * X).derivative.eval (u t₀)) ≠ 0 := by
      rw [hu0]
      exact mul_ne_zero hwn hd
    exact ((hu.mul he).inv hn).continuousAt
  have hpos : 0 < ‖A t₀‖ := norm_pos_iff.mpr hAn
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.mp
    (hA.norm.eventually (lt_mem_nhds (half_lt_self hpos)))
  refine ⟨min r ρ, lt_min hr hρ, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (‖A t₀‖ / 2) (half_pos hpos)]
    with n hn t ht hzero
  have htr := ball_subset_ball (min_le_left r ρ) ht
  have htρ := ball_subset_ball (min_le_right r ρ) ht
  have hsmall := hn t (ball_subset_closedBall htr)
  have hlarge : ‖A t₀‖ / 2 < ‖A t‖ := hρA htρ
  have he : ‖A t‖ < ‖A t₀‖ / 2 := by
    simpa only [hzero, zero_mul, zero_add, dist_zero_left] using hsmall
  exact (not_lt_of_ge he.le) hlarge

end RealRooted.Toeplitz
