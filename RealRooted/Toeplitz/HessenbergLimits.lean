/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.HessenbergSeries
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZerosDominant
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZeros
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Limits of zeros from local Hessenberg inverse branches

We apply the merged finite-sum BKW theorem to the residue formula for Hessenberg Toeplitz
sections. Distinct inverse branches automatically satisfy the nondegeneracy condition.
The analytic inverse function theorem constructs a complete local enumeration from any complete
list of simple roots at one parameter. A smallest-modulus tie gives a liminf limit of zeros,
and a unique smallest root gives an eventually zero-free neighborhood. Thus the liminf and
limsup characterizations agree away from the finite set of root-collision parameters.
The sibling module `HessenbergSpectrum` extends both inclusions across root collisions.
The general-band extension of RealRooted issue #2529 remains open.

The analytic input is Sokal, *Chromatic roots are dense in the whole complex plane*,
arXiv:cond-mat/0012369v3, Theorem 1.5. We reuse its formalized finite-sum API.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- Mapping coefficients commutes with forming a finite Hessenberg Toeplitz section. -/
theorem laurentSection_hessenbergSymbol_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (Q : R[X]) (n : ℕ) :
    laurentSection (hessenbergSymbol (Q.map f)) n =
      (laurentSection (hessenbergSymbol Q) n).map f := by
  ext i j
  simp only [laurentSection, hessenbergSymbol, Matrix.map_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem root_ne_zero (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) {t w : ℂ}
    (hw : Q.eval w = t * w) : w ≠ 0 := by
  intro h
  simp only [h, ← Polynomial.coeff_zero_eq_eval_zero, hQ, mul_zero] at hw
  exact one_ne_zero hw

private theorem roots_of_factorization {ι : Type*} (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (s : Finset ι) (z : ι → ℂ) (t a : ℂ) (hz : Set.InjOn z s)
    (hf : Q - C t * X = C a * Lagrange.nodal s z) {i : ι} (hi : i ∈ s) :
    Q.eval (z i) = t * z i ∧ (Q - C t * X).derivative.eval (z i) ≠ 0 := by
  classical
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (fun p : ℂ[X] => p.coeff 0) hf
    simp [h, hQ] at he
  have hroot : (Q - C t * X).eval (z i) = 0 := by
    rw [hf]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal_at_node hi,
      mul_zero]
  constructor
  · simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] using hroot
  · rw [hf, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    apply mul_ne_zero ha
    apply inv_eq_zero.not.mp
    rw [← Lagrange.nodalWeight_eq_eval_derivative_nodal hi]
    exact Lagrange.nodalWeight_ne_zero hz hi

private theorem derivative_denominator (Q : ℂ[X]) (t w : ℂ) :
    (Q - C t * X).derivative.eval w = Q.derivative.eval w - t := by
  simp

private theorem analyticAt_residue (Q : ℂ[X]) {u : ℂ → ℂ} {t : ℂ}
    (hu : AnalyticAt ℂ u t) (hun : u t ≠ 0)
    (hd : (Q - C t * X).derivative.eval (u t) ≠ 0) :
    AnalyticAt ℂ (fun w => -(u w * (Q - C w * X).derivative.eval (u w))⁻¹) t := by
  simp_rw [derivative_denominator] at hd ⊢
  have he : AnalyticAt ℂ (fun w => Q.derivative.eval (u w)) t :=
    ((AnalyticOnNhd.eval_polynomial Q.derivative) (u t) (Set.mem_univ _)).comp hu
  exact ((hu.mul (he.sub analyticAt_id)).inv (mul_ne_zero hun hd)).neg

/-- The ratio of the reciprocal inverse branches of a normalized Hessenberg symbol is never
locally constant when the branches have different values at the center. No analyticity
hypothesis is needed for this algebraic obstruction. -/
theorem not_eventually_eq_hessenberg_root_ratio (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (u v : ℂ → ℂ) {t₀ : ℂ}
    (hu : ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t)
    (hv : ∀ᶠ t in 𝓝 t₀, Q.eval (v t) = t * v t)
    (hne : u t₀ ≠ v t₀) :
    ¬∀ᶠ t in 𝓝 t₀, (u t)⁻¹ / (v t)⁻¹ = (u t₀)⁻¹ / (v t₀)⁻¹ := by
  intro hc
  let c := (u t₀)⁻¹ / (v t₀)⁻¹
  let S := {t | Q.eval (u t) = t * u t ∧ Q.eval (v t) = t * v t ∧
    (u t)⁻¹ / (v t)⁻¹ = c}
  have hS : S ∈ 𝓝 t₀ := hu.and (hv.and hc)
  have hprop (t : ℂ) (ht : t ∈ S) : v t = c * u t := by
    have hun := root_ne_zero Q hQ ht.1
    have hvn := root_ne_zero Q hQ ht.2.1
    have he := ht.2.2
    field_simp [hun, hvn] at he
    linear_combination he
  have hc1 := eq_one_of_hessenberg_roots_proportional Q hQ
    (infinite_of_mem_nhds t₀ hS) u v c
    (fun t ht => ht.1) (fun t ht => ht.2.1) hprop
  have he := hprop t₀ (mem_of_mem_nhds hS)
  rw [hc1, one_mul] at he
  exact hne he.symm

private theorem exists_analytic_inverse_branch (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    {t₀ w : ℂ} (hw : Q.eval w = t₀ * w)
    (hd : (Q - C t₀ * X).derivative.eval w ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u t₀ ∧ u t₀ = w ∧
      ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t := by
  have hwn := root_ne_zero Q hQ hw
  let f (z : ℂ) := Q.eval z / z
  have hf : AnalyticAt ℂ f w := by
    have he : AnalyticAt ℂ (fun z => Q.eval z) w :=
      (AnalyticOnNhd.eval_polynomial Q) w (Set.mem_univ _)
    exact he.div analyticAt_id hwn
  have hft : f w = t₀ := by simp only [f, hw, mul_div_cancel_right₀ _ hwn]
  have hfder : deriv f w = (Q.derivative.eval w * w - Q.eval w) / w ^ 2 := by
    simpa only [f, id_eq, mul_one] using
      ((Q.hasDerivAt w).fun_div (hasDerivAt_id w) hwn).deriv
  have hfne : deriv f w ≠ 0 := by
    rw [hfder]
    apply div_ne_zero _ (pow_ne_zero _ hwn)
    rw [hw, ← sub_mul]
    exact mul_ne_zero (by simpa only [derivative_denominator] using hd) hwn
  let u := hf.hasStrictDerivAt.localInverse f (deriv f w) w hfne
  have hu : AnalyticAt ℂ u t₀ := by
    rw [← hft]
    exact hf.analyticAt_localInverse hfne
  have hu0 : u t₀ = w := by
    rw [← hft]
    exact mem_of_mem_nhds (hf.hasStrictDerivAt.eventually_left_inverse hfne)
  refine ⟨u, hu, hu0, ?_⟩
  have he : ∀ᶠ t in 𝓝 t₀, f (u t) = t := by
    rw [← hft]
    exact hf.hasStrictDerivAt.eventually_right_inverse hfne
  have hn : ∀ᶠ t in 𝓝 t₀, u t ≠ 0 := hu.continuousAt.eventually_ne (by simpa only [hu0] using hwn)
  filter_upwards [he, hn] with t ht htn
  exact (div_eq_iff htn).mp ht

/-- A simple inverse root extends to an analytic root branch even when other roots collide. -/
theorem exists_analyticAt_hessenberg_root (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    {t₀ w : ℂ} (hw : Q.eval w = t₀ * w)
    (hd : (Q - C t₀ * X).derivative.eval w ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u t₀ ∧ u t₀ = w ∧
      ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t :=
  exists_analytic_inverse_branch Q hQ hw hd

/-- A complete list of distinct inverse roots at one parameter extends to a complete analytic
list on a ball. This constructs the local branches needed by BKW from simple roots, using
the inverse function theorem for `Q(z) / z`. The degree is at least two for a genuine
Hessenberg band with a nonzero outer coefficient. -/
theorem exists_ball_hessenberg_roots {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w) :
    ∃ r > 0, ∃ z : ι → ℂ → ℂ,
      (∀ k ∈ s, z k t₀ = w k) ∧
      (∀ k ∈ s, AnalyticOnNhd ℂ (z k) (ball t₀ r)) ∧
      (∀ t ∈ ball t₀ r, Set.InjOn (fun k => z k t) s) ∧
      ∀ t ∈ ball t₀ r, Q - C t * X = C a * Lagrange.nodal s (fun k => z k t) := by
  classical
  have hex (k : ι) : ∃ u : ℂ → ℂ, k ∈ s →
      AnalyticAt ℂ u t₀ ∧ u t₀ = w k ∧ ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t := by
    by_cases hk : k ∈ s
    · obtain ⟨hr, hd⟩ := roots_of_factorization Q hQ s w t₀ a hinj hf hk
      obtain ⟨u, hu⟩ := exists_analytic_inverse_branch Q hQ hr hd
      exact ⟨u, fun _ => hu⟩
    · exact ⟨fun _ => 0, fun h => (hk h).elim⟩
  choose z hz using hex
  have han : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ s, AnalyticAt ℂ (z k) t := by
    rw [Filter.eventually_all_finset]
    exact fun k hk => (hz k hk).1.eventually_analyticAt
  have heq : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ s, Q.eval (z k t) = t * z k t := by
    rw [Filter.eventually_all_finset]
    exact fun k hk => (hz k hk).2.2
  have hdist : ∀ᶠ t in 𝓝 t₀, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z i t ≠ z j t := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hne : z i t₀ ≠ z j t₀ := by
        rw [(hz i hi).2.1, (hz j hj).2.1]
        exact fun h => hij (hinj hi hj h)
      filter_upwards [((hz i hi).1.continuousAt.ne_iff_eventually_ne
        (hz j hj).1.continuousAt).mp hne] with t ht _
      exact ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (han.and (heq.and hdist))
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (fun p : ℂ[X] => p.coeff 0) hf
    simp [h, hQ] at he
  have hsmall (t : ℂ) : (C t * X : ℂ[X]).degree < Q.degree := by
    apply Polynomial.degree_lt_degree
    have ht : (C t * X : ℂ[X]).natDegree ≤ 1 := by
      simpa only [Polynomial.natDegree_X] using Polynomial.natDegree_C_mul_le t (X : ℂ[X])
    lia
  have hdQ : Q.degree = s.card := by
    have he := congrArg Polynomial.degree hf
    simpa only [Polynomial.degree_sub_eq_left_of_degree_lt (hsmall t₀),
      Polynomial.degree_C_mul ha, Lagrange.degree_nodal] using he
  have hlQ : Q.leadingCoeff = a := by
    have he := congrArg Polynomial.leadingCoeff hf
    simpa only [Polynomial.leadingCoeff_sub_of_degree_lt (hsmall t₀),
      (Lagrange.nodal_monic (s := s) (v := w)).leadingCoeff_C_mul] using he
  refine ⟨r, hr, z, fun k hk => (hz k hk).2.1,
    fun k hk t ht => (hball ht).1 k hk, ?_, ?_⟩
  · intro t ht i hi j hj hij
    by_contra hne
    exact (hball ht).2.2 i hi j hj hne hij
  · intro t ht
    have hzt : Set.InjOn (fun k => z k t) s := by
      intro i hi j hj hij
      by_contra hne
      exact (hball ht).2.2 i hi j hj hne hij
    apply Polynomial.eq_of_degree_le_of_eval_index_eq s hzt
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt (hsmall t), hdQ]
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt (hsmall t), hdQ,
        Polynomial.degree_C_mul ha, Lagrange.degree_nodal]
    · rw [Polynomial.leadingCoeff_sub_of_degree_lt (hsmall t), hlQ,
        (Lagrange.nodal_monic (s := s) (v := fun k => z k t)).leadingCoeff_C_mul]
    · intro k hk
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, (hball ht).2.1 k hk, sub_self,
        Lagrange.eval_nodal_at_node (v := fun k => z k t) hk, mul_zero]

/-- A continuous inverse root agrees locally with its simple analytic branch. -/
private theorem eventually_eq_hessenberg_branch {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (s : Finset ι) (z : ι → ℂ → ℂ)
    {t₀ a : ℂ} {r : ℝ} (hr : 0 < r)
    (hza : ∀ k ∈ s, AnalyticOnNhd ℂ (z k) (ball t₀ r))
    (hinj : ∀ t ∈ ball t₀ r, Set.InjOn (fun k => z k t) s)
    (hf : ∀ t ∈ ball t₀ r, Q - C t * X = C a * Lagrange.nodal s (fun k => z k t))
    {i : ι} (hi : i ∈ s) (u : ℂ → ℂ) (hu : ContinuousAt u t₀)
    (hu0 : u t₀ = z i t₀) (hroot : ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t) :
    ∀ᶠ t in 𝓝 t₀, u t = z i t := by
  classical
  have hother : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ s.erase i, u t ≠ z k t := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hne : u t₀ ≠ z k t₀ := by
      rw [hu0]
      exact fun he => Finset.ne_of_mem_erase hk
        (hinj t₀ (mem_ball_self hr) (Finset.mem_of_mem_erase hk) hi he.symm)
    exact (hu.ne_iff_eventually_ne
      (hza k (Finset.mem_of_mem_erase hk) t₀ (mem_ball_self hr)).continuousAt).mp hne
  filter_upwards [hroot, hother, ball_mem_nhds t₀ hr] with t ht ho hb
  have he : (C a * Lagrange.nodal s (fun k => z k t)).eval (u t) = 0 := by
    rw [← hf t hb]
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] using ht
  have ha : a ≠ 0 := by
    intro ha
    have hc := congrArg (fun p : ℂ[X] => p.coeff 0) (hf t₀ (mem_ball_self hr))
    simp [ha, hQ] at hc
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, ha, false_or,
    Lagrange.nodal, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Finset.prod_eq_zero_iff, sub_eq_zero] at he
  obtain ⟨k, hk, hek⟩ := he
  by_cases hki : k = i
  · simpa only [hki] using hek
  · exact (ho k (Finset.mem_erase.mpr ⟨hki, hk⟩) hek).elim

/-- Near a simple-root parameter with a unique smallest inverse root, the characteristic
polynomials normalized by any continuous branch through that root converge uniformly to the
isolated residue. The normalization is independent of the enumeration of the other branches. -/
theorem exists_ball_tendstoUniformlyOn_hessenberg_residue {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w)
    {i : ι} (hi : i ∈ s) (hmin : ∀ k ∈ s, k ≠ i → ‖w i‖ < ‖w k‖)
    (u : ℂ → ℂ) (hu : ContinuousAt u t₀) (hu0 : u t₀ = w i)
    (hroot : ∀ᶠ t in 𝓝 t₀, Q.eval (u t) = t * u t) :
    ∃ δ > 0, TendstoUniformlyOn
      (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t * u t ^ n +
        (u t * (Q - C t * X).derivative.eval (u t))⁻¹)
      (fun _ => (0 : ℂ)) atTop (ball t₀ δ) := by
  classical
  obtain ⟨r, hr, z, hz0, hza, hzi, hzf⟩ :=
    exists_ball_hessenberg_roots Q hQ hdeg s w t₀ a hinj hf
  have hzroot (t : ℂ) (ht : t ∈ ball t₀ r) (k : ι) (hk : k ∈ s) :=
    roots_of_factorization Q hQ s (fun k => z k t) t a (hzi t ht) (hzf t ht) hk
  have hn (t : ℂ) (ht : t ∈ ball t₀ r) (k : ι) (hk : k ∈ s) : z k t ≠ 0 :=
    root_ne_zero Q hQ (hzroot t ht k hk).1
  have heq := eventually_eq_hessenberg_branch Q hQ s z hr hza hzi hzf hi u hu
    (hu0.trans (hz0 i hi).symm) hroot
  let α (k : ι) (t : ℂ) := -(z k t * (Q - C t * X).derivative.eval (z k t))⁻¹
  obtain ⟨ρ, hρ, htail⟩ := Complex.exists_ball_tendstoUniformlyOn_sum_mul_pow_zero
    (s.erase i) α (fun k t => u t * (z k t)⁻¹)
    (fun k hk => (analyticAt_residue Q
      (hza k (Finset.mem_of_mem_erase hk) t₀ (mem_ball_self hr))
      (hn _ (mem_ball_self hr) k (Finset.mem_of_mem_erase hk))
      (hzroot _ (mem_ball_self hr) k (Finset.mem_of_mem_erase hk)).2).continuousAt)
    (fun k hk => hu.mul ((hza k (Finset.mem_of_mem_erase hk) t₀
      (mem_ball_self hr)).continuousAt.inv₀
      (hn _ (mem_ball_self hr) k (Finset.mem_of_mem_erase hk))))
    (fun k hk => by
      rw [norm_mul, norm_inv, hu0, hz0 k (Finset.mem_of_mem_erase hk), ← div_eq_mul_inv]
      exact (div_lt_one (norm_pos_iff.mpr (by
        simpa only [hz0 k (Finset.mem_of_mem_erase hk)] using
          hn _ (mem_ball_self hr) k (Finset.mem_of_mem_erase hk)))).mpr
        (hmin k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)))
  obtain ⟨σ, hσ, hσeq⟩ := Metric.mem_nhds_iff.mp heq
  refine ⟨min r (min ρ σ), lt_min hr (lt_min hρ hσ), ?_⟩
  apply (htail.mono (ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)))).congr
  exact Filter.Eventually.of_forall fun n t ht => by
    have htr := ball_subset_ball (min_le_left r (min ρ σ)) ht
    have hts := ball_subset_ball (le_trans (min_le_right r (min ρ σ)) (min_le_right ρ σ)) ht
    have hui : u t = z i t := hσeq hts
    dsimp only
    rw [eval_charpoly_hessenbergSymbol_eq_sum Q hQ t s (fun k => z k t)
      ⟨i, hi⟩ (hzi t htr) a (hzf t htr)]
    have he := Finset.sum_erase_add s (fun k => α k t * ((z k t)⁻¹) ^ n) hi
    have hp : (z i t)⁻¹ ^ n * u t ^ n = 1 := by
      rw [← mul_pow, hui, inv_mul_cancel₀ (hn t htr i hi), one_pow]
    change (∑ k ∈ s.erase i, α k t * (u t * (z k t)⁻¹) ^ n) = _
    have hsum : (∑ k ∈ s.erase i, α k t * (u t * (z k t)⁻¹) ^ n) =
        (∑ k ∈ s.erase i, α k t * (z k t)⁻¹ ^ n) * u t ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow]
      ring
    rw [hsum]
    change _ = (∑ k ∈ s, α k t * (z k t)⁻¹ ^ n) * u t ^ n + _
    rw [← he, add_mul, mul_assoc, hp, mul_one, hui]
    dsimp only [α]
    ring

/-- A smallest-modulus tie among a complete set of simple analytic inverse branches gives a
liminf limit of zeros of the actual Toeplitz characteristic polynomials. Any number of roots
may tie. The local factorization and analytic branches are explicit inputs, rather than an
assumed exponential-sum formula or an assumed BKW nondegeneracy condition. -/
theorem isLimitOfZeros_hessenbergSymbol_of_roots {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (s : Finset ι)
    (z : ι → ℂ → ℂ) (a : ℂ → ℂ) {t₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ k ∈ s, AnalyticOnNhd ℂ (z k) (ball t₀ r))
    (hinj : ∀ t ∈ ball t₀ r, Set.InjOn (fun k => z k t) s)
    (hf : ∀ t ∈ ball t₀ r, Q - C t * X = C (a t) * Lagrange.nodal s (fun k => z k t))
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hmini : ∀ k ∈ s, ‖z i t₀‖ ≤ ‖z k t₀‖)
    (hminj : ∀ k ∈ s, ‖z j t₀‖ ≤ ‖z k t₀‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ := by
  classical
  let α (k : ι) (t : ℂ) := -(z k t * (Q - C t * X).derivative.eval (z k t))⁻¹
  let β (k : ι) (t : ℂ) := (z k t)⁻¹
  have hroot (t : ℂ) (ht : t ∈ ball t₀ r) (k : ι) (hk : k ∈ s) :=
    roots_of_factorization Q hQ s (fun k => z k t) t (a t) (hinj t ht) (hf t ht) hk
  have hn (t : ℂ) (ht : t ∈ ball t₀ r) (k : ι) (hk : k ∈ s) : z k t ≠ 0 :=
    root_ne_zero Q hQ (hroot t ht k hk).1
  have hα : ∀ k ∈ s, AnalyticOnNhd ℂ (α k) (ball t₀ r) := by
    intro k hk t ht
    exact analyticAt_residue Q (hz k hk t ht) (hn t ht k hk) (hroot t ht k hk).2
  have hβ : ∀ k ∈ s, AnalyticOnNhd ℂ (β k) (ball t₀ r) := by
    intro k hk t ht
    exact (hz k hk t ht).inv (hn t ht k hk)
  have hαn (t : ℂ) (ht : t ∈ ball t₀ r) (k : ι) (hk : k ∈ s) : α k t ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (hn t ht k hk) (hroot t ht k hk).2))
  have hnd : Complex.HasNondegenerateDominance s β (ball t₀ r) := by
    intro k hk l hl hkl ω _ heq
    have hnot := not_eventually_eq_hessenberg_root_ratio Q hQ (z k) (z l)
      (Filter.mem_of_superset (ball_mem_nhds t₀ hr) (fun t ht => (hroot t ht k hk).1))
      (Filter.mem_of_superset (ball_mem_nhds t₀ hr) (fun t ht => (hroot t ht l hl).1))
      (fun he => hkl (hinj t₀ (mem_ball_self hr) hk hl he))
    exfalso
    apply hnot
    have hcenter : β k t₀ / β l t₀ = ω := by
      rw [heq (mem_ball_self hr), mul_div_cancel_right₀ _ (inv_ne_zero (hn _
        (mem_ball_self hr) l hl))]
    filter_upwards [ball_mem_nhds t₀ hr] with t ht
    change β k t / β l t = β k t₀ / β l t₀
    rw [hcenter, heq ht, mul_div_cancel_right₀ _ (inv_ne_zero (hn t ht l hl))]
  have hdom (l : ι) (hl : l ∈ s) (hmin : ∀ k ∈ s, ‖z l t₀‖ ≤ ‖z k t₀‖) :
      ∀ k ∈ s, ‖β k t₀‖ ≤ ‖β l t₀‖ := by
    intro k hk
    simp only [β, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (hn t₀ (mem_ball_self hr) l hl)) (hmin k hk)
  have hlim := Complex.isLimitOfZeros_finset_dominant s α β isOpen_ball
    (convex_ball t₀ r).isPreconnected hα hβ
    (fun k hk => ⟨t₀, mem_ball_self hr, hαn _ (mem_ball_self hr) k hk⟩)
    (fun k hk => ⟨t₀, mem_ball_self hr, inv_ne_zero (hn _ (mem_ball_self hr) k hk)⟩)
    hnd (mem_ball_self hr) hi hj hij (hdom i hi hmini) (hdom j hj hminj)
  apply Complex.isLimitOfZeros_of_eventually_zero_imp hr hlim
  exact Filter.Eventually.of_forall fun n t ht hzero => by
    rw [eval_charpoly_hessenbergSymbol_eq_sum Q hQ t s (fun k => z k t)
      ⟨i, hi⟩ (hinj t ht) (a t) (hf t ht)]
    exact hzero

/-- A unique smallest inverse root excludes zeros of all sufficiently late characteristic
polynomials from a fixed neighborhood. This also excludes subsequential limits of zeros.
As in `isLimitOfZeros_hessenbergSymbol_of_roots`, the local complete analytic enumeration
of simple roots is an explicit input. -/
theorem eventually_ne_zero_hessenbergSymbol_of_roots {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (s : Finset ι)
    (z : ι → ℂ → ℂ) (a : ℂ → ℂ) {t₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ k ∈ s, AnalyticOnNhd ℂ (z k) (ball t₀ r))
    (hinj : ∀ t ∈ ball t₀ r, Set.InjOn (fun k => z k t) s)
    (hf : ∀ t ∈ ball t₀ r, Q - C t * X = C (a t) * Lagrange.nodal s (fun k => z k t))
    {i : ι} (hi : i ∈ s)
    (hmin : ∀ k ∈ s, k ≠ i → ‖z i t₀‖ < ‖z k t₀‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (hessenbergSymbol Q) n).charpoly.eval t ≠ 0 := by
  classical
  let α (k : ι) (t : ℂ) := -(z k t * (Q - C t * X).derivative.eval (z k t))⁻¹
  let β (k : ι) (t : ℂ) := (z k t)⁻¹
  have hroot (k : ι) (hk : k ∈ s) := roots_of_factorization Q hQ s
    (fun k => z k t₀) t₀ (a t₀) (hinj t₀ (mem_ball_self hr)) (hf t₀ (mem_ball_self hr)) hk
  have hn (k : ι) (hk : k ∈ s) : z k t₀ ≠ 0 := root_ne_zero Q hQ (hroot k hk).1
  have hα : ∀ k ∈ s, ContinuousAt (α k) t₀ := by
    intro k hk
    exact (analyticAt_residue Q (hz k hk t₀ (mem_ball_self hr))
      (hn k hk) (hroot k hk).2).continuousAt
  have hβ : ∀ k ∈ s, ContinuousAt (β k) t₀ := by
    intro k hk
    exact ((hz k hk t₀ (mem_ball_self hr)).inv (hn k hk)).continuousAt
  obtain ⟨δ, hδ, he⟩ := Complex.eventually_forall_ne_zero_of_unique_dominant s α β i hi
    hα hβ (inv_ne_zero (hn i hi))
    (fun k hk hki => by
      simp only [β, norm_inv]
      exact (inv_lt_inv₀ (norm_pos_iff.mpr (hn k hk))
        (norm_pos_iff.mpr (hn i hi))).mpr (hmin k hk hki))
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (hn i hi) (hroot i hi).2)))
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  filter_upwards [he] with n hn t ht
  have htr := ball_subset_ball (min_le_left r δ) ht
  have htδ := ball_subset_ball (min_le_right r δ) ht
  rw [eval_charpoly_hessenbergSymbol_eq_sum Q hQ t s (fun k => z k t)
    ⟨i, hi⟩ (hinj t htr) (a t) (hf t htr)]
  exact hn t htδ

/-- A smallest-modulus tie at a parameter with simple inverse roots gives a limit of zeros.
The analytic branches and BKW nondegeneracy are constructed in the proof, and no restriction
is placed on the number of roots attaining the minimum. -/
theorem isLimitOfZeros_hessenbergSymbol_of_simple_roots {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hmini : ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖) (hminj : ∀ k ∈ s, ‖w j‖ ≤ ‖w k‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ := by
  obtain ⟨r, hr, z, hz0, hza, hzi, hzf⟩ :=
    exists_ball_hessenberg_roots Q hQ hdeg s w t₀ a hinj hf
  apply isLimitOfZeros_hessenbergSymbol_of_roots Q hQ s z (fun _ => a) hr
    hza hzi hzf hi hj hij
  · intro k hk
    simpa only [hz0 i hi, hz0 k hk] using hmini k hk
  · intro k hk
    simpa only [hz0 j hj, hz0 k hk] using hminj k hk

/-- At a parameter with simple inverse roots, a unique smallest root gives an eventually
zero-free neighborhood for the actual Toeplitz characteristic polynomials. -/
theorem eventually_ne_zero_hessenbergSymbol_of_simple_roots {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w)
    {i : ι} (hi : i ∈ s) (hmin : ∀ k ∈ s, k ≠ i → ‖w i‖ < ‖w k‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (hessenbergSymbol Q) n).charpoly.eval t ≠ 0 := by
  obtain ⟨r, hr, z, hz0, hza, hzi, hzf⟩ :=
    exists_ball_hessenberg_roots Q hQ hdeg s w t₀ a hinj hf
  apply eventually_ne_zero_hessenbergSymbol_of_roots Q hQ s z (fun _ => a) hr
    hza hzi hzf hi
  intro k hk hki
  simpa only [hz0 i hi, hz0 k hk] using hmin k hk hki

/-- The Schmidt--Spitzer equivalence at every parameter with simple inverse roots of a
normalized Hessenberg symbol. The only excluded parameters are root collisions; a tie
among three or more distinct roots is included. -/
theorem isLimitOfZeros_hessenbergSymbol_iff {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (hessenbergSymbol Q) n).charpoly.eval t) t₀ ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ := by
  classical
  constructor
  · intro hlim
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun k => ‖w k‖) hs
    by_contra htie
    have hstrict (k : ι) (hk : k ∈ s) (hki : k ≠ i) : ‖w i‖ < ‖w k‖ := by
      apply lt_of_le_of_ne (hmin k hk)
      intro he
      exact htie ⟨i, hi, k, hk, hki.symm, he, hmin⟩
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_hessenbergSymbol_of_simple_roots
      Q hQ hdeg s w t₀ a hinj hf hi hstrict
    obtain ⟨n, hn, t, ht, hzero⟩ := (he.and (hlim δ hδ)).exists
    exact hn t ht hzero
  · rintro ⟨i, hi, j, hj, hij, heq, hmin⟩
    apply isLimitOfZeros_hessenbergSymbol_of_simple_roots Q hQ hdeg s w t₀ a hinj hf
      hi hj hij hmin
    intro k hk
    rw [← heq]
    exact hmin k hk

/-- The subsequential (limsup) zero-limit condition agrees with the smallest-modulus tie
condition at parameters with simple inverse roots. Together with
`isLimitOfZeros_hessenbergSymbol_iff`, this gives equality of the liminf and limsup sets away
from the finite set of root-collision parameters. -/
theorem frequently_isRoot_hessenbergSymbol_iff {ι : Type*}
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q - C t₀ * X = C a * Lagrange.nodal s w) :
    (∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
      (laurentSection (hessenbergSymbol Q) n).charpoly.eval t = 0) ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖w i‖ = ‖w j‖ ∧ ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖ := by
  classical
  constructor
  · intro hlim
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun k => ‖w k‖) hs
    by_contra htie
    have hstrict (k : ι) (hk : k ∈ s) (hki : k ≠ i) : ‖w i‖ < ‖w k‖ := by
      apply lt_of_le_of_ne (hmin k hk)
      intro he
      exact htie ⟨i, hi, k, hk, hki.symm, he, hmin⟩
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_hessenbergSymbol_of_simple_roots
      Q hQ hdeg s w t₀ a hinj hf hi hstrict
    obtain ⟨n, ⟨t, ht, hzero⟩, hn⟩ := ((hlim δ hδ).and_eventually he).exists
    exact hn t ht hzero
  · intro htie δ hδ
    exact ((isLimitOfZeros_hessenbergSymbol_iff Q hQ hdeg s hs w t₀ a hinj hf).mpr
      htie δ hδ).frequently

/-- A nonreal smallest-modulus tie with simple inverse roots of a real Hessenberg symbol
forces every sufficiently late characteristic polynomial to fail to split over the reals.
This is the simple-root part of the real-symbol corollary requested in issue #2529. -/
theorem eventually_not_splits_hessenbergSymbol {ι : Type*}
    (Q : ℝ[X]) (hQ : Q.coeff 0 = 1) (hdeg : 2 ≤ Q.natDegree)
    (s : Finset ι) (w : ι → ℂ) (t₀ a : ℂ) (hinj : Set.InjOn w s)
    (hf : Q.map Complex.ofRealHom - C t₀ * X = C a * Lagrange.nodal s w)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hmini : ∀ k ∈ s, ‖w i‖ ≤ ‖w k‖) (hminj : ∀ k ∈ s, ‖w j‖ ≤ ‖w k‖)
    (him : t₀.im ≠ 0) :
    ∀ᶠ n in atTop, ¬(laurentSection (hessenbergSymbol Q) n).charpoly.Splits := by
  have hQ' : (Q.map Complex.ofRealHom).coeff 0 = 1 := by simp [hQ]
  have hdeg' : 2 ≤ (Q.map Complex.ofRealHom).natDegree := by
    simpa only [Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective] using hdeg
  have hlim := isLimitOfZeros_hessenbergSymbol_of_simple_roots
    (Q.map Complex.ofRealHom) hQ' hdeg' s w t₀ a hinj hf hi hj hij hmini hminj
  have hmap (n : ℕ) :
      (laurentSection (hessenbergSymbol (Q.map Complex.ofRealHom)) n).charpoly =
        ((laurentSection (hessenbergSymbol Q) n).charpoly).map Complex.ofRealHom := by
    have hm := laurentSection_hessenbergSymbol_map Complex.ofRealHom Q n
    rw [hm, Matrix.charpoly_map]
  simp_rw [hmap] at hlim
  exact RealRooted.eventually_not_splits_of_nonreal_limit him
    (Filter.Eventually.of_forall fun n => (Matrix.charpoly_monic _).ne_zero) hlim

end RealRooted.Toeplitz
