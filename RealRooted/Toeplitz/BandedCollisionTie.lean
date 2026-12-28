/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedSpectrum
import RealRooted.Toeplitz.BandedCollisionRoots
import RealRooted.Toeplitz.BandedCollision
import RealRooted.Toeplitz.BandedDominance
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Central modulus ties at root-collision parameters of general bands

At a simple-root parameter, `isLimitOfZeros_bandedSymbol_of_simple_modulus_tie` shows that a
central modulus tie of the roots of `Q - t X ^ r` is a liminf limit of zeros of the finite
sections. Here we remove the simple-root hypothesis.

Near an arbitrary parameter `t₀` we use the analytic root labels of
`exists_ball_banded_roots_powerSubstitution` in the uniformizing coordinate `t = t₀ + u ^ N!`.
For the inverse roots `y i u`, a central tie means that two distinct `r`-subsets have maximal
product modulus. If such ties did not accumulate at `u = 0`, then a single subset `I` would be
the strict maximiser on a punctured disc, since the punctured disc is connected. The tie at
`u = 0` gives a second maximiser `J` there, and `∏ J / ∏ I` would attain its maximal modulus `1`
at the interior point `0` while having modulus `< 1` elsewhere, contradicting the maximum
modulus principle. Hence ties at nearby simple-root parameters accumulate at `t₀`, and
closedness of the set of zero limits gives the result.

This completes the lower inclusion of P. Schmidt and F. Spitzer, *The Toeplitz matrices of an
arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38, Theorem 1 (p. 20), at
root-collision parameters; see RealRooted issue #2529.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology Metric

namespace RealRooted.Toeplitz

/-- Two distinct `r`-subsets of the labels both have maximal product modulus. -/
private def TwoMaxSubsets {N : ℕ} (r : ℕ) (y : Fin N → ℂ) : Prop :=
  ∃ I J : Finset (Fin N), I.card = r ∧ J.card = r ∧ I ≠ J ∧
    ∀ K : Finset (Fin N), K.card = r →
      ‖∏ i ∈ K, y i‖ ≤ ‖∏ i ∈ I, y i‖ ∧ ‖∏ i ∈ K, y i‖ ≤ ‖∏ i ∈ J, y i‖

/-- Two maximal subsets survive a relabelling of the alphabet. -/
private theorem TwoMaxSubsets.of_equiv {N r : ℕ} {y y' : Fin N → ℂ}
    (h : TwoMaxSubsets r y) (e : Fin N ≃ Fin N) (hy : ∀ i, y' i = y (e i)) :
    TwoMaxSubsets r y' := by
  obtain ⟨I, J, hI, hJ, hne, hmax⟩ := h
  have hprod (K : Finset (Fin N)) : ∏ i ∈ K.map e.symm.toEmbedding, y' i = ∏ i ∈ K, y i := by
    simp [Finset.prod_map, hy]
  refine ⟨I.map e.symm.toEmbedding, J.map e.symm.toEmbedding, by simpa using hI,
    by simpa using hJ, fun h => hne (Finset.map_injective _ h), fun K hK => ?_⟩
  have hK' : ∏ i ∈ K, y' i = ∏ i ∈ K.map e.toEmbedding, y i := by
    simp [Finset.prod_map, hy]
  rw [hprod, hprod, hK']
  exact hmax _ (by simpa using hK)

/-- For roots sorted by increasing modulus, two maximal inverse-root subset products exist
exactly at the central modulus tie. -/
private theorem twoMaxSubsets_inv_iff {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (w : Fin (r + s) → ℂ) (hmono : Monotone fun i => ‖w i‖) (hw : ∀ i, w i ≠ 0) :
    TwoMaxSubsets r (fun i => (w i)⁻¹) ↔ ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  have hanti : Antitone fun i => ‖(w i)⁻¹‖ := fun i j hij => by
    simp only [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (hw i)) (hmono hij)
  have hz (i : Fin (r + s)) : (w i)⁻¹ ≠ 0 := inv_ne_zero (hw i)
  have htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ ↔
      ‖(w ⟨r - 1, by lia⟩)⁻¹‖ = ‖(w ⟨r, by lia⟩)⁻¹‖ := by
    simp only [norm_inv, inv_inj]
  rw [htie, ← exists_dominant_subset_tie_iff hr hs (fun i => (w i)⁻¹) hanti hz]
  constructor
  · rintro ⟨I, J, hI, hJ, hne, hmax⟩
    by_cases hIL : I = largestRootSubset r s
    · subst hIL
      exact ⟨J, hJ, Ne.symm hne, le_antisymm (norm_prod_le_largestRootSubset _ hanti hJ)
        (hmax _ (card_largestRootSubset r s)).2⟩
    · exact ⟨I, hI, hIL, le_antisymm (norm_prod_le_largestRootSubset _ hanti hI)
        (hmax _ (card_largestRootSubset r s)).1⟩
  · rintro ⟨I, hI, hne, heq⟩
    exact ⟨I, largestRootSubset r s, hI, card_largestRootSubset r s, hne, fun K hK =>
      ⟨heq ▸ norm_prod_le_largestRootSubset _ hanti hK,
        norm_prod_le_largestRootSubset _ hanti hK⟩⟩

/-- Two root labellings of the same polynomial differ by a permutation. -/
private theorem exists_equiv_of_prod_eq {N : ℕ} {a : ℂ} (ha : a ≠ 0) (v w : Fin N → ℂ)
    (h : C a * ∏ i, (X - C (v i)) = C a * ∏ i, (X - C (w i))) :
    ∃ e : Fin N ≃ Fin N, ∀ i, v (e i) = w i := by
  classical
  have hroots (u : Fin N → ℂ) : (C a * ∏ i, (X - C (u i))).roots = univ.val.map u := by
    have hm := roots_multiset_prod_X_sub_C (univ.val.map u)
    simp only [Multiset.map_map, Function.comp_def] at hm
    rw [roots_C_mul _ ha, Finset.prod_eq_multiset_prod]
    exact hm
  have hm := congrArg roots h
  rw [hroots, hroots] at hm
  have hc (c : ℂ) : Fintype.card {i // w i = c} = Fintype.card {i // v i = c} := by
    have hcount := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at hcount
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using hcount.symm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

/-- A punctured complex disc is preconnected: it is the exponential image of a half-plane. -/
private theorem isPreconnected_ball_diff_zero {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (ball (0 : ℂ) δ \ {0}) := by
  have h : ball (0 : ℂ) δ \ {0} = Complex.exp '' {z : ℂ | z.re < Real.log δ} := by
    ext u
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hu0⟩
      exact ⟨Complex.log u, by
        rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.mpr hu0) hu,
        Complex.exp_log hu0⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero z⟩
      rw [Complex.norm_exp]
      calc Real.exp z.re < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr hz
        _ = δ := Real.exp_log hδ
  rw [h]
  exact (convex_halfSpace_re_lt (Real.log δ)).isPreconnected.image _
    Complex.continuous_exp.continuousOn

/-- Ties are not isolated in the uniformizing coordinate: if two distinct `r`-subsets of
nonvanishing analytic labels have maximal product modulus at `u = 0`, then such ties occur at
parameters `u ≠ 0` arbitrarily close to `0`. The proof combines the connectedness of the
punctured disc with the maximum modulus principle for a ratio of two subset products. -/
private theorem frequently_twoMaxSubsets {N r : ℕ} (hrN : r ≤ N) {ρ : ℝ} (hρ : 0 < ρ)
    (y : Fin N → ℂ → ℂ) (hy : ∀ i, AnalyticOnNhd ℂ (y i) (ball 0 ρ))
    (hy0 : ∀ i, ∀ u ∈ ball (0 : ℂ) ρ, y i u ≠ 0) (h0 : TwoMaxSubsets r fun i => y i 0) :
    ∃ᶠ u in 𝓝[≠] (0 : ℂ), TwoMaxSubsets r fun i => y i u := by
  classical
  by_contra hfreq
  rw [not_frequently] at hfreq
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.mp hfreq
  have hδ : 0 < min ε ρ := lt_min hε hρ
  have hδρ : ball (0 : ℂ) (min ε ρ) ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  have hnot : ∀ u ∈ ball (0 : ℂ) (min ε ρ), u ≠ 0 → ¬TwoMaxSubsets r fun i => y i u :=
    fun u hu hu0 => hεsub ⟨ball_subset_ball (min_le_left _ _) hu, hu0⟩
  let F (K : Finset (Fin N)) (u : ℂ) : ℂ := ∏ i ∈ K, y i u
  have hFa (K : Finset (Fin N)) : AnalyticOnNhd ℂ (F K) (ball 0 ρ) :=
    Finset.analyticOnNhd_fun_prod K fun i _ => hy i
  have hFc (K : Finset (Fin N)) (u : ℂ) (hu : u ∈ ball (0 : ℂ) (min ε ρ)) :
      ContinuousAt (fun v => ‖F K v‖) u :=
    (hFa K u (hδρ hu)).continuousAt.norm
  have hF0 (K : Finset (Fin N)) (u : ℂ) (hu : u ∈ ball (0 : ℂ) ρ) : F K u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hy0 i u hu
  have huniq : ∀ u ∈ ball (0 : ℂ) (min ε ρ), u ≠ 0 → ∃ M : Finset (Fin N), M.card = r ∧
      ∀ K : Finset (Fin N), K.card = r → K ≠ M → ‖F K u‖ < ‖F M u‖ := by
    intro u hu hu0
    obtain ⟨M, hM, hmax⟩ := (powersetCard r (univ : Finset (Fin N))).exists_max_image
      (fun K => ‖F K u‖) (powersetCard_nonempty.mpr (by simpa using hrN))
    rw [mem_powersetCard] at hM
    refine ⟨M, hM.2, fun K hK hKM => lt_of_not_ge fun hle =>
      hnot u hu hu0 ⟨M, K, hM.2, hK, Ne.symm hKM, fun L hL => ?_⟩⟩
    have hL' := hmax L (mem_powersetCard.mpr ⟨subset_univ L, hL⟩)
    exact ⟨hL', hL'.trans hle⟩
  set u₀ : ℂ := ((min ε ρ / 2 : ℝ) : ℂ) with hu₀
  have hu₀b : u₀ ∈ ball (0 : ℂ) (min ε ρ) := by
    rw [mem_ball, dist_zero_right, hu₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hu₀0 : u₀ ≠ 0 := by
    rw [hu₀]; exact_mod_cast (half_pos hδ).ne'
  obtain ⟨I, hI, hIu⟩ := huniq u₀ hu₀b hu₀0
  let U₁ : Set ℂ := {u | u ∈ ball (0 : ℂ) (min ε ρ) ∧
    ∀ K : Finset (Fin N), K.card = r → K ≠ I → ‖F K u‖ < ‖F I u‖}
  let U₂ : Set ℂ := {u | u ∈ ball (0 : ℂ) (min ε ρ) ∧
    ∃ K : Finset (Fin N), K.card = r ∧ K ≠ I ∧ ‖F I u‖ < ‖F K u‖}
  have hU₁ : IsOpen U₁ := by
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    have hK : ∀ᶠ v in 𝓝 u, ∀ K : Finset (Fin N), K.card = r → K ≠ I → ‖F K v‖ < ‖F I v‖ := by
      refine Filter.eventually_all.mpr fun K => ?_
      by_cases hc : K.card = r ∧ K ≠ I
      · filter_upwards [(hFc K u hu.1).eventually_lt (hFc I u hu.1) (hu.2 K hc.1 hc.2)]
          with v hv _ _ using hv
      · exact Filter.Eventually.of_forall fun v h1 h2 => absurd ⟨h1, h2⟩ hc
    filter_upwards [isOpen_ball.mem_nhds hu.1, hK] with v hv hv' using ⟨hv, hv'⟩
  have hU₂ : IsOpen U₂ := by
    refine isOpen_iff_mem_nhds.mpr fun u ⟨hu, K, hK, hKI, hlt⟩ => ?_
    filter_upwards [isOpen_ball.mem_nhds hu, (hFc I u hu).eventually_lt (hFc K u hu) hlt]
      with v hv hv' using ⟨hv, K, hK, hKI, hv'⟩
  have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun u hu₁ ⟨_, K, hK, hKI, h2⟩ =>
    lt_asymm (hu₁.2 K hK hKI) h2
  have hcover : ball (0 : ℂ) (min ε ρ) \ {0} ⊆ U₁ ∪ U₂ := by
    rintro u ⟨hu, hu0⟩
    obtain ⟨M, hM, hMu⟩ := huniq u hu hu0
    by_cases hMI : M = I
    · subst hMI
      exact Or.inl ⟨hu, hMu⟩
    · exact Or.inr ⟨hu, M, hM, hMI, hMu I hI (Ne.symm hMI)⟩
  have hsub : ball (0 : ℂ) (min ε ρ) \ {0} ⊆ U₁ :=
    (isPreconnected_ball_diff_zero hδ).subset_left_of_subset_union hU₁ hU₂ hdisj hcover
      ⟨u₀, ⟨hu₀b, hu₀0⟩, hu₀b, hIu⟩
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (min ε ρ) := mem_ball_self hδ
  have hI0 (K : Finset (Fin N)) (hK : K.card = r) : ‖F K 0‖ ≤ ‖F I 0‖ := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[≠] (0 : ℂ))
      ((hFc K 0 h0b).tendsto.mono_left nhdsWithin_le_nhds)
      ((hFc I 0 h0b).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ)]
      with u hu0 hu
    by_cases hKI : K = I
    · rw [hKI]
    · exact ((hsub ⟨hu, hu0⟩).2 K hK hKI).le
  obtain ⟨J, hJ, hJI, hJeq⟩ : ∃ J : Finset (Fin N), J.card = r ∧ J ≠ I ∧ ‖F J 0‖ = ‖F I 0‖ := by
    obtain ⟨A, B, hA, hB, hAB, hmax⟩ := h0
    by_cases hAI : A = I
    · subst hAI
      exact ⟨B, hB, Ne.symm hAB, le_antisymm (hI0 B hB) (hmax A hA).2⟩
    · exact ⟨A, hA, hAI, le_antisymm (hI0 A hA) (hmax I hI).1⟩
  let g (u : ℂ) : ℂ := F J u / F I u
  have hg : DifferentiableOn ℂ g (ball 0 (min ε ρ)) :=
    (((hFa J).div (hFa I) fun u hu => hF0 I u hu).mono hδρ).differentiableOn
  have hlt (u : ℂ) (hu : u ∈ ball (0 : ℂ) (min ε ρ)) (hu0 : u ≠ 0) : ‖g u‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hF0 I u (hδρ hu)))]
    exact (hsub ⟨hu, hu0⟩).2 J hJ hJI
  have hg0 : ‖g 0‖ = 1 := by
    rw [norm_div, hJeq, div_self (norm_ne_zero_iff.mpr (hF0 I 0 (mem_ball_self hρ)))]
  have hmaxg : IsMaxOn (norm ∘ g) (ball 0 (min ε ρ)) 0 := fun u hu => by
    change ‖g u‖ ≤ ‖g 0‖
    by_cases hu0 : u = 0
    · rw [hu0]
    · exact ((hlt u hu hu0).trans_eq hg0.symm).le
  have heq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) _).isPreconnected isOpen_ball hg h0b hmaxg hu₀b
  simp only [Function.comp_apply, Function.const_apply] at heq
  exact (hlt u₀ hu₀b hu₀0).ne (heq.trans hg0)

/-- Labels in the uniformizing coordinate are nonzero roots. -/
private theorem banded_label_ne_zero {N r : ℕ} (Q : ℂ[X]) (hr : 0 < r) (hQ : Q.coeff 0 ≠ 0)
    (t : ℂ) (z : Fin N → ℂ) (hf : Q - C t * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (z i)))
    (i : Fin N) : z i ≠ 0 := by
  apply banded_root_ne_zero_of_eval Q hr.ne' hQ (t := t)
  have h1 : (C Q.leadingCoeff * ∏ j, (X - C (z j))).eval (z i) = 0 := by
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (mem_univ i) (by simp), mul_zero]
  rw [← hf] at h1
  simpa [sub_eq_zero] using h1

/-- A central modulus tie is a limit of zeros of the finite sections at any parameter of a
general band, including root-collision parameters. -/
theorem isLimitOfZeros_bandedSymbol_of_central_tie {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ := by
  obtain ⟨ρ, hρ, z, hza, hzf, hzi⟩ :=
    exists_ball_banded_roots_powerSubstitution Q hN hr (by lia : r < r + s) hQ t₀
  have hz0 (i : Fin (r + s)) (u : ℂ) (hu : u ∈ ball (0 : ℂ) ρ) : z i u ≠ 0 :=
    banded_label_ne_zero Q hr hQ _ (fun j => z j u) (hzf u hu) i
  have hw0 (i : Fin (r + s)) : w i ≠ 0 := banded_label_ne_zero Q hr hQ t₀ w hf i
  -- the labels at `u = 0` are a permutation of `w`
  have hf0 : C Q.leadingCoeff * ∏ i, (X - C (z i 0)) =
      C Q.leadingCoeff * ∏ i, (X - C (w i)) := by
    rw [← hzf 0 (mem_ball_self hρ), ← hf, zero_pow (Nat.factorial_ne_zero _), add_zero]
  obtain ⟨e, he⟩ := exists_equiv_of_prod_eq (leadingCoeff_ne_zero.mpr fun h => hQ (by simp [h]))
    (fun i => z i 0) w hf0
  have htw : TwoMaxSubsets r fun i => (w i)⁻¹ :=
    (twoMaxSubsets_inv_iff hr hs w hmono hw0).mpr htie
  have ht0 : TwoMaxSubsets r fun i => (z i 0)⁻¹ :=
    htw.of_equiv e.symm fun i => by rw [← he (e.symm i), Equiv.apply_symm_apply]
  -- ties accumulate at `u = 0`
  have hfreq := frequently_twoMaxSubsets (by lia : r ≤ r + s) hρ (fun i u => (z i u)⁻¹)
    (fun i u hu => (hza i u hu).inv (hz0 i u hu))
    (fun i u hu => inv_ne_zero (hz0 i u hu)) ht0
  -- each nearby tie is at a simple-root parameter
  have hlim (u : ℂ) (hu : u ∈ ball (0 : ℂ) ρ) (hu0 : u ≠ 0)
      (htu : TwoMaxSubsets r fun i => (z i u)⁻¹) :
      Complex.IsLimitOfZeros (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t)
        (t₀ + u ^ (r + s).factorial) := by
    let σ := Tuple.sort fun i => ‖z i u‖
    have hmono' : Monotone fun i => ‖z (σ i) u‖ := Tuple.monotone_sort fun i => ‖z i u‖
    have hf' : Q - C (t₀ + u ^ (r + s).factorial) * X ^ r =
        C Q.leadingCoeff * ∏ i, (X - C (z (σ i) u)) :=
      (hzf u hu).trans (congrArg _ (Fintype.prod_equiv σ _ _ fun _ => rfl).symm)
    have htie' := (twoMaxSubsets_inv_iff hr hs (fun i => z (σ i) u) hmono'
      fun i => hz0 _ u hu).mp (htu.of_equiv σ fun _ => rfl)
    exact isLimitOfZeros_bandedSymbol_of_simple_modulus_tie Q hN hr hs hQ _ _
      ((hzi u hu hu0).comp σ.injective) hf' hmono' htie'
  apply (Complex.isClosed_isLimitOfZeros _).mem_of_frequently_of_tendsto
    (f := fun u : ℂ => t₀ + u ^ (r + s).factorial) (b := 𝓝[≠] (0 : ℂ))
  · exact (hfreq.and_eventually (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ)))).mono
      fun u ⟨htu, hu0, hu⟩ => hlim u hu hu0 htu
  · have hc : Continuous fun u : ℂ => t₀ + u ^ (r + s).factorial := by fun_prop
    simpa [zero_pow (Nat.factorial_ne_zero _)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds

end RealRooted.Toeplitz
