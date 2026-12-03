/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Toeplitz.BandedCollision
public import RealRooted.Toeplitz.WidomFormula
public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedDominance
import RealRooted.Toeplitz.BandedRoots
public import RealRooted.Mathlib.Analysis.Complex.Dominance
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZerosDominant
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-!
# Lower inclusion at simple-root ties for primitive banded symbols

Widom coefficients are analytic in a distinct root alphabet. For primitive band
exponents, two different inverse branches cannot be proportional. If two subset
products were proportional and dominant on an open set, exchanging roots
between the subsets would give two proportional inverse branches. Hence the
finite-sum BKW theorem applies. This is the primitive-symbol part of the lower
inclusion in issue #2529; symbols with a common divisor in their exponents and
collision parameters require additional arguments.

The full spectral target is P. Schmidt and F. Spitzer, *The Toeplitz matrices
of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). The results here are preparatory or restricted as stated.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology Metric Set

namespace RealRooted.Toeplitz

/-- The determinant expression for a Widom coefficient is analytic in distinct
analytic root branches. -/
theorem analyticAt_widomCoefficient {N : ℕ} (r : ℕ) (α : Fin N → ℂ → ℂ)
    {t₀ : ℂ} (hα : ∀ i, AnalyticAt ℂ (α i) t₀)
    (hinj : Function.Injective (fun i => α i t₀)) (I : Finset (Fin N)) :
    AnalyticAt ℂ (fun t => widomCoefficient r (fun i => α i t) I) t₀ := by
  have hdet (M : ℂ → Matrix (Fin N) (Fin N) ℂ)
      (hM : ∀ i j, AnalyticAt ℂ (fun t => M t i j) t₀) :
      AnalyticAt ℂ (fun t => (M t).det) t₀ := by
    simp only [Matrix.det_apply']
    exact univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
      (univ.analyticAt_fun_prod fun i _ => hM (σ i) i)
  apply (hdet _ ?_).div (hdet _ ?_) (det_vandermonde_desc_ne_zero _ hinj)
  · intro i j
    change AnalyticAt ℂ (fun t =>
      if (j.val < r ↔ i ∈ I) then α i t ^ (N - 1 - j.val) else 0) t₀
    split_ifs
    · exact (hα i).pow _
    · exact analyticAt_const
  · intro i j
    exact (hα i).pow _

/-- Dominant proportional subset products would force proportional individual
branches on an open set, by comparing a root selected by only one subset. -/
private theorem hasNondegenerateDominance_subset_products {N : ℕ} (r : ℕ)
    (a : ℂ) (ha : a ≠ 0) (α : Fin N → ℂ → ℂ)
    {D : Set ℂ} (hDc : IsPreconnected D)
    (hα : ∀ i, AnalyticOnNhd ℂ (α i) D) (hn : ∀ t ∈ D, ∀ i, α i t ≠ 0)
    (hprop : ∀ i j : Fin N, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ¬EqOn (α i) (fun t => ω * α j t) D) :
    Complex.HasNondegenerateDominance (univ.powersetCard r)
      (fun I t => a * ∏ i ∈ I, α i t) D := by
  intro I hI J hJ hIJ ω hω heq
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hcard : I.card = J.card := (mem_powersetCard.mp hI).2.trans
    (mem_powersetCard.mp hJ).2.symm
  obtain ⟨i, hi, hiJ⟩ := Finset.not_subset.mp
    (fun hs : I ⊆ J => hIJ (eq_of_subset_of_card_le hs hcard.ge))
  obtain ⟨j, hj, hjI⟩ := Finset.not_subset.mp
    (fun hs : J ⊆ I => hIJ (eq_of_subset_of_card_le hs hcard.le).symm)
  let V := interior {t | t ∈ D ∧ ∀ K ∈ univ.powersetCard r,
    ‖a * ∏ k ∈ K, α k t‖ ≤ ‖a * ∏ k ∈ I, α k t‖}
  have hVD : V ⊆ D := fun t ht => (interior_subset ht).1
  have hnorm (t : ℂ) (ht : t ∈ V) : ‖α i t‖ = ‖α j t‖ := by
    have hdomI : ∀ K : Finset (Fin N), K ⊆ univ → K.card = I.card →
        ‖∏ k ∈ K, α k t‖ ≤ ‖∏ k ∈ I, α k t‖ := by
      intro K hK hc
      have hle := (interior_subset ht).2 K (mem_powersetCard.mpr
        ⟨hK, hc.trans (mem_powersetCard.mp hI).2⟩)
      simpa only [norm_mul, mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)] using hle
    have hp : ‖∏ k ∈ I, α k t‖ = ‖∏ k ∈ J, α k t‖ := by
      have h := congrArg norm (heq (hVD ht))
      simp only [norm_mul, hω, one_mul] at h
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) h
    have hdomJ : ∀ K : Finset (Fin N), K ⊆ univ → K.card = J.card →
        ‖∏ k ∈ K, α k t‖ ≤ ‖∏ k ∈ J, α k t‖ := by
      intro K hK hc
      rw [← hp]
      exact hdomI K hK (hc.trans hcard.symm)
    have hsepI := (dominant_subset_prod_iff (fun k => α k t) (subset_univ I)
      (fun k _ => hn t (hVD ht) k)).mp hdomI
    have hsepJ := (dominant_subset_prod_iff (fun k => α k t) (subset_univ J)
      (fun k _ => hn t (hVD ht) k)).mp hdomJ
    exact le_antisymm (hsepJ j hj i (mem_univ i) hiJ)
      (hsepI i hi j (mem_univ j) hjI)
  obtain ⟨c, hc, hce⟩ := Complex.exists_norm_eq_one_eqOn_mul (hα i) (hα j) hDc
    ⟨x, hVD hx, hn x (hVD hx) j⟩ isOpen_interior hVD ⟨x, hx⟩ hnorm
  exact hprop i j (fun hij => hjI (hij ▸ hi)) c hc hce

/-- For primitive bands, the Widom subset products satisfy Sokal's
nondegenerate-dominance condition. The condition is derived from the symbol and
its inverse roots, rather than supplied as an analytic hypothesis. -/
theorem hasNondegenerateDominance_banded_products {N r : ℕ} (Q : ℂ[X])
    (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0) (hprim : Nat.Coprime r (Q.support.gcd id))
    (z : Fin N → ℂ → ℂ) {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hz : ∀ i, AnalyticOnNhd ℂ (z i) D)
    (hinj : ∀ t ∈ D, Function.Injective (fun i => z i t))
    (hroot : ∀ t ∈ D, ∀ i, Q.eval (z i t) = t * z i t ^ r) :
    Complex.HasNondegenerateDominance (univ.powersetCard r)
      (fun I t => -Q.coeff 0 * ∏ i ∈ I, -(z i t)⁻¹) D := by
  by_cases hD : D.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hD
    have hDn : D.Infinite := infinite_of_mem_nhds t₀ (hDo.mem_nhds ht₀)
    have hn (t : ℂ) (ht : t ∈ D) (i : Fin N) : z i t ≠ 0 :=
      banded_root_ne_zero_of_eval Q hr hQ (hroot t ht i)
    let α (i : Fin N) (t : ℂ) := -(z i t)⁻¹
    apply hasNondegenerateDominance_subset_products r (-Q.coeff 0)
      (neg_ne_zero.mpr hQ) α hDc
      (fun i t ht => ((hz i t ht).inv (hn t ht i)).neg)
      (fun t ht i => neg_ne_zero.mpr (inv_ne_zero (hn t ht i)))
    intro i j hij c _ heq
    have hc (t : ℂ) (ht : t ∈ D) : z j t = c * z i t := by
      have he := heq ht
      dsimp only [α] at he
      field_simp [hn t ht i, hn t ht j] at he
      linear_combination -he
    have hc1 := eq_one_of_banded_roots_proportional Q hr hQ hprim hDn
      (z i) (z j) c (fun t ht => hroot t ht i) (fun t ht => hroot t ht j) hc
    exact hij (hinj t₀ ht₀ (by simpa only [hc1, one_mul] using (hc t₀ ht₀).symm))
  · have he : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hD
    subst D
    intro I _ J _ _ c _ _
    simp only [mem_empty_iff_false, false_and, ofPred_false, interior_empty]

/-- A tie between dominant root subsets gives a liminf zero limit for a primitive
banded symbol. Local analytic roots and their complete factorization are explicit
inputs; nondegeneracy and the Widom expansion are proved from those inputs. -/
theorem isLimitOfZeros_bandedSymbol_of_roots {N r : ℕ} (Q : ℂ[X])
    (hr : 0 < r) (hrN : r ≤ N) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id)) (a : ℂ) (z : Fin N → ℂ → ℂ)
    {t₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ i, AnalyticOnNhd ℂ (z i) (ball t₀ ρ))
    (hinj : ∀ t ∈ ball t₀ ρ, Function.Injective (fun i => z i t))
    (hf : ∀ t ∈ ball t₀ ρ,
      Q - C t * X ^ r = C a * ∏ i, (X - C (z i t)))
    (I J : Finset (Fin N)) (hI : I.card = r) (hJ : J.card = r) (hIJ : I ≠ J)
    (hsepI : ∀ i ∈ I, ∀ j, j ∉ I → ‖z i t₀‖ ≤ ‖z j t₀‖)
    (hsepJ : ∀ i ∈ J, ∀ j, j ∉ J → ‖z i t₀‖ ≤ ‖z j t₀‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ := by
  have hroot (t : ℂ) (ht : t ∈ ball t₀ ρ) (i : Fin N) :
      Q.eval (z i t) = t * z i t ^ r :=
    eval_banded_root_of_factorization Q t a (fun i => z i t) (hf t ht) i
  have hn (t : ℂ) (ht : t ∈ ball t₀ ρ) (i : Fin N) : z i t ≠ 0 :=
    banded_root_ne_zero_of_eval Q hr.ne' hQ (hroot t ht i)
  let α (i : Fin N) (t : ℂ) := -(z i t)⁻¹
  let S := (univ : Finset (Fin N)).powersetCard r
  let A (K : Finset (Fin N)) (t : ℂ) := widomCoefficient r (fun i => α i t) K
  let B (K : Finset (Fin N)) (t : ℂ) := -Q.coeff 0 * ∏ i ∈ K, α i t
  have hα (i : Fin N) : AnalyticOnNhd ℂ (α i) (ball t₀ ρ) :=
    fun t ht => ((hz i t ht).inv (hn t ht i)).neg
  have hαn (t : ℂ) (ht : t ∈ ball t₀ ρ) (i : Fin N) : α i t ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (hn t ht i))
  have hαj (t : ℂ) (ht : t ∈ ball t₀ ρ) : Function.Injective (fun i => α i t) := by
    intro i j he
    exact hinj t ht (inv_injective (neg_injective he))
  have hA (K : Finset (Fin N)) : AnalyticOnNhd ℂ (A K) (ball t₀ ρ) :=
    fun t ht => analyticAt_widomCoefficient r α (fun i => hα i t ht) (hαj t ht) K
  have hB (K : Finset (Fin N)) : AnalyticOnNhd ℂ (B K) (ball t₀ ρ) :=
    fun t ht => analyticAt_const.mul (K.analyticAt_fun_prod fun i _ => hα i t ht)
  have hdom (K : Finset (Fin N)) (hK : K.card = r)
      (hsep : ∀ i ∈ K, ∀ j, j ∉ K → ‖z i t₀‖ ≤ ‖z j t₀‖) :
      ∀ L ∈ S, ‖B L t₀‖ ≤ ‖B K t₀‖ := by
    intro L hL
    simp only [B, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_prod_le_of_subset_separated (fun i => α i t₀) (subset_univ L)
      ((mem_powersetCard.mp hL).2.trans hK.symm)
    intro i hi j _ hj
    simp only [α, norm_neg, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (hn t₀ (mem_ball_self hρ) i)) (hsep i hi j hj)
  have hlim := Complex.isLimitOfZeros_finset_dominant S A B isOpen_ball
    (convex_ball t₀ ρ).isPreconnected (fun K _ => hA K) (fun K _ => hB K)
    (fun K hK => ⟨t₀, mem_ball_self hρ, widomCoefficient_ne_zero hrN _
      (hαj _ (mem_ball_self hρ)) (hαn _ (mem_ball_self hρ)) K
      (mem_powersetCard.mp hK).2⟩)
    (fun K _ => ⟨t₀, mem_ball_self hρ, mul_ne_zero (neg_ne_zero.mpr hQ)
      (prod_ne_zero_iff.mpr fun i _ => hαn _ (mem_ball_self hρ) i)⟩)
    (hasNondegenerateDominance_banded_products Q hr.ne' hQ hprim z isOpen_ball
      (convex_ball t₀ ρ).isPreconnected hz hinj hroot)
    (mem_ball_self hρ) (mem_powersetCard.mpr ⟨subset_univ I, hI⟩)
    (mem_powersetCard.mpr ⟨subset_univ J, hJ⟩) hIJ (hdom I hI hsepI) (hdom J hJ hsepJ)
  apply Complex.isLimitOfZeros_of_eventually_zero_imp hρ hlim
  exact Filter.Eventually.of_forall fun n t ht he => by
    have hfac := eq_prod_one_add_of_factorization (Q - C t * X ^ r) a
      (fun i => z i t) (hn t ht) (hf t ht)
    have hfac' : Q - C t * X ^ r = C (Q.coeff 0) * ∏ i, (1 + C (α i t) * X) := by
      simpa only [coeff_sub, coeff_C_mul, coeff_X_pow, Ne.symm hr.ne', ite_false,
        mul_zero, sub_zero, α] using hfac
    rw [eval_charpoly_bandedSymbol_eq_sum Q hrN t (Q.coeff 0) (fun i => α i t)
      (hαj t ht) hfac']
    exact he

/-- At a simple-root tie of a primitive symbol, the analytic branches used in
`isLimitOfZeros_bandedSymbol_of_roots` are constructed automatically. -/
theorem isLimitOfZeros_bandedSymbol_of_simple_roots {N r : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = N) (hr : 0 < r) (hrs : r < N) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id)) (t₀ : ℂ) (w : Fin N → ℂ)
    (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (I J : Finset (Fin N)) (hI : I.card = r) (hJ : J.card = r) (hIJ : I ≠ J)
    (hsepI : ∀ i ∈ I, ∀ j, j ∉ I → ‖w i‖ ≤ ‖w j‖)
    (hsepJ : ∀ i ∈ J, ∀ j, j ∉ J → ‖w i‖ ≤ ‖w j‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ := by
  obtain ⟨ρ, hρ, z, hz₀, hza, hzj, hzf⟩ :=
    exists_ball_banded_roots Q hN hrs t₀ w hinj hf
  apply isLimitOfZeros_bandedSymbol_of_roots Q hr hrs.le hQ hprim Q.leadingCoeff z hρ
    hza hzj hzf I J hI hJ hIJ
  · intro i hi j hj
    simpa only [hz₀] using hsepI i hi j hj
  · intro i hi j hj
    simpa only [hz₀] using hsepJ i hi j hj

/-- The central modulus tie gives a zero limit for a primitive general band at
every simple-root parameter. Any number of roots may have the central modulus. -/
theorem isLimitOfZeros_bandedSymbol_of_modulus_tie {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (hprim : Nat.Coprime r (Q.support.gcd id)) (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ := by
  have hwroot (i : Fin (r + s)) : Q.eval (w i) = t₀ * w i ^ r :=
    eval_banded_root_of_factorization Q t₀ Q.leadingCoeff w hf i
  have hwn (i : Fin (r + s)) : w i ≠ 0 :=
    banded_root_ne_zero_of_eval Q hr.ne' hQ (hwroot i)
  let α (i : Fin (r + s)) := -(w i)⁻¹
  have hαn (i : Fin (r + s)) : α i ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hwn i))
  have hαm : Antitone fun i => ‖α i‖ := by
    intro i j hij
    simp only [α, norm_neg, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (hwn i)) (hmono hij)
  have htie' : ‖α ⟨r - 1, by lia⟩‖ = ‖α ⟨r, by lia⟩‖ := by
    simp only [α, norm_neg, norm_inv, htie]
  obtain ⟨J, hJ, hJI, hprod⟩ :=
    (exists_dominant_subset_tie_iff hr hs α hαm hαn).mpr htie'
  have hdomJ : ∀ K : Finset (Fin (r + s)), K ⊆ univ → K.card = J.card →
      ‖∏ i ∈ K, α i‖ ≤ ‖∏ i ∈ J, α i‖ := by
    intro K _ hK
    rw [hprod]
    exact norm_prod_le_largestRootSubset α hαm (hK.trans hJ)
  have hsepJ := (dominant_subset_prod_iff α (subset_univ J) (fun i _ => hαn i)).mp hdomJ
  apply isLimitOfZeros_bandedSymbol_of_simple_roots Q hN hr (by lia) hQ hprim t₀ w hinj hf
    (largestRootSubset r s) J (card_largestRootSubset r s) hJ hJI.symm
  · intro i hi j hj
    rw [mem_largestRootSubset] at hi hj
    exact hmono (by change i.val ≤ j.val; lia)
  · intro i hi j hj
    have he := hsepJ i hi j (mem_univ j) hj
    simp only [α, norm_neg, norm_inv] at he
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hwn j)) (norm_pos_iff.mpr (hwn i))).mp he

end RealRooted.Toeplitz
