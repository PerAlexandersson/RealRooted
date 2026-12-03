/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.WidomFormula
public import RealRooted.Toeplitz.LaurentSection
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedDominance
import RealRooted.Toeplitz.BandedRoots
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZeros
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Exclusion of zero limits for general bands at simple-root parameters

Widom's finite sum and strict subset-product dominance give a fixed eventually
zero-free ball whenever the inverse roots are simple and the central moduli are
separated. Analytic branches are constructed using Tau Ceti's simple-root lift;
no branch hypothesis remains in the simple-root theorem. This is the generic
upper inclusion of Schmidt--Spitzer in issue #2529. The lower inclusion and
collision parameters require further arguments.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology Metric

namespace RealRooted.Toeplitz

/-- The determinant form of the Widom coefficient varies continuously with a
distinct root alphabet. -/
theorem continuousAt_widomCoefficient {N : ℕ} (r : ℕ) (α : Fin N → ℂ → ℂ)
    {t₀ : ℂ} (hα : ∀ i, ContinuousAt (α i) t₀)
    (hinj : Function.Injective (fun i => α i t₀)) (I : Finset (Fin N)) :
    ContinuousAt (fun t => widomCoefficient r (fun i => α i t) I) t₀ := by
  have hdet : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M.det) :=
    continuous_id.matrix_det
  have hnum : ContinuousAt (fun t => Matrix.of fun i j : Fin N =>
      if (j.val < r ↔ i ∈ I) then α i t ^ (N - 1 - j.val) else 0) t₀ := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    change ContinuousAt (fun t =>
      if (j.val < r ↔ i ∈ I) then α i t ^ (N - 1 - j.val) else 0) t₀
    split_ifs
    · exact (hα i).pow _
    · exact continuousAt_const
  have hden : ContinuousAt (fun t => Matrix.of fun i j : Fin N =>
      α i t ^ (N - 1 - j.val)) t₀ := by
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hα i).pow _
  exact (hdet.continuousAt.comp hnum).div (hdet.continuousAt.comp hden)
    (det_vandermonde_desc_ne_zero _ hinj)

/-- Strict separation of a complete local negative-reciprocal root enumeration
excludes late zeros from a fixed ball. The simple-root theorem below constructs
this local enumeration automatically. -/
theorem eventually_ne_zero_bandedSymbol_of_roots {N r : ℕ} (Q : ℂ[X])
    (hr : r ≤ N) (a : ℂ) (ha : a ≠ 0) (α : Fin N → ℂ → ℂ)
    {t₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ i, ContinuousAt (α i) t₀)
    (hinj : ∀ t ∈ ball t₀ ρ, Function.Injective (fun i => α i t))
    (hnz : ∀ i, α i t₀ ≠ 0)
    (hf : ∀ t ∈ ball t₀ ρ,
      Q - C t * X ^ r = C a * ∏ i, (1 + C (α i t) * X))
    (I : Finset (Fin N)) (hI : I.card = r)
    (hsep : ∀ i ∈ I, ∀ j, j ∉ I → ‖α j t₀‖ < ‖α i t₀‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t ≠ 0 := by
  let S := (univ : Finset (Fin N)).powersetCard r
  let A (J : Finset (Fin N)) (t : ℂ) := widomCoefficient r (fun i => α i t) J
  let B (J : Finset (Fin N)) (t : ℂ) := -a * ∏ i ∈ J, α i t
  have hI' : I ∈ S := mem_powersetCard.mpr ⟨subset_univ _, hI⟩
  have hB (J : Finset (Fin N)) : ContinuousAt (B J) t₀ :=
    continuousAt_const.mul (tendsto_finsetProd _ fun i _ => hc i)
  obtain ⟨ε, hε, he⟩ := Complex.eventually_forall_ne_zero_of_unique_dominant S A B I hI'
    (fun J _ => continuousAt_widomCoefficient r α hc (hinj _ (mem_ball_self hρ)) J)
    (fun J _ => hB J)
    (mul_ne_zero (neg_ne_zero.mpr ha) (prod_ne_zero_iff.mpr fun i _ => hnz i))
    (fun J hJ hne => by
      have hcard := (mem_powersetCard.mp hJ).2
      have hp := norm_prod_lt_of_subset_separated (fun i => α i t₀)
        (subset_univ J) (hcard.trans hI.symm) hne (fun i _ => hnz i)
        (fun i hi j _ hj => hsep i hi j hj)
      simpa only [B, norm_mul] using mul_lt_mul_of_pos_left hp
        (norm_pos_iff.mpr (neg_ne_zero.mpr ha)))
    (widomCoefficient_ne_zero hr _ (hinj _ (mem_ball_self hρ)) hnz I hI)
  refine ⟨min ρ ε, lt_min hρ hε, ?_⟩
  filter_upwards [he] with n hn t ht
  have htρ := ball_subset_ball (min_le_left ρ ε) ht
  rw [eval_charpoly_bandedSymbol_eq_sum Q hr t a (fun i => α i t)
    (hinj t htρ) (hf t htρ)]
  exact hn t (ball_subset_ball (min_le_right ρ ε) ht)

private theorem banded_root_ne_zero {N r : ℕ} (Q : ℂ[X]) (hr : r ≠ 0)
    (hQ : Q.coeff 0 ≠ 0) (t a : ℂ) (z : Fin N → ℂ)
    (hf : Q - C t * X ^ r = C a * ∏ i, (X - C (z i))) (i : Fin N) : z i ≠ 0 := by
  have hp : (Q - C t * X ^ r).eval (z i) = 0 := by
    rw [hf, eval_mul, eval_C, eval_prod]
    rw [prod_eq_zero (mem_univ i) (by simp only [eval_sub, eval_X, eval_C, sub_self]),
      mul_zero]
  intro hi
  rw [hi, eval_sub, eval_mul, eval_C, eval_pow, eval_X, zero_pow hr,
    mul_zero, sub_zero, ← coeff_zero_eq_eval_zero] at hp
  exact hQ hp

/-- The general-band upper inclusion at every simple-root parameter. A strict gap
between a group of `r` smallest inverse roots and all other roots excludes zeros
from one fixed neighborhood for all sufficiently late sections. This excludes
both liminf and subsequential zero limits. All local branches are constructed. -/
theorem eventually_ne_zero_bandedSymbol_of_simple_roots {N r : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = N) (hr : 0 < r) (hrs : r < N) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin N → ℂ) (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (I : Finset (Fin N)) (hI : I.card = r)
    (hsep : ∀ i ∈ I, ∀ j, j ∉ I → ‖w i‖ < ‖w j‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t ≠ 0 := by
  obtain ⟨ρ, hρ, z, hz₀, hza, hzj, hzf⟩ :=
    exists_ball_banded_roots Q hN hrs t₀ w hinj hf
  have hzn (t : ℂ) (ht : t ∈ ball t₀ ρ) (i : Fin N) : z i t ≠ 0 :=
    banded_root_ne_zero Q hr.ne' hQ t Q.leadingCoeff (fun i => z i t) (hzf t ht) i
  let α (i : Fin N) (t : ℂ) := -(z i t)⁻¹
  have hαc (i : Fin N) : ContinuousAt (α i) t₀ :=
    ((hza i t₀ (mem_ball_self hρ)).continuousAt.inv₀ (hzn _ (mem_ball_self hρ) i)).neg
  have hαj (t : ℂ) (ht : t ∈ ball t₀ ρ) : Function.Injective (fun i => α i t) := by
    intro i j hij
    exact hzj t ht (inv_injective (neg_injective hij))
  have hαn (i : Fin N) : α i t₀ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (hzn _ (mem_ball_self hρ) i))
  refine eventually_ne_zero_bandedSymbol_of_roots Q hrs.le (Q.coeff 0) hQ α hρ
    hαc hαj hαn ?_ I hI ?_
  · intro t ht
    have he := eq_prod_one_add_of_factorization (Q - C t * X ^ r) Q.leadingCoeff
      (fun i => z i t) (hzn t ht) (hzf t ht)
    simpa only [coeff_sub, coeff_C_mul, coeff_X_pow, Ne.symm hr.ne', ite_false,
      mul_zero, sub_zero, α] using he
  · intro i hi j hj
    simp only [α, norm_neg, norm_inv, hz₀]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr (by rw [← hz₀]; exact hzn _ (mem_ball_self hρ) j))
      (norm_pos_iff.mpr (by rw [← hz₀]; exact hzn _ (mem_ball_self hρ) i))).mpr
        (hsep i hi j hj)

end RealRooted.Toeplitz
