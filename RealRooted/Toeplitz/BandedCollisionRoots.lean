/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import RealRooted.Toeplitz.BandedCollision
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# Analytic inverse roots after a power substitution

At an arbitrary parameter, including a root collision, the inverse polynomial
of a genuine general band has analytic roots after `t = t₀ + u^(N!)`.
The roots retain their multiplicities at `u = 0` and are distinct away from
zero on a sufficiently small disc. We use Tau Ceti's monic Puiseux splitting
and the finiteness of banded collision parameters. This supplies local root
coordinates for the collision step in RealRooted issue #2529.

The full spectral target is P. Schmidt and F. Spitzer, *The Toeplitz matrices
of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). The results here are preparatory or restricted as stated.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric Set

namespace RealRooted.Toeplitz

/-- Away from finitely many parameters, the inverse polynomial is separable. -/
private theorem eventually_separable_banded_denominator (Q : ℂ[X]) {r : ℕ}
    (hr : r ≠ 0) (hQ : Q.coeff 0 ≠ 0) (t₀ : ℂ) :
    ∀ᶠ t in 𝓝[≠] t₀, (Q - C t * X ^ r).Separable := by
  have he : ∀ᶠ t in 𝓝[≠] t₀,
      ¬∃ w, (Q - C t * X ^ r).eval w = 0 ∧
        (Q - C t * X ^ r).derivative.eval w = 0 :=
    nhdsNE_le_cofinite t₀ (mem_cofinite.mpr (by
      simpa only [Set.compl_ofPred, not_not] using
        finite_banded_multipleRoot_parameters Q hr hQ))
  filter_upwards [he] with t ht
  apply (Polynomial.separable_def _).mpr
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro w
  simp only [Polynomial.coe_aeval_eq_eval]
  exact not_and_or.mp fun hw => ht ⟨w, hw⟩

/-- Colliding inverse roots become analytic after the factorial power
substitution. No simplicity hypothesis is imposed at the center. -/
theorem exists_ball_banded_roots_powerSubstitution {N r : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = N) (hr : 0 < r) (hrs : r < N) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) :
    ∃ ρ > 0, ∃ z : Fin N → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (z i) (ball 0 ρ)) ∧
      (∀ u ∈ ball 0 ρ,
        Q - C (t₀ + u ^ N.factorial) * X ^ r =
          C Q.leadingCoeff * ∏ i, (X - C (z i u))) ∧
      ∀ u ∈ ball 0 ρ, u ≠ 0 → Function.Injective (fun i => z i u) := by
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun he => hQ (by simp [he])
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_separable_banded_denominator Q hr.ne' hQ t₀))
  let F (b : ℂ × ℂ) : ℂ[X] := C Q.leadingCoeff⁻¹ * (Q - C (t₀ + b.2) * X ^ r)
  have hmon (b : ℂ × ℂ) : (F b).Monic := by
    have hsmall : (C (t₀ + b.2) * X ^ r : ℂ[X]).degree < Q.degree :=
      (degree_C_mul_X_pow_le r _).trans_lt (by
        rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp ha), hN]; exact_mod_cast hrs)
    simp only [Monic, F, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt hsmall]
    exact inv_mul_cancel₀ ha
  have hdeg (b : ℂ × ℂ) : (F b).natDegree = N := by
    rw [natDegree_C_mul (inv_ne_zero ha)]
    exact (natDegree_banded_denominator Q (by lia) (t₀ + b.2)).trans hN
  have hsep (b : ℂ × ℂ) (hb : b.2 ∈ ball (0 : ℂ) R \ {0}) : (F b).Separable := by
    apply Polynomial.Separable.unit_mul
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)))
    apply hball (show t₀ + b.2 ∈ ball t₀ R by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
        dist_zero_right] using hb.1)
      (by simpa only [mem_compl_iff, mem_singleton_iff, add_eq_left] using hb.2)
  let U := ball (0 : ℂ) 1
  have hU0 : (0 : ℂ) ∈ U := mem_ball_self zero_lt_one
  let : SimplyConnectedSpace U :=
    @SimplyConnectedSpace.ofContractible U _ ((convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, hU0⟩)
  have hcoeff (k : ℕ) : AnalyticOnNhd ℂ (fun b : ℂ × ℂ => (F b).coeff k) (U ×ˢ ball 0 R) := by
    intro b _
    simp only [F, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_pow]
    exact analyticAt_const.mul (analyticAt_const.sub
      ((analyticAt_const.add analyticAt_snd).mul analyticAt_const))
  have hρ : 0 < min R 1 := lt_min hR one_pos
  obtain ⟨z, hza, hzf, hzj⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball
      (U := U) (F := F) (d := N) (n := N.factorial) (R' := min R 1) isOpen_ball
      (fun k _ => (hcoeff k).mono (prod_mono subset_rfl sdiff_subset))
      (fun k _ => (hcoeff k).continuousOn) (fun b _ => hmon b) (fun b _ => hdeg b)
      (fun b hb => hsep b hb.2) N.factorial_ne_zero
      ((pow_le_of_le_one hρ.le (min_le_right R 1) N.factorial_ne_zero).trans (min_le_left R 1))
      (dvd_refl _)
  refine ⟨min R 1, hρ, fun i u => z i (0, u), fun i u hu =>
    (hza i (0, u) ⟨hU0, hu⟩).comp (analyticAt_const.prod analyticAt_id), fun u hu => ?_,
    fun u hu hun => hzj (0, u) ⟨hU0, hu, hun⟩⟩
  have heq := congrArg (fun q : ℂ[X] => C Q.leadingCoeff * q) (hzf (0, u) ⟨hU0, hu⟩)
  simpa only [F, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using heq

end RealRooted.Toeplitz
