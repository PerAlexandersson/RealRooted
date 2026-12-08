/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic

/-!
# Analytic inverse-root branches for general bands

At a simple-root parameter, the denominator `Q(z) - t z^r` has a complete analytic
root enumeration on a ball. We use Tau Ceti's analytic ordered lift for monic
polynomials after normalizing by the fixed leading coefficient. This constructs
the branch data needed for the general-band extension in issue #2529.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- A complete distinct inverse-root list extends analytically near a parameter.
The degree condition is exactly the presence of positive powers in the Laurent
symbol `Q(z) / z^r`; no branch regularity is assumed. -/
theorem exists_ball_banded_roots {N r : ℕ} (Q : ℂ[X]) (hN : Q.natDegree = N)
    (hr : r < N) (t₀ : ℂ) (w : Fin N → ℂ) (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ δ > 0, ∃ z : Fin N → ℂ → ℂ,
      (∀ i, z i t₀ = w i) ∧
      (∀ i, AnalyticOnNhd ℂ (z i) (ball t₀ δ)) ∧
      (∀ t ∈ ball t₀ δ, Function.Injective (fun i => z i t)) ∧
      ∀ t ∈ ball t₀ δ,
        Q - C t * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (z i t)) := by
  have hQ : Q ≠ 0 := by intro h; simp only [h, natDegree_zero] at hN; lia
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hsmall (t : ℂ) : (C t * X ^ r : ℂ[X]).degree < Q.degree := by
    apply degree_lt_degree
    have hb := natDegree_C_mul_le t (X ^ r : ℂ[X])
    rw [natDegree_X_pow] at hb
    lia
  let p (t : ℂ) : ℂ[X] := C Q.leadingCoeff⁻¹ * (Q - C t * X ^ r)
  have hmon (t : ℂ) : (p t).Monic := by
    change (p t).leadingCoeff = 1
    simp only [p, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt (hsmall t)]
    exact inv_mul_cancel₀ ha
  have hdeg (t : ℂ) : (p t).natDegree = N := by
    dsimp only [p]
    rw [natDegree_C_mul (inv_ne_zero ha)]
    exact (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (hsmall t))).trans hN
  let c (t : ℂ) (i : Fin N) := (p t).coeff i.val
  have hc (t : ℂ) : TauCeti.Polynomial.monicOfCoeff (c t) = p t :=
    TauCeti.Polynomial.monicOfCoeff_coeff (hmon t) (hdeg t)
  have hc₀ : TauCeti.Polynomial.monicOfCoeff (c t₀) = ∏ i, (X - C (w i)) := by
    rw [hc]
    dsimp only [p]
    rw [hf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  obtain ⟨Ψ, hΨ₀, hΨ, hfactor⟩ :=
    TauCeti.Polynomial.exists_analyticAt_monicOfCoeff_eq_prod_X_sub_C hinj hc₀
  have hca : AnalyticAt ℂ c t₀ := by
    apply AnalyticAt.pi
    intro i
    simp only [p, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_pow]
    fun_prop
  let z (i : Fin N) (t : ℂ) := Ψ (c t) i
  have hz (i : Fin N) : AnalyticAt ℂ (z i) t₀ := by
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
      (Ψ (c t₀))).comp (f := fun t : ℂ => Ψ (c t)) (hΨ.comp hca)
  have han : ∀ᶠ t in 𝓝 t₀, ∀ i, AnalyticAt ℂ (z i) t := by
    rw [eventually_all]
    exact fun i => (hz i).eventually_analyticAt
  have hfac : ∀ᶠ t in 𝓝 t₀,
      Q - C t * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (z i t)) ∧
      Function.Injective (fun i => z i t) := by
    filter_upwards [hca.continuousAt.tendsto.eventually hfactor] with t ht
    refine ⟨?_, ht.2⟩
    have he := congrArg (fun q : ℂ[X] => C Q.leadingCoeff * q) ht.1
    rw [hc] at he
    dsimp only [p] at he
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] at he
    exact he
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (han.and hfac)
  refine ⟨δ, hδ, z, ?_, ?_, ?_, ?_⟩
  · intro i
    exact congrFun hΨ₀ i
  · intro i t ht
    exact (hball ht).1 i
  · intro t ht
    exact (hball ht).2.2
  · intro t ht
    exact (hball ht).2.1

/-- Rewriting a complete inverse-root factorization using negative reciprocal roots.
This normalization is algebraic and does not require distinct roots. -/
theorem eq_prod_one_add_of_factorization {K : Type*} [Field K] {N : ℕ}
    (p : K[X]) (a : K) (z : Fin N → K) (hz : ∀ i, z i ≠ 0)
    (hf : p = C a * ∏ i, (X - C (z i))) :
    p = C (p.coeff 0) * ∏ i, (1 + C (-(z i)⁻¹) * X) := by
  have hlin (i : Fin N) : (X - C (z i) : K[X]) =
      C (-z i) * (1 + C (-(z i)⁻¹) * X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
    simp only [neg_mul_neg, mul_inv_cancel₀ (hz i), map_one, one_mul, map_neg]
    ring
  have he : a * ∏ i, -z i = p.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, hf, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
  calc
    p = C a * ∏ i, (C (-z i) * (1 + C (-(z i)⁻¹) * X)) := by
      rw [hf]
      congr 1
      exact Finset.prod_congr rfl fun i _ => hlin i
    _ = _ := by rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul, he]

end RealRooted.Toeplitz
