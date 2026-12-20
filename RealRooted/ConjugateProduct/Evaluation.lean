/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Real interpolation on conjugate nodes

The evaluation step in the weighted Hermite signature proof for
https://github.com/PerAlexandersson/RealRooted/issues/2708.
The real dimension may exceed the number of distinct nodes; in particular this
applies to the roots of a polynomial with repetitions.
-/

@[expose] public noncomputable section

open Polynomial
open scoped ComplexConjugate

namespace Polynomial

private theorem sum_re_coeff_mul_pow {q : ℂ[X]} {n : ℕ} (hq : q.natDegree < n) (z : ℂ) :
    (∑ i : Fin n, ((q.coeff i).re : ℂ) * z ^ i.val) =
      (q.eval z + conj (q.eval (conj z))) / 2 := by
  have he (z : ℂ) : q.eval z = ∑ i : Fin n, q.coeff i * z ^ i.val := by
    rw [q.eval_eq_sum_range' hq]
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => q.coeff i * z ^ i) n).symm
  have hre (w : ℂ) : (w.re : ℂ) = (w + conj w) / 2 := by
    rw [Complex.add_conj, Complex.ofReal_mul]
    norm_num
  rw [he z, he (conj z), map_sum]
  simp only [map_mul, map_pow, starRingEnd_apply, star_star]
  simp_rw [hre]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [starRingEnd_apply]
  ring

/-- Evaluation of real coefficient vectors at real nodes and one member of each
nonreal conjugate pair. -/
def conjugateNodeEvaluation (s : Finset ℂ) (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ]
      (((s.filter fun z => z.im = 0) → ℝ) × ((s.filter fun z => 0 < z.im) → ℂ)) where
  toFun b := (fun z => (∑ i : Fin n, (b i : ℂ) * (z : ℂ) ^ i.val).re,
    fun z => ∑ i : Fin n, (b i : ℂ) * (z : ℂ) ^ i.val)
  map_add' b c := by
    apply Prod.ext
    · funext z
      simp only [Prod.fst_add, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
        Complex.add_re]
    · funext z
      simp only [Prod.snd_add, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by
    apply Prod.ext
    · funext z
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
        ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, RingHom.id_apply]
    · funext z
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
        ← Finset.mul_sum, RingHom.id_apply, Complex.real_smul]

/-- Conjugate-symmetric interpolation is surjective even if the dimension bound
comes from a root multiset with repetitions. -/
theorem conjugateNodeEvaluation_surjective (s : Finset ℂ) {n : ℕ}
    (hn : 0 < n) (hs : s.card ≤ n) (hc : ∀ z ∈ s, conj z ∈ s) :
    Function.Surjective (conjugateNodeEvaluation s n) := by
  classical
  intro v
  let value : ℂ → ℂ := fun z =>
    if h : z ∈ s.filter fun z => 0 < z.im then v.2 ⟨z, h⟩
    else if h : conj z ∈ s.filter fun z => 0 < z.im then conj (v.2 ⟨conj z, h⟩)
    else if h : z ∈ s.filter fun z => z.im = 0 then (v.1 ⟨z, h⟩ : ℂ) else 0
  let q := Lagrange.interpolate s id value
  have hdeg : q.natDegree < n := by
    by_cases hq : q = 0
    · simpa only [hq, natDegree_zero] using hn
    · exact (natDegree_lt_iff_degree_lt hq).mpr
        ((Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans_le (by exact_mod_cast hs))
  have heval (z : ℂ) (hz : z ∈ s) : q.eval z = value z :=
    Lagrange.eval_interpolate_at_node value (Set.injOn_id _) hz
  refine ⟨fun i => (q.coeff i).re, Prod.ext ?_ ?_⟩ <;> funext z
  · obtain ⟨hz, hz0⟩ := Finset.mem_filter.mp z.property
    change (∑ i : Fin n, ((q.coeff i).re : ℂ) * (z : ℂ) ^ i.val).re = v.1 z
    rw [sum_re_coeff_mul_pow hdeg, Complex.conj_eq_iff_im.mpr hz0, heval _ hz]
    simp [value, hz, hz0]
  · obtain ⟨hz, hzpos⟩ := Finset.mem_filter.mp z.property
    change (∑ i : Fin n, ((q.coeff i).re : ℂ) * (z : ℂ) ^ i.val) = v.2 z
    rw [sum_re_coeff_mul_pow hdeg, heval _ hz, heval _ (hc _ hz)]
    simp [value, hz, hzpos, hc _ hz, not_lt_of_ge hzpos.le]

end Polynomial
