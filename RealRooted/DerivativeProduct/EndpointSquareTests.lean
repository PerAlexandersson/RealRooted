module

public import RealRooted.DerivativeProduct.ProductPower
import RealRooted.DerivativeProduct.ProductPowerEndpointDerivatives
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.ProductPowerRoots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

/-!
# Endpoint simplicity from source-square tests

The logarithmic derivative is strictly oriented outward at a nonroot endpoint of the
root hull. Applied to the images of squared linear factors, this forces the first
kernel derivative to be nonzero whenever the source set contains two distinct values.
The first endpoint character then gives simple roots for every rooted source, without
assuming that its image splits.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial Set

namespace RealRooted

/-- Outside its root hull, the logarithmic derivative of a nonconstant split polynomial
has strictly positive outward orientation. -/
theorem IsRealRootedIn.mul_eval_derivative_pos {p : ℝ[X]} {e ε : ℝ} (hε : ε ≠ 0)
    (hp : IsRealRootedIn {r | 0 ≤ ε * (e - r)} p) (hd : p.natDegree ≠ 0)
    (hv : 0 < p.eval e) : 0 < ε * p.derivative.eval e := by
  have hroots : p.roots ≠ 0 := by
    intro h
    apply hd
    rw [hp.splits.natDegree_eq_card_roots, h, Multiset.card_zero]
  have hterm (r : ℝ) (hr : r ∈ p.roots) : 0 < ε * (1 / (e - r)) := by
    have hne : e - r ≠ 0 := by
      intro h
      have her : e = r := sub_eq_zero.mp h
      exact hv.ne' (her ▸ (mem_roots hp.ne_zero).mp hr)
    have hpos : 0 < ε * (e - r) :=
      lt_of_le_of_ne (hp.mem_of_mem_roots hr) (Ne.symm (mul_ne_zero hε hne))
    have heq : ε * (1 / (e - r)) = (ε * (e - r)) / (e - r) ^ 2 := by
      field_simp
    rw [heq]
    exact div_pos hpos (sq_pos_of_ne_zero hne)
  have hs : 0 < (p.roots.map fun r ↦ ε * (1 / (e - r))).sum := by
    simpa only [Multiset.map_const', Multiset.sum_replicate, nsmul_zero] using
      (Multiset.sum_lt_sum_of_nonempty hroots hterm)
  rw [hp.splits.eval_derivative_eq_eval_mul_sum hv.ne']
  have heq : ε * (p.eval e * (p.roots.map fun r ↦ 1 / (e - r)).sum) =
      p.eval e * (p.roots.map fun r ↦ ε * (1 / (e - r))).sum := by
    rw [Multiset.sum_map_mul_left]
    ring
  rw [heq]
  exact mul_pos hv hs

variable {w g : ℝ[X]} {c : ℕ → ℝ} {e ε : ℝ} {J : Set ℝ}

/-- A square test at a source value different from the endpoint level rules out a zero
kernel derivative. Only the location and nonconstant degree of that square are used. -/
theorem eval_derivative_ne_zero_of_self_test (hc0 : c 0 = 1) (he : w.eval e = 0)
    (hε : ε ≠ 0) {r : ℝ} (hr : r ≠ g.eval e)
    (ht : IsRealRootedIn {x | 0 ≤ ε * (e - x)}
      (derivProduct w c (g - C r) (g - C r)))
    (hd : (derivProduct w c (g - C r) (g - C r)).natDegree ≠ 0) :
    g.derivative.eval e ≠ 0 := by
  intro hg
  have hv : 0 < (derivProduct w c (g - C r) (g - C r)).eval e := by
    rw [eval_derivProduct_of_eval_eq_zero he, hc0, one_mul, eval_sub, eval_C]
    exact mul_self_pos.mpr (sub_ne_zero.mpr (Ne.symm hr))
  have hpos := ht.mul_eval_derivative_pos hε hd hv
  rw [eval_derivative_derivProduct_of_eval_eq_zero he, hc0, one_mul] at hpos
  simp only [derivative_sub, derivative_C, sub_zero, hg, zero_mul, mul_zero,
    zero_add, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- The first character level lies outside the source set under square tests. -/
theorem first_character_not_mem_of_self_tests (hc0 : c 0 = 1) (he : w.eval e = 0)
    (hε : ε ≠ 0) (hscale : 0 < ε * (c 1 * w.derivative.eval e))
    (hg : g.derivative.eval e ≠ 0)
    (ht : ∀ r ∈ J, IsRealRootedIn {x | 0 ≤ ε * (e - x)}
      (derivProduct w c (g - C r) (g - C r)))
    (hd : ∀ r ∈ J, (derivProduct w c (g - C r) (g - C r)).natDegree ≠ 0) :
    g.eval e + c 1 * w.derivative.eval e * g.derivative.eval e ∉ J := by
  let b := g.eval e + c 1 * w.derivative.eval e * g.derivative.eval e
  intro hb
  have hscale0 : c 1 * w.derivative.eval e ≠ 0 := fun h ↦ by simp [h] at hscale
  have hv : 0 < (derivProduct w c (g - C b) (g - C b)).eval e := by
    rw [eval_derivProduct_of_eval_eq_zero he, hc0, one_mul, eval_sub, eval_C]
    apply mul_self_pos.mpr
    dsimp [b]
    intro hz
    exact mul_ne_zero hscale0 hg (by linarith)
  have hpos := (ht b hb).mul_eval_derivative_pos hε (hd b hb) hv
  rw [eval_derivative_derivProduct_of_eval_eq_zero he, hc0, one_mul] at hpos
  simp only [derivative_sub, derivative_C, sub_zero, eval_sub, eval_C] at hpos
  dsimp [b] at hpos
  nlinarith [mul_pos hscale (sq_pos_of_ne_zero hg)]

/-- With a nonzero endpoint kernel derivative, square tests already force every endpoint
root of every rooted source image to be simple. No splitting hypothesis on the image occurs. -/
theorem rootMultiplicity_derivProductPowMap_of_self_tests (hc0 : c 0 = 1)
    (he : w.eval e = 0) (hε : ε ≠ 0)
    (hscale : 0 < ε * (c 1 * w.derivative.eval e)) (hg : g.derivative.eval e ≠ 0)
    (ht : ∀ r ∈ J, IsRealRootedIn {x | 0 ≤ ε * (e - x)}
      (derivProduct w c (g - C r) (g - C r)))
    (hd : ∀ r ∈ J, (derivProduct w c (g - C r) (g - C r)).natDegree ≠ 0)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (derivProductPowMap w c g p).rootMultiplicity e = if p.eval (g.eval e) = 0 then 1 else 0 := by
  have hb := first_character_not_mem_of_self_tests hc0 he hε hscale hg ht hd
  have hpb : p.eval (g.eval e + c 1 * w.derivative.eval e * g.derivative.eval e) ≠ 0 :=
    fun h ↦ hb (hp.mem_of_isRoot h)
  by_cases hpa : p.eval (g.eval e) = 0
  · rw [ite_eq_left hpa]
    have hv : (derivProductPowMap w c g p).eval e = 0 := by
      rw [eval_derivProductPowMap_of_eval_eq_zero hc0 he, hpa]
    have hdv : (derivProductPowMap w c g p).derivative.eval e ≠ 0 := by
      have h := eval_derivative_derivProductPowMap hc0 he g p
      rw [hpa, sub_zero] at h
      intro hz
      rw [hz, mul_zero] at h
      exact hpb h.symm
    have hne : derivProductPowMap w c g p ≠ 0 := by
      intro hz
      simp [hz] at hdv
    have hpos := (rootMultiplicity_pos hne).mpr hv
    have hle : (derivProductPowMap w c g p).rootMultiplicity e ≤ 1 := by
      by_contra h
      exact hdv ((one_lt_rootMultiplicity_iff_isRoot hne).mp (by lia)).2
    lia
  · rw [ite_eq_right hpa]
    apply rootMultiplicity_eq_zero
    simpa only [IsRoot.def, eval_derivProductPowMap_of_eval_eq_zero hc0 he] using hpa

end RealRooted
