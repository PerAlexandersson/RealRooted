module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Analytic.Order
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Jensen
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Growth
import RealRooted.Mathlib.Analysis.Calculus.IteratedDeriv.Mul
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import Mathlib.Tactic.Linarith

/-!
# Removing real zeros from Laguerre–Pólya functions

An entire cofactor obtained by dividing a Laguerre–Pólya function by a real
linear factor remains in the class. Jensen's criterion makes the removal
exact: the Jensen polynomials of the cofactor divide the next Jensen
polynomials of the original function.

This is a finite-factor step toward the canonical-product converse in
[issue #1868](https://github.com/PerAlexandersson/RealRooted/issues/1868).
-/

public section

noncomputable section

open Polynomial Complex Filter Topology

namespace RealRooted

/-- A real splitting polynomial, evaluated on the complex plane, is Laguerre–Pólya. -/
theorem isLaguerrePolya_aeval {p : ℝ[X]} (hp : p.Splits) :
    IsLaguerrePolya (fun z : ℂ => aeval z p) := by
  refine ⟨fun _ => p, fun _ => Or.inr hp, ?_⟩
  have heval (z : ℂ) : (p.map ofRealHom).eval z = aeval z p := by
    rw [eval_map, aeval_def]
    rfl
  simp only [heval]
  intro u hu x
  exact ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

/-- The Jensen polynomial identity for multiplication by the coordinate. -/
private theorem jensenPolynomial_mul_coordinate (gamma : ℕ → ℝ) (n : ℕ) :
    jensenPolynomial (n + 1) (fun k => (k : ℝ) * gamma (k - 1)) =
      C (n + 1 : ℝ) * (X * jensenPolynomial n gamma) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    simp only [coeff_jensenPolynomial, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      coeff_C_mul, coeff_X_mul]
    by_cases hk : k ≤ n
    · rw [ite_eq_left (by lia), ite_eq_left hk]
      have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.add_one_mul_choose_eq n k)
      push_cast at h
      rw [← mul_assoc, ← h, mul_assoc]
    · rw [ite_eq_right (by lia), ite_eq_right hk, mul_zero]

/-- Cancelling the coordinate from an entire Laguerre–Pólya function preserves the class. -/
theorem IsLaguerrePolya.of_id_mul {g : ℂ → ℂ}
    (hf : IsLaguerrePolya (fun z => z * g z)) (hg : Differentiable ℂ g) :
    IsLaguerrePolya g := by
  have hd (k : ℕ) :
      iteratedDeriv (k + 1) (fun z => z * g z) 0 =
        (k + 1 : ℂ) * iteratedDeriv k g 0 :=
    iteratedDeriv_fun_id_mul_zero (hg.analyticAt 0).contDiffAt
  have hreal (k : ℕ) : iteratedDeriv k g 0 = ((iteratedDeriv k g 0).re : ℂ) := by
    refine Complex.ext (by rfl) ?_
    have hi := (hf.iterate_deriv (k + 1)).im_ofReal 0
    simp only [ofReal_zero, hd, mul_im, add_re, natCast_re, one_re, add_im,
      natCast_im, one_im, add_zero, zero_mul] at hi
    simp only [ofReal_im]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply (isLaguerrePolya_iff_jensenPolynomial_splits hg hreal).mpr
  intro n
  have hcoef : (fun k => (iteratedDeriv k (fun z => z * g z) 0).re) =
      fun k : ℕ => (k : ℝ) * (iteratedDeriv (k - 1) g 0).re := by
    funext k
    cases k with
    | zero => simp
    | succ k => simp only [hd, mul_re, add_re, natCast_re, one_re, add_im,
        natCast_im, one_im, add_zero, zero_mul, sub_zero, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]
  have hs := hf.jensenPolynomial_splits (n + 1)
  rw [hcoef, jensenPolynomial_mul_coordinate (fun k => (iteratedDeriv k g 0).re)] at hs
  have hC : (C (n + 1 : ℝ) : ℝ[X]) ≠ 0 := by
    simp only [ne_eq, C_eq_zero]
    positivity
  exact ((splits_mul_iff_right hC (Splits.C _)).mp hs).of_X_mul

/-- Dividing out a real zero gives the analytic divided difference in the same class. -/
theorem IsLaguerrePolya.dslope {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    {r : ℝ} (hr : f (r : ℂ) = 0) : IsLaguerrePolya (_root_.dslope f (r : ℂ)) := by
  have hg : Differentiable ℂ (_root_.dslope f (r : ℂ)) :=
    fun z => ((hf.differentiable.analyticAt z).dslope (r : ℂ)).differentiableAt
  have hshift := hf.comp_affine_real 1 r
  have hmul : IsLaguerrePolya (fun z => z * _root_.dslope f (r : ℂ) (z + r)) := by
    convert hshift using 1
    funext z
    simp only [ofReal_one, one_mul]
    simpa only [smul_eq_mul, add_sub_cancel_right] using
      sub_smul_dslope_of_zero hr (z + (r : ℂ))
  have hco := hmul.of_id_mul (hg.comp (differentiable_id.add_const (r : ℂ)))
  simpa only [ofReal_one, one_mul, ofReal_neg, neg_add_cancel_right] using
    hco.comp_affine_real 1 (-r)

/-- Cancelling any real linear factor from an entire function preserves the class. -/
theorem IsLaguerrePolya.of_sub_mul {g : ℂ → ℂ} (r : ℝ)
    (hf : IsLaguerrePolya (fun z => (z - r) * g z)) (hg : Differentiable ℂ g) :
    IsLaguerrePolya g := by
  have hshift : IsLaguerrePolya (fun z => z * g (z + r)) := by
    simpa only [ofReal_one, one_mul, add_sub_cancel_right] using
      hf.comp_affine_real 1 r
  have hco := hshift.of_id_mul (hg.comp (differentiable_id.add_const (r : ℂ)))
  simpa only [ofReal_one, one_mul, ofReal_neg, neg_add_cancel_right] using
    hco.comp_affine_real 1 (-r)

/-- Cancellation along the multiplicative generation of real splitting polynomials. -/
private theorem isLaguerrePolya_of_aeval_mul {p : ℝ[X]} (hp : p.Splits) :
    ∀ g : ℂ → ℂ, p ≠ 0 → Differentiable ℂ g →
      IsLaguerrePolya (fun z => aeval z p * g z) → IsLaguerrePolya g := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · intro g ha _ hfg
      have ha' : a ≠ 0 := by simpa only [ne_eq, C_eq_zero] using ha
      simp only [aeval_C, coe_algebraMap] at hfg
      simpa only [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ ha', ofReal_one, one_mul]
        using hfg.const_mul_real a⁻¹
    · intro g _ hg hfg
      simp only [map_add, aeval_X, aeval_C, coe_algebraMap] at hfg
      apply IsLaguerrePolya.of_sub_mul (-a) _ hg
      simpa only [ofReal_neg, sub_neg_eq_add] using hfg
  | one =>
    intro g _ _ hfg
    simpa only [map_one, one_mul] using hfg
  | mul p q _ _ ihp ihq =>
    intro g hpq hg hfg
    apply ihq g (right_ne_zero_of_mul hpq) hg
    apply ihp (fun z => aeval z q * g z) (left_ne_zero_of_mul hpq)
      (q.differentiable_aeval.mul hg)
    simpa only [map_mul, mul_assoc] using hfg

/-- An entire cofactor of a nonzero real splitting polynomial remains Laguerre–Pólya. -/
theorem IsLaguerrePolya.of_aeval_mul {p : ℝ[X]} {g : ℂ → ℂ}
    (hf : IsLaguerrePolya (fun z => aeval z p * g z))
    (hp : p.Splits) (hp0 : p ≠ 0) (hg : Differentiable ℂ g) : IsLaguerrePolya g :=
  isLaguerrePolya_of_aeval_mul hp g hp0 hg hf

/-- Removing the full multiplicity of a real zero gives a Laguerre–Pólya cofactor
that is nonzero at that point. -/
theorem IsLaguerrePolya.exists_eq_sub_pow_mul {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hne : f ≠ 0) (r : ℝ) :
    ∃ g : ℂ → ℂ, IsLaguerrePolya g ∧ g (r : ℂ) ≠ 0 ∧
      ∀ z, f z = (z - r) ^ analyticOrderNatAt f (r : ℂ) * g z := by
  obtain ⟨x, _, hx⟩ := hf.exists_pos_ne_zero_ofReal hne
  obtain ⟨g, hg, hgr, _, hfg⟩ := hf.orderLE.exists_eq_sub_pow_mul
    hf.differentiable ⟨(x : ℂ), hx⟩ (r : ℂ)
  have hprod : IsLaguerrePolya
      (fun z => aeval z ((X - C r) ^ analyticOrderNatAt f (r : ℂ)) * g z) := by
    simpa only [map_pow, map_sub, aeval_X, aeval_C, coe_algebraMap] using
      (funext hfg ▸ hf)
  exact ⟨g, hprod.of_aeval_mul ((Splits.X_sub_C r).pow _)
    (pow_ne_zero _ (X_sub_C_ne_zero r)) hg, hgr, hfg⟩

end RealRooted
