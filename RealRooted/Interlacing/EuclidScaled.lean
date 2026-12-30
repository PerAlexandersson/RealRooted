module

public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.Euclid
import RealRooted.Interlacing.ReversalCommonFactor
import RealRooted.ProductSequence.Interlacing
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Scaled Euclidean steps

A Euclidean remainder sequence with rational coefficients is most easily checked after clearing
denominators, in the form `c f + d h = q g` with `c, d > 0`.  Such a step carries interlacing from
`h, g` to `g, f` (`interlaces_of_scaled_euclid_step`), and the chain ends with `c f = (a X + b) g`
at a common factor `g` that splits (`interlaces_of_C_mul_eq_linear_mul`).  Both are rescalings of
`interlaces_of_euclid_step` and `interlaces_self_mul_of_natDegree_eq_one`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowIntegerChain.lean`), where the integer
certificate checker `interlaces_of_check` applies these two steps along a chain.
-/

public section

open Polynomial

namespace RealRooted

/-- One scaled Euclidean step: `c f + d h = q g` with `c, d > 0`, `h ≪ g`, positive leading
coefficients of `h` and `f`, and `deg f = deg g + 1` give `g ≪ f`. -/
theorem interlaces_of_scaled_euclid_step {f g h q : ℝ[X]} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hrec : Interlaces h g) (hstep : C c * f + C d * h = q * g)
    (hh_pos : HasPosLeadingCoeff h) (hf_pos : HasPosLeadingCoeff f)
    (hdeg : g.natDegree + 1 = f.natDegree) : Interlaces g f := by
  have hrec' := hrec.C_mul_both (div_pos hd hc).ne' one_ne_zero
  rw [C_1, one_mul] at hrec'
  have hone : (C c⁻¹ * C c : ℝ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc.ne', C_1]
  refine interlaces_of_euclid_step (q := C c⁻¹ * q) hrec' ?_ ?_ hf_pos hdeg
  · rw [div_eq_inv_mul, C_mul, mul_assoc, ← hstep]
    linear_combination (-f) * hone
  · change 0 < _
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact mul_pos (div_pos hd hc) hh_pos

/-- The end of a scaled Euclidean chain: if `g ≠ 0` splits and `c f = (a X + b) g` with `c ≠ 0`
and `a ≠ 0`, then `g ≪ f`. -/
theorem interlaces_of_C_mul_eq_linear_mul {f g : ℝ[X]} {a b c : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (hg : g ≠ 0) (hgs : g.Splits) (hstep : C c * f = (C a * X + C b) * g) : Interlaces g f := by
  have hf : f = C c⁻¹ * (C a * X + C b) * g := by
    rw [mul_assoc, ← hstep, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [hf]
  refine interlaces_self_mul_of_natDegree_eq_one hg hgs ?_
  rw [natDegree_C_mul (inv_ne_zero hc)]
  compute_degree!

end RealRooted
