module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.RootLocation.Basic
import RealRooted.Derivative.Interlacing
import RealRooted.FiniteFreeAdditive.LeakeRyderDegrees
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.ObreschkoffConverse.DegreeGap
import RealRooted.Basic.ProperPosition
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Upper root bounds with two deficient convolution factors

The upper ray bound extends to two deficient factors whenever their degree
sum is at least the ambient degree. Two successive derivative normalizations
reduce to full-degree factors. This is the location step in the root-deletion
proof of the Weyl inequalities following Leake--Ryder, Corollary 1.7
(arXiv:1811.06382v1).
-/

public section

open Polynomial Set

namespace RealRooted

/-- Iterated differentiation preserves a closed upper root bound, including
constant derivatives, as long as it does not pass the polynomial's degree. -/
theorem IsRealRootedIn.iterate_derivative_Iic {p : ℝ[X]} {b : ℝ}
    (hp : IsRealRootedIn (Iic b) p) {k : ℕ} (hk : k ≤ p.natDegree) :
    IsRealRootedIn (Iic b) (derivative^[k] p) := by
  induction k generalizing p with
  | zero => simpa only [Function.iterate_zero, id_eq] using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hkp : k ≤ p.natDegree := by lia
    have hq := ih hp hkp
    have hdeg := natDegree_iterate_derivative_eq_sub hp.ne_zero hkp
    have hnonconstant : (derivative^[k] p).natDegree ≠ 0 := by lia
    have hinterl := derivative_interlaces_of_natDegree_ne_zero hq.splits hnonconstant
    exact ⟨derivative_ne_zero.mpr hnonconstant, hq.splits.derivative,
      hinterl.toStrictInterl.roots_le_of_right hq.2.2⟩

/-- The upper ray bound allows both inputs to have deficient degree.
The degree-sum hypothesis retains nonvanishing, including constant output. -/
theorem IsRealRootedIn.finiteFreeAdditiveConvolution_Iic_of_degree_sum
    {n : ℕ} {p q : ℝ[X]} {B b : ℝ}
    (hp : IsRealRootedIn (Iic B) p) (hq : IsRealRootedIn (Iic b) q)
    (hpn : p.natDegree ≤ n) (hqn : q.natDegree ≤ n)
    (hsum : n ≤ p.natDegree + q.natDegree) :
    IsRealRootedIn (Iic (B + b)) (finiteFreeAdditiveConvolution n p q) := by
  let m := p.natDegree
  let r := p.natDegree + q.natDegree - n
  let Q := finiteFreeAdditiveDerivativeNormalization n m q
  have hQ : IsRealRootedIn (Iic b) Q := by
    apply IsRealRootedIn.C_mul (by positivity)
    exact hq.iterate_derivative_Iic (by dsimp [m]; lia)
  have hQdeg : Q.natDegree = r := by
    dsimp [Q, finiteFreeAdditiveDerivativeNormalization]
    rw [natDegree_C_mul (by positivity),
      natDegree_iterate_derivative_eq_sub hq.ne_zero (by dsimp [m]; lia)]
    dsimp [r, m]
    lia
  have hrm : r ≤ m := by dsimp [r, m]; lia
  have hP : IsRealRootedIn (Iic B)
      (finiteFreeAdditiveDerivativeNormalization m r p) := by
    apply IsRealRootedIn.C_mul (by positivity)
    exact hp.iterate_derivative_Iic (Nat.sub_le m r)
  rw [finiteFreeAdditiveConvolution_eq_lowerDegree hpn le_rfl,
    finiteFreeAdditiveConvolution_comm,
    finiteFreeAdditiveConvolution_eq_lowerDegree hrm hQdeg.le]
  have hbound := hQ.finiteFreeAdditiveConvolution_Iic hQdeg
    (natDegree_finiteFreeAdditiveDerivativeNormalization hrm hp.ne_zero rfl) hP
  simpa only [add_comm b B] using hbound

end RealRooted
