module

public import RealRooted.Basic.Coefficients
public import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Leading coefficients at a degree drop

A positive-leading split polynomial with roots bounded above has a lower
bound on its second coefficient. When its leading coefficient tends to zero,
that second coefficient has a nonnegative limit. Thus a family of this kind
cannot lose a degree and acquire negative leading coefficient. This makes
explicit the degree-loss contradiction in Leake--Ryder, *On the Further
Structure of the Finite Free Convolutions*, arXiv:1811.06382v1,
Proposition 4.4.
-/

public section

open Polynomial Filter Topology

namespace RealRooted

/-- An upper root bound gives a lower bound for the next coefficient of a
positive-leading split polynomial, including constant polynomials. -/
theorem nextCoeff_add_mul_leadingCoeff_nonneg {p : ℝ[X]} {U : ℝ}
    (hp : p.Splits) (hpos : HasPosLeadingCoeff p) (hU : ∀ t ∈ p.roots, t ≤ U) :
    0 ≤ p.nextCoeff + (p.natDegree : ℝ) * U * p.leadingCoeff := by
  have hsum : p.roots.sum ≤ (p.natDegree : ℝ) * U := by
    have := Multiset.sum_le_card_nsmul p.roots U hU
    simpa only [splits_iff_card_roots.mp hp, nsmul_eq_mul] using this
  rw [hp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsum) hpos.le]

/-- A positive-leading, fixed-degree split family with a uniform upper root
bound has a nonnegative second-coefficient limit if its top coefficient tends
to zero. This applies to arbitrary nontrivial filters, including one-sided
limits, and allows roots to escape to negative infinity. -/
theorem coeff_pred_nonneg_of_tendsto {B : Type*} {l : Filter B} [l.NeBot]
    {F : B → ℝ[X]} {n : ℕ} (hn : 0 < n) {U c : ℝ}
    (hdeg : ∀ᶠ x in l, (F x).natDegree = n)
    (hs : ∀ᶠ x in l, (F x).Splits)
    (hpos : ∀ᶠ x in l, HasPosLeadingCoeff (F x))
    (hU : ∀ᶠ x in l, ∀ t ∈ (F x).roots, t ≤ U)
    (htop : Tendsto (fun x => (F x).coeff n) l (𝓝 0))
    (hpred : Tendsto (fun x => (F x).coeff (n - 1)) l (𝓝 c)) : 0 ≤ c := by
  have hlim : Tendsto (fun x => (F x).coeff (n - 1) +
      (n : ℝ) * U * (F x).coeff n) l (𝓝 c) := by
    simpa only [mul_zero, add_zero] using hpred.add (tendsto_const_nhds.mul htop)
  apply ge_of_tendsto hlim
  filter_upwards [hdeg, hs, hpos, hU] with x hx hsx hpx hUx
  have hbound := nextCoeff_add_mul_leadingCoeff_nonneg hsx hpx hUx
  simpa only [nextCoeff, hx, Nat.ne_of_gt hn, ite_false, leadingCoeff] using hbound

end RealRooted
