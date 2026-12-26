/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic.Linarith

/-!
# Derivatives at simple roots of split polynomials

An upstream-shaped formula for the derivative at a root of multiplicity one,
without requiring the polynomial to be monic.
-/

public section

namespace Polynomial

/-- At a simple member `s`, every summand indexed by another member contains the
zero factor `s - s`. -/
theorem derivative_sum_collapse {K : Type*} [Field K] [DecidableEq K]
    (M : Multiset K) (s : K)
    (hroot : s ∈ M) (hmultiplicity : M.count s = 1) :
    (M.map (fun r : K => ((M.erase r).map (fun t : K => s - t)).prod)).sum
      = ((M.erase s).map (fun t : K => s - t)).prod := by
  rw [Multiset.sum_map_eq_nsmul_single s, hmultiplicity, one_smul]
  intro r hrs _
  exact Multiset.prod_eq_zero <| Multiset.mem_map.2
    ⟨s, (Multiset.mem_erase_of_ne hrs.symm).2 hroot, sub_self s⟩

/-- The derivative at a root of multiplicity one is the leading coefficient
times the product of its differences from all the other roots. -/
theorem Splits.eval_derivative_at_root_of_roots_count_one {K : Type*} [Field K] [DecidableEq K]
    {p : K[X]} (hsplits : p.Splits) (s : K) (hroot : s ∈ p.roots)
    (hmultiplicity : p.roots.count s = 1) :
    p.derivative.eval s = p.leadingCoeff * ((p.roots.erase s).map (fun r => s - r)).prod := by
  rw [hsplits.eval_derivative, derivative_sum_collapse p.roots s hroot hmultiplicity]

end Polynomial
