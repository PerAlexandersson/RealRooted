/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Additions to Mathlib.Algebra.Polynomial.Roots

This file contains polynomial-root lemmas intended for upstreaming to Mathlib.
In particular, `Polynomial.roots_comp` decomposes the roots of a composition
into fibers, without assuming that the outer polynomial splits.
-/

public section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A root multiplicity is at most the degree of its polynomial. -/
lemma rootMultiplicity_le_natDegree (p : R[X]) (a : R) :
    p.rootMultiplicity a ≤ p.natDegree := by
  classical
  exact (count_roots p).symm.le.trans
    ((Multiset.count_le_card a p.roots).trans (card_roots' p))

/-- Multiplying a polynomial by `X` does not change the sum of its roots. -/
@[simp] theorem sum_roots_X_mul (p : R[X]) :
    (X * p).roots.sum = p.roots.sum := by
  by_cases hp : p = 0
  · simp [hp]
  rw [roots_mul (mul_ne_zero X_ne_zero hp), roots_X]
  simp

/-- The roots of a nonconstant composition are the roots of the fibers over the outer
roots, with each fiber repeated according to the outer root's multiplicity.
No splitting hypothesis on the outer polynomial is needed. -/
theorem roots_comp {f g : R[X]} (hf : f ≠ 0) (hg : g.natDegree ≠ 0) :
    (f.comp g).roots = f.roots.bind (fun a => (g - C a).roots) := by
  classical
  obtain ⟨q, hfactor, _, hqroots⟩ := exists_prod_multiset_X_sub_C_mul f
  have hq : q ≠ 0 := by
    intro hzero
    simp [hzero] at hfactor
    exact hf hfactor.symm
  have hcomp : f.comp g ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (hzero | ⟨_, hconstant⟩)
    · exact hf hzero
    · exact hg (by rw [hconstant, natDegree_C])
  have hqcomp : (q.comp g).roots = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hroot : q.IsRoot (g.eval x) := by
      simpa only [IsRoot, eval_comp] using isRoot_of_mem_roots hx
    have hmem := (mem_roots hq).mpr hroot
    simp only [hqroots, Multiset.notMem_zero] at hmem
  have hfactorcomp :
      f.comp g = ((f.roots.map fun a => X - C a).prod).comp g * q.comp g := by
    rw [← mul_comp, hfactor]
  rw [hfactorcomp] at hcomp ⊢
  rw [roots_mul hcomp, hqcomp, add_zero, multiset_prod_comp, Multiset.map_map]
  simp only [Function.comp_def, sub_comp, X_comp, C_comp]
  rw [roots_multiset_prod, Multiset.bind_map]
  intro hzero
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hzero
  exact hg (by rw [sub_eq_zero.mp ha, natDegree_C])

/-- The number of roots of a composition, counted with multiplicity, is at most
its inner degree times the number of roots of its outer polynomial. -/
theorem card_roots_comp_le {f g : R[X]} (hf : f ≠ 0) (hg : g.natDegree ≠ 0) :
    (f.comp g).roots.card ≤ g.natDegree * f.roots.card := by
  classical
  rw [roots_comp hf hg, Multiset.card_bind]
  calc
    _ ≤ (f.roots.map (fun _ => g.natDegree)).sum := by
      induction f.roots using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply]
        exact Nat.add_le_add (by simpa only [natDegree_sub_C] using card_roots' (g - C a)) ih
    _ = _ := by simp [Nat.mul_comm]

end Polynomial
