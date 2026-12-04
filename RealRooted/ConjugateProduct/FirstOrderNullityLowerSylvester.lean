/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import RealRooted.ConjugateProduct.FirstOrderNullityUpperSylvester
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-divisor relations in the Sylvester kernel

If `g` divides both inputs, each polynomial `h` of degree below `deg g`
gives the relation `((p/g)h,-(q/g)h)`. The first component makes this map
injective. Thus Sylvester nullity is at least the degree of every common divisor.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open scoped Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

private theorem mul_mem_degreeLT_of_natDegree_le {n d : ℕ} (hd : d ≤ n)
    (f : K[X]) (hf : f.natDegree ≤ n - d) (h : K[X]_d) :
    f * h.val ∈ degreeLT K n := by
  by_cases hz : f * h.val = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have hh : h.val ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hdeg := (natDegree_lt_iff_degree_lt hh).mpr (mem_degreeLT.mp h.property)
  apply mem_degreeLT.mpr
  apply (natDegree_lt_iff_degree_lt hz).mp
  have hm := natDegree_mul_le (p := f) (q := h.val)
  lia

/-- The degree of any common divisor is bounded by the nullity of the
fixed-degree polynomial relation map. The second input may drop degree or vanish. -/
theorem natDegree_le_finrank_ker_sylvesterMap_of_dvd
    {p q g : K[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n)
    (hq : q.natDegree ≤ n) (hgp : g ∣ p) (hgq : g ∣ q) :
    g.natDegree ≤ Module.finrank K (LinearMap.ker (sylvesterMap p q hn.le hq)) := by
  classical
  obtain ⟨a, ha⟩ := hgp
  obtain ⟨b, hb⟩ := hgq
  have hg : g ≠ 0 := by intro h; exact hp (by rw [ha, h, zero_mul])
  have ha0 : a ≠ 0 := by intro h; exact hp (by rw [ha, h, mul_zero])
  have hdeg : g.natDegree + a.natDegree = n := by
    rw [← natDegree_mul hg ha0, ← ha, hn]
  have hd : g.natDegree ≤ n := by lia
  have haDeg : a.natDegree ≤ n - g.natDegree := by lia
  have hbDeg : b.natDegree ≤ n - g.natDegree := by
    by_cases hz : b = 0
    · simp only [hz, natDegree_zero, Nat.zero_le]
    · have h := hq
      rw [hb, natDegree_mul hg hz] at h
      lia
  let S := sylvesterMap p q hn.le hq
  let F : K[X]_g.natDegree →ₗ[K] LinearMap.ker S :=
    { toFun := fun h =>
        ⟨(⟨a * h.val, mul_mem_degreeLT_of_natDegree_le hd a haDeg h⟩,
          ⟨-(b * h.val), Submodule.neg_mem _
            (mul_mem_degreeLT_of_natDegree_le hd b hbDeg h)⟩), by
          apply Subtype.ext
          change p * (-(b * h.val)) + q * (a * h.val) = 0
          rw [ha, hb]
          ring⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext
        · change a * (x.val + y.val) = a * x.val + a * y.val
          exact mul_add _ _ _
        · change -(b * (x.val + y.val)) = -(b * x.val) + -(b * y.val)
          rw [mul_add, neg_add_rev, add_comm]
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext
        · change a * (c • x.val) = c • (a * x.val)
          exact mul_smul_comm _ _ _
        · change -(b * (c • x.val)) = c • (-(b * x.val))
          rw [mul_smul_comm, smul_neg] }
  have hF : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply mul_left_cancel₀ ha0
    exact congrArg (fun z => z.val.1.val) h
  have h := F.finrank_le_finrank_of_injective hF
  have hdim : Module.finrank K K[X]_g.natDegree = g.natDegree := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (degreeLT.basis K _)
  rwa [hdim] at h

/-- Every common divisor contributes its degree to fixed-degree Sylvester
nullity, without any root-separation or squarefreeness hypothesis. -/
theorem natDegree_le_finrank_ker_sylvester_of_dvd
    {p q g : K[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n)
    (hq : q.natDegree ≤ n) (hgp : g ∣ p) (hgq : g ∣ q) :
    g.natDegree ≤ Module.finrank K (LinearMap.ker (sylvester p q n n).mulVecLin) := by
  rw [finrank_ker_sylvester_eq_sylvesterMap p q n hn.le hq]
  exact natDegree_le_finrank_ker_sylvesterMap_of_dvd hp hn hq hgp hgq

end Polynomial
