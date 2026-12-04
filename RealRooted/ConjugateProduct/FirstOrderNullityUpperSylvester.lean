/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Upper bounds for fixed-degree Sylvester nullity

A short polynomial relation is zero below the degree complementary to the
gcd. Consequently the last gcd-degree coefficients inject the Sylvester
kernel into a vector space of that dimension. The second input may drop degree.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open scoped Polynomial

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The kernel of the fixed-degree Sylvester map has dimension at most the
gcd degree. Only the degree of the first polynomial must be exact. -/
theorem finrank_ker_sylvesterMap_le_natDegree_gcd
    {p q : K[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n)
    (hq : q.natDegree ≤ n) :
    Module.finrank K (LinearMap.ker (sylvesterMap p q hn.le hq)) ≤
      (EuclideanDomain.gcd p q).natDegree := by
  let d := (EuclideanDomain.gcd p q).natDegree
  have hd : d ≤ n := by
    rw [← hn]
    exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left p q) hp
  let S := sylvesterMap p q hn.le hq
  let F : LinearMap.ker S →ₗ[K] Fin d → K :=
    { toFun := fun x i => (x.val.1.val).coeff (n - d + i.val)
      map_add' := by intro x y; ext i; exact coeff_add _ _ _
      map_smul' := by intro a x; ext i; exact AddMonoidAlgebra.coeff_smul_apply _ _ _ }
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have hrel : x.val.1.val * q + x.val.2.val * p = 0 := by
      have h := congrArg Subtype.val x.property
      change p * x.val.2.val + q * x.val.1.val = 0 at h
      simpa only [mul_comm, add_comm] using h
    have hdeg : x.val.1.val.degree < (n - d : ℕ) := by
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro k hk
      by_cases hkn : k < n
      · have hi : k - (n - d) < d := by lia
        have he := congrFun hx ⟨k - (n - d), hi⟩
        change x.val.1.val.coeff (n - d + (k - (n - d))) = 0 at he
        rwa [Nat.add_sub_of_le hk] at he
      · exact (degree_lt_iff_coeff_zero _ n).mp (mem_degreeLT.mp x.val.1.property) k
          (Nat.le_of_not_gt hkn)
    have hA : x.val.1.val = 0 :=
      eq_zero_of_mul_add_mul_eq_zero_of_degree_lt hrel (by simpa only [hn] using hdeg)
    have hB : x.val.2.val = 0 := by
      rw [hA, zero_mul, zero_add] at hrel
      exact (mul_eq_zero.mp hrel).resolve_right hp
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact hA
    · exact hB
  have h := F.finrank_le_finrank_of_injective hF
  rwa [Module.finrank_fin_fun] at h

omit [DecidableEq K] in
/-- The fixed-degree Sylvester matrix and its polynomial relation map
have the same kernel dimension. -/
theorem finrank_ker_sylvester_eq_sylvesterMap
    (p q : K[X]) (n : ℕ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    Module.finrank K (LinearMap.ker (sylvester p q n n).mulVecLin) =
      Module.finrank K (LinearMap.ker (sylvesterMap p q hp hq)) := by
  classical
  let S := sylvesterMap p q hp hq
  let b₁ := degreeLT.basisProd K n n
  let b₂ := degreeLT.basis K (n + n)
  have hmat : LinearMap.toMatrix b₁ b₂ S = sylvester p q n n :=
    toMatrix_sylvesterMap' p q hp hq
  have hrank : (sylvester p q n n).rank = Module.finrank K (LinearMap.range S) := by
    rw [← hmat, Matrix.rank_eq_finrank_range_toLin _ b₂ b₁, Matrix.toLin_toMatrix]
  have hdim := S.finrank_range_add_finrank_ker
  have hdimM := (sylvester p q n n).mulVecLin.finrank_range_add_finrank_ker
  have hcard : Module.finrank K (K[X]_n × K[X]_n) = n + n :=
    by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b₁
  rw [hcard] at hdim
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdimM
  change (sylvester p q n n).rank + _ = n + n at hdimM
  rw [← hrank] at hdim
  exact (Nat.add_left_cancel (hdim.trans hdimM.symm)).symm

/-- The fixed-degree Sylvester matrix has nullity at most the gcd degree,
including constant and degree-drop cases. -/
theorem finrank_ker_sylvester_le_natDegree_gcd
    {p q : K[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n)
    (hq : q.natDegree ≤ n) :
    Module.finrank K (LinearMap.ker (sylvester p q n n).mulVecLin) ≤
      (EuclideanDomain.gcd p q).natDegree := by
  rw [finrank_ker_sylvester_eq_sylvesterMap p q n hn.le hq]
  exact finrank_ker_sylvesterMap_le_natDegree_gcd hp hn hq

end Polynomial
