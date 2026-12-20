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
  let S := sylvesterMap p q hn.le hq
  let F : LinearMap.ker S →ₗ[K] Fin d → K :=
    { toFun := fun x i => (x.val.1.val).coeff (n - d + i.val)
      map_add' := by intro x y; ext i; exact coeff_add _ _ _
      map_smul' := by intro a x; ext i; exact AddMonoidAlgebra.coeff_smul_apply _ _ _ }
  have hF : ∀ x, F x = 0 → x = 0 := by
    intro x hx
    have h : p * x.val.2.val + q * x.val.1.val = 0 := congrArg Subtype.val x.property
    have hrel : x.val.1.val * q + x.val.2.val * p = 0 := by simpa only [mul_comm, add_comm] using h
    have hA : x.val.1.val = 0 := by
      refine eq_zero_of_mul_add_mul_eq_zero_of_degree_lt hrel
        ((degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_)
      replace hk : n - d ≤ k := hn ▸ hk
      by_cases hkn : k < n
      · simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_sub_of_le hk,
          Pi.zero_apply] using congrFun hx ⟨k - (n - d), by lia⟩
      · exact (degree_lt_iff_coeff_zero _ n).mp (mem_degreeLT.mp x.val.1.property) k
          (Nat.le_of_not_gt hkn)
    rw [hA, zero_mul, zero_add] at hrel
    exact Subtype.ext (Prod.ext (Subtype.ext hA)
      (Subtype.ext ((mul_eq_zero.mp hrel).resolve_right hp)))
  exact F.finrank_le_finrank_of_injective (fun x y hxy => sub_eq_zero.mp
    (hF (x - y) ((LinearMap.map_sub F x y).trans (sub_eq_zero.mpr hxy))))
    |>.trans_eq (Module.finrank_fin_fun K)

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
