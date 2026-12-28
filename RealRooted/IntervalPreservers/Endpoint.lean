module

public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Endpoint coordinates

We construct the endpoint basis in equation `e:bern` of the interval-preserver manuscript.
This is the algebraic first step toward `t:main` (Alexandersson–Brändén–Shapiro Problem 1.1).
-/

open Polynomial

namespace RealRooted.IntervalPreservers

noncomputable section

public section

variable {K : Type*} [Field K]

private theorem one_sub_X_degree_le : (1 - X : K[X]).natDegree ≤ 1 := by
  exact (natDegree_sub_le _ _).trans (by simp)

private theorem one_sub_X_pow_degree_le (j : ℕ) :
    ((1 - X : K[X]) ^ j).natDegree ≤ j := by
  exact natDegree_pow_le.trans (by
    simpa using Nat.mul_le_mul_left j (one_sub_X_degree_le (K := K)))

private theorem mem_degreeLT_succ_iff (p : K[X]) (n : ℕ) :
    p ∈ degreeLT K (n + 1) ↔ p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

private theorem flip_mem {n : ℕ} (p : degreeLT K (n + 1)) :
    p.val.comp (1 - X) ∈ degreeLT K (n + 1) := by
  rw [mem_degreeLT_succ_iff]
  have hp := (mem_degreeLT_succ_iff p.val n).mp p.property
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ one_sub_X_degree_le).trans
    (by simpa using hp))

private theorem reflect_mem {n : ℕ} (p : degreeLT K (n + 1)) :
    p.val.reflect n ∈ degreeLT K (n + 1) := by
  rw [mem_degreeLT_succ_iff]
  exact natDegree_reflect_le.trans
    (max_le le_rfl ((mem_degreeLT_succ_iff p.val n).mp p.property))

/-- The endpoint polynomial `B_j` in equation `e:bern`. -/
@[expose] def endpoint (n j : ℕ) : K[X] := X ^ (n - j) * (X - 1) ^ j

/-- Substitution by `1-X`, restricted to degree at most `n` (`e:bern`). -/
private def flipEquiv (n : ℕ) : degreeLT K (n + 1) ≃ₗ[K] degreeLT K (n + 1) where
  toFun p := ⟨p.val.comp (1 - X), flip_mem p⟩
  invFun p := ⟨p.val.comp (1 - X), flip_mem p⟩
  left_inv p := by ext; simp [comp_assoc]
  right_inv p := by ext; simp [comp_assoc]
  map_add' p q := by ext; simp [add_comp]
  map_smul' c p := by ext; simp [smul_comp]

/-- Reflection in degree `n`, restricted to degree at most `n` (`e:bern`). -/
private def reflectEquiv (n : ℕ) : degreeLT K (n + 1) ≃ₗ[K] degreeLT K (n + 1) where
  toFun p := ⟨p.val.reflect n, reflect_mem p⟩
  invFun p := ⟨p.val.reflect n, reflect_mem p⟩
  left_inv p := by ext; simp
  right_inv p := by ext; simp
  map_add' p q := by ext; simp [reflect_add]
  map_smul' c p := by ext; simp [smul_eq_C_mul, reflect_C_mul]

/-- The endpoint basis of the space of polynomials of degree at most `n` (`e:bern`). -/
def endpointBasis (n : ℕ) : Module.Basis (Fin (n + 1)) K (degreeLT K (n + 1)) :=
  (degreeLT.basis K (n + 1)).map ((flipEquiv n).trans (reflectEquiv n))

private theorem reflect_one_sub_pow (j : ℕ) :
    ((1 - X : K[X]) ^ j).reflect j = (X - 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (one_sub_X_pow_degree_le j) one_sub_X_degree_le, ih]
    simp [reflect_sub, pow_succ]

/-- The basis vectors are precisely the endpoint inputs in `e:bern`. -/
@[simp] theorem endpointBasis_val (n : ℕ) (j : Fin (n + 1)) :
    (endpointBasis (K := K) n j : K[X]) = endpoint n j := by
  change (((degreeLT.basis K (n + 1) j : K[X]).comp (1 - X)).reflect n) = _
  rw [degreeLT.basis_val, X_pow_comp]
  have hj : (j : ℕ) ≤ n := by lia
  have h := reflect_mul (1 : K[X]) ((1 - X) ^ (j : ℕ))
    (F := n - j) (G := j) (by simp) (one_sub_X_pow_degree_le j)
  simpa [Nat.sub_add_cancel hj, reflect_one_sub_pow, endpoint] using h

/-- Reflection after substitution expands in endpoint coordinates (`e:bern`). -/
theorem endpoint_expansion (n : ℕ) (p : K[X]) (hp : p.natDegree ≤ n) :
    (p.comp (1 - X)).reflect n =
      ∑ j : Fin (n + 1), p.coeff j • endpoint n j := by
  let q : degreeLT K (n + 1) := ⟨p, (mem_degreeLT_succ_iff p n).mpr hp⟩
  have h := congrArg (fun r : degreeLT K (n + 1) =>
    (((flipEquiv n).trans (reflectEquiv n)) r : K[X]))
      ((degreeLT.basis K (n + 1)).sum_repr q)
  change ((flipEquiv n).trans (reflectEquiv n) q : K[X]) = _
  simpa only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    ← Module.Basis.map_apply, show (degreeLT.basis K (n + 1)).map
      ((flipEquiv n).trans (reflectEquiv n)) = endpointBasis n from rfl,
    endpointBasis_val, degreeLT.basis_repr] using h.symm

/-- Every polynomial of degree at most `n` has endpoint coordinates (`e:bern`). -/
theorem exists_endpoint_coordinates (n : ℕ) (p : degreeLT K (n + 1)) :
    ∃ c : Fin (n + 1) → K, (p : K[X]) = ∑ j, c j • endpoint n j := by
  refine ⟨fun j => (endpointBasis n).repr p j, ?_⟩
  have h := congrArg (fun q : degreeLT K (n + 1) => (q : K[X]))
    ((endpointBasis n).sum_repr p)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, endpointBasis_val] using h.symm

/-- Vanishing on the endpoint basis forces vanishing on the whole space (`e:bern`). -/
theorem map_eq_zero_of_endpoint {V : Type*} [AddCommGroup V] [Module K V] (n : ℕ)
    (T : degreeLT K (n + 1) →ₗ[K] V)
    (hT : ∀ j, T (endpointBasis n j) = 0) : T = 0 := by
  apply (endpointBasis n).ext
  intro j
  simpa using hT j

/-- Images of endpoint basis vectors bound the degree of every output (the
bounded coefficient space used before `l:sign` in §2). -/
theorem map_natDegree_le (n : ℕ) (T : degreeLT K (n + 1) →ₗ[K] K[X])
    (p : degreeLT K (n + 1)) :
    (T p).natDegree ≤ Finset.univ.sup (fun j => (T (endpointBasis n j)).natDegree) := by
  have h : T p = ∑ j, (endpointBasis n).repr p j • T (endpointBasis n j) := by
    conv_lhs => rw [← (endpointBasis n).sum_repr p]
    simp only [map_sum, map_smul]
  rw [h]
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_smul_le _ _).trans
    (Finset.le_sup (f := fun j : Fin (n + 1) => (T (endpointBasis n j)).natDegree)
      (Finset.mem_univ j))

end

end

end RealRooted.IntervalPreservers
