module

import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A matrix of polynomials acts on a sequence by matrix-vector multiplication. -/
def matPolyAction (G : List (List ℝ[X])) (fs : List ℝ[X]) : List ℝ[X] :=
  G.map (fun row => (row.zipWith (· * ·) fs).sum)

@[simp] lemma length_matPolyAction (G : List (List ℝ[X])) (fs : List ℝ[X]) :
    (matPolyAction G fs).length = G.length := by
  simp [matPolyAction]

/-- The row-major list action agrees with matrix-vector multiplication. -/
theorem matPolyAction_ofFn {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ[X])
    (fs : Fin n → ℝ[X]) :
    matPolyAction (List.ofFn fun i ↦ List.ofFn fun j ↦ G i j) (List.ofFn fs) =
      List.ofFn (G.mulVec fs) := by
  simp only [matPolyAction, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  have hzip : (List.ofFn fun j ↦ G i j).zipWith (· * ·) (List.ofFn fs) =
      List.ofFn fun j ↦ G i j * fs j :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  simp [hzip, List.sum_ofFn, Matrix.mulVec, dotProduct]

end RealRooted
