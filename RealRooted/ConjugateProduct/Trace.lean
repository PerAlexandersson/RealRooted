/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Hermite
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Signature
public import Mathlib.Basic.Sign.Basic
import RealRooted.ConjugateProduct.HermiteRootCounts
import RealRooted.ConjugateProduct.Signature
import RealRooted.RootVieta.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Multiplication traces and weighted Hermite signatures

The trace definition of the weighted Hermite matrix in Section 3 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
Spectral mapping for traces and the characteristic polynomial of multiplication
by the residue-class generator identify the entries with weighted Newton sums.
The quotient may be nonreduced; no separability hypothesis is used.
-/

@[expose] public noncomputable section

open Polynomial

namespace Polynomial

private theorem trace_aeval_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (g : ℝ[X]) :
    (aeval A g).trace =
      (((A.charpoly.map Complex.ofRealHom).roots.map
        (fun z => g.eval₂ Complex.ofRealHom z)).sum).re := by
  have hm : (aeval A g).map Complex.ofRealHom =
      aeval (A.map Complex.ofRealHom) (g.map Complex.ofRealHom) := by
    induction g using Polynomial.induction_on' with
    | add g h ihg ihh =>
      rw [map_add, Matrix.map_add Complex.ofRealHom (map_add Complex.ofRealHom),
        Polynomial.map_add, map_add, ihg, ihh]
    | monomial j a =>
      simp only [aeval_monomial, map_monomial]
      rw [← Matrix.map_pow]
      ext i j
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  have he := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits (A.map Complex.ofRealHom).charpoly) (g.map Complex.ofRealHom)
  rw [← hm, Matrix.charpoly_map] at he
  have ht := AddMonoidHom.map_trace Complex.ofRealHom (aeval A g)
  rw [← ht] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_re, eval_map] using hr

/-- The weighted Newton sum is the trace of multiplication by the weight times
a power of the residue-class generator in the polynomial quotient. -/
theorem weightedNewtonSum_eq_trace {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X]) (k : ℕ) :
    weightedNewtonSum p k g =
      Algebra.trace ℝ (AdjoinRoot p)
        (aeval (AdjoinRoot.root p) g * AdjoinRoot.root p ^ k) := by
  classical
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  let A := Algebra.leftMulMatrix pb.basis pb.gen
  have hA : A.charpoly = p := by
    change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = p
    rw [charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic hp]
  have he := trace_aeval_real A (g * X ^ k)
  rw [hA] at he
  rw [weightedNewtonSum_eq_sum_complexRoots]
  have htrace : Algebra.trace ℝ (AdjoinRoot p)
      (aeval (AdjoinRoot.root p) g * AdjoinRoot.root p ^ k) =
      (aeval A (g * X ^ k)).trace := by
    rw [Algebra.trace_eq_matrix_trace pb.basis]
    have hex : aeval (AdjoinRoot.root p) g * AdjoinRoot.root p ^ k =
        aeval pb.gen (g * X ^ k) := by
      simp only [map_mul, map_pow, aeval_X, pb, AdjoinRoot.powerBasis_gen]
    rw [hex, aeval_algHom_apply]
  rw [htrace, he]
  simp only [eval₂_mul, eval₂_pow, eval₂_X, complexRoots]

/-- The weighted Hermite matrix defined by multiplication traces in `ℝ[s]/(p)`,
in the power basis `1, s, ..., s^(D-1)`. -/
def traceHermiteMatrix (p g : ℝ[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) ℝ :=
  fun i j => Algebra.trace ℝ (AdjoinRoot p)
    (aeval (AdjoinRoot.root p) g * AdjoinRoot.root p ^ (i.val + j.val))

/-- The multiplication-trace construction agrees entrywise with the Newton-sum
construction, including at repeated roots. -/
theorem traceHermiteMatrix_eq_weightedHermiteMatrix {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X]) :
    traceHermiteMatrix p g = weightedHermiteMatrix p g := by
  ext i j
  exact (weightedNewtonSum_eq_trace hp g (i.val + j.val)).symm

/-- The weighted Hermite signature theorem for the trace matrix on `ℝ[s]/(p)`.
The sum ranges over distinct real roots, with no squarefreeness assumption. -/
theorem traceHermiteMatrix_signature {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree ≠ 0)
    (g : ℝ[X]) :
    Matrix.signature (traceHermiteMatrix p g) =
      ∑ r ∈ p.roots.toFinset, (SignType.sign (g.eval r) : ℤ) := by
  rw [traceHermiteMatrix_eq_weightedHermiteMatrix hp]
  exact weightedHermiteMatrix_signature hp hd g

/-- The trace-defined weighted Hermite matrix is real symmetric. -/
theorem traceHermiteMatrix_isHermitian {p : ℝ[X]} (hp : p.Monic) (g : ℝ[X]) :
    (traceHermiteMatrix p g).IsHermitian := by
  rw [traceHermiteMatrix_eq_weightedHermiteMatrix hp]
  exact weightedHermiteMatrix_isHermitian p g

/-- The endpoint root-count identity for the trace-defined Hermite matrices,
including at a repeated root. -/
theorem two_mul_card_roots_gt_eq_trace_signatures_sub_one {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) {R : ℝ} (hR : p.IsRoot R) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      Matrix.signature (traceHermiteMatrix p 1) +
        Matrix.signature (traceHermiteMatrix p (X - C R)) - 1 := by
  rw [traceHermiteMatrix_eq_weightedHermiteMatrix hp,
    traceHermiteMatrix_eq_weightedHermiteMatrix hp]
  exact two_mul_card_roots_gt_eq_signatures_sub_one hp hd hR

/-- The arbitrary-endpoint identity for the squared and linear trace weights. -/
theorem two_mul_card_roots_gt_eq_trace_signatures {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) (R : ℝ) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      Matrix.signature (traceHermiteMatrix p ((X - C R) ^ 2)) +
        Matrix.signature (traceHermiteMatrix p (X - C R)) := by
  rw [traceHermiteMatrix_eq_weightedHermiteMatrix hp,
    traceHermiteMatrix_eq_weightedHermiteMatrix hp]
  exact two_mul_card_roots_gt_eq_signatures hp hd R

end Polynomial
