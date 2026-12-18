/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.CauchyBinet

/-!
# Cauchy–Binet indexed by increasing embeddings

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/LinearAlgebra/Matrix/Adjugate.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace Matrix

open scoped BigOperators

/-- Cauchy–Binet with the intermediate columns indexed by increasing embeddings. -/
theorem det_mul_eq_sum_fin_orderEmb {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ e : Fin m ↪o Fin n, (A.submatrix id e).det * (B.submatrix e id).det := by
  have h := det_submatrix_mul_eq_sum_powersetCard A B id id
  simp only [submatrix_id_id] at h
  rw [h, ← Set.powersetCard.ofFinEmbEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]

end Matrix
