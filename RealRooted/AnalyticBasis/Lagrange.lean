/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.AnalyticBasis.Basic
public import Mathlib.Analysis.Analytic.Basic
import RealRooted.AnalyticBasis.TotalNonneg
public import RealRooted.Mathlib.LinearAlgebra.Lagrange.Quadrature

/-!
# Analytic total nonnegativity in Lagrange coordinates

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2601_19998/InitialMinors.lean`.
Reference: Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases
through Symmetric Functions*, arXiv:2601.19998. The source preprint is
copyright © 2026 Pablo Díaz and Esmeralda Mainar, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/); no endorsement is implied.

The paper's term “TP” means nonnegative minors. We use `IsTotallyNonnegSystemOn`
and the existing `Matrix.IsTotallyNonnegRect` predicate throughout.
-/

public section

open scoped Polynomial ENNReal

namespace RealRooted.AnalyticBasis

/-- The existing Lagrange operator matrix is collocation of the images of its cardinal basis. -/
theorem lagrange_collocationMatrix_eq {n : ℕ} (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (x : Fin n → ℝ) :
    Lagrange.collocationMatrix D x =
      collocationMatrix (fun j y ↦ (D (Lagrange.basis Finset.univ x j)).eval y) x :=
  rfl

/-- The analytic criterion applies to the images of the Lagrange cardinal polynomials.
The basis depends on the fixed nodes `x`; the hypotheses concern that particular system. -/
theorem isTotallyNonneg_lagrange_collocationMatrix {n : ℕ}
    (D : ℝ[X] →ₗ[ℝ] ℝ[X]) (x : Fin n → ℝ) {r : ℝ≥0∞}
    (hseries : ∀ j : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (fun y ↦ (D (Lagrange.basis Finset.univ x j)).eval y) p 0 r)
    (hwronskian : (infiniteWronskian
      (fun j y ↦ (D (Lagrange.basis Finset.univ x j)).eval y)).IsTotallyNonnegRect)
    (hx : ∀ i, 0 < x i ∧ x i ∈ Metric.eball 0 r) (hmono : StrictMono x) :
    (Lagrange.collocationMatrix D x).IsTotallyNonneg := by
  rw [lagrange_collocationMatrix_eq]
  exact (isTotallyNonnegSystemOn_of_infiniteWronskian hseries hwronskian) x hx hmono

end RealRooted.AnalyticBasis
