/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.AnalyticBasis.Basic
public import Mathlib.Analysis.Analytic.Basic
import RealRooted.AnalyticBasis.Expansion
public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.OfOrder

/-!
# Total nonnegativity criteria for analytic bases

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

The criterion requires a convergent Maclaurin series on the stated ball. Real analyticity on
an arbitrary real interval is insufficient. We prove nonnegativity of every minor directly
from its Schur expansion; no criterion from nonnegative initial minors is assumed.
The derivative-system statements retain the same positive-node convergence domain.
-/

public section

open scoped ENNReal Matrix

namespace RealRooted.AnalyticBasis

/-- Open-ball radius total nonnegativity criterion: if every `f m` admits a Maclaurin series on
`Metric.eball 0 r` and the infinite Wronskian `W_f` is totally nonnegative, then `f` is totally
nonnegative on `{x : ℝ | 0 < x ∧ x ∈ Metric.eball 0 r}`. -/
theorem isTotallyNonnegSystemOn_of_infiniteWronskian {n : ℕ} {f : Fin n → ℝ → ℝ}
    {r : ℝ≥0∞}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) :
    IsTotallyNonnegSystemOn f {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} := by
  intro x hx hmono k rows cols hrows hcols
  have hsub_ps : ∀ m : Fin k,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r' : ℝ≥0∞),
        HasFPowerSeriesOnBall ((f ∘ cols) m) p 0 r' ∧
        ∀ l : Fin k, (x ∘ rows) l ∈ Metric.eball 0 r' := by
    intro m
    obtain ⟨p, hp⟩ := hf_ps (cols m)
    exact ⟨p, r, hp, fun l ↦ (hx (rows l)).2⟩
  have hdet_eq : ((collocationMatrix f x).submatrix rows cols).det =
      (collocationMatrix (f ∘ cols) (x ∘ rows)).det := by
    rw [collocationMatrix_submatrix_square]
  rw [hdet_eq]
  have hsum := (det_collocationMatrix_hasSum hsub_ps).1
  refine hsum.nonneg fun μ ↦ ?_
  have hV : 0 ≤ vandermondeDet (x ∘ rows) :=
    (vandermondeDet_pos_of_strictMono (hmono.comp hrows)).le
  have hC : 0 ≤ (partitionFactorialProd k μ : ℝ)⁻¹ :=
    inv_nonneg.mpr (partitionFactorialProd_cast_pos k μ).le
  have hW_sub : (infiniteWronskianAt (f ∘ cols) 0).IsTotallyNonnegRect := by
    have hsub := hf_tp.submatrix strictMono_id hcols
    convert hsub using 1
    ext k m
    rfl
  have hW : 0 ≤ infinitePartitionMinor (infiniteWronskianAt (f ∘ cols) 0)ᵀ
      k k le_rfl le_rfl μ :=
    infinitePartitionMinor_wronskian_nonneg hW_sub k k le_rfl le_rfl μ
  have hS : 0 ≤ schurEval μ (fun l ↦ (x ∘ rows) l - 0) :=
    schurEval_nonneg_of_nonneg μ fun l ↦ by
      simp only [sub_zero, Function.comp_apply]
      exact (hx (rows l)).1.le
  exact mul_nonneg hV (mul_nonneg (mul_nonneg hC hW) hS)

/-- Total nonnegativity on `(0, ∞)` when every `f m` is represented by its Maclaurin series on all
of `ℝ` (`r = ⊤`) and `infiniteWronskian f` is totally nonnegative. -/
theorem isTotallyNonnegSystemOn_Ioi_of_infiniteWronskian {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 ⊤)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) :
    IsTotallyNonnegSystemOn f (Set.Ioi 0) := by
  have h := isTotallyNonnegSystemOn_of_infiniteWronskian hf_ps hf_tp
  refine h.mono fun y hy ↦ ⟨hy, ?_⟩
  simp

/-- Total nonnegativity on `(0, R)` when every `f m` admits a Maclaurin series on
`Metric.eball 0 (ENNReal.ofReal R)` and `infiniteWronskian f` is totally nonnegative. -/
theorem isTotallyNonnegSystemOn_Ioo_of_infiniteWronskian {n : ℕ} {f : Fin n → ℝ → ℝ}
    {R : ℝ}
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 (ENNReal.ofReal R))
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) :
    IsTotallyNonnegSystemOn f (Set.Ioo 0 R) := by
  have h := isTotallyNonnegSystemOn_of_infiniteWronskian hf_ps hf_tp
  refine h.mono fun y hy ↦ ⟨hy.1, ?_⟩
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hy.1]
  exact ENNReal.ofReal_lt_ofReal_iff (hy.1.trans hy.2) |>.mpr hy.2

/-- Forward derivative-system criterion: if `W_f` is totally nonnegative and each
`f m` admits a Maclaurin power series on `Metric.eball 0 r`, then every derivative system
`f_k = (iteratedDeriv k (f 0), …, iteratedDeriv k (f (n-1)))` is totally nonnegative on
`{y | 0 < y ∧ y ∈ Metric.eball 0 r}`. -/
theorem isTotallyNonnegSystemOn_iteratedDeriv {n : ℕ}
    {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) (k : ℕ) :
    IsTotallyNonnegSystemOn (fun m ↦ iteratedDeriv k (f m))
      {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} :=
  isTotallyNonnegSystemOn_of_infiniteWronskian
    (fun m ↦
      let ⟨_, hp⟩ := hf_ps m
      hasFPowerSeriesOnBall_iteratedDeriv hp k)
    (isTotallyNonnegRect_infiniteWronskian_iteratedDeriv hf_tp k)

/-- Global `(0, ∞)` specialization of the forward derivative-system criterion when `r = ⊤`. -/
theorem isTotallyNonnegSystemOn_Ioi_iteratedDeriv {n : ℕ}
    {f : Fin n → ℝ → ℝ}
    (hf_ps : ∀ m : Fin n, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 ⊤)
    (hf_tp : (infiniteWronskian f).IsTotallyNonnegRect) (k : ℕ) :
    IsTotallyNonnegSystemOn (fun m ↦ iteratedDeriv k (f m)) (Set.Ioi 0) := by
  have h := isTotallyNonnegSystemOn_iteratedDeriv hf_ps hf_tp k
  refine h.mono fun y hy ↦ ⟨hy, ?_⟩
  simp

/-- A totally nonnegative system gives collocation matrices nonnegative through every order. -/
theorem IsTotallyNonnegSystemOn.isTotallyNonnegOfOrder {n : ℕ} {f : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hf : IsTotallyNonnegSystemOn f I) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hmono : StrictMono x) (r : ℕ) :
    (collocationMatrix f x).IsTotallyNonnegOfOrder r :=
  (hf.isTotallyNonneg hx hmono).toRect.ofOrder r

end RealRooted.AnalyticBasis
