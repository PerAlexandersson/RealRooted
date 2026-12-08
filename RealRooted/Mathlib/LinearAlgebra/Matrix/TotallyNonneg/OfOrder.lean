/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg

/-!
# Total nonnegativity up to a given order

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/TotalPositivity/Basic.lean`.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- Every minor of size at most `r` has nonnegative determinant. -/
def IsTotallyNonnegOfOrder (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det

/-- Total nonnegativity implies total nonnegativity of each order. -/
theorem IsTotallyNonnegRect.ofOrder {A : Matrix ι κ R} (hA : A.IsTotallyNonnegRect) (r : ℕ) :
    A.IsTotallyNonnegOfOrder r := fun _ _ _ _ hr hc ↦ hA hr hc

/-- Decreasing the order preserves total nonnegativity. -/
theorem IsTotallyNonnegOfOrder.mono {A : Matrix ι κ R} {r s : ℕ}
    (hA : A.IsTotallyNonnegOfOrder r) (hs : s ≤ r) : A.IsTotallyNonnegOfOrder s :=
  fun _ hk _ _ hr hc ↦ hA (hk.trans hs) hr hc

/-- The order-bounded predicates recover rectangular total nonnegativity. -/
theorem isTotallyNonnegRect_iff_forall_order (A : Matrix ι κ R) :
    A.IsTotallyNonnegRect ↔ ∀ r, A.IsTotallyNonnegOfOrder r :=
  ⟨fun h r ↦ h.ofOrder r, fun h k _ _ hr hc ↦ h k le_rfl hr hc⟩

/-- Order-bounded total nonnegativity is preserved by increasing submatrices. -/
theorem IsTotallyNonnegOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} {r : ℕ} (hA : A.IsTotallyNonnegOfOrder r)
    {rows : ι' → ι} {cols : κ' → κ} (hr : StrictMono rows) (hc : StrictMono cols) :
    (A.submatrix rows cols).IsTotallyNonnegOfOrder r := by
  intro k hk rows' cols' hr' hc'
  exact hA hk (hr.comp hr') (hc.comp hc')

end Matrix
