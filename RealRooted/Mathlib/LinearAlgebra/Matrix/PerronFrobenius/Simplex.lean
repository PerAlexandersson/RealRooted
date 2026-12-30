/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Convex.StdSimplex

/-!
# The standard simplex as a set of vectors

The Perron-Frobenius API uses membership in a set of vectors, rather than the
new bundled `Convexity.StdSimplex`. This definition preserves that interface
without depending on Mathlib's deprecated set-valued `stdSimplex` API.
-/

@[expose] public section

namespace RealRooted

open Set

/-- Nonnegative vectors whose coordinates sum to one. -/
def standardSimplex (R ι : Type*) [Semiring R] [PartialOrder R] [Fintype ι] :
    Set (ι → R) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

theorem isCompact_standardSimplex (ι : Type*) [Fintype ι] :
    IsCompact (standardSimplex ℝ ι) := by
  have h := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext f
  simp [standardSimplex]

instance (ι : Type*) [Fintype ι] : CompactSpace (standardSimplex ℝ ι) :=
  isCompact_iff_compactSpace.mp (isCompact_standardSimplex ι)

end RealRooted
