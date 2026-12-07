/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor derivatives after removing a linear factor

Multiplication by the coordinate shifts the Taylor derivatives by one, with the
corresponding natural-number factor.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The Taylor derivatives of `z * f z` at zero shift those of `f` by one. -/
theorem iteratedDeriv_fun_id_mul_zero {f : 𝕜 → 𝕜} {n : ℕ}
    (hf : ContDiffAt 𝕜 (n + 1) f 0) :
    iteratedDeriv (n + 1) (fun z => z * f z) 0 =
      (n + 1 : 𝕜) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_fun_mul (f := fun z : 𝕜 => z) (n := n + 1) contDiffAt_id hf]
  simp [iteratedDeriv_fun_id_zero]
