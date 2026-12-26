module

import RealRooted.WangYeh.TriangularMatrix
public import Mathlib.Data.Nat.Choose.Basic
public import RealRooted.AissenSchoenbergWhitneyBase

/-!
# Wang--Yeh recurrence examples

This module checks concrete coefficient recurrences against the generic
Wang--Yeh triangular-array criterion.
-/

public section

namespace RealRooted

/-- Pascal's triangle satisfies the Wang--Yeh criterion with parameters
`(r,s,t,a,b,c) = (0,0,1,0,0,1)`, so every binomial row is a PF sequence. -/
theorem isPolyaFreqSeq_choose_row :
    ∀ n : ℕ, IsPolyaFreqSeq (fun k => (Nat.choose n k : ℝ)) := by
  intro n
  exact wangYeh_triangularMatrix_rows_pf (fun n k => (Nat.choose n k : ℝ)) 0 0 1 0 0 1
    (fun hij => by simp [Nat.choose_eq_zero_of_lt hij]) (by norm_num) (fun m => by simp)
    (fun m k => by simpa using congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_succ_succ' m k))
    (fun m k => Nat.cast_nonneg _) (by norm_num) (by norm_num) n

end RealRooted
