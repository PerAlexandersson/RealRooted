module

public import RealRooted.ProductFamily
import RealRooted.PosCombo
public import RealRooted.InterlacingSequenceBasic
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Staircase-weighted sums

This file packages interlacing for the staircase-weighted sum
`X * (f_0 + ... + f_{m-1}) + (f_m + ... + f_{n-1})`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The staircase-weighted sum
`X * (f₀ + ··· + f_{m-1}) + (f_m + ··· + f_{n-1})`. -/
def staircaseSum (fs : List ℝ[X]) (m : Nat) : ℝ[X] :=
  X * (fs.take m).sum + (fs.drop m).sum

@[simp] theorem staircaseSum_zero (fs : List ℝ[X]) :
    staircaseSum fs 0 = fs.sum := by
  simp [staircaseSum]

@[simp] theorem staircaseSum_length (fs : List ℝ[X]) :
    staircaseSum fs fs.length = X * fs.sum := by
  simp [staircaseSum]

/-- In an interlacing sequence with nonnegative coefficients, the distinguished
term `f_m` interlaces the staircase-weighted sum built at the same index. -/
theorem strictInterl_get_staircaseSum_of_isInterlacingSeqNonneg
    {fs : List ℝ[X]} {m : Nat}
    (hfs : IsInterlacingSeqNonneg fs)
    (hm : m < fs.length) :
    StrictInterl (fs.get ⟨m, hm⟩) (staircaseSum fs m) := by
  let f : ℝ[X] := fs.get ⟨m, hm⟩
  have hpair : fs.Pairwise StrictInterl := (isInterlacingSeq_iff_pairwise.mp hfs.2)
  have hf_rr : (f ≠ 0 ∧ f.Splits) := hfs.realRooted f (List.get_mem _ _)
  have hf_nonneg : HasNonnegCoeffs f := hfs.nonnegCoeffs f (List.get_mem _ _)
  have hd : fs.drop m = f :: fs.drop (m + 1) := List.drop_eq_getElem_cons hm
  have hf_take : f ∈ fs.take (m + 1) := by grind
  have hdrop : ∀ p ∈ fs.drop m, StrictInterl f p := fun p hp => by
    rw [hd] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simpa [f] using StrictInterl.refl hf_rr.1 hf_rr.2
    · exact hpair.rel_of_mem_take_of_mem_drop hf_take hp'
  by_cases hm0 : m = 0
  · subst hm0
    simpa [staircaseSum, f] using StrictInterl.sum_left_of_common_left_signed fs f
      (by simpa using hdrop) hfs.posLeadingCoeff (by grind)
  · have htake_ne : fs.take m ≠ [] := fun h => by
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      lia
    have hprefix : StrictInterl (fs.take m).sum f :=
      StrictInterl.sum_right (fs.take m) f
        (fun _ hp => hpair.rel_of_mem_take_of_mem_drop hp (hd ▸ List.mem_cons_self))
        (fun p hp => hfs.posLeadingCoeff p (List.mem_of_mem_take hp)) htake_ne
    have hnn : HasNonnegCoeffs (fs.take m).sum :=
      hasNonnegCoeffs_sum (fs.take m) (fun p hp => hfs.nonnegCoeffs p (List.mem_of_mem_take hp))
    have hX := strictInterl_mul_X_of_strictInterl_of_nonneg hprefix hnn hf_nonneg
    have hsum := StrictInterl.sum_left_of_common_left_signed
      ((X * (fs.take m).sum) :: fs.drop m) f (List.forall_mem_cons.2 ⟨hX, hdrop⟩)
      (List.forall_mem_cons.2 ⟨(hnn.pos_leadingCoeff (right_ne_zero_of_mul hX.2.1.1)).X_mul,
        fun p hp => hfs.posLeadingCoeff p (List.mem_of_mem_drop hp)⟩) (by lia)
    simpa [staircaseSum, f, List.sum_cons] using hsum

/-- Real-rootedness corollary for staircase-weighted sums of an interlacing
sequence with nonnegative coefficients. -/
theorem isRealRooted_staircaseSum_of_isInterlacingSeqNonneg
    {fs : List ℝ[X]} {m : Nat}
    (hfs : IsInterlacingSeqNonneg fs)
    (hm : m < fs.length) : ((staircaseSum fs m) ≠ 0 ∧ (staircaseSum fs m).Splits) :=
  (strictInterl_get_staircaseSum_of_isInterlacingSeqNonneg hfs hm).2.1

end RealRooted
