module

public import RealRooted.ThresholdMatrix
import RealRooted.ThresholdMatrix.Basic
import RealRooted.MatrixInterlacing.AffinePair
import RealRooted.AffineProperPosition
import RealRooted.AffineFamily
public import RealRooted.InterlacingSequenceBasic

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A zero-aware nonnegative interlacing triple projects to an interlacing
pair consisting of its last entry and the last entry after one digit step. -/
theorem interl_last_digit_step_of_triple
    (a b c : ℝ[X])
    (hseq : IsInterlacingSeq0Nonneg [a, b, c])
    (hreal : ∀ f ∈ [a, b, c], f ≠ 0 → (f ≠ 0 ∧ f.Splits)) :
    Interl c (X * a + X * b + (1 + X) * c) := by
  have ha := hseq.2 a (by simp)
  have hb := hseq.2 b (by simp)
  have hc := hseq.2 c (by simp)
  have hac : Interl a c := hseq.1.interl (i := ⟨0, by simp⟩) (j := ⟨2, by simp⟩)
    (by change (0 : ℕ) < 2; norm_num)
  have hbc : Interl b c := hseq.1.interl (i := ⟨1, by simp⟩) (j := ⟨2, by simp⟩)
    (by change (1 : ℕ) < 2; norm_num)
  have hcc : Interl c c := Interl.refl (fun hc0 => (hreal c (by simp) hc0).2)
  have hcX := interl_mul_X_of_interl hcc hc hc
  have hsum := interl_add_right_of_common_left_of_nonneg
    (interl_mul_X_of_interl hac ha hc) (interl_mul_X_of_interl hbc hb hc) ha.X_mul hb.X_mul
  convert interl_add_right_of_common_left_of_nonneg hsum
    (interl_add_right_of_common_left_of_nonneg hcc hcX hc hc.X_mul)
    (ha.X_mul.add hb.X_mul) (hc.add hc.X_mul) using 1
  ring

/-- A zero-aware nonnegative interlacing triple projects to an interlacing
pair consisting of its sum and the sum after one digit step. -/
theorem interl_sum_digit_step_of_triple
    (a b c : ℝ[X])
    (hseq : IsInterlacingSeq0Nonneg [a, b, c])
    (hreal : ∀ f ∈ [a, b, c], f ≠ 0 → (f ≠ 0 ∧ f.Splits)) :
    Interl (a + b + c)
      (((1 + 3 * X) * a + (2 + 2 * X) * b) + (3 + X) * c) := by
  let row : List ℝ[X] := List.ofFn fun j : Fin 3 =>
    C (3 - (j : ℝ)) * X + C ((j : ℝ) + 1)
  have hrow : ∀ p ∈ row, HasNonnegCoeffs p := by
    simp only [row, List.forall_mem_ofFn_iff]
    intro j
    have hj : (j : ℝ) < 3 := by exact_mod_cast j.isLt
    exact hasNonnegCoeffs_affine_linear (by linarith) (by positivity)
  have hpair := interl_zipWith_sum_pair_of_2x2_weak
    (n := 3) (row₁ := List.replicate 3 1) (row₂ := row) (fs := [a, b, c])
    (by simp) (by simp [row])
    (by simpa only [List.mem_replicate, and_imp] using fun _ _ h => h ▸ hasNonnegCoeffs_one)
    hrow (fun j₁ j₂ hj s t hs ht => ?_) (by simp) hseq hreal
  · norm_num [row, List.ofFn_succ, map_ofNat] at hpair
    convert hpair using 1 <;> ring
  · simp only [List.get_eq_getElem, List.getElem_replicate, mul_one,
      row, List.getElem_ofFn]
    have hj₂ : (j₂ : ℝ) < 3 := by exact_mod_cast j₂.isLt
    have hj₁₂ : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    convert interl_affine_linear_affine_linear_of_cross
      (u := s + (3 - (j₂ : ℝ))) (v := t + ((j₂ : ℝ) + 1))
      (U := s + (3 - (j₁ : ℝ))) (V := t + ((j₁ : ℝ) + 1))
      (by linarith) (by linarith) (by nlinarith) using 1 <;>
      simp only [C_add, C_sub, C_ofNat, C_1] <;> ring

end RealRooted
