module

import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.TypeIReverse
import RealRooted.MultiplierSequence.Sign
public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.TypeI
import RealRooted.MultiplierSequence.PolyaSchur.Growth
import RealRooted.MultiplierSequence.PolyaSchur

/-!
# Signed Type-I Pólya--Schur classification

This file packages the classical global-sign and alternating-sign conventions
around the sign-sensitive Type-I Laguerre--Pólya class.
-/

@[expose] public section

noncomputable section

namespace RealRooted

/-- A function is signed Type-I when it, its global negation, its reflection
at zero, or the negation of that reflection is Type-I Laguerre--Pólya. -/
def IsLaguerrePolyaTypeISigned (f : ℂ → ℂ) : Prop :=
  (IsLaguerrePolyaTypeI f ∨ IsLaguerrePolyaTypeI (fun z => -f z)) ∨
    (IsLaguerrePolyaTypeI (fun z => f (-z)) ∨
      IsLaguerrePolyaTypeI (fun z => -f (-z)))

/-- Full signed Pólya--Schur classification for an exponential generating
series with a positive radius of convergence. -/
theorem IsMultiplierSequence.iff_signedLaguerrePolya_egf
    {gamma : ℕ → ℝ}
    (hpositive : ∃ R : NNReal, 0 < R ∧
      Summable (fun k => ‖gamma k‖ * (R : ℝ) ^ k / k.factorial)) :
    IsMultiplierSequence gamma ↔
      IsLaguerrePolyaTypeISigned (complexExpGeneratingFunction gamma) := by
  have hP {g : ℕ → ℝ} (hg : ∀ k, ‖g k‖ = ‖gamma k‖) :=
    IsPFMultiplierSequence.iff_laguerrePolya_egf (gamma := g)
      (by obtain ⟨R, hR, hs⟩ := hpositive; exact ⟨R, hR, by simpa [hg] using hs⟩)
  have hm {g : ℕ → ℝ} (h : IsPFMultiplierSequence g) :=
    (isPFMultiplierSequence_iff_multiplierSequence_and_nonneg.mp h).1
  have hA := complexExpGeneratingFunction_alternating gamma
  have hN := complexExpGeneratingFunction_const_mul (-1) gamma
  have hNA := complexExpGeneratingFunction_const_mul (-1) fun k => (-1 : ℝ) ^ k * gamma k
  rw [hA] at hNA
  simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one] at hN hNA
  unfold IsLaguerrePolyaTypeISigned
  constructor
  · intro h
    rcases h.exists_pf_sign_normalization with (h | h) | h | h
    · exact .inl (.inl ((hP fun _ => rfl).mp h))
    · exact .inl (.inr (hN ▸ (hP (by simp)).mp h))
    · exact .inr (.inl (hA ▸ (hP (by simp)).mp h))
    · exact .inr (.inr (hNA ▸ (hP (by simp)).mp h))
  · rintro ((h | h) | h | h)
    · exact hm ((hP fun _ => rfl).mpr h)
    · rw [← hN] at h
      simpa using (hm ((hP (by simp)).mpr h)).const_mul (-1)
    · rw [← hA] at h
      simpa [← mul_assoc, ← mul_pow] using (hm ((hP (by simp)).mpr h)).alternating
    · rw [← hNA] at h
      simpa [← mul_assoc, ← mul_pow] using ((hm ((hP (by simp)).mpr h)).const_mul (-1)).alternating

end RealRooted
