module

public import RealRooted.IteratedDerivativeShift
import RealRooted.RootMultiplicityMatching
import RealRooted.SameDegreeMultiplicityLowerCount

/-!
# Root matching for derivative shifts

This module combines coefficient continuity of `tDeriv` with the
multiplicity-aware finite matching API. It provides the root transport needed
when derivative shifts are used to regularize a compatible polynomial pair.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- For every positive radius, all roots of a sufficiently small positive
`tDeriv` shift can be matched, with multiplicity, to roots of the original
splitting polynomial within that radius. -/
theorem exists_delta_roots_rel_tDeriv
    {p : ℝ[X]} (hp : p.Splits) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ ⦃eps : ℝ⦄, 0 < eps → eps < δ →
      Multiset.Rel (fun r q ↦ |q - r| < ρ) p.roots (tDeriv eps p).roots := by
  obtain ⟨η, hη_pos, hηρ, hsep⟩ :=
    Multiset.exists_pos_lt_and_two_mul_le_abs_sub_toFinset p.roots hρ
  have hshift (nu : ℝ) : p + C nu * (-p.derivative) = tDeriv nu p := by
    simp only [tDeriv, sub_eq_add_neg, mul_neg]
  obtain ⟨δ, hδ_pos, hlocal⟩ := exists_eps_forall_root_count_le_card_filter_near
    (f := p) (g := -p.derivative) (μ0 := 0) (by rwa [hshift, tDeriv_zero_eps]) η hη_pos
  refine ⟨δ, hδ_pos, fun eps heps hepsδ => ?_⟩
  have hcount := hlocal eps (by simpa [abs_of_pos heps] using hepsδ)
    (by rw [hshift]; exact splits_tDeriv heps hp)
    (by rw [hshift, hshift, natDegree_tDeriv, natDegree_tDeriv])
  rw [hshift, hshift, tDeriv_zero_eps] at hcount
  refine (Multiset.rel_of_forall_le_count_of_card_eq hsep hcount ?_).mono
    fun _ _ _ _ hclose ↦ lt_trans hclose hηρ
  rw [Polynomial.splits_iff_card_roots.mp (splits_tDeriv heps hp), natDegree_tDeriv,
    Polynomial.splits_iff_card_roots.mp hp]

end RealRooted
