module

import RealRooted.Derivative.ShiftRootMatching
public import RealRooted.LiuOppositeSigns.NoCommonRoots
import RealRooted.RootMultiplicityMatching
public import RealRooted.IteratedDerivativeShift

/-!
# Derivative-shift regularization for Liu pairs

This module proves that sufficiently small common positive derivative shifts
preserve the no-common-root condition used in Liu's finite root-count descent.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted
namespace LiuOppositeSigns

/-- A common positive `tDeriv` shift of two nonzero splitting polynomials with
no common roots still has no common roots when the shift is sufficiently
small. -/
theorem NoCommonRoots.exists_delta_tDeriv
    {f g : ℝ[X]} (hno : NoCommonRoots f g)
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hf : f.Splits) (hg : g.Splits) :
    ∃ δ > 0, ∀ ⦃eps : ℝ⦄, 0 < eps → eps < δ →
      NoCommonRoots (tDeriv eps f) (tDeriv eps g) := by
  obtain ⟨η, hη_pos, _, hsep⟩ :=
    Multiset.exists_pos_lt_and_two_mul_le_abs_sub_toFinset
      (f.roots + g.roots) zero_lt_one
  obtain ⟨δf, hδf_pos, hfrel⟩ := exists_delta_roots_rel_tDeriv hf hη_pos
  obtain ⟨δg, hδg_pos, hgrel⟩ := exists_delta_roots_rel_tDeriv hg hη_pos
  refine ⟨min δf δg, lt_min hδf_pos hδg_pos, ?_⟩
  intro eps heps_pos hepsδ x hfx hgx
  obtain ⟨a, ha_mem, hax⟩ := by
    simpa only [Function.flip_def] using
      Multiset.exists_mem_of_rel_of_mem
        ((Multiset.rel_flip).2 (hfrel heps_pos (hepsδ.trans_le (min_le_left _ _))))
        ((Polynomial.mem_roots (tDeriv_ne_zero hf_ne)).mpr hfx)
  obtain ⟨b, hb_mem, hbx⟩ := by
    simpa only [Function.flip_def] using
      Multiset.exists_mem_of_rel_of_mem
        ((Multiset.rel_flip).2 (hgrel heps_pos (hepsδ.trans_le (min_le_right _ _))))
        ((Polynomial.mem_roots (tDeriv_ne_zero hg_ne)).mpr hgx)
  have := hsep a (by simp [ha_mem]) b (by simp [hb_mem]) (by
    rintro rfl
    exact hno a ((Polynomial.mem_roots hf_ne).mp ha_mem) ((Polynomial.mem_roots hg_ne).mp hb_mem))
  have h := abs_sub_le a x b
  rw [abs_sub_comm a x] at h
  linarith

end LiuOppositeSigns
end RealRooted
