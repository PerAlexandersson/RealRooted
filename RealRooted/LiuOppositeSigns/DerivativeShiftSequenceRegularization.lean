module

import RealRooted.Compatibility.Basic
public import RealRooted.Derivative.ShiftSequence
import RealRooted.LiuOppositeSigns.DerivativeShiftRegularization
import RealRooted.Mathlib.Data.Multiset.Rel
import TauCeti.Data.Multiset.Rel
import RealRooted.Derivative.ShiftRootMatching
public import RealRooted.LiuOppositeSigns.NoCommonRoots
public import RealRooted.Compatibility.Pair

/-!
# Finite derivative-shift regularization for Liu's opposite-sign theorem

Liu's source proof reduces to endpoints with no common zeros and then treats
those endpoints as if all zeros were simple.  That implication is false for
individual endpoints.  The theorems below provide the required rigorous
replacement: repeatedly apply a common positive derivative shift, choosing a
new sufficiently small parameter at each stage.

Every parameter can additionally be bounded by an arbitrary `κ > 0`.  This
quantitative bound is retained for the later limiting argument rather than
merely producing one unrelated pair with simple roots.
-/

public section

namespace RealRooted
namespace LiuOppositeSigns

open Polynomial

noncomputable section

/-- Two successive root matchings within half the radius give a matching within the radius. -/
private theorem roots_rel_of_half {s t u : Multiset ℝ} {ρ : ℝ}
    (hst : Multiset.Rel (fun r q ↦ |q - r| < ρ / 2) s t)
    (htu : Multiset.Rel (fun r q ↦ |q - r| < ρ / 2) t u) :
    Multiset.Rel (fun r q ↦ |q - r| < ρ) s u := by
  refine (Multiset.Rel.comp hst htu).mono ?_
  rintro a _ c _ ⟨b, hab, hbc⟩
  exact (abs_sub_le c b a).trans_lt ((add_lt_add hbc hab).trans_eq (add_halves ρ))

/-- Choose bounded common shifts whose final roots stay uniformly close to the originals. -/
theorem NoCommonRoots.exists_applyTDerivList_roots_rel
    {f g : ℝ[X]} (hcomp : Compatible f g) (hno : NoCommonRoots f g)
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hf : f.Splits) (hg : g.Splits)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (n : ℕ) :
    ∃ epss : List ℝ,
      epss.length = n ∧
      (∀ eps ∈ epss, 0 < eps ∧ eps < κ) ∧
      Compatible (applyTDerivList epss f) (applyTDerivList epss g) ∧
      NoCommonRoots (applyTDerivList epss f) (applyTDerivList epss g) ∧
      Multiset.Rel (fun r q ↦ |q - r| < ρ)
        f.roots (applyTDerivList epss f).roots ∧
      Multiset.Rel (fun r q ↦ |q - r| < ρ)
        g.roots (applyTDerivList epss g).roots := by
  induction n generalizing f g ρ with
  | zero =>
    have hrefl (s : Multiset ℝ) : Multiset.Rel (fun r q ↦ |q - r| < ρ) s s :=
      Multiset.rel_refl_of_refl_on fun _ _ => by simpa using hρ
    exact ⟨[], rfl, by simp, hcomp, hno, hrefl _, hrefl _⟩
  | succ n ih =>
    have hhalf := half_pos hρ
    obtain ⟨δ, hδ, hpreserve⟩ := hno.exists_delta_tDeriv hf_ne hg_ne hf hg
    obtain ⟨δf, hδf, hfclose⟩ := exists_delta_roots_rel_tDeriv hf hhalf
    obtain ⟨δg, hδg, hgclose⟩ := exists_delta_roots_rel_tDeriv hg hhalf
    obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min hδ (lt_min hδf (lt_min hδg hκ)))
    simp only [lt_min_iff] at hlt
    obtain ⟨hεno, hεf, hεg, hεκ⟩ := hlt
    have hc : Compatible (tDeriv ε f) (tDeriv ε g) := by
      simpa using hcomp.iterateTDeriv hε 1
    obtain ⟨es, hlen, hb, hc', hn', hfr, hgr⟩ :=
      ih hc (hpreserve hε hεno) (tDeriv_ne_zero hf_ne) (tDeriv_ne_zero hg_ne)
        (splits_tDeriv hε hf) (splits_tDeriv hε hg) hhalf
    refine ⟨ε :: es, by simp [hlen], ?_, hc', hn', roots_rel_of_half (hfclose hε hεf) hfr,
      roots_rel_of_half (hgclose hε hεg) hgr⟩
    exact List.forall_mem_cons.mpr ⟨⟨hε, hεκ⟩, hb⟩

end

end LiuOppositeSigns
end RealRooted
