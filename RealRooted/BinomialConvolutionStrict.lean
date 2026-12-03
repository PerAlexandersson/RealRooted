module

public import RealRooted.BorceaBranden.UnivariateFiniteSymbol
public import RealRooted.SimpleRoots
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.OperatorPreservesInterlacing
import RealRooted.AllCombo
import RealRooted.SimpleRoots.ConstantPerturbation
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Regularization
import RealRooted.Linear
import RealRooted.Wronskian.Forward

/-!
# Constant images and strictness of sequence preservers

The shared constant-perturbation criterion proves simplicity preservation for
real-linear splitting preservers whose image of `1` is a nonzero constant.
Nonvanishing on split inputs then preserves coprimality of interlacing pairs.
These are the general strictness arguments requested in RealRooted #2360,
including the finite degree space and the zero-output alternative.
-/

public section

open Polynomial

namespace RealRooted
namespace BorceaBranden

/-- A bounded splitting preserver taking `1` to a nonzero constant sends simple
real-rooted inputs to zero or simple real-rooted outputs. No output-degree or
injectivity hypothesis is required. -/
theorem PreservesRealRootedUpTo.isSimpleRealRooted_or_zero
    {N : ℕ} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : PreservesRealRootedUpTo N T)
    {c : ℝ} (hc : c ≠ 0) (h1 : T 1 = C c)
    {f : ℝ[X]} (hf : IsSimpleRealRooted f) (hdeg : f.natDegree ≤ N) :
    T f = 0 ∨ IsSimpleRealRooted (T f) := by
  by_cases hzero : T f = 0
  · exact Or.inl hzero
  have hs : (T f).Splits := (hT hdeg hf.2.1).resolve_left hzero
  obtain ⟨ε, hε, hplus, hminus⟩ := hf.exists_pos_splits_add_C
  have hC (a : ℝ) : T (C a) = C (a * c) := by
    rw [show (C a : ℝ[X]) = a • 1 by rw [smul_eq_C_mul, mul_one],
      T.map_smul, h1, smul_eq_C_mul, ← C_mul]
  have hpert (a : ℝ) (ha : (f + C a).Splits) : (T f + C (a * c)).Splits := by
    have hh := hT (by rw [natDegree_add_C]; exact hdeg) ha
    rw [T.map_add, hC] at hh
    exact hh.elim (fun hz => hz ▸ Splits.zero) id
  exact Or.inr ⟨hzero, hs,
    hasSimpleRoots_of_splits_add_C_of_splits_sub_C hzero (mul_ne_zero hε.ne' hc)
      (hpert ε hplus) (by simpa only [neg_mul] using hpert (-ε) hminus)⟩

/-- Nonvanishing on split inputs removes the zero alternative in simplicity
preservation. The preserver can have a kernel outside the split locus. -/
theorem PreservesRealRootedUpTo.isSimpleRealRooted
    {N : ℕ} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : PreservesRealRootedUpTo N T)
    {c : ℝ} (hc : c ≠ 0) (h1 : T 1 = C c)
    (hne : ∀ p : ℝ[X], p.natDegree ≤ N → p ≠ 0 → p.Splits → T p ≠ 0)
    {f : ℝ[X]} (hf : IsSimpleRealRooted f) (hdeg : f.natDegree ≤ N) :
    IsSimpleRealRooted (T f) :=
  (hT.isSimpleRealRooted_or_zero hc h1 hf hdeg).resolve_left (hne f hdeg hf.1 hf.2.1)

/-- A bounded splitting preserver with nonzero constant image and nonvanishing
on split inputs preserves coprimality of positive-leading interlacing pairs.
A separate directed-preservation certificate determines the output orientation. -/
theorem PreservesRealRootedUpTo.isCoprime
    {N : ℕ} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : PreservesRealRootedUpTo N T)
    {c : ℝ} (hc : c ≠ 0) (h1 : T 1 = C c)
    (hne : ∀ p : ℝ[X], p.natDegree ≤ N → p ≠ 0 → p.Splits → T p ≠ 0)
    {f g : ℝ[X]} (hfg : StrictInterl f g) (hcop : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hfdeg : f.natDegree ≤ N) (hgdeg : g.natDegree ≤ N) :
    IsCoprime (T f) (T g) := by
  have hall := allComboRealRooted_of_strictInterl hfg
  have hbound (a b : ℝ) : (C a * f + C b * g).natDegree ≤ N :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le ..).trans hfdeg) ((natDegree_C_mul_le ..).trans hgdeg))
  have hout := allComboRealRooted_map_of_pencil hall
    (fun a b hp => hT (hbound a b) hp.2)
  have hTf := hne f hfdeg hf.ne_zero hfg.1.2
  have hTg := hne g hgdeg hg.ne_zero hfg.2.1.2
  have hor : StrictInterl (T f) (T g) ∨ StrictInterl (T g) (T f) := by
    rcases interl_or_reverse_of_allComboRealRooted hout with h | h
    · exact Or.inl (h.toStrictInterl_of_ne hTf hTg)
    · exact Or.inr (h.toStrictInterl_of_ne hTg hTf)
  have hno : ∀ r, ¬ ((T f).IsRoot r ∧ (T g).IsRoot r) := by
    intro r hr
    by_cases hfd : f.natDegree = 0
    · have hfc := eq_C_of_natDegree_eq_zero hfd
      have heq : T f = C (f.coeff 0 * c) := by
        conv_lhs => rw [hfc]
        rw [show (C (f.coeff 0) : ℝ[X]) = f.coeff 0 • 1 by
          rw [smul_eq_C_mul, mul_one], T.map_smul, h1, smul_eq_C_mul, ← C_mul]
      have hn : f.coeff 0 * c ≠ 0 := by
        intro hz
        exact hTf (by rw [heq, hz, C_0])
      exact hn (by simpa only [heq, IsRoot.def, eval_C] using hr.1)
    have hno : ∀ t, f.IsRoot t → ¬ g.IsRoot t :=
      fun _ hfr hgr => hcop.not_isRoot_right hfr hgr
    have hs := hfg.hasSimpleRoots_of_isCoprime hcop
    have hsF := hT.isSimpleRealRooted hc h1 hne ⟨hf.ne_zero, hfg.1.2, hs.1⟩ hfdeg
    have hsG := hT.isSimpleRealRooted hc h1 hne ⟨hg.ne_zero, hfg.2.1.2, hs.2⟩ hgdeg
    have hW (t : ℝ) := wronskian_eval_pos_of_strictInterl hf hg hfg hno
      (by have := hfg.natDegree_le; lia) t
    have hsource :=
      ObreschkoffConverse.combo_eq_zero_or_realRooted_simple_of_wronskian_eval_ne_zero
        hall (fun t hz => by
          have hw := hW t
          simp only [ObreschkoffConverse.wronskianPoly, eval_sub, eval_mul] at hz
          simp only [wronskian, eval_sub, eval_mul] at hw
          linarith)
    let a := (T g).derivative.eval r
    let b := -(T f).derivative.eval r
    have ha : a ≠ 0 := hsG.2.2.eval_derivative_ne_zero hr.2
    have hb : b ≠ 0 := neg_ne_zero.mpr (hsF.2.2.eval_derivative_ne_zero hr.1)
    have hin : C a * f + C b * g ≠ 0 := fun hz =>
      ObreschkoffConverse.no_nontrivial_linear_relation_of_no_common_root
        hf.ne_zero hfg.1.2 hno (Nat.pos_of_ne_zero hfd) ha hb hz
    have hsout := hT.isSimpleRealRooted hc h1 hne
      ⟨hin, hall a b, ((hsource a b).resolve_left hin).2⟩ (hbound a b)
    rw [T.map_add, linearMap_C_mul, linearMap_C_mul] at hsout
    have hroot : (C a * T f + C b * T g).IsRoot r := by
      simp only [IsRoot.def, eval_add, eval_mul, eval_C, hr.1.eq_zero, hr.2.eq_zero,
        mul_zero, add_zero]
    apply hsout.2.2.eval_derivative_ne_zero hroot
    simp only [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    dsimp [a, b]
    ring
  rcases hor with h | h
  · exact h.isCoprime_iff_no_common_root.mpr hno
  · exact (h.isCoprime_iff_no_common_root.mpr fun r hr => hno r hr.symm).symm

end BorceaBranden
end RealRooted
