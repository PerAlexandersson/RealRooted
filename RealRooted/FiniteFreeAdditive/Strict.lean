module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.SimpleRoots
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.Linear
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Regularization
import RealRooted.SimpleRoots.ConstantPerturbation
import RealRooted.Wronskian.Forward

/-!
# Genuine strictness for finite-free additive convolution

Convolution with a nonzero split kernel of full ambient degree preserves simple
real roots. The kernel may have repeated roots and either leading sign. The
proof transfers two opposite constant perturbations and applies the strict
Laguerre inequality through the shared constant-perturbation criterion.

For a monic full-degree kernel, a positive-leading coprime interlacing pair is
sent to another coprime interlacing pair. The existing weak theorem fixes the
orientation. A shared image root would produce a double root in the image of a
nonzero simple source pencil, contradicting simplicity preservation. Constant
inputs and both allowed degree types are included.

These are the genuine simple-root and coprimality endpoints of issue #2359.
-/

public section

open Polynomial

namespace RealRooted

/-- A nonzero split kernel of full ambient degree preserves simple real roots.
The kernel need not be monic or have simple roots; input roots may have either sign. -/
theorem hasSimpleRoots_finiteFreeAdditiveConvolution_right
    {D : ℕ} {f g : ℝ[X]} (hfdeg : f.natDegree ≤ D) (hfs : f.Splits)
    (hfsimple : HasSimpleRoots f) (hg : g ≠ 0) (hgs : g.Splits)
    (hgdeg : g.natDegree = D) :
    HasSimpleRoots (finiteFreeAdditiveConvolution D f g) := by
  have hne := finiteFreeAdditiveConvolution_ne_zero_right hfdeg hfsimple.ne_zero hg hgdeg
  have hsimple : IsSimpleRealRooted f := ⟨hfsimple.ne_zero, hfs, hfsimple⟩
  obtain ⟨ε, hε, hplus, hminus⟩ := hsimple.exists_pos_splits_add_C
  have htop : g.coeff D ≠ 0 := by
    rw [← hgdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hg
  apply hasSimpleRoots_of_splits_add_C_of_splits_sub_C hne (mul_ne_zero hε.ne' htop)
  · have hs := splits_finiteFreeAdditiveConvolution D hplus hgs
      (by rw [natDegree_add_C]; exact hfdeg) hgdeg.le
    rwa [finiteFreeAdditiveConvolution_add_C_left] at hs
  · have hs := splits_finiteFreeAdditiveConvolution D hminus hgs
      (by rw [natDegree_add_C]; exact hfdeg) hgdeg.le
    rwa [finiteFreeAdditiveConvolution_add_C_left, neg_mul] at hs

/-- Finite-free additive convolution preserves nonzero simple real-rootedness
when its split kernel has full ambient degree. -/
theorem IsSimpleRealRooted.finiteFreeAdditiveConvolution
    {D : ℕ} {f g : ℝ[X]} (hf : IsSimpleRealRooted f) (hfdeg : f.natDegree ≤ D)
    (hg : g ≠ 0) (hgs : g.Splits) (hgdeg : g.natDegree = D) :
    IsSimpleRealRooted (finiteFreeAdditiveConvolution D f g) :=
  ⟨finiteFreeAdditiveConvolution_ne_zero_right hfdeg hf.1 hg hgdeg,
    splits_finiteFreeAdditiveConvolution D hf.2.1 hgs hfdeg hgdeg.le,
    hasSimpleRoots_finiteFreeAdditiveConvolution_right hfdeg hf.2.1 hf.2.2 hg hgs hgdeg⟩

/-- Convolution with a monic split full-degree kernel preserves the directed
interlacing and coprimality of positive-leading inputs. Thus both output root
sets are simple, although the kernel may have repeated roots. -/
theorem StrictInterl.finiteFreeAdditiveConvolution
    {D : ℕ} {f h g : ℝ[X]} (hfh : StrictInterl f h) (hcop : IsCoprime f h)
    (hf : HasPosLeadingCoeff f) (hh : HasPosLeadingCoeff h)
    (hfdeg : f.natDegree ≤ D) (hhdeg : h.natDegree ≤ D)
    (hg : g.Monic) (hgs : g.Splits) (hgdeg : g.natDegree = D) :
    StrictInterl (finiteFreeAdditiveConvolution D f g)
        (finiteFreeAdditiveConvolution D h g) ∧
      IsCoprime (finiteFreeAdditiveConvolution D f g)
        (finiteFreeAdditiveConvolution D h g) := by
  let A := RealRooted.finiteFreeAdditiveConvolution D f g
  let B := RealRooted.finiteFreeAdditiveConvolution D h g
  have hAB : StrictInterl A B :=
    strictInterl_finiteFreeAdditiveConvolution_right hg hgs hgdeg hhdeg hfdeg hfh hh hf
  refine ⟨hAB, hAB.isCoprime_iff_no_common_root.mpr ?_⟩
  intro r hr
  have hAdeg : A.natDegree = f.natDegree :=
    natDegree_finiteFreeAdditiveConvolution_right_eq hfdeg hf.ne_zero hg hgdeg
  by_cases hfzero : f.natDegree = 0
  · have hroots : A.roots = 0 := by
      apply Multiset.card_eq_zero.mp
      rw [← hAB.1.2.natDegree_eq_card_roots, hAdeg, hfzero]
    have haroot := (mem_roots hAB.1.1).mpr hr.1
    simp [hroots] at haroot
  have hno : ∀ t, f.IsRoot t → ¬ h.IsRoot t :=
    fun _ hfr hhr => hcop.not_isRoot_right hfr hhr
  have hsimple := hfh.hasSimpleRoots_of_isCoprime hcop
  have hAsimple : HasSimpleRoots A :=
    hasSimpleRoots_finiteFreeAdditiveConvolution_right hfdeg hfh.1.2 hsimple.1
      hg.ne_zero hgs hgdeg
  have hBsimple : HasSimpleRoots B :=
    hasSimpleRoots_finiteFreeAdditiveConvolution_right hhdeg hfh.2.1.2 hsimple.2
      hg.ne_zero hgs hgdeg
  have hall := allComboRealRooted_of_strictInterl hfh
  have hW (t : ℝ) := wronskian_eval_pos_of_strictInterl hf hh hfh hno
    (by have := hfh.natDegree_le; lia) t
  have hsourceSimple :=
    ObreschkoffConverse.combo_eq_zero_or_realRooted_simple_of_wronskian_eval_ne_zero
      hall (fun t hz => by
        have hw := hW t
        simp only [ObreschkoffConverse.wronskianPoly, eval_sub, eval_mul] at hz
        simp only [wronskian, eval_sub, eval_mul] at hw
        linarith)
  have hα : B.derivative.eval r ≠ 0 := hBsimple.eval_derivative_ne_zero hr.2
  have hβ : -A.derivative.eval r ≠ 0 :=
    neg_ne_zero.mpr (hAsimple.eval_derivative_ne_zero hr.1)
  have hinne : C (B.derivative.eval r) * f + C (-A.derivative.eval r) * h ≠ 0 := fun hz =>
    ObreschkoffConverse.no_nontrivial_linear_relation_of_no_common_root
      hf.ne_zero hfh.1.2 hno (Nat.pos_of_ne_zero hfzero) hα hβ hz
  have hinsimple := ((hsourceSimple _ _).resolve_left hinne).2
  have hcomboDegree :
      (C (B.derivative.eval r) * f + C (-A.derivative.eval r) * h).natDegree ≤ D :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le ..).trans hfdeg) ((natDegree_C_mul_le ..).trans hhdeg))
  have houtSimple := hasSimpleRoots_finiteFreeAdditiveConvolution_right
    hcomboDegree (hall _ _) hinsimple hg.ne_zero hgs hgdeg
  rw [finiteFreeAdditiveConvolution_C_mul_add_left] at houtSimple
  have houtRoot : (C (B.derivative.eval r) * A + C (-A.derivative.eval r) * B).IsRoot r := by
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, hr.1.eq_zero, hr.2.eq_zero,
      mul_zero, add_zero]
  have hderne := houtSimple.eval_derivative_ne_zero houtRoot
  apply hderne
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add,
    eval_mul, eval_C]
  ring

end RealRooted
