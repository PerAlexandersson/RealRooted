module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.SimpleRoots
import RealRooted.FiniteFreeAdditive.Preservation
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.BinomialConvolutionStrict

/-!
# Genuine strictness for finite-free additive convolution

Convolution with a nonzero split kernel of full ambient degree preserves simple
real roots. The kernel may have repeated roots and either leading sign. The
proof applies the shared bounded splitting-preserver criterion, using the
nonzero constant image and nonvanishing on split inputs.

For a monic full-degree kernel, the same general criterion preserves
coprimality of positive-leading interlacing pairs. The directed convolution
theorem determines the output orientation, including constant inputs.

These are the genuine simple-root and coprimality endpoints of issue #2359.
-/

public section

open Polynomial

namespace RealRooted

/-- The constant image of the convolution map is its kernel's top coefficient. -/
private theorem convolutionLinearMap_one (D : ℕ) (g : ℝ[X]) :
    finiteFreeAdditiveConvolutionLinearMap D g 1 = C (g.coeff D) := by
  change finiteFreeAdditiveConvolution D 1 g = _
  simpa only [C_1, one_mul] using finiteFreeAdditiveConvolution_C_left D 1 g

/-- A split kernel gives a splitting preserver on the ambient degree box. -/
private theorem convolutionLinearMap_preserves {D : ℕ} {g : ℝ[X]}
    (hgs : g.Splits) (hgdeg : g.natDegree = D) :
    BorceaBranden.PreservesRealRootedUpTo D (finiteFreeAdditiveConvolutionLinearMap D g) :=
  fun hfdeg hfs => Or.inr (splits_finiteFreeAdditiveConvolution D hfs hgs hfdeg hgdeg.le)

/-- A nonzero split kernel of full ambient degree preserves simple real roots.
The kernel need not be monic or have simple roots; input roots may have either sign. -/
theorem hasSimpleRoots_finiteFreeAdditiveConvolution_right
    {D : ℕ} {f g : ℝ[X]} (hfdeg : f.natDegree ≤ D) (hfs : f.Splits)
    (hfsimple : HasSimpleRoots f) (hg : g ≠ 0) (hgs : g.Splits)
    (hgdeg : g.natDegree = D) :
    HasSimpleRoots (finiteFreeAdditiveConvolution D f g) := by
  have htop : g.coeff D ≠ 0 := by
    rw [← hgdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hg
  exact (BorceaBranden.PreservesRealRootedUpTo.isSimpleRealRooted
    (convolutionLinearMap_preserves hgs hgdeg) htop (convolutionLinearMap_one D g)
    (fun _ hd hn _ => finiteFreeAdditiveConvolution_ne_zero_right hd hn hg hgdeg)
    ⟨hfsimple.ne_zero, hfs, hfsimple⟩ hfdeg).2.2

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
  refine ⟨strictInterl_finiteFreeAdditiveConvolution_right
    hg hgs hgdeg hhdeg hfdeg hfh hh hf, ?_⟩
  apply BorceaBranden.PreservesRealRootedUpTo.isCoprime
    (convolutionLinearMap_preserves hgs hgdeg) (c := g.coeff D) ?_ (convolutionLinearMap_one D g)
    (fun _ hd hn _ => finiteFreeAdditiveConvolution_ne_zero_right hd hn hg.ne_zero hgdeg)
    hfh hcop hf hh hfdeg hhdeg
  rw [← hgdeg, coeff_natDegree, hg.leadingCoeff]
  exact one_ne_zero

end RealRooted
