module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.OrderedRoots
public import RealRooted.RootLocation.Basic
import RealRooted.FiniteFreeAdditive.OrderedRoots
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.RootLocation.Derivative
import Mathlib.Tactic

/-!
# Root intervals for lower-degree finite-free additive convolution

Let the convolution kernel have exact degree `D`. For an input of degree
`m ≤ D`, replacing the kernel by its normalized `(D - m)`th derivative
reduces convolution to ambient degree `m`. Rolle's theorem keeps this
normalized kernel in the original root interval.

Consequently the interval-sum and individual ordered-root bounds hold for
every nonzero input of degree at most `D`. No monicity, leading-coefficient
sign or simple-root assumptions are needed. RealRooted issue #2359.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The derivative normalization retains the kernel's closed root interval. -/
private theorem normalization_isRealRootedIn_Icc {D m : ℕ} {g : ℝ[X]} {a b : ℝ}
    (hgdeg : g.natDegree = D) (hg : IsRealRootedIn (Icc a b) g) :
    IsRealRootedIn (Icc a b) (finiteFreeAdditiveDerivativeNormalization D m g) := by
  rw [finiteFreeAdditiveDerivativeNormalization]
  apply IsRealRootedIn.C_mul (by positivity)
  exact hg.iterate_derivative_Icc (by rw [hgdeg]; exact Nat.sub_le D m)

/-- Convolution with a full-degree kernel sends every lower-degree interval-rooted
input to the sum interval. The output is nonzero, including when the input is constant. -/
theorem IsRealRootedIn.finiteFreeAdditiveConvolution_Icc_of_natDegree_le
    {D : ℕ} {f g : ℝ[X]} {A B a b : ℝ}
    (hfdeg : f.natDegree ≤ D) (hgdeg : g.natDegree = D)
    (hf : IsRealRootedIn (Icc A B) f) (hg : IsRealRootedIn (Icc a b) g) :
    IsRealRootedIn (Icc (A + a) (B + b)) (finiteFreeAdditiveConvolution D f g) := by
  rw [finiteFreeAdditiveConvolution_eq_lowerDegree hfdeg le_rfl]
  exact IsRealRootedIn.finiteFreeAdditiveConvolution_Icc rfl
    (natDegree_finiteFreeAdditiveDerivativeNormalization hfdeg hg.ne_zero hgdeg) hf
    (normalization_isRealRootedIn_Icc hgdeg hg)

/-- Each ordered root of a lower-degree input moves by an amount in the full-degree
kernel's root interval. Repeated roots and either leading-coefficient sign are allowed. -/
theorem orderedRoot_finiteFreeAdditiveConvolution_bounds_of_le
    {D : ℕ} {f g : ℝ[X]} {a b : ℝ}
    (hfdeg : f.natDegree ≤ D) (hgdeg : g.natDegree = D)
    (hf : f ≠ 0 ∧ f.Splits) (hg : IsRealRootedIn (Icc a b) g)
    (i : Fin f.natDegree) :
    orderedRoot f f.natDegree i + a ≤
        orderedRoot (finiteFreeAdditiveConvolution D f g) f.natDegree i ∧
      orderedRoot (finiteFreeAdditiveConvolution D f g) f.natDegree i ≤
        orderedRoot f f.natDegree i + b := by
  rw [finiteFreeAdditiveConvolution_eq_lowerDegree hfdeg le_rfl]
  exact orderedRoot_finiteFreeAdditiveConvolution_bounds rfl
    (natDegree_finiteFreeAdditiveDerivativeNormalization hfdeg hg.ne_zero hgdeg) hf
    (normalization_isRealRootedIn_Icc hgdeg hg) i

end RealRooted
