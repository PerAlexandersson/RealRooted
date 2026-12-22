module

public import RealRooted.Mathlib.Analysis.Complex.OpenMapping
import RealRooted.PartialSymmetrization

/-!
# Open mapping for bivariate multiaffine quotients

This file supplies the local nonconstancy input for the open-mapping step in
Borcea--Brändén, Part II, Lemma 1.4.
-/

public section

open Filter Metric Set
open scoped Topology

namespace RealRooted

/-- A nonzero cross determinant makes the bivariate quotient injective wherever
both denominators are nonzero. -/
theorem bivariateQuotient_ne_of_ne
    (a b c d z t : ℂ) (hcross : a * d ≠ b * c)
    (hdenz : c + d * z ≠ 0) (hdent : c + d * t ≠ 0) (hzt : z ≠ t) :
    (a + b * z) / (c + d * z) ≠
      (a + b * t) / (c + d * t) := by
  intro heq
  have hmul := (div_eq_div_iff hdenz hdent).mp heq
  have hzero : (a * d - b * c) * (t - z) = 0 := by linear_combination hmul
  exact (mul_ne_zero (sub_ne_zero.mpr hcross)
    (sub_ne_zero.mpr hzt.symm)) hzero

/-- Under the denominator half-plane hypothesis, a nonzero cross determinant
rules out local eventual constancy of the bivariate quotient. -/
theorem bivariateQuotient_not_eventually_constant
    (a b c d z : ℂ) (hcross : a * d ≠ b * c)
    (hcd : 0 < (c / d).im) (hz : 0 < z.im) :
    ¬∀ᶠ t in 𝓝 z,
      (a + b * t) / (c + d * t) = (a + b * z) / (c + d * z) := by
  intro hconst
  have hpos : ∀ᶠ t in 𝓝 z, 0 < t.im :=
    (Complex.continuous_im.tendsto z).eventually (lt_mem_nhds hz)
  obtain ⟨t, ⟨heq, ht⟩, htne⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (hconst.and hpos)).and
      (eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ))).exists
  exact bivariateQuotient_ne_of_ne a b c d z t hcross
    (add_mul_ne_zero_of_im_div_pos c d z hcd hz.le)
    (add_mul_ne_zero_of_im_div_pos c d t hcd ht.le) (Ne.symm htne) heq.symm

end RealRooted
