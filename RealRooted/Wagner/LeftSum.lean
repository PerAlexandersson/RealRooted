module

import RealRooted.WagnerRightSum
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Basic.PolynomialFacts

/-!
# Wagner (2): Common-left addition theorems

If h ≪ f and h ≪ g with positive leading coefficients, then h ≪ (f + g).
Includes SumCompatibleLeft for recursive n-summand assembly.
-/

public section

open Polynomial Filter

noncomputable section

namespace RealRooted

section

/-- Wagner (2): if `h` interlaces both `f` and `g`, and `f` and `g` have positive
leading coefficients, then `h` interlaces `f + g`.

Neither real-rootedness of `f + g` nor coprimeness of `f` and `g` is assumed.
The proof adjoins a root `r` to the right of all roots, applies Wagner (1) to
`f, g ≪ (X - r) h`, and removes the extra root again. -/
theorem StrictInterl.add_of_left {f g h : ℝ[X]}
    (hhf : StrictInterl h f) (hhg : StrictInterl h g)
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g) :
    StrictInterl h (f + g) := by
  wlog hh_pos : HasPosLeadingCoeff h generalizing h
  · have hn := hasPosLeadingCoeff_neg
      (lt_of_le_of_ne (not_lt.mp hh_pos) (mt leadingCoeff_eq_zero.mp hhf.1.1))
    have h1 : (-1 : ℝ) ≠ 0 := by norm_num
    simpa using (this (hhf.C_mul_left h1) (hhg.C_mul_left h1) (by simpa using hn)).C_mul_left h1
  obtain ⟨r, hr⟩ := exists_root_upper_bound (f * g)
  have hfg := mul_ne_zero hf_pos.ne_zero hg_pos.ne_zero
  have hf_le : ∀ s ∈ f.roots, s ≤ r := fun s hs => hr s (by simp [roots_mul hfg, hs])
  have hg_le : ∀ s ∈ g.roots, s ≤ r := fun s hs => hr s (by simp [roots_mul hfg, hs])
  have hh_le : ∀ s ∈ h.roots, s ≤ r := hhf.roots_le_of_right hf_le
  have hright : ∀ p : ℝ[X], StrictInterl h p → HasPosLeadingCoeff p →
      (∀ s ∈ p.roots, s ≤ r) → StrictInterl p ((X - C r) * h) := fun p hp hp_pos hp_le =>
    hp.natDegree_eq_or_eq_succ.elim
      (fun hd => hp.mul_X_sub_C_of_sameDegree_of_roots_le r hd.symm hh_pos hp_pos hh_le hp_le)
      fun hd => (strictInterl_iff_strictInterl_mul_X_sub_C_of_roots_le r hp.1.2 hp.2.1.2
        hh_pos hp_pos hh_le hp_le hd.symm).mp hp
  have hsum := StrictInterl.add_of_right_of_posLeadingCoeff (hright f hhf hf_pos hf_le)
    (hright g hhg hg_pos hg_le) hf_pos hg_pos
  have hsum_pos := (hf_pos.add_and_natDegree hg_pos).1
  have hsum_le := hsum.roots_le_of_right (roots_le_X_sub_C_mul hhf.1.2 hh_le)
  have hd := natDegree_mul (X_sub_C_ne_zero r) hhf.1.1
  rcases hsum.natDegree_eq_or_eq_succ with hdeg | hdeg
  · exact (strictInterl_iff_strictInterl_mul_X_sub_C_of_roots_le r hhf.1.2 hsum.1.2
      hh_pos hsum_pos hh_le hsum_le (by simp at hd; lia)).mpr hsum
  · exact hsum.of_mul_X_sub_C_of_sameDegree_of_roots_le (by simp at hd; lia) hh_pos
      hsum_pos hh_le hsum_le

/-- Recursive compatibility data for iterating Wagner (2) along a nonempty
list. Each new head term must be interlaced by the same left bound and have
positive leading coefficient; by `StrictInterl.add_of_left`, no real-rootedness
or coprimeness condition on the partial sums is needed. -/
inductive SumCompatibleLeft (h : ℝ[X]) : List ℝ[X] → Prop
  | singleton {p : ℝ[X]}
      (hstrictInterl : StrictInterl h p) (hpos : HasPosLeadingCoeff p) :
      SumCompatibleLeft h [p]
  | cons {p : ℝ[X]} {l : List ℝ[X]}
      (hstrictInterl : StrictInterl h p) (hpos : HasPosLeadingCoeff p)
      (hl : SumCompatibleLeft h l) :
      SumCompatibleLeft h (p :: l)

namespace SumCompatibleLeft

lemma hasPosLeadingCoeff_sum {h : ℝ[X]} :
    ∀ {l : List ℝ[X]}, SumCompatibleLeft h l → HasPosLeadingCoeff l.sum
  | _, singleton _ hpos => by simpa
  | _, @cons _ p l _ hpos hl => by
      have htail_pos : HasPosLeadingCoeff l.sum := hasPosLeadingCoeff_sum hl
      grind [hasPosLeadingCoeff_add_of_natDegree_lt_right,
        hasPosLeadingCoeff_add_of_same_natDegree, hasPosLeadingCoeff_add_of_natDegree_lt_left]

lemma toStrictInterl {h : ℝ[X]} :
    ∀ {l : List ℝ[X]}, SumCompatibleLeft h l → StrictInterl h l.sum
  | _, singleton hstrictInterl _ => by simpa
  | _, @cons _ p l hstrictInterl hpos hl =>
      StrictInterl.add_of_left hstrictInterl (toStrictInterl hl)
        hpos (hasPosLeadingCoeff_sum hl)

end SumCompatibleLeft

end
end RealRooted
