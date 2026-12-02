module

public import RealRooted.Mesh.Basic
public import RealRooted.NarayanaTransformation.Basis
import RealRooted.NarayanaTransformation.Rising
import RealRooted.Linear

/-!
# Separation of the rising-factorial transform

We expose the translate-interlacing invariant needed by the inverse-average theorem
of issue #2681. The factor step is the existing Su--Yang--Zhang recurrence theorem;
the invariant was previously available only in a private proof of PF preservation.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

/-- Every rising-factorial basis polynomial is monic, for every real step. -/
theorem monic_risingFactorialPolynomial (h : ℝ) (n : ℕ) :
    (risingFactorialPolynomial h n).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_add_C ((i : ℝ) * h)

/-- Every rising-factorial basis polynomial has degree equal to its index. -/
theorem natDegree_risingFactorialPolynomial (h : ℝ) (n : ℕ) :
    (risingFactorialPolynomial h n).natDegree = n := by
  induction n with
  | zero => simp [risingFactorialPolynomial]
  | succ n ih =>
    rw [risingFactorialPolynomial_succ_mul,
      natDegree_mul (monic_risingFactorialPolynomial h n).ne_zero
        (X_add_C_ne_zero _), ih, natDegree_X_add_C]

/-- The nonzero PF rising-factorial image interlaces its translation by the step. -/
theorem strictInterl_risingFactorial_shift {h : ℝ} (hh : 0 < h) {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hp0 : p ≠ 0) :
    let q := basisTransform (risingFactorialPolynomial h) p
    StrictInterl (q.comp (X + C h)) q := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn0 : n = 0
    · have hpC := eq_C_of_natDegree_eq_zero (hn.trans hn0)
      rw [hpC] at hp hp0 ⊢
      simpa [risingFactorialPolynomial] using
        StrictInterl.refl hp0 (hp.ne_zero_and_splits hp0).2
    · obtain ⟨r, q, hr, hpq, hqpf, hqdeg⟩ :=
        hp.exists_X_sub_C_factor_of_pos_natDegree (by lia)
      have hq0 : q ≠ 0 := by
        intro hq
        exact hp0 (by rw [hpq, hq, mul_zero])
      have hshift := ih q.natDegree (by lia) hqpf hq0 rfl
      have hqimage := generalizedRisingFactorialPreservesPF hh hqpf
      have hstep := (risingFactorialStep_pf_shiftStrictInterl hh.le
        (neg_nonneg.mpr hr) hqimage hshift).2
      have hpq' : p = (X + C (-r)) * q := by simpa [sub_eq_add_neg] using hpq
      simpa only [hpq', basisTransform_risingFactorial_mul_X_add_C] using hstep

/-- The rising-factorial transform of every PF polynomial has mesh at least its positive
step. This includes the zero polynomial and constants. -/
theorem meshGE_risingFactorialTransform {h : ℝ} (hh : 0 < h) {p : ℝ[X]}
    (hp : IsPFPolynomial p) :
    (basisTransform (risingFactorialPolynomial h) p).MeshGE h := by
  by_cases hp0 : p = 0
  · simp only [hp0, basisTransform_zero]
    exact ⟨by simp, hh.le, by simp⟩
  · apply (Polynomial.MeshGE.iff_interl_comp_sub hh).mpr
    have ht := (strictInterl_risingFactorial_shift hh hp hp0).toInterl.comp_X_add_C (-h)
    simpa only [comp_assoc, add_comp, X_comp, C_comp, add_assoc, ← C_add,
      neg_add_cancel, C_0, add_zero, comp_X, C_neg, sub_eq_add_neg] using ht

end RealRooted.PositiveInverseAverage
