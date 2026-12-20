module

public import RealRooted.NarayanaTransformation.Falling
public import RealRooted.NarayanaTransformation.Basis

/-!
# Rising-factorial transform preservation.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted

private theorem generalizedRisingFactorialPreservesPF_shiftStrictInterl {μ : ℝ}
    (hμ : 0 < μ) :
    ∀ n (p : ℝ[X]), p.natDegree = n → p ≠ 0 → IsPFPolynomial p →
      let q := basisTransform (risingFactorialPolynomial μ) p
      IsPFPolynomial q ∧ StrictInterl (q.comp (X + C μ)) q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro p hpdeg hp0 hp
      by_cases hn0 : n = 0
      · obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero (by lia)⟩
        have h : basisTransform (risingFactorialPolynomial μ) (C c) = C c := by
          simp [risingFactorialPolynomial]
        simp only [h, C_comp]
        exact ⟨hp, StrictInterl.refl hp0 (hp.ne_zero_and_splits hp0).2⟩
      · obtain ⟨u, q, hu, hfactor, hq, hqdeg⟩ :=
          hp.exists_X_sub_C_factor_of_pos_natDegree (by lia)
        obtain ⟨h1, h2⟩ := ih q.natDegree (by lia) q rfl
          (right_ne_zero_of_mul (hfactor ▸ hp0)) hq
        rw [show p = (X + C (-u)) * q by simpa [sub_eq_add_neg] using hfactor,
          basisTransform_risingFactorial_mul_X_add_C]
        exact risingFactorialStep_pf_shiftStrictInterl hμ.le (neg_nonneg.mpr hu) h1 h2

/-- Su--Yang--Zhang generalized rising-factorial transform preserves PF polynomials. -/
theorem generalizedRisingFactorialPreservesPF :
    ∀ {μ : ℝ}, 0 < μ → ∀ {p : ℝ[X]},
      IsPFPolynomial p → IsPFPolynomial (basisTransform (risingFactorialPolynomial μ) p) := by
  intro μ hμ p hp
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using IsPFPolynomial.zero
  · exact (generalizedRisingFactorialPreservesPF_shiftStrictInterl hμ p.natDegree p rfl
      hp0 hp).1


end RealRooted

open Polynomial

namespace RealRooted

/-- For `μ > 0`, the generalized rising-factorial transform preserves PF polynomials. -/
theorem IsPFPolynomial.basisTransform_risingFactorial {μ : ℝ} (hμ : 0 < μ) {p : ℝ[X]}
    (hp : IsPFPolynomial p) :
    IsPFPolynomial (basisTransform (risingFactorialPolynomial μ) p) :=
  generalizedRisingFactorialPreservesPF hμ hp

end RealRooted
