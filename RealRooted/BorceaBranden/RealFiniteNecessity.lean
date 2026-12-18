module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
public import RealRooted.BorceaBranden.RealHKOConverse
public import RealRooted.BorceaBranden.RealFiniteClassification

@[expose] public section

noncomputable section

namespace RealRooted
namespace BorceaBranden

private theorem eq_zero_of_range_stableOrZero_of_eval_eq_zero
    {D σ : Type*} [AddCommMonoid D] [Module ℝ D]
    (T : D →ₗ[ℝ] MvPolynomial σ ℝ)
    (hT : ∀ f, MvRealStableOrZero (T f))
    (z : σ → ℂ) (hz : ∀ i, 0 < (z i).im)
    (f : D) (heval : MvPolynomial.eval z (complexifyMv (T f)) = 0) :
    T f = 0 := by
  rcases hT f with hzero | hstable
  · exact hzero
  · exact (hstable z hz heval).elim

private def evalComplexifyLinear
    {D σ : Type*} [AddCommMonoid D] [Module ℝ D]
    (T : D →ₗ[ℝ] MvPolynomial σ ℝ) (z : σ → ℂ) : D →ₗ[ℝ] ℂ where
  toFun f := MvPolynomial.eval z (complexifyMv (T f))
  map_add' f g := by simp [complexifyMv]
  map_smul' c f := by
    simp [complexifyMv, MvPolynomial.smul_eq_C_mul]

private def ratioReLinear
    {D : Type*} [AddCommMonoid D] [Module ℝ D]
    (e : D →ₗ[ℝ] ℂ) (a : ℂ) : D →ₗ[ℝ] ℝ where
  toFun f := ((e f) / a).re
  map_add' f g := by simp [add_div]
  map_smul' c f := by
    simp only [map_smul, Complex.real_smul]
    rw [mul_div_assoc]
    simp

private def ratioImLinear
    {D : Type*} [AddCommMonoid D] [Module ℝ D]
    (e : D →ₗ[ℝ] ℂ) (a : ℂ) : D →ₗ[ℝ] ℝ where
  toFun f := ((e f) / a).im
  map_add' f g := by simp [add_div]
  map_smul' c f := by
    simp only [map_smul, Complex.real_smul]
    rw [mul_div_assoc]
    simp

private theorem eq_of_div_re_im
    {x a : ℂ} (ha : a ≠ 0) {r s : ℝ}
    (hre : (x / a).re = r) (him : (x / a).im = s) :
    x = (r + s * Complex.I) * a := by
  have hratio : x / a = (r : ℂ) + (s : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  exact (div_eq_iff ha).mp hratio

/-- A real linear map has a rank-at-most-two representation whose entire
range pencil is real stable or zero. -/
def HasStableRankTwoRangeRepresentation
    {D σ : Type*} [AddCommMonoid D] [Module ℝ D]
    (T : D →ₗ[ℝ] MvPolynomial σ ℝ) : Prop :=
  ∃ (α β : D →ₗ[ℝ] ℝ) (P Q : MvPolynomial σ ℝ),
    AllComboMvRealStableOrZero P Q ∧
      ∀ f, T f = (α f) • P + (β f) • Q

/-- Borcea--Brändén, arXiv:0809.0401, Lemma 3.2(i), for an arbitrary real
module domain. -/
theorem hasStableRankTwoRangeRepresentation_of_forall_realStableOrZero
    {D σ : Type*} [AddCommGroup D] [Module ℝ D]
    (T : D →ₗ[ℝ] MvPolynomial σ ℝ)
    (hT : ∀ f, MvRealStableOrZero (T f)) :
    HasStableRankTwoRangeRepresentation T := by
  let z : σ → ℂ := fun _ => Complex.I
  have hz : ∀ i, 0 < (z i).im := by simp [z]
  let e := evalComplexifyLinear T z
  have represent (p q : D) (α β : D →ₗ[ℝ] ℝ)
      (he : ∀ f, e f = (α f : ℂ) * e p + (β f : ℂ) * e q) :
      HasStableRankTwoRangeRepresentation T := by
    refine ⟨α, β, T p, T q, ?_, ?_⟩
    · intro c d
      simpa [MvPolynomial.smul_eq_C_mul] using hT (c • p + d • q)
    · intro f
      have h : e (f - (α f • p + β f • q)) = 0 := by
        rw [map_sub, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, he f,
          sub_self]
      have hzero := eq_zero_of_range_stableOrZero_of_eval_eq_zero T hT z hz _ h
      simpa [sub_eq_zero] using hzero
  by_cases hzero : ∀ f, e f = 0
  · exact represent 0 0 0 0 (by simp [hzero])
  obtain ⟨p, hp⟩ := not_forall.mp hzero
  let a := e p
  have ha : a ≠ 0 := hp
  by_cases hone : ∀ f, (e f / a).im = 0
  · apply represent p 0 (ratioReLinear e a) 0
    intro f
    simpa [ratioReLinear, a] using eq_of_div_re_im ha rfl (hone f)
  obtain ⟨q, hq⟩ := not_forall.mp hone
  let d := (e q / a).im
  have hd : d ≠ 0 := hq
  let β := d⁻¹ • ratioImLinear e a
  let α := ratioReLinear e a - (e q / a).re • β
  apply represent p q α β
  intro f
  have hβ : β f = (e f / a).im / d := by simp [β, ratioImLinear, div_eq_mul_inv, mul_comm]
  have hα : α f = (e f / a).re - β f * (e q / a).re := by simp [α, ratioReLinear, mul_comm]
  have hratio : e f / a = (α f : ℂ) + (β f : ℂ) * (e q / a) := by
    apply Complex.ext
    · simp [hα]
    · simp [hβ, d, hd]
  change e f = (α f : ℂ) * a + _
  rw [(div_eq_iff ha).mp hratio]
  field_simp [ha]

/-- The range-rigidity implication in Borcea--Branden, arXiv:0809.0401,
Lemma 3.2(i): if every value of a real linear operator is real stable or zero,
then its range has the stable rank-at-most-two representation. -/
theorem hasStableRankTwoRepresentation_of_forall_realStableOrZero
    {σ : Type*} {κ : σ → ℕ}
    {T : MvPolynomial.degreeOfLE σ ℝ κ →ₗ[ℝ] MvPolynomial σ ℝ}
    (hT : ∀ f, MvRealStableOrZero (T f)) :
    HasStableRankTwoRepresentation κ T := by
  exact hasStableRankTwoRangeRepresentation_of_forall_realStableOrZero T hT

end BorceaBranden
end RealRooted
