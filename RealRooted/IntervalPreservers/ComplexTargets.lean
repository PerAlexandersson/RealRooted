module

public import RealRooted.IntervalPreservers.Main
public import RealRooted.IntervalPreservers.ComplexZeroOptimizer
public import RealRooted.IntervalPreservers.TwoValueProducts

/-!
# The two-value criterion for an arbitrary complex target

We keep the existing real-target predicates and add a separate target
predicate for `cor:twoValues`. No closedness or boundedness of the target
and no condition on the operator's rank or coefficients is needed.
-/

open Polynomial RealRooted Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Zero outputs or actual complex roots in an arbitrary complex set
(`cor:twoValues`). -/
@[expose] def ComplexAdmissible (J : Set ℂ) (p : ℂ[X]) : Prop :=
  p = 0 ∨ ∀ z : ℂ, p.IsRoot z → z ∈ J

/-- This predicate specializes exactly to the existing real-target API
(`cor:twoValues`). -/
theorem complexAdmissible_real_iff (J : Set ℝ) (p : ℂ[X]) :
    ComplexAdmissible (Complex.ofReal '' J) p ↔ Admissible J p := Iff.rfl

/-- Nonzero scalar removal for arbitrary complex targets (`cor:twoValues`). -/
theorem ComplexAdmissible.smul {J : Set ℂ} {p : ℂ[X]} (hp : ComplexAdmissible J p) (c : ℂ) :
    ComplexAdmissible J (c • p) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  rcases hp with hz | hr
  · exact Or.inl (by simp [hz])
  right
  intro z hz
  apply hr z
  have he : c * p.eval z = 0 := by simpa only [IsRoot.def, eval_smul, smul_eq_mul] using hz
  exact (mul_eq_zero.mp he).resolve_left hc

/-- Exact-degree preservation for an arbitrary complex target
(`cor:twoValues`). -/
@[expose] def ComplexPreservesExactDegree (n : ℕ) (J : Set ℂ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ p : degreeLT ℂ (n + 1), p.val.Monic → p.val.natDegree = n →
    (∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) →
    ComplexAdmissible J (T p)

/-- Tests with two possibly absent interior values (`cor:twoValues`). -/
@[expose] def ComplexTwoValueTests (n : ℕ) (J : Set ℂ) (T : ℂ[X] →ₗ[ℂ] ℂ[X]) : Prop :=
  ∀ a b i j : ℕ, a + b + i + j = n → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Icc (0 : ℝ) 1,
      ComplexAdmissible J (T (X ^ a * (X - 1) ^ b *
        (X - C (s : ℂ)) ^ i * (X - C (t : ℂ)) ^ j))

/-- Restrict the input of a bounded complex operator to real polynomials
without assuming its outputs are real (`lem:moveZero`). -/
@[expose] def realInputRestriction (n : ℕ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) : ℝ[X] →ₗ[ℝ] ℂ[X] :=
  ((extend n T).restrictScalars ℝ).comp complexify

/-- The two-value criterion on real inputs already allows genuinely
complex outputs and every complex target (`cor:twoValues`). -/
theorem complex_two_value_real_inputs (n : ℕ) (J : Set ℂ) (U : ℝ[X] →ₗ[ℝ] ℂ[X]) :
    (∀ p : ℝ[X], p.Monic → p.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) p →
      ComplexAdmissible J (U p)) ↔
    (∀ a b i j : ℕ, a + b + i + j = n → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1,
        ComplexAdmissible J (U (X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j))) := by
  constructor
  · intro h a b i j hsum s hs t ht
    exact h _ (twoValue_monic a b i j s t) ((twoValue_natDegree a b i j s t).trans hsum)
      (twoValue_rooted a b i j s t hs ht)
  · intro h p hpm hpd hpr
    by_cases hzero : U p = 0
    · exact Or.inl hzero
    right
    intro z hz
    obtain ⟨q, hqm, hqd, hqr, hqne, hqz, hqcard⟩ :=
      exists_complex_zero_two_interior n U p hpm hpd hpr z hzero hz
    obtain ⟨a, b, i, j, hsum, s, hs, t, ht, heq⟩ :=
      eq_twoValue_of_interior_card_le_two q hqr hqm hqcard
    have hadm : ComplexAdmissible J (U q) := by
      rw [heq]
      exact h a b i j (hsum.trans hqd) s hs t ht
    exact hadm.resolve_left hqne z hqz

/-- The full two-value theorem with a bounded complex-linear operator
and an arbitrary complex target, including the whole real axis
(`cor:twoValues`). -/
theorem complex_two_value_theorem (n : ℕ) (J : Set ℂ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) :
    ComplexPreservesExactDegree n J T ↔ ComplexTwoValueTests n J (extend n T) := by
  constructor
  · intro h a b i j hsum s hs t ht
    let q : ℝ[X] := X ^ a * (X - 1) ^ b * (X - C s) ^ i * (X - C t) ^ j
    have hqm : q.Monic := twoValue_monic a b i j s t
    have hqd : q.natDegree = n := (twoValue_natDegree a b i j s t).trans hsum
    have hqr := (admissible_complexify_iff (Icc (0 : ℝ) 1) q).mpr
      (Or.inr (twoValue_rooted a b i j s t hs ht))
    let p : degreeLT ℂ (n + 1) := ⟨complexify q, by
      rw [mem_degreeLT]
      change (q.map Complex.ofRealHom).degree < (n + 1 : ℕ)
      rw [degree_map_eq_of_injective Complex.ofRealHom.injective]
      exact degree_le_natDegree.trans_lt (by rw [hqd]; exact_mod_cast Nat.lt_succ_self n)⟩
    have hpm : (p : ℂ[X]).Monic := hqm.map Complex.ofRealHom
    have hpd : (p : ℂ[X]).natDegree = n := by
      change (q.map Complex.ofRealHom).natDegree = n
      rw [natDegree_map, hqd]
    have hout := h p hpm hpd (hqr.resolve_left hpm.ne_zero)
    have heq : complexify q = X ^ a * (X - 1) ^ b *
        (X - C (s : ℂ)) ^ i * (X - C (t : ℂ)) ^ j := by simp [q, complexify]
    rw [← heq]
    exact (extend_coe n T p).symm ▸ hout
  · intro h p hpm hpd hpr
    obtain ⟨q, hqm, hqr, heq⟩ :=
      (show Admissible (Icc (0 : ℝ) 1) p.val from Or.inr hpr).exists_real_monic hpm.ne_zero
    have hpq : p.val = complexify q := by
      simpa only [hpm.leadingCoeff, one_smul, complexify, LinearMap.coe_mk,
        AddHom.coe_mk] using heq
    have hqd : q.natDegree = n := by
      rw [hpq] at hpd
      change (q.map Complex.ofRealHom).natDegree = n at hpd
      simpa only [natDegree_map] using hpd
    have hreal : ∀ a b i j : ℕ, a + b + i + j = n → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Icc (0 : ℝ) 1, ComplexAdmissible J
          (realInputRestriction n T (X ^ a * (X - 1) ^ b *
            (X - C s) ^ i * (X - C t) ^ j)) := by
      intro a b i j hsum s hs t ht
      change ComplexAdmissible J (extend n T (complexify _))
      simpa [complexify] using h a b i j hsum s hs t ht
    have hout := (complex_two_value_real_inputs n J (realInputRestriction n T)).mpr hreal q
      hqm hqd hqr
    change ComplexAdmissible J (extend n T (complexify q)) at hout
    rwa [← hpq, extend_coe] at hout

end

end

end RealRooted.IntervalPreservers
