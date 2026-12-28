module

import RealRooted.IntervalPreservers.ProperTargetTheorem
public import RealRooted.IntervalPreservers.Sharpness
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots

/-!
# Closed proper targets in coefficient space

The root-limit argument needs closedness, not compactness. Combining it
with the proper-target theorem extends the closure criterion used by
`cor:rayMinimal`.
-/

open Polynomial Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Bounded-degree coefficient limits retain admissibility in any closed
real target, allowing degree loss (`thm:ray`, `cor:rayMinimal`). -/
theorem Admissible.of_tendsto_coeff_closed (J : Set ℝ) (hJ : IsClosed J)
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (D : ℕ)
    (hdeg : ∀ k, (P k).natDegree ≤ D) (hpdeg : p.natDegree ≤ D)
    (hadm : ∀ k, Admissible J (P k))
    (hlim : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    Admissible J p := by
  by_cases hp : p = 0
  · exact Or.inl hp
  right
  have heval (z : ℂ) : Tendsto (fun k => (P k).eval z) atTop (𝓝 (p.eval z)) := by
    have hexpand (q : ℂ[X]) (hq : q.natDegree ≤ D) :
        q.eval z = ∑ j ∈ Finset.range (D + 1), q.coeff j * z ^ j := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)]
      simp [eval_finsetSum]
    simp_rw [hexpand p hpdeg, fun k => hexpand (P k) (hdeg k)]
    exact tendsto_finsetSum _ (fun j _ => (hlim j).mul_const _)
  have hclosed : IsClosed (Complex.ofReal '' J) :=
    Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap J hJ
  have hroots (k : ℕ) (z : ℂ) (hz : z ∈ (P k).roots) : z ∈ Complex.ofReal '' J := by
    have hpne : P k ≠ 0 := (mem_roots'.mp hz).1
    exact (hadm k |>.resolve_left hpne) z ((mem_roots'.mp hz).2)
  intro z hz
  exact roots_mem_of_tendsto_eval_of_natDegree_le hclosed hdeg hroots heval z
    ((mem_roots hp).mpr hz)

/-- Admissibility on the coefficient closure for a closed target
(`cor:rayMinimal`). -/
theorem admissible_on_coefficient_closure_closed (n : ℕ) (J : Set ℝ) (hJ : IsClosed J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, Admissible J (T p)) (p : degreeLT ℂ (n + 1))
    (hp : (degreeLTEquiv ℂ (n + 1)) p ∈ closure ((degreeLTEquiv ℂ (n + 1)) '' A)) :
    Admissible J (T p) := by
  classical
  obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.mp hp
  have haA (k : ℕ) : (degreeLTEquiv ℂ (n + 1)).symm (a k) ∈ A := by
    obtain ⟨q, hq, heq⟩ := ha k
    simpa [← heq] using hq
  let P (k : ℕ) := T ((degreeLTEquiv ℂ (n + 1)).symm (a k))
  let D := (Finset.univ : Finset (Fin (n + 1))).sup
    (fun j => (T (endpointBasis n j)).natDegree)
  have hbound (q : degreeLT ℂ (n + 1)) : (T q).natDegree ≤ D := map_natDegree_le n T q
  have hcoeff (l : ℕ) : Tendsto (fun k => (P k).coeff l) atTop (𝓝 ((T p).coeff l)) := by
    have heq (q : degreeLT ℂ (n + 1)) : (T q).coeff l =
        ∑ j : Fin (n + 1), (degreeLTEquiv ℂ (n + 1) q) j *
          (T (degreeLT.basis ℂ (n + 1) j)).coeff l := by
      conv_lhs => rw [← (degreeLT.basis ℂ (n + 1)).sum_repr q]
      simp only [map_sum, map_smul, finsetSum_coeff,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, degreeLT.basis_repr]
      rfl
    have hex (k : ℕ) : (P k).coeff l = ∑ j : Fin (n + 1), a k j *
        (T (degreeLT.basis ℂ (n + 1) j)).coeff l := by
      dsimp only [P]
      rw [heq]
      simp only [LinearEquiv.apply_symm_apply]
    rw [heq p]
    have h := tendsto_finsetSum Finset.univ
      (fun j _ => ((tendsto_pi_nhds.mp halim) j).mul_const
        ((T (degreeLT.basis ℂ (n + 1) j)).coeff l))
    exact h.congr' (Eventually.of_forall fun k => (hex k).symm)
  exact Admissible.of_tendsto_coeff_closed J hJ P (T p) D (fun k => hbound _) (hbound p)
    (fun k => hA _ (haA k)) hcoeff

/-- The closure criterion for every closed proper real target
(`thm:minimal`, used by `cor:rayMinimal`). -/
theorem universal_iff_test_closure_closed (n : ℕ) (J : Set ℝ) (hJ : IsClosed J)
    (hproper : J ≠ Set.univ) (a b : ℝ) (hab : a < b) (hsegment : Icc a b ⊆ J)
    (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, p.val.Monic ∧ p.val.natDegree = n ∧
      ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    (∀ T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X],
      (∀ p ∈ A, Admissible J (T p)) → PreservesExactDegree n J T) ↔ TestsInClosure n A := by
  constructor
  · intro h
    by_contra hclosure
    obtain ⟨T, _, _, _, hpass, _, hbad⟩ :=
      exists_complex_separator n J a b hab hsegment A hA hclosure
    exact hbad (h (T.comp (degreeLT ℂ (n + 1)).subtype) hpass)
  · intro hclosure T hpass
    apply (complex_theorem_1_1_proper n J hproper T).mpr
    intro i j m hsum t ht
    exact admissible_on_coefficient_closure_closed n J hJ T A hpass _
      (hclosure i j m hsum t ht)

end

end

end RealRooted.IntervalPreservers
