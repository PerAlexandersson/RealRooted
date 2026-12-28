module

public import RealRooted.IntervalPreservers.Main
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots

/-!
# Closedness of admissibility in coefficient space

We import the bounded-degree complex root-limit theorem from RealRooted
and apply it to the sufficiency direction of `t:sharp`, §4 of
the interval-preserver manuscript. Zero outputs are allowed throughout.
-/

open Polynomial Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Coefficientwise bounded-degree limits of admissible complex outputs are
admissible (`t:sharp`). We use actual complex roots, including at degree loss. -/
theorem Admissible.of_tendsto_coeff (J : Set ℝ) (hJ : IsCompact J)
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
    (hJ.image Complex.continuous_ofReal).isClosed
  have hroots (k : ℕ) (z : ℂ) (hz : z ∈ (P k).roots) : z ∈ Complex.ofReal '' J := by
    have hpne : P k ≠ 0 := (mem_roots'.mp hz).1
    exact (hadm k |>.resolve_left hpne) z ((mem_roots'.mp hz).2)
  intro z hz
  exact roots_mem_of_tendsto_eval_of_natDegree_le hclosed hdeg hroots heval z
    ((mem_roots hp).mpr hz)

/-- Admissibility remains true at any coefficient-space closure point of a
family of inputs (`t:sharp`, sufficiency of the closure condition). -/
theorem admissible_on_coefficient_closure (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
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
  exact Admissible.of_tendsto_coeff J hJ P (T p) D (fun k => hbound _) (hbound p)
    (fun k => hA _ (haA k)) hcoeff

/-- The coefficient-space closure condition is sufficient for a test
family to characterize all operators (`t:sharp`, forward construction). -/
theorem preservesExactDegree_of_test_closure (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (A : Set (degreeLT ℂ (n + 1)))
    (hA : ∀ p ∈ A, Admissible J (T p))
    (hclosure : ∀ i j m : ℕ, i + j + m = n → ∀ t ∈ Icc (0 : ℝ) 1,
      (degreeLTEquiv ℂ (n + 1))
        (truncate n (X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m)) ∈
          closure ((degreeLTEquiv ℂ (n + 1)) '' A)) :
    PreservesExactDegree n J T := by
  apply preservesExactDegree_of_tests n J hJ T
  intro i j m hsum t ht
  exact admissible_on_coefficient_closure n J hJ T A hA _ (hclosure i j m hsum t ht)

end

end

end RealRooted.IntervalPreservers
