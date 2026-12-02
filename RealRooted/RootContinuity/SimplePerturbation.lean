module

public import RealRooted.SimpleRoots
public import Mathlib.Topology.Compactness.Compact
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic

/-!
# Uniform persistence of simple real-rootedness

A bounded-degree real polynomial family with continuous coefficients remains split near a
simple split member of maximal degree. Compactness makes the neighborhood uniform in an
additional parameter. This supplies the uniform perturbation step requested in the
unpublished manuscript [RealRooted #2376](https://github.com/PerAlexandersson/RealRooted/issues/2376).
-/

public section

open Polynomial Filter Topology Set

namespace RealRooted

private theorem exists_contDiffAt_root {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : E → ℝ[X]) {t : E} {r : ℝ}
    (hF : ContDiffAt ℝ 1 (fun z : E × ℝ => (p z.1).eval z.2) (t, r))
    (hr : (p t).IsRoot r) (hd : (p t).derivative.eval r ≠ 0) :
    ∃ ξ : E → ℝ, ContinuousAt ξ t ∧ ξ t = r ∧
      ∀ᶠ u in 𝓝 t, (p u).IsRoot (ξ u) := by
  let F : E × ℝ → ℝ := fun z => (p z.1).eval z.2
  let A : ℝ →L[ℝ] ℝ := fderiv ℝ F (t, r) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hfull : HasFDerivAt F (fderiv ℝ F (t, r)) (t, r) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hA : A = ContinuousLinearMap.toSpanSingleton ℝ ((p t).derivative.eval r) := by
    apply HasFDerivAt.unique
    · exact hfull.comp r (hasFDerivAt_prodMk_right t r)
    · exact (p t).hasFDerivAt r
  have hAinv : A.IsInvertible := by
    rw [hA]
    exact ContinuousLinearMap.toSpanSingleton_isInvertible hd
  refine ⟨hF.implicitFunction (by simp) hAinv,
    (hF.contDiffAt_implicitFunction (by simp) hAinv).continuousAt,
    hF.implicitFunction_apply_self (by simp) hAinv, ?_⟩
  filter_upwards [hF.eventually_apply_implicitFunction (by simp) hAinv] with u hu
  change F (u, hF.implicitFunction (by simp) hAinv u) = 0
  exact hu.trans hr

private theorem eventually_splits_of_smooth_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : E → ℝ[X]) {t : E} {d : ℕ}
    (hdegree : ∀ᶠ u in 𝓝 t, (p u).natDegree ≤ d) (hbase : (p t).natDegree = d)
    (hs : (p t).Splits) (hsimple : HasSimpleRoots (p t))
    (hsmooth : ∀ x, (p t).IsRoot x →
      ContDiffAt ℝ 1 (fun z : E × ℝ => (p z.1).eval z.2) (t, x)) :
    ∀ᶠ u in 𝓝 t, (p u).Splits := by
  classical
  let I := (p t).roots.toFinset
  have hroot (i : I) : (p t).IsRoot i :=
    (mem_roots hsimple.ne_zero).mp (Multiset.mem_toFinset.mp i.2)
  choose ξ hcont hvalue hroots using fun i : I =>
    exists_contDiffAt_root p (hsmooth i (hroot i)) (hroot i)
      (hsimple.eval_derivative_ne_zero (hroot i))
  have hdistinct : ∀ᶠ u in 𝓝 t, Function.Injective (fun i : I => ξ i u) := by
    have hne : ∀ i j : I, ∀ᶠ u in 𝓝 t, i ≠ j → ξ i u ≠ ξ j u := by
      intro i j
      by_cases hij : i = j
      · exact .of_forall fun _ h => (h hij).elim
      · have hb : ξ i t ≠ ξ j t := by
          rw [hvalue, hvalue]
          exact fun h => hij (Subtype.ext h)
        have hsub : ξ i t - ξ j t ≠ 0 := sub_ne_zero.mpr hb
        exact (((hcont i).sub (hcont j)).eventually_ne hsub).mono
          fun _ hu _ => sub_ne_zero.mp hu
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hne i)]
      with u hu
    intro i j hij
    by_contra hne
    exact hu i j hne hij
  have hcard : Fintype.card I = d := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hsimple.roots_nodup,
      ← hs.natDegree_eq_card_roots, hbase]
  filter_upwards [hdegree, hdistinct, Filter.eventually_all.mpr hroots] with u hdeg hinj hroots
  apply Polynomial.splits_of_finset_roots_of_natDegree_le_card
    (s := Finset.univ.image fun i : I => ξ i u)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hroots i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
    exact hdeg

/-- Bounded-degree coefficientwise continuous perturbations of a simple split polynomial
remain split, provided the base polynomial has the full allowed degree. -/
theorem eventually_splits_of_continuous_coeff {T : Type*} [TopologicalSpace T]
    (p : T → ℝ[X]) {t : T} {d : ℕ}
    (hdegree : ∀ᶠ u in 𝓝 t, (p u).natDegree ≤ d) (hbase : (p t).natDegree = d)
    (hs : (p t).Splits) (hsimple : HasSimpleRoots (p t))
    (hcoeff : ∀ k, ContinuousAt (fun u => (p u).coeff k) t) :
    ∀ᶠ u in 𝓝 t, (p u).Splits := by
  classical
  let q : (Fin (d + 1) → ℝ) → ℝ[X] := fun v => ∑ i, C (v i) * X ^ (i : ℕ)
  let v : T → Fin (d + 1) → ℝ := fun u i => (p u).coeff i
  have hrepr (u : T) (hu : (p u).natDegree ≤ d) : q (v u) = p u := by
    dsimp only [q, v]
    calc
      _ = ∑ i ∈ Finset.range (d + 1), C ((p u).coeff i) * X ^ i :=
        Fin.sum_univ_eq_sum_range (fun i => C ((p u).coeff i) * X ^ i) (d + 1)
      _ = p u := ((p u).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hu)).symm
  have hqdeg (w : Fin (d + 1) → ℝ) : (q w).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ i.2)
  have hq0 := hrepr t hbase.le
  have hevent : ∀ᶠ w in 𝓝 (v t), (q w).Splits := by
    apply eventually_splits_of_smooth_eval q (.of_forall hqdeg)
      (by rw [hq0]; exact hbase) (by rw [hq0]; exact hs) (by rw [hq0]; exact hsimple)
    intro x _
    dsimp only [q]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    fun_prop
  have hv : ContinuousAt v t := continuousAt_pi.mpr fun i => hcoeff i
  filter_upwards [hdegree, hv.tendsto.eventually hevent] with u hdeg hu
  rwa [hrepr u hdeg] at hu

/-- Compactness makes persistence of simple real-rootedness uniform in an auxiliary
parameter. The parameter set need not be connected, and the limit may vary over it. -/
theorem eventually_forall_splits_of_isCompact {T : Type*} [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) (p : ℝ × T → ℝ[X]) {d : ℕ}
    (hdegree : ∀ u, (p u).natDegree ≤ d)
    (hbase : ∀ k ∈ K, (p (0, k)).natDegree = d)
    (hs : ∀ k ∈ K, (p (0, k)).Splits)
    (hsimple : ∀ k ∈ K, HasSimpleRoots (p (0, k)))
    (hcoeff : ∀ k ∈ K, ∀ i, ContinuousAt (fun u => (p u).coeff i) (0, k)) :
    ∀ᶠ β in 𝓝 (0 : ℝ), ∀ k ∈ K, (p (β, k)).Splits := by
  let S : Set (ℝ × T) := {u | (p u).Splits}
  have hnear (k : T) (hk : k ∈ K) : S ∈ 𝓝 (0, k) :=
    eventually_splits_of_continuous_coeff p (.of_forall hdegree) (hbase k hk)
      (hs k hk) (hsimple k hk) (hcoeff k hk)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨β, k⟩ ⟨hβ, hk⟩
    have hβ0 : β = 0 := mem_singleton_iff.mp hβ
    subst β
    exact mem_interior_iff_mem_nhds.mpr (hnear k hk)
  obtain ⟨U, V, hU, _, h0, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  filter_upwards [hU.mem_nhds (h0 (mem_singleton 0))] with β hβ
  intro k hk
  exact (interior_subset (s := S)) (hUV ⟨hβ, hKV hk⟩)

end RealRooted
