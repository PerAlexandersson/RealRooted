module

public import RealRooted.IntervalPreservers.CompactSeparation
import TauCeti.Analysis.Polynomial.Monic.RootBound

/-!
# Uniform root bounds for compact monic output families

We import TauCeti's scale-invariant root bound and apply it to the
compression step in the proof of `t:sharp`, §4 of the interval-preserver manuscript.
-/

open Polynomial Set Finset RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Monic outputs of bounded degree over the root cube have a uniform
real-root bound (`t:sharp`, compression of the separator). -/
theorem exists_uniform_monic_root_bound (n d : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hmonic : ∀ u : Fin n → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) → (T (tupleInput u)).Monic)
    (hdeg : ∀ u : Fin n → ℝ, (T (tupleInput u)).natDegree ≤ d) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : Fin n → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) →
      ∀ x : ℝ, (T (tupleInput u)).IsRoot x → |x| ≤ R := by
  let F : (Fin n → ℝ) → ℝ := fun u => ∑ j : Fin (d + 1), ‖(T (tupleInput u)).coeff j‖
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro j _
    exact (continuous_map_tupleInput_coeff n j T).norm
  obtain ⟨v, hv, hmax⟩ := (isCompact_rootCube n).exists_isMaxOn
    ⟨(fun _ => 0), by simp⟩ hF.continuousOn
  have hFnn : 0 ≤ F v := sum_nonneg (fun _ _ => norm_nonneg _)
  let M := F v + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨2 * M, by linarith, fun u hu x hx => ?_⟩
  have hcoeff (k : ℕ) (hk : k < (T (tupleInput u)).natDegree) :
      ‖(T (tupleInput u)).coeff k‖ ≤ M ^ ((T (tupleInput u)).natDegree - k) := by
    have hkd : k < d + 1 := by have := hdeg u; lia
    have hle : ‖(T (tupleInput u)).coeff k‖ ≤ F u :=
      single_le_sum (f := fun j : Fin (d + 1) => ‖(T (tupleInput u)).coeff j‖)
        (fun j (_ : j ∈ Finset.univ) => norm_nonneg _)
        (mem_univ (⟨k, hkd⟩ : Fin (d + 1)))
    have hFuv : F u ≤ F v := hmax hu
    have hleM : ‖(T (tupleInput u)).coeff k‖ ≤ M :=
      hle.trans (hFuv.trans (le_add_of_nonneg_right zero_le_one))
    exact hleM.trans (le_self_pow₀ hM (by lia))
  simpa only [Real.norm_eq_abs] using hx.norm_le_two_mul (hmonic u hu) hcoeff

/-- A real-rooted polynomial with roots bounded by `R` is compressed into
`[0,1]` by `W=2R Y-R` (`t:sharp`). -/
theorem rooted_compressed {p : ℝ[X]} {R : ℝ} (hR : 0 < R) (hp : p ≠ 0)
    (hs : p.Splits) (hbound : ∀ x : ℝ, p.IsRoot x → |x| ≤ R) :
    IsRealRootedIn (Icc (0 : ℝ) 1) (p.comp (C (2 * R) * X + C (-R))) := by
  have hr : IsRealRootedIn (Icc (-R) R) p := by
    apply RealRooted.IsRealRootedIn.of_rootsIn hp hs
    intro x hx
    exact abs_le.mp (hbound x hx)
  have hcomp := hr.comp_C_mul_X_add_C (a := 2 * R) (-R) (by positivity)
  apply hcomp.mono
  intro x hx
  change -R ≤ 2 * R * x + -R ∧ 2 * R * x + -R ≤ R at hx
  constructor <;> nlinarith [hx.1, hx.2]

/-- An invertible real affine substitution cannot turn a nonsplitting
output into a splitting output (`t:sharp`). -/
theorem not_splits_comp_affine {p : ℝ[X]} (hp : ¬ p.Splits)
    (a b : ℝ) (ha : a ≠ 0) : ¬ (p.comp (C a * X + C b)).Splits := by
  intro hs
  have hback := hs.comp_of_natDegree_le_one
    (show (C a⁻¹ * X + C (-b / a) : ℝ[X]).natDegree ≤ 1 by compute_degree)
  have heq : (p.comp (C a * X + C b)).comp (C a⁻¹ * X + C (-b / a)) = p := by
    apply Polynomial.funext
    intro x
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    field_simp
    ring
  exact hp (heq ▸ hback)

end

end

end RealRooted.IntervalPreservers
