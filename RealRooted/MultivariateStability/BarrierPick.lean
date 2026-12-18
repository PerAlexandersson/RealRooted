module

public import RealRooted.MultivariateStability.Barrier
import RealRooted.HermiteBiehler.Basic
import RealRooted.LiebSokalPointwise
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The cross-coordinate barrier ratio is a Pick-type function

`MvRealStable.cross_coordinate_ratio_nonpos`: along a coordinate line above the roots of a real
stable polynomial, the ratio `(∂_i p) / p` has nonpositive imaginary part on the upper half-plane.
-/

public section

namespace RealRooted

noncomputable section

/-- Complex evaluation of a coordinate restriction is evaluation on its complex coordinate line. -/
private lemma eval_complexify_coordinateRestriction {m : ℕ} (z : Fin m → ℝ)
    (j : Fin m) (Q : MvPolynomial (Fin m) ℝ) (w : ℂ) :
    ((coordinateRestriction z j Q).map (algebraMap ℝ ℂ)).eval w =
      MvPolynomial.eval (fun k => if k = j then (z k : ℂ) + w else (z k : ℂ))
        (complexifyMv Q) := by
  dsimp [coordinateRestriction]
  rw [eval_complexify_realAffineLineRestriction]
  apply congrArg (fun f : Fin m → ℂ => MvPolynomial.eval f (complexifyMv Q))
  funext k
  by_cases hkj : k = j
  · subst k
    simp
  · simp [hkj]

/-- Imaginary parts of multivariate evaluation quotients converge away from a zero denominator. -/
private lemma tendsto_im_eval_div_eval {m : ℕ} (P Q : MvPolynomial (Fin m) ℂ)
    {U : ℕ → Fin m → ℂ} {U₀ : Fin m → ℂ}
    (hU : Filter.Tendsto U Filter.atTop (nhds U₀))
    (hden : MvPolynomial.eval U₀ Q ≠ 0) :
    Filter.Tendsto
      (fun n => (MvPolynomial.eval (U n) P / MvPolynomial.eval (U n) Q).im)
      Filter.atTop (nhds (MvPolynomial.eval U₀ P / MvPolynomial.eval U₀ Q).im) := by
  have hnum : Filter.Tendsto (fun n => MvPolynomial.eval (U n) P)
      Filter.atTop (nhds (MvPolynomial.eval U₀ P)) :=
    (MvPolynomial.continuous_eval P).continuousAt.tendsto.comp hU
  have hden' : Filter.Tendsto (fun n => MvPolynomial.eval (U n) Q)
      Filter.atTop (nhds (MvPolynomial.eval U₀ Q)) :=
    (MvPolynomial.continuous_eval Q).continuousAt.tendsto.comp hU
  exact Complex.continuous_im.continuousAt.tendsto.comp (hnum.div hden' hden)

/-- For `p` real stable and `z` above its roots, restrict `p` and `∂_i p` to the line `z + t e_j`
(`F` and `G`).  Then `F` has no zeros in the open upper half-plane and `Im (G / F) ≤ 0` there.
This is Lemma Q of the Pick-function route to the Marcus–Spielman–Srivastava barrier
convexity (issue #950); together with the Pick lemma it gives monotonicity and convexity of
`Φ_i` in `z_j`. -/
theorem MvRealStable.cross_coordinate_ratio_nonpos
    {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {z : Fin m → ℝ}
    (hstable : MvRealStable p) (habove : AboveRoots p z)
    (i j : Fin m) {w : ℂ} (hw : 0 < w.im) :
    let F := coordinateRestriction z j p
    let G := coordinateRestriction z j (MvPolynomial.pderiv i p)
    ((F.map (algebraMap ℝ ℂ)).eval w ≠ 0 ∧
      ((G.map (algebraMap ℝ ℂ)).eval w /
        (F.map (algebraMap ℝ ℂ)).eval w).im ≤ 0) := by
  dsimp only
  have hne : coordinateRestriction z j p ≠ 0 := by
    intro h
    have := coordinateRestriction_eval_pos_of_aboveRoots j habove 0 le_rfl
    simp [h] at this
  have hs := (hstable.orZero.coordinateRestriction_zero_or_splits z j).resolve_left hne
  have hw' := eval_complexify_ne_zero_of_splits_of_im_pos hs hne hw
  refine ⟨hw', ?_⟩
  let u : Fin m → ℂ := fun k => if k = j then (z k : ℂ) + w else (z k : ℂ)
  have hu : MvPolynomial.eval u (complexifyMv p) ≠ 0 := by
    rw [← eval_complexify_coordinateRestriction]
    exact hw'
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let U : ℕ → Fin m → ℂ := fun n k => u k + (ε n : ℂ) * Complex.I
  have hε : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : Filter.Tendsto U Filter.atTop (nhds u) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    simpa [U] using
      (((Complex.continuous_ofReal.tendsto 0).comp hε).mul_const Complex.I).const_add (u k)
  rw [eval_complexify_coordinateRestriction, eval_complexify_coordinateRestriction,
    show complexifyMv (MvPolynomial.pderiv i p) = MvPolynomial.pderiv i (complexifyMv p)
      from MvPolynomial.pderiv_map.symm]
  refine le_of_tendsto (tendsto_im_eval_div_eval _ _ hU hu) (Filter.Eventually.of_forall ?_)
  intro n
  apply hstable.eval_pderiv_div_eval_im_nonpos i (U n)
  intro k
  have hk : 0 ≤ (u k).im := by by_cases h : k = j <;> simp [u, h, hw.le]
  have hpos : 0 < ε n := by unfold ε; positivity
  simpa [U] using add_pos_of_nonneg_of_pos hk hpos

/-- Every root of the cross-coordinate denominator lies strictly below any
nonnegative evaluation parameter. -/
theorem coordinateRestriction_roots_lt_of_aboveRoots
    {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {z : Fin m → ℝ}
    (habove : AboveRoots p z) (j : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    ∀ r ∈ (coordinateRestriction z j p).roots, r < t := by
  intro r hr
  exact lt_of_lt_of_le (coordinateRestriction_roots_lt_zero_of_aboveRoots j habove r hr) ht

end

end RealRooted
