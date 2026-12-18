module

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Perfect
import RealRooted.MultivariateStability.BarrierCross
import RealRooted.MultivariateStability.PickRatio
public import RealRooted.MultivariateStability.Barrier

/-!
# The MSS barrier update lemma

Marcus–Spielman–Srivastava, *Interlacing families II*, Lemma 5.11: if `p` is real stable, `z` is
above its roots, `δ > 0` and `Φ_j p z ≤ 1 − 1/δ`, then `z + δ e_j` is above the roots of
`p − ∂_j p` (`aboveRoots_sub_pderiv_of_barrier_le`) and no barrier increases:
`Φ_i (p − ∂_j p) (z + δ e_j) ≤ Φ_i p z` (`barrier_sub_pderiv_le_of_barrier_le`).  The proof uses
the monotonicity and convexity of the barriers along coordinate lines (`BarrierCross`).
-/

public section

namespace RealRooted

noncomputable section

open scoped BigOperators

private theorem aboveRoots_add_nonneg {m : ℕ} {p : MvPolynomial (Fin m) ℝ}
    {z w : Fin m → ℝ} (hp : AboveRoots p z) (hw : ∀ i, 0 ≤ w i) :
    AboveRoots p (z + w) := by
  intro v hv
  simpa only [Pi.add_apply, add_assoc] using hp (w + v) (fun i => add_nonneg (hw i) (hv i))

private theorem barrier_le_of_nonneg {m : ℕ} {p : MvPolynomial (Fin m) ℝ}
    {z w : Fin m → ℝ} (hstable : MvRealStable p) (habove : AboveRoots p z)
    (i : Fin m) (hw : ∀ k, 0 ≤ w k) :
    barrier i p (z + w) ≤ barrier i p z := by
  classical
  have haux : ∀ (s : Finset (Fin m)),
      barrier i p (z + (∑ k ∈ s, w k • Function.update (0 : Fin m → ℝ) k 1)) ≤
        barrier i p z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hs_nonneg : ∀ k, 0 ≤ ∑ j ∈ s, w j • Function.update
            (0 : Fin m → ℝ) j 1 k := by
          intro k
          apply Finset.sum_nonneg
          intro j hj
          apply smul_nonneg (hw j)
          by_cases hkj : k = j
          · subst k
            simp
          · simp [Function.update, hkj]
        have habove_s := aboveRoots_add_nonneg habove hs_nonneg
        have hstep := barrierLine_le_of_nonneg hstable habove_s i a (hw a)
        have hs_sum : (∑ k ∈ s, w k • Function.update (0 : Fin m → ℝ) k 1) =
            fun i => ∑ k ∈ s, w k • Function.update (0 : Fin m → ℝ) k 1 i := by
          funext k
          simp only [Finset.sum_apply, Pi.smul_apply]
        rw [hs_sum] at ih
        rw [Finset.sum_insert ha, hs_sum]
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, add_assoc, add_comm,
          add_left_comm] using hstep.trans ih
  have hsum : (∑ k : Fin m, w k • Function.update (0 : Fin m → ℝ) k 1) = w := by
    funext k
    simp [Finset.sum_apply, Function.update_apply]
  simpa only [hsum] using haux Finset.univ

private theorem eval_derivative_coordinateRestriction_at {m : ℕ}
    (z : Fin m → ℝ) (i : Fin m) (p : MvPolynomial (Fin m) ℝ) (t : ℝ) :
    (coordinateRestriction z i p).derivative.eval t =
      MvPolynomial.eval (Function.update z i (z i + t)) (MvPolynomial.pderiv i p) := by
  have hder := congrArg (fun q : Polynomial ℝ => q.eval t)
    (show (coordinateRestriction z i p).derivative =
      realAffineLineRestriction z (Function.update (0 : Fin m → ℝ) i 1)
        (MvPolynomial.pderiv i p) by
      unfold coordinateRestriction
      let phi : MvPolynomial (Fin m) ℝ →+* Polynomial ℝ :=
        MvPolynomial.eval₂Hom Polynomial.C
          (fun j => Polynomial.C (z j) +
            Polynomial.C (Function.update (0 : Fin m → ℝ) i 1 j) * Polynomial.X)
      change (phi p).derivative = phi (MvPolynomial.pderiv i p)
      induction p using MvPolynomial.induction_on with
      | C c => simp [phi]
      | add p q hp hq =>
          simpa only [map_add, MvPolynomial.eval₂_add, Polynomial.derivative_add] using
            congrArg₂ (· + ·) hp hq
      | mul_X p j hp =>
          by_cases hji : j = i
          · subst j
            have hphiX : phi (MvPolynomial.X i) = Polynomial.C (z i) + Polynomial.X := by simp [phi]
            rw [MvPolynomial.pderiv_mul]
            simp only [map_mul, map_add, Polynomial.derivative_mul, hp]
            rw [hphiX, MvPolynomial.pderiv_X_self, map_one, Polynomial.derivative_add,
              Polynomial.derivative_C, Polynomial.derivative_X]
            ring
          · have hphiX : phi (MvPolynomial.X j) = Polynomial.C (z j) := by simp [phi, hji]
            rw [MvPolynomial.pderiv_mul]
            simp only [map_mul, map_add, Polynomial.derivative_mul, hp]
            rw [hphiX, MvPolynomial.pderiv_X_of_ne hji, map_zero,
              Polynomial.derivative_C])
  rw [hder, eval_realAffineLineRestriction]
  apply congrArg (fun f : Fin m → ℝ => MvPolynomial.eval f (MvPolynomial.pderiv i p))
  funext j
  by_cases hji : j = i <;> simp_all

private theorem barrierLine_ratio {m : ℕ} (i j : Fin m)
    (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    barrierLine i j p z = fun t =>
      (coordinateRestriction z j (MvPolynomial.pderiv i p)).eval t /
        (coordinateRestriction z j p).eval t := by
  funext t
  unfold barrierLine barrier
  rw [eval_coordinateRestriction, eval_coordinateRestriction]
  congr 1 <;>
    apply congrArg (fun f : Fin m → ℝ => MvPolynomial.eval f _) <;> funext k <;>
    by_cases hkj : k = j <;> simp_all

/-- The MSS update point lies above the roots after one derivative subtraction. -/
theorem aboveRoots_sub_pderiv_of_barrier_le {m : ℕ}
    {p : MvPolynomial (Fin m) ℝ} {z : Fin m → ℝ} {δ : ℝ} {j : Fin m}
    (hstable : MvRealStable p) (habove : AboveRoots p z) (hδ : 0 < δ)
    (hbarrier : barrier j p z ≤ 1 - 1 / δ) :
    AboveRoots (p - MvPolynomial.pderiv j p)
      (z + δ • Function.update (0 : Fin m → ℝ) j 1) := by
  intro v hv
  let w := z + v
  have hw : AboveRoots p w := aboveRoots_add_nonneg habove hv
  have hbarrier_w : barrier j p w < 1 := by
    have hle := barrier_le_of_nonneg hstable habove j hv
    calc
      barrier j p w ≤ barrier j p z := hle
      _ ≤ 1 - 1 / δ := hbarrier
      _ < 1 := by nlinarith [one_div_pos.mpr hδ]
  let q := coordinateRestriction w j p
  have hqpos : ∀ t, 0 ≤ t → 0 < q.eval t := by
    exact fun t ht => coordinateRestriction_eval_pos_of_aboveRoots j hw t ht
  have hqroots : ∀ r ∈ q.roots, r < 0 := coordinateRestriction_roots_lt_zero_of_aboveRoots j hw
  have hqsplit : q.Splits := by
    rcases hstable.orZero.coordinateRestriction_zero_or_splits w j with hzero | hsplits
    · have := hqpos 0 (by positivity)
      simp_all [q]
    · exact hsplits
  have hqbarrier : univariateBarrier q 0 < 1 := by rwa [← barrier_eq_coordinateRestriction w j p]
  have hpositive := sub_derivative_eval_pos_of_univariateBarrier_lt_one
    hqsplit hqpos hqroots hqbarrier (δ) hδ.le
  have hpoly : coordinateRestriction w j (p - MvPolynomial.pderiv j p) = q - q.derivative := by
    apply Polynomial.funext
    intro t
    simp only [q, eval_coordinateRestriction, MvPolynomial.eval_sub, Polynomial.eval_sub]
    rw [eval_derivative_coordinateRestriction_at]
  rw [← hpoly] at hpositive
  have heval : (coordinateRestriction w j (p - MvPolynomial.pderiv j p)).eval δ =
      MvPolynomial.eval (w + δ • Function.update (0 : Fin m → ℝ) j 1)
        (p - MvPolynomial.pderiv j p) := by
    rw [eval_coordinateRestriction]
    apply congrArg (fun f : Fin m → ℝ =>
      MvPolynomial.eval f (p - MvPolynomial.pderiv j p))
    funext k
    by_cases hkj : k = j <;> simp_all [w, Function.update, add_comm]
  have hpoint : z + δ • Function.update (0 : Fin m → ℝ) j 1 + v =
      w + δ • Function.update (0 : Fin m → ℝ) j 1 := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply]
    dsimp [w]
    ring
  rwa [hpoint, ← heval]

/-- The MSS barrier does not increase under one derivative update. -/
theorem barrier_sub_pderiv_le_of_barrier_le {m : ℕ}
    {p : MvPolynomial (Fin m) ℝ} {z : Fin m → ℝ} {δ : ℝ} {i j : Fin m}
    (hstable : MvRealStable p) (habove : AboveRoots p z) (hδ : 0 < δ)
    (hbarrier : barrier j p z ≤ 1 - 1 / δ) :
    barrier i (p - MvPolynomial.pderiv j p)
        (z + δ • Function.update (0 : Fin m → ℝ) j 1) ≤ barrier i p z := by
  let y := z + δ • Function.update (0 : Fin m → ℝ) j 1
  have hpoint : Function.update z j (z j + δ) = y := by
    funext k
    by_cases hkj : k = j <;> simp_all [y]
  have hF := coordinateRestriction_eval_pos_of_aboveRoots j habove δ hδ.le
  have hratio := PickRatio.polynomialRatio_hasDerivAt (coordinateRestriction z j p)
    (coordinateRestriction z j (MvPolynomial.pderiv i p)) hF.ne'
  rw [← barrierLine_ratio] at hratio
  have hidentity : barrier i (p - MvPolynomial.pderiv j p) y =
      barrier i p y - deriv (barrierLine i j p z) δ / (1 - barrier j p y) := by
    rw [eval_coordinateRestriction, hpoint] at hF
    have hq := aboveRoots_sub_pderiv_of_barrier_le hstable habove hδ hbarrier
    have hqpos : 0 < MvPolynomial.eval y p - MvPolynomial.eval y (MvPolynomial.pderiv j p) := by
      simpa only [y, add_zero, MvPolynomial.eval_sub] using hq 0 (fun _ => le_rfl)
    rw [barrier, barrier, barrier, map_sub, MvPolynomial.eval_sub, MvPolynomial.eval_sub,
      MvPolynomial.pderiv_comm i j p, hratio.deriv, PickRatio.polynomialRatioDerivative,
      eval_derivative_coordinateRestriction_at, eval_derivative_coordinateRestriction_at,
      eval_coordinateRestriction, eval_coordinateRestriction, hpoint]
    field_simp [hF.ne', hqpos.ne']
    ring
  have hconv := barrierLine_convexOn_of_aboveRoots hstable habove i j
  have hs := hconv.slope_le_deriv (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hδ.le) hδ hratio.differentiableAt
  have hsec : -deriv (barrierLine i j p z) δ ≤ (barrier i p z - barrier i p y) / δ := by
    rw [slope_def_field, sub_zero] at hs
    simpa only [← neg_div, neg_sub, barrierLine, zero_smul, add_zero, y] using neg_le_neg hs
  have hden : 1 / δ ≤ 1 - barrier j p y := by
    have hy : barrier j p y ≤ 1 - 1 / δ :=
      (barrierLine_le_of_nonneg hstable habove j j hδ.le).trans hbarrier
    linarith
  have hi : barrier i p y ≤ barrier i p z := barrierLine_le_of_nonneg hstable habove i j hδ.le
  rw [hidentity, sub_eq_add_neg, ← neg_div, ← le_sub_iff_add_le',
    div_le_iff₀ ((one_div_pos.mpr hδ).trans_le hden)]
  exact hsec.trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hi))

end

end RealRooted
