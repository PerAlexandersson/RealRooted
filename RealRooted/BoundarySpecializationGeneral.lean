module

public import RealRooted.BorceaBranden.BoundarySpecialization
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
public import RealRooted.Mathlib.Algebra.MvPolynomial.Specialize
import RealRooted.Mathlib.RingTheory.MvPolynomial.Hyperbolic
import RealRooted.Mathlib.Algebra.MvPolynomial.EvalOnVars
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# General boundary specialization

This module proves that specializing finitely many coordinates of a stable
polynomial to real boundary values preserves upper-half-plane stability up to
the zero polynomial, without coordinate-degree restrictions.
-/

public section

open Complex

namespace RealRooted

noncomputable section

/-- Affine restrictions converge pointwise when one base coordinate tends to
zero, with the limiting polynomial specialized in that coordinate. -/
private lemma tendsto_eval_affineLineRestriction_update_specializeZero
    {alpha : Type*} [DecidableEq alpha]
    (P : MvPolynomial alpha ℂ) (i : alpha)
    (z v : alpha → ℂ) {δ : ℕ → ℂ}
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) (t : ℂ) :
    Filter.Tendsto
      (fun k => (MvPolynomial.affineLineRestriction
        (Function.update z i (δ k)) (Function.update v i 0) P).eval t)
      Filter.atTop
      (nhds ((MvPolynomial.affineLineRestriction z v
        (MvPolynomial.specializeZero i P)).eval t)) := by
  classical
  let base : ℕ → alpha → ℂ := fun k => Function.update z i (δ k)
  let direction : alpha → ℂ := Function.update v i 0
  let Q := MvPolynomial.specializeZero i P
  let A := MvPolynomial.affineLineRestriction z v Q
  have hbase : Filter.Tendsto base Filter.atTop
      (nhds (Function.update z i 0)) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hji : j = i
    · subst j
      simpa [base] using hδ
    · simp [base, hji]
  have hassign : Filter.Tendsto
      (fun k j => base k j + direction j * t) Filter.atTop
      (nhds fun j => Function.update z i 0 j + direction j * t) := by
    rw [tendsto_pi_nhds]
    exact fun j => (tendsto_pi_nhds.mp hbase j).add_const _
  have heval := (MvPolynomial.continuous_eval P).continuousAt.tendsto.comp hassign
  have hsource :
      (fun k => (MvPolynomial.affineLineRestriction (base k) direction P).eval t) =
        (fun k => MvPolynomial.eval (fun j => base k j + direction j * t) P) := by
    funext k
    rw [MvPolynomial.eval_affineLineRestriction]
  have htarget : A.eval t = MvPolynomial.eval
      (fun j => Function.update z i 0 j + direction j * t) P := by
    dsimp [A, Q]
    rw [MvPolynomial.eval_affineLineRestriction, MvPolynomial.eval_specializeZero]
    apply congrArg (fun w : alpha → ℂ => MvPolynomial.eval w P)
    funext j
    by_cases hji : j = i
    · subst j
      simp [direction]
    · simp [direction, hji]
  change Filter.Tendsto
    (fun k => (MvPolynomial.affineLineRestriction (base k) direction P).eval t)
    Filter.atTop (nhds (A.eval t))
  rwa [hsource, htarget]

/-- Specializing one coordinate to zero preserves upper-half-plane stability
up to the zero polynomial, with no coordinate-degree restriction. -/
theorem MvUpperHalfPlaneStable.specializeZero_zero_or_general
    {alpha : Type*} {P : MvPolynomial alpha ℂ}
    (hP : MvUpperHalfPlaneStable P) (i : alpha) :
    MvUpperHalfPlaneStableOrZero (MvPolynomial.specializeZero i P) := by
  classical
  let Q := MvPolynomial.specializeZero i P
  by_cases hQ : Q = 0
  · exact Or.inl hQ
  right
  intro z hz hQz
  obtain ⟨u, _, hQu⟩ := exists_upperHalfPlane_eval_ne_zero hQ
  let v := fun j => if j ∈ Q.vars then u j - z j else 0
  let A := MvPolynomial.affineLineRestriction z v Q
  have hA : A ≠ 0 := by
    intro he
    apply hQu
    rw [MvPolynomial.eval_eq_of_eq_on_vars Q u (fun j => z j + v j * 1)
      (by intro j hj; simp [v, hj]), ← MvPolynomial.eval_affineLineRestriction]
    rw [show MvPolynomial.affineLineRestriction z v Q = 0 from he, Polynomial.eval_zero]
  let U : Set ℂ := {t | ∀ j ∈ Q.vars, 0 < (z j + v j * t).im}
  have hU : IsOpen U := by
    rw [show U = ⋂ j ∈ Q.vars, {t : ℂ | 0 < (z j + v j * t).im} by ext; simp [U]]
    exact isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (by fun_prop)
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let base := fun k => Function.update z i ((δ k : ℂ) * I)
  let d := Function.update v i 0
  let p := fun k => MvPolynomial.affineLineRestriction (base k) d P
  have hroots (k : ℕ) (r : ℂ) (hr : r ∈ (p k).roots) : r ∈ Uᶜ := by
    intro hrU
    refine hP (fun j => base k j + d j * r) ?_ ?_
    · intro j
      by_cases hji : j = i
      · subst j
        simpa [base, d] using (show 0 < δ k by unfold δ; positivity)
      simp only [base, d, Function.update_of_ne hji]
      by_cases hj : j ∈ Q.vars
      · exact hrU j hj
      · simpa [v, hj] using hz j
    · rw [← MvPolynomial.eval_affineLineRestriction]
      exact (Polynomial.mem_roots'.mp hr).2
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hI : Filter.Tendsto (fun k => (δ k : ℂ) * I) Filter.atTop (nhds 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp hδ).mul_const I
  have hroot : (0 : ℂ) ∈ A.roots := by
    refine Polynomial.mem_roots'.mpr ⟨hA, ?_⟩
    change A.eval 0 = 0
    simpa only [A, MvPolynomial.eval_affineLineRestriction, mul_zero, add_zero] using hQz
  exact Polynomial.roots_mem_of_tendsto_eval_of_natDegree_le hU.isClosed_compl
    (fun k => MvPolynomial.natDegree_affineLineRestriction_le (base k) d P) hroots
    (tendsto_eval_affineLineRestriction_update_specializeZero P i z v hI) 0 hroot
    (fun j _ => by simpa using hz j)

/-- Repeatedly specializing an ordered finite list of coordinates to zero
preserves upper-half-plane stability up to the zero polynomial, with no degree
restriction. -/
theorem MvUpperHalfPlaneStable.specializeZeroList_zero_or_general
    {alpha : Type*} {P : MvPolynomial alpha ℂ}
    (hP : MvUpperHalfPlaneStable P) (l : List alpha) :
    MvUpperHalfPlaneStableOrZero (specializeZeroList l P) := by
  induction l generalizing P with
  | nil => exact hP.orZero
  | cons i l ih =>
      rcases hP.specializeZero_zero_or_general i with hzero | hstable
      · simpa [specializeZeroList_cons, hzero] using
          (MvUpperHalfPlaneStableOrZero.zero (sigma := alpha))
      · exact ih hstable

/-- Specializing after translating one coordinate by a real scalar is direct
specialization at that scalar. -/
theorem _root_.MvPolynomial.specializeZero_translate_single_eq_specializeAt_real
    {alpha : Type*} [DecidableEq alpha]
    (P : MvPolynomial alpha ℂ) (i : alpha) (c : ℝ) :
    MvPolynomial.specializeZero i
        (MvPolynomial.aeval
          (fun j => MvPolynomial.C
            ((Function.update (0 : alpha → ℝ) i c j : ℝ) : ℂ) +
            MvPolynomial.X j) P) =
      MvPolynomial.specializeAt i (c : ℂ) P := by
  classical
  apply MvPolynomial.funext
  intro z
  simp only [MvPolynomial.eval_specializeZero,
    MvPolynomial.eval_specializeAt, ← MvPolynomial.aeval_eq_eval,
    MvPolynomial.comp_aeval_apply]
  congr 1
  ext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

/-- Specializing one coordinate at a real boundary value preserves
upper-half-plane stability up to the zero polynomial, with no coordinate-degree
restriction. -/
theorem MvUpperHalfPlaneStable.specializeAt_real_zero_or_general
    {alpha : Type*} {P : MvPolynomial alpha ℂ}
    (hP : MvUpperHalfPlaneStable P) (i : alpha) (c : ℝ) :
    MvUpperHalfPlaneStableOrZero
      (MvPolynomial.specializeAt i (c : ℂ) P) := by
  classical
  let a : alpha → ℝ := Function.update 0 i c
  have htranslated := (hP.translate_add_real a).specializeZero_zero_or_general i
  simpa only [a,
    MvPolynomial.specializeZero_translate_single_eq_specializeAt_real] using
      htranslated

/-- Weak stability is preserved when one coordinate is specialized at a real
boundary value. -/
theorem MvUpperHalfPlaneStableOrZero.specializeAt_real_general
    {alpha : Type*} {P : MvPolynomial alpha ℂ}
    (hP : MvUpperHalfPlaneStableOrZero P) (i : alpha) (c : ℝ) :
    MvUpperHalfPlaneStableOrZero
      (MvPolynomial.specializeAt i (c : ℂ) P) := by
  rcases hP with rfl | hP
  · simpa using (MvUpperHalfPlaneStableOrZero.zero (sigma := alpha))
  · exact hP.specializeAt_real_zero_or_general i c

/-- Repeated specialization at real boundary values preserves weak stability.
Coordinates are processed in list order and may be repeated. -/
theorem MvUpperHalfPlaneStableOrZero.specializeAtList_real_general
    {alpha : Type*} {P : MvPolynomial alpha ℂ}
    (hP : MvUpperHalfPlaneStableOrZero P) (c : alpha → ℝ) (l : List alpha) :
    MvUpperHalfPlaneStableOrZero
      (MvPolynomial.specializeAtList (fun i => (c i : ℂ)) l P) := by
  induction l generalizing P with
  | nil => exact hP
  | cons i l ih => exact ih (hP.specializeAt_real_general i (c i))

/-- Specializing an entire finite right block at zero preserves
upper-half-plane stability up to the zero polynomial, with no coordinate-degree
restriction. The left block may have arbitrary cardinality and degrees. -/
theorem MvUpperHalfPlaneStable.specializeRight_zero_or_general
    {tau sigma : Type*} [Finite sigma]
    {P : MvPolynomial (Sum tau sigma) ℂ}
    (hP : MvUpperHalfPlaneStable P) :
    MvUpperHalfPlaneStableOrZero
      (_root_.RealRooted.specializeRight (fun _ : sigma => 0) P) := by
  classical
  let := Fintype.ofFinite sigma
  let l : List (Sum tau sigma) := Finset.univ.toList.map Sum.inr
  exact MvUpperHalfPlaneStableOrZero.specializeRight_zero_of_specializeZeroList l
    (fun j => by cases j <;> simp [l]) (hP.specializeZeroList_zero_or_general l)

end

end RealRooted
