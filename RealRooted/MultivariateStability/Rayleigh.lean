module

public import RealRooted.Multiaffine.TwoCoordinateSlice
import RealRooted.MultivariateStability.Specialization
import RealRooted.PartialSymmetrization
public import RealRooted.MultivariateStability

/-!
# Rayleigh consequences of multivariate stability

For a real multiaffine polynomial in two variables, upper-half-plane
stability is equivalent to nontriviality and nonnegativity of its Rayleigh
difference.  Finite boundary slices then show that every real-stable
multiaffine polynomial is Rayleigh, without requiring a finite ambient
variable type.
-/

public section

namespace RealRooted

noncomputable section

/-- Restricting a real-stable polynomial to affine motion in two coordinates
preserves real stability up to the zero polynomial.  Only variables actually
occurring in the polynomial are specialized, so the ambient variable type
need not be finite. -/
theorem MvRealStable.twoCoordinateAffineSlice_zero_or
    {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ ℝ}
    (hP : MvRealStable P) (x : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    MvPolynomial.twoCoordinateAffineSlice x i j P = 0 ∨
      MvRealStable (MvPolynomial.twoCoordinateAffineSlice x i j P) := by
  let l := MvPolynomial.twoCoordinateSpectators P i j
  let Q := MvPolynomial.specializeAtList x l P
  obtain hQ | hQ : Q = 0 ∨ MvRealStable Q := by
    simpa only [Q, l] using hP.specializeAtList_zero_or_general x
      (MvPolynomial.twoCoordinateSpectators P i j)
  · left
    apply MvPolynomial.funext
    intro z
    simp only [map_zero]
    rw [MvPolynomial.eval_twoCoordinateAffineSlice x i j hij]
    let w : σ → ℝ := Function.update
      (Function.update x i (x i + z 0)) j (x j + z 1)
    have heval := MvPolynomial.eval_specializeAtList_twoCoordinateSpectators
      x w i j hij P
    change MvPolynomial.eval w Q = _ at heval
    rw [hQ, map_zero] at heval
    simpa [w, hij] using heval.symm
  · right
    change MvUpperHalfPlaneStable
      (complexifyMv (MvPolynomial.twoCoordinateAffineSlice x i j P))
    rw [complexifyMv, MvPolynomial.map_twoCoordinateAffineSlice]
    intro z hz
    rw [MvPolynomial.eval_twoCoordinateAffineSlice
      (fun k => Complex.ofRealHom (x k)) i j hij]
    let w : σ → ℂ := fun k =>
      if k = i then (x i : ℂ) + z 0
      else if k = j then (x j : ℂ) + z 1
      else Complex.I
    have hw : ∀ k, 0 < (w k).im := by
      intro k
      by_cases hki : k = i
      · subst k
        simpa [w] using hz 0
      · by_cases hkj : k = j
        · subst k
          simpa [w, hki] using hz 1
        · simp [w, hki, hkj]
    have hQw : MvPolynomial.eval w (complexifyMv Q) ≠ 0 := hQ w hw
    have hspectators :
        MvPolynomial.twoCoordinateSpectators (complexifyMv P) i j =
          MvPolynomial.twoCoordinateSpectators P i j := by
      simp [MvPolynomial.twoCoordinateSpectators, complexifyMv,
        MvPolynomial.vars_map_of_injective P
          Complex.ofRealHom.injective]
    simp only [Q, l, complexifyMv_specializeAtList] at hQw
    rw [← hspectators] at hQw
    rw [MvPolynomial.eval_specializeAtList_twoCoordinateSpectators
      (fun k => (x k : ℂ)) w i j hij] at hQw
    have hwi : w i = (x i : ℂ) + z 0 := by simp [w]
    have hwj : w j = (x j : ℂ) + z 1 := by simp [w, Ne.symm hij]
    rw [hwi, hwj] at hQw
    change MvPolynomial.eval
      (Function.update
        (Function.update (fun k => (x k : ℂ)) i ((x i : ℂ) + z 0))
        j ((x j : ℂ) + z 1)) (complexifyMv P) ≠ 0
    exact hQw

/-- The imaginary part of a real fractional-linear coefficient quotient is
controlled by its two-by-two determinant. -/
theorem im_bivariateQuotient_ofReal
    (a b c d : ℝ) (z : ℂ) :
    (((a : ℂ) + (b : ℂ) * z) / ((c : ℂ) + (d : ℂ) * z)).im =
      (b * c - a * d) * z.im /
        Complex.normSq ((c : ℂ) + (d : ℂ) * z) := by
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  ring

/-- A nonzero real affine denominator cannot vanish at an
upper-half-plane point. -/
theorem ofReal_add_mul_ne_zero_of_im_pos
    (c d : ℝ) (z : ℂ) (hcd : c ≠ 0 ∨ d ≠ 0) (hz : 0 < z.im) :
    (c : ℂ) + (d : ℂ) * z ≠ 0 := by
  intro hzero
  have him := congrArg Complex.im hzero
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_add, Complex.zero_im] at him
  have hmul : d * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hd | hz0
  · have hre := congrArg Complex.re hzero
    simp only [hd, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.ofReal_re, Complex.zero_re] at hre
    exact hcd.resolve_right (fun h ↦ h hd) hre
  · exact (ne_of_gt hz) hz0

/-- For a real bivariate coefficient form, the Rayleigh property is exactly
nonnegativity of the coefficient determinant. -/
theorem isRayleigh_bivariate_iff (a b c d : ℝ) :
    MvPolynomial.IsRayleigh
        ((MvPolynomial.C a : MvPolynomial (Fin 2) ℝ) +
          MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 +
          MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1) ↔
      0 ≤ b * c - a * d := by
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a +
      MvPolynomial.C b * MvPolynomial.X 0 +
      MvPolynomial.C c * MvPolynomial.X 1 +
      MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1
  have hma : MvPolynomial.IsMultiaffine P := by
    simpa [P] using MvPolynomial.isMultiaffine_bivariate
      (0 : Fin 2) 1 (by decide) a b c d
  have hdiff : MvPolynomial.rayleighDifference P 0 1 =
      MvPolynomial.C (b * c - a * d) := by
    simpa [P] using MvPolynomial.rayleighDifference_bivariate
      (0 : Fin 2) 1 (by decide) a b c d
  constructor
  · intro h
    have h01 := h 0 1 (fun _ => 0)
    rw [hdiff] at h01
    simpa using h01
  · intro hdet i j x
    change 0 ≤ MvPolynomial.eval x
      (MvPolynomial.rayleighDifference P i j)
    fin_cases i
    · fin_cases j
      · exact hma.eval_rayleighDifference_self_nonneg 0 x
      · norm_num [P, MvPolynomial.rayleighDifference,
          MvPolynomial.pderiv_mul]
        linarith
    · fin_cases j
      · norm_num [P, MvPolynomial.rayleighDifference,
          MvPolynomial.pderiv_mul]
        linarith
      · exact hma.eval_rayleighDifference_self_nonneg 1 x

/-- A real bivariate multiaffine polynomial is stable exactly when it is
nonzero and its coefficient determinant is nonnegative. -/
theorem mvRealStable_bivariate_coeff_iff (a b c d : ℝ) :
    MvRealStable
        ((MvPolynomial.C a : MvPolynomial (Fin 2) ℝ) +
          MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 +
          MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1) ↔
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
        0 ≤ b * c - a * d := by
  simp only [MvRealStable, MvUpperHalfPlaneStable, MvStableIn, complexifyMv,
    Set.mem_ofPred_eq, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Complex.ofRealHom_eq_coe]
  constructor
  · intro h
    refine ⟨?_, not_lt.1 fun hdet ↦ ?_⟩
    · by_contra! h0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
      exact h ![Complex.I, Complex.I] (Fin.forall_fin_two.2 ⟨by simp, by simp⟩) (by simp)
    have hcd : c ≠ 0 ∨ d ≠ 0 := by
      by_contra! h0
      simp [h0.1, h0.2] at hdet
    have hden := ofReal_add_mul_ne_zero_of_im_pos c d Complex.I hcd (by simp)
    have hw : 0 < (-((a + b * Complex.I) / (c + d * Complex.I) : ℂ)).im := by
      rw [Complex.neg_im, im_bivariateQuotient_ofReal]
      exact neg_pos.2 (div_neg_of_neg_of_pos (by simpa using hdet) (Complex.normSq_pos.2 hden))
    exact h ![Complex.I, -((a + b * Complex.I) / (c + d * Complex.I))]
      (Fin.forall_fin_two.2 ⟨by simp, hw⟩) ((bivariate_eq_zero_iff _ _ _ _ _ _ hden).2 rfl)
  · rintro ⟨hcoeff, hdet⟩ z hz h0
    by_cases hcd : c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := hcd
      obtain rfl : b = 0 := by simpa [(hz 0).ne'] using congrArg Complex.im h0
      simp_all
    have hden := ofReal_add_mul_ne_zero_of_im_pos c d (z 0) (not_and_or.1 hcd) (hz 0)
    have him := congrArg Complex.im ((bivariate_eq_zero_iff _ _ _ _ _ _ hden).1 h0)
    rw [Complex.neg_im, im_bivariateQuotient_ofReal] at him
    linarith [hz 1, div_nonneg (mul_nonneg hdet (hz 0).le)
      (Complex.normSq_nonneg ((c : ℂ) + d * z 0))]

/-- Bivariate real stability is equivalent to nontriviality together with
the Rayleigh property. -/
theorem mvRealStable_bivariate_iff (a b c d : ℝ) :
    MvRealStable
        ((MvPolynomial.C a : MvPolynomial (Fin 2) ℝ) +
          MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 +
          MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1) ↔
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
        MvPolynomial.IsRayleigh
          ((MvPolynomial.C a : MvPolynomial (Fin 2) ℝ) +
            MvPolynomial.C b * MvPolynomial.X 0 +
            MvPolynomial.C c * MvPolynomial.X 1 +
            MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [mvRealStable_bivariate_coeff_iff, isRayleigh_bivariate_iff]

/-- Every real-stable multiaffine polynomial is Rayleigh.  The proof reduces
each inequality to the bivariate criterion through a finite boundary slice. -/
theorem MvRealStable.isRayleigh_of_isMultiaffine
    {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : MvRealStable P) (hPma : MvPolynomial.IsMultiaffine P) :
    MvPolynomial.IsRayleigh P := by
  classical
  intro i j x
  by_cases hij : i = j
  · subst j
    exact hPma.eval_rayleighDifference_self_nonneg i x
  · rcases hP.twoCoordinateAffineSlice_zero_or x i j hij with
      hzero | hstable
    · have hdiff :=
        hPma.rayleighDifference_twoCoordinateAffineSlice x i j hij
      have heval := congrArg
        (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ))) hdiff
      have hvalue :
          MvPolynomial.eval x
            (MvPolynomial.rayleighDifference P i j) = 0 := by
        simpa [hzero, MvPolynomial.rayleighDifference] using heval.symm
      simp [hvalue]
    · rw [hPma.twoCoordinateAffineSlice_eq x i j hij] at hstable
      have hdet := (mvRealStable_bivariate_coeff_iff
        (MvPolynomial.eval x P)
        (MvPolynomial.eval x (MvPolynomial.pderiv i P))
        (MvPolynomial.eval x (MvPolynomial.pderiv j P))
        (MvPolynomial.eval x
          (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))).mp hstable
      rw [MvPolynomial.eval_rayleighDifference]
      exact hdet.2

/-- A weakly real-stable multiaffine polynomial is Rayleigh, including the
zero polynomial. -/
theorem MvRealStableOrZero.isRayleigh_of_isMultiaffine
    {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : MvRealStableOrZero P) (hPma : MvPolynomial.IsMultiaffine P) :
    MvPolynomial.IsRayleigh P := by
  rcases hP with rfl | hP
  · intro i j x
    simp [MvPolynomial.rayleighDifference]
  · exact hP.isRayleigh_of_isMultiaffine hPma

end

end RealRooted
