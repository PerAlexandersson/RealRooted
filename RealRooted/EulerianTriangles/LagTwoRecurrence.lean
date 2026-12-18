module

public import RealRooted.EulerianTriangles.LagTwoOperators
import RealRooted.Interlacing.OuterDifference
import RealRooted.Linear
import RealRooted.MaWang.CriticalSign
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.PosCombo

/-!
# The general positive lag-two Euler recurrence

We prove simple negative roots and simultaneous adjacent and auxiliary
interlacing for the recurrence governed by `lagTwoEulerStep` and
`lagTwoEulerCore`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The simultaneous induction package for two consecutive rows. -/
structure LagTwoEulerPairCertificate (P : ℕ → ℝ[X]) (n : ℕ) : Prop where
  current : SimpleNegRooted (P n) n
  next : SimpleNegRooted (P (n + 1)) (n + 1)
  adjacent : StrictInterl (P n) (P (n + 1))
  auxiliary : StrictInterl (lagTwoEulerCore n (P n)) (P (n + 1))

private theorem simpleNegRooted_linear {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    SimpleNegRooted (C u + C v * X) 1 := by
  have hdegree : (C u + C v * X : ℝ[X]).natDegree = 1 := by
    compute_degree!
    exact hv.ne'
  have hne : (C u + C v * X : ℝ[X]) ≠ 0 := by
    intro hzero
    have := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hzero
    simp_all
  have hnonneg : HasNonnegCoeffs (C u + C v * X : ℝ[X]) := by
    exact (hasNonnegCoeffs_C hu.le).add
      (hasNonnegCoeffs_C_mul hv.le hasNonnegCoeffs_X)
  exact ⟨hdegree, by
      rw [HasPosLeadingCoeff, leadingCoeff, hdegree]
      simpa using hv,
    hnonneg, by simpa using hu,
    Splits.of_natDegree_le_one hdegree.le,
    hasSimpleRoots_of_natDegree_le_one hne hdegree.le⟩

private theorem lagTwoEuler_base
    {P : ℕ → ℝ[X]} {w u v : ℝ}
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v)
    (hzero : P 0 = C w) (hone : P 1 = C u + C v * X) :
    LagTwoEulerPairCertificate P 0 := by
  have hP0 : SimpleNegRooted (P 0) 0 := by
    rw [hzero]
    simpa using SimpleNegRooted.one.C_mul hw
  have hP1 : SimpleNegRooted (P 1) 1 := by
    rw [hone]
    exact simpleNegRooted_linear hu hv
  have hadj : StrictInterl (P 0) (P 1) :=
    StrictInterl.of_degree_zero_right_of_degree_one
      hP0.pos.ne_zero hP0.splits hP1.pos.ne_zero hP1.splits
      hP0.natDegree_eq hP1.natDegree_eq
  have hcore : lagTwoEulerCore 0 (P 0) = P 0 := by
    have hder : (P 0).derivative = 0 :=
      derivative_eq_zero.mpr hP0.natDegree_eq
    simp [lagTwoEulerCore, thetaPlusOne, polarTheta, theta, hder]
  exact ⟨hP0, hP1, hadj, by simpa [hcore] using hadj⟩

/-- General lag-two Euler recurrence theorem.  Positive constants start the
sequence; the first row is a positive linear polynomial; and every later row
uses positive `a`, `b ≥ a`, and a nonnegative lag coefficient. -/
theorem lagTwoEuler_recurrence_certificate
    (P : ℕ → ℝ[X]) (a b c : ℕ → ℝ) (w u v : ℝ)
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v)
    (hzero : P 0 = C w) (hone : P 1 = C u + C v * X)
    (ha : ∀ n, 0 < a (n + 2))
    (hab : ∀ n, a (n + 2) ≤ b (n + 2))
    (hc : ∀ n, 0 ≤ c (n + 2))
    (hrec : ∀ n, P (n + 2) =
      lagTwoEulerStep (n + 1) (a (n + 2)) (b (n + 2)) (P (n + 1)) +
        C (c (n + 2)) * X * lagTwoEulerCore n (P n)) :
    ∀ n, LagTwoEulerPairCertificate P n := by
  intro n
  induction n with
  | zero => exact lagTwoEuler_base hw hu hv hzero hone
  | succ n ih =>
      let A := lagTwoEulerStep (n + 1) (a (n + 2)) (b (n + 2)) (P (n + 1))
      let H := lagTwoEulerCore n (P n)
      have hAdeg : A.natDegree = n + 2 :=
        natDegree_lagTwoEulerStep ih.next.natDegree_eq ih.next.pos (ha n)
      have hHdeg : H.natDegree = n :=
        natDegree_lagTwoEulerCore ih.current.natDegree_eq ih.current.pos.ne_zero
      have hLA : (C (c (n + 2)) * X * H).natDegree < A.natDegree := by
        have := (natDegree_C_mul_le (c (n + 2)) X).trans natDegree_X_le
        have := natDegree_mul_le (p := C (c (n + 2)) * X) (q := H)
        lia
      have houtdeg : (P (n + 2)).natDegree = n + 2 := by
        rw [hrec n]
        exact (natDegree_add_eq_left_of_natDegree_lt hLA).trans hAdeg
      have hApos : HasPosLeadingCoeff A := by
        have htop : 0 < (P (n + 1)).coeff (n + 1) := by
          simpa [HasPosLeadingCoeff, leadingCoeff, ih.next.natDegree_eq] using ih.next.pos
        rw [HasPosLeadingCoeff, leadingCoeff, hAdeg, coeff_lagTwoEulerStep_succ,
          coeff_eq_zero_of_natDegree_lt (by rw [ih.next.natDegree_eq]; lia)]
        nlinarith [mul_pos (ha n) htop]
      have houtpos : HasPosLeadingCoeff (P (n + 2)) := by
        rw [hrec n]
        exact hasPosLeadingCoeff_add_of_natDegree_lt_left hLA hApos
      have hrootSign : ∀ r, (P (n + 1)).IsRoot r →
          (P (n + 2)).eval r * (P (n + 1)).derivative.eval r < 0 := by
        intro r hr
        have hrneg := ih.next.isRoot_neg hr
        have h1 := mul_pos (mul_pos (lt_of_lt_of_le (ha n) (hab n)) (by linarith : 0 < 1 - r))
          (sq_pos_of_ne_zero (ih.next.simple.eval_derivative_ne_zero hr))
        rw [hrec n]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [lagTwoEulerStep_eval_isRoot hr]
        nlinarith [mul_neg_of_neg_of_pos hrneg h1, mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hc n) hrneg.le)
          (ih.auxiliary.eval_mul_eval_derivative_nonneg ih.current.lagTwoEulerCore.pos
            ih.next.pos hr)]
      have hpackage := strictInterl_package_of_eval_mul_derivative_neg_succ
        ih.next.splits ih.next.pos houtpos ih.next.natDegree_eq houtdeg hrootSign
      have hHnn : HasNonnegCoeffs H :=
        ih.current.nonneg.lagTwoEulerCore_nonneg ih.current.natDegree_eq.le
      have hqXH : StrictInterl (lagTwoEulerCore (n + 1) (P (n + 1))) (X * H) :=
        strictInterl_mul_X_of_strictInterl_of_nonneg
          (ih.adjacent.lagTwoEulerCore_adjacent ih.current ih.next)
          ih.current.lagTwoEulerCore.nonneg ih.next.lagTwoEulerCore.nonneg
      have hsum := StrictInterl.weightedSum_left_of_common_left
        [(1, A), (c (n + 2), X * H)] _ (by simp [hc n])
        (by simpa [hqXH] using ih.next.lagTwoEulerCore_strictInterl_step (ha n) (hab n))
        ih.next.lagTwoEulerCore.pos
        (by simpa [hApos] using ih.current.lagTwoEulerCore.pos.X_mul) ⟨(1, A), by simp⟩
      refine ⟨ih.next, ⟨houtdeg, houtpos, ?_, ?_, hpackage.2.2.1, hpackage.2.2.2.2.1⟩,
        hpackage.1, ?_⟩ <;> rw [hrec n]
      · exact (ih.next.nonneg.lagTwoEulerStep ih.next.natDegree_eq (ha n).le (hab n)).add
          ((hasNonnegCoeffs_C_mul (hc n) hasNonnegCoeffs_X).mul hHnn)
      · rw [coeff_add, coeff_lagTwoEulerStep_zero]
        simpa using mul_pos (ha n) ih.next.coeff_zero_pos
      · simpa [A, H, weightedSum, weightedSum_cons, mul_assoc] using hsum

/-- Every row in the general recurrence has its full set of simple negative
roots. -/
theorem lagTwoEuler_recurrence_simpleNegRooted
    (P : ℕ → ℝ[X]) (a b c : ℕ → ℝ) (w u v : ℝ)
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v)
    (hzero : P 0 = C w) (hone : P 1 = C u + C v * X)
    (ha : ∀ n, 0 < a (n + 2))
    (hab : ∀ n, a (n + 2) ≤ b (n + 2))
    (hc : ∀ n, 0 ≤ c (n + 2))
    (hrec : ∀ n, P (n + 2) =
      lagTwoEulerStep (n + 1) (a (n + 2)) (b (n + 2)) (P (n + 1)) +
        C (c (n + 2)) * X * lagTwoEulerCore n (P n)) (n : ℕ) :
    SimpleNegRooted (P n) n :=
  (lagTwoEuler_recurrence_certificate P a b c w u v hw hu hv hzero hone
    ha hab hc hrec n).current

end RealRooted
