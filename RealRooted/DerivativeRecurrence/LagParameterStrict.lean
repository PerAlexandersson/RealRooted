module

public import RealRooted.DerivativeRecurrence.LagParameterFamily
public import RealRooted.SimpleRoots
import RealRooted.PosCombo
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Derivative.Algebra
import RealRooted.Derivative.Interlacing
import RealRooted.Linear
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.MaWang.ForcingBudget

/-!
# Consecutive interlacing of the derivative-lag family

For the family `F n a = derivativeLagFamily β n a` of
`RealRooted.DerivativeRecurrence.LagParameterFamily`, the recurrence

`F (n+1) a = X F n (a+1) + β X F n' a + (a + n) F n a`

(`derivativeLagFamily_succ_eq`) together with the parameter interlacing
`F n (a+1) ≪ F n a` gives consecutive interlacing `F n a ≪ F (n+1) a`
(RealRooted issue #2515, "A307419 strict interlacing").

* `strictInterl_derivativeLagFamily_succ_self`: weak interlacing for `β, a ≥ 0`.
* `strictInterl_isCoprime_derivativeLagFamily_succ`: for `β, a > 0` the
  interlacing is strict (no common root), and every row has simple roots
  (`hasSimpleRoots_derivativeLagFamily`).
* At `a = 0` every positive-degree row has the root `0`. After dividing it out,
  `F (n+1) 0 / X ≪ F (n+2) 0 / X` strictly for `β > 0`
  (`strictInterl_isCoprime_derivativeLagFamily_zero_divX`).  For `β = 1` this
  is the issue's statement `Q n / u ≺ Q (n+1) / u` for A307419, whose rows are
  `derivativeLagFamily 1 n 0`.

The strict steps use the root-flux criterion
`strictInterl_isCoprime_iff_eval_mul_derivative_neg`: at a root `r < 0` of the
current row, the derivative term `β r F n' a (r)` has the strict sign and the
shifted term has the weak sign supplied by the parameter interlacing.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### Weak consecutive interlacing -/

/-- For nonnegative parameters, each derivative-lag row interlaces the next
row at the same parameter. -/
theorem strictInterl_derivativeLagFamily_succ_self {beta a : ℝ}
    (hbeta : 0 ≤ beta) (ha : 0 ≤ a) (n : ℕ) :
    StrictInterl (derivativeLagFamily beta n a) (derivativeLagFamily beta (n + 1) a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hone : derivativeLagFamily beta 1 a = X + C a := by
      simp [derivativeLagFamily_succ]
    rw [derivativeLagFamily_zero, hone]
    exact (interlaces_one_linear (p := X + C a) (by simp)).toStrictInterl
  let f := derivativeLagFamily beta n a
  let shifted := derivativeLagFamily beta n (a + 1)
  have hsame : StrictInterl shifted f := strictInterl_derivativeLagFamily_add_one hbeta ha n
  have hf_nonneg : HasNonnegCoeffs f := hasNonnegCoeffs_derivativeLagFamily hbeta ha n
  have hs_nonneg : HasNonnegCoeffs shifted :=
    hasNonnegCoeffs_derivativeLagFamily hbeta (by positivity) n
  have hf_degree : f.natDegree = n := natDegree_derivativeLagFamily beta a n
  have hf_pos : HasPosLeadingCoeff f :=
    hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta a n)
  have hweighted : StrictInterl f
      (weightedSum [(1, X * shifted), (beta, X * f.derivative), (a + n, f)]) := by
    apply StrictInterl.weightedSum_left_of_common_left
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨zero_le_one, hbeta, by positivity⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨strictInterl_mul_X_of_strictInterl_of_nonneg hsame hs_nonneg hf_nonneg,
        strictInterl_mul_X_of_strictInterl_of_nonneg
          (derivative_interlaces_of_natDegree_ne_zero hsame.2.1.2
            (by lia)).toStrictInterl hf_nonneg.derivative hf_nonneg,
        StrictInterl.refl hsame.2.1.1 hsame.2.1.2⟩
    · exact hf_pos
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hasPosLeadingCoeff_of_monic
        (monic_X.mul (monic_derivativeLagFamily beta (a + 1) n)),
        (hf_pos.derivative (by lia)).X_mul, hf_pos⟩
    · exact ⟨(1, X * shifted), by simp⟩
  simpa [f, shifted, weightedSum, derivativeLagFamily_succ_eq, add_assoc] using hweighted

/-! ### Strict consecutive interlacing for a positive parameter -/

/-- At a root of a row with simple roots, the next row and the derivative of the
row have strictly opposite signs. -/
private theorem derivativeLagFamily_flux_neg {beta a : ℝ}
    (hbeta : 0 < beta) (ha : 0 < a) (n : ℕ)
    (hsimple : HasSimpleRoots (derivativeLagFamily beta n a))
    {r : ℝ} (hr : (derivativeLagFamily beta n a).IsRoot r) :
    (derivativeLagFamily beta (n + 1) a).eval r *
      (derivativeLagFamily beta n a).derivative.eval r < 0 := by
  have hneg : r < 0 := roots_derivativeLagFamily_neg hbeta.le ha n r
    ((mem_roots (monic_derivativeLagFamily beta a n).ne_zero).mpr hr)
  have hnonneg := StrictInterl.eval_mul_eval_derivative_nonneg
      (strictInterl_derivativeLagFamily_add_one hbeta.le ha.le n)
      (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta (a + 1) n))
      (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta a n)) hr
  have hder := hsimple.eval_derivative_ne_zero hr
  set A := (derivativeLagFamily beta n (a + 1)).eval r
  set D := (derivativeLagFamily beta n a).derivative.eval r
  have hsucc : (derivativeLagFamily beta (n + 1) a).eval r = r * A + beta * (r * D) := by
    simp [derivativeLagFamily_succ_eq, A, D, hr.eq_zero]
  rw [hsucc]
  have h1 : r * (A * D) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hnonneg
  have h2 : r * (beta * (D * D)) < 0 :=
    mul_neg_of_neg_of_pos hneg (mul_pos hbeta (mul_self_pos.mpr hder))
  linarith [show (r * A + beta * (r * D)) * D = r * (A * D) + r * (beta * (D * D)) by ring]

/-- For positive parameters every derivative-lag row has simple roots. -/
theorem hasSimpleRoots_derivativeLagFamily {beta : ℝ} (hbeta : 0 < beta) :
    ∀ (n : ℕ) {a : ℝ}, 0 < a → HasSimpleRoots (derivativeLagFamily beta n a)
  | 0, a, _ => by
      intro r hr
      simp at hr
  | n + 1, a, ha => by
      have hsimple := hasSimpleRoots_derivativeLagFamily hbeta n ha
      exact hasSimpleRoots_of_eval_mul_derivative_neg
        (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta a n))
        (splits_derivativeLagFamily hbeta.le ha.le n) hsimple.roots_nodup
        (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta a (n + 1)))
        (by simp [natDegree_derivativeLagFamily]) (by simp [natDegree_derivativeLagFamily])
        fun _ hr => derivativeLagFamily_flux_neg hbeta ha n hsimple hr

/-- **Strict consecutive interlacing** (issue #2515): for positive parameters,
`F n a` interlaces `F (n + 1) a` and the two rows are coprime, so their roots
strictly interlace. -/
theorem strictInterl_isCoprime_derivativeLagFamily_succ {beta a : ℝ}
    (hbeta : 0 < beta) (ha : 0 < a) (n : ℕ) :
    StrictInterl (derivativeLagFamily beta n a) (derivativeLagFamily beta (n + 1) a) ∧
      IsCoprime (derivativeLagFamily beta n a) (derivativeLagFamily beta (n + 1) a) := by
  have hsimple := hasSimpleRoots_derivativeLagFamily hbeta n ha
  exact (strictInterl_isCoprime_iff_eval_mul_derivative_neg
    (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta a n))
    (splits_derivativeLagFamily hbeta.le ha.le n) hsimple.roots_nodup
    (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta a (n + 1)))
    (by simp [natDegree_derivativeLagFamily]) (by simp [natDegree_derivativeLagFamily])).2
    fun _ hr => derivativeLagFamily_flux_neg hbeta ha n hsimple hr

/-! ### The parameter-zero rows divided by `X` -/

/-- The row `F (n + 1) 0` divided by `X`. -/
private def lagQuot (beta : ℝ) (n : ℕ) : ℝ[X] :=
  derivativeLagFamily beta n 2 + C beta * (derivativeLagFamily beta n 1).derivative

/-- At parameter zero, `X` factors out of every positive-degree row. -/
private theorem derivativeLagFamily_succ_zero (beta : ℝ) (n : ℕ) :
    derivativeLagFamily beta (n + 1) 0 = X * lagQuot beta n := by
  rw [derivativeLagFamily_succ, lagQuot]
  norm_num
  ring

private theorem lagQuot_monic_natDegree (beta : ℝ) (n : ℕ) :
    (lagQuot beta n).Monic ∧ (lagQuot beta n).natDegree = n := by
  have hm := monic_derivativeLagFamily beta 0 (n + 1)
  have hd := natDegree_derivativeLagFamily beta 0 (n + 1)
  rw [derivativeLagFamily_succ_zero] at hm hd
  have hmq : (lagQuot beta n).Monic := monic_X.of_mul_monic_left hm
  refine ⟨hmq, ?_⟩
  rw [natDegree_mul X_ne_zero hmq.ne_zero, natDegree_X] at hd
  lia

private theorem hasNonnegCoeffs_lagQuot {beta : ℝ} (hbeta : 0 ≤ beta) (n : ℕ) :
    HasNonnegCoeffs (lagQuot beta n) :=
  (hasNonnegCoeffs_derivativeLagFamily hbeta zero_le_two n).add
    (hasNonnegCoeffs_C_mul hbeta
      (hasNonnegCoeffs_derivativeLagFamily hbeta zero_le_one n).derivative)

private theorem eval_zero_lagQuot_pos {beta : ℝ} (hbeta : 0 ≤ beta) (n : ℕ) :
    0 < (lagQuot beta n).eval 0 := by
  have hpoch : 0 < (derivativeLagFamily beta n 2).eval 0 := by
    rw [eval_zero_derivativeLagFamily]
    exact ascPochhammer_pos n 2 zero_lt_two
  have hder : 0 ≤ (derivativeLagFamily beta n 1).derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact (hasNonnegCoeffs_derivativeLagFamily hbeta zero_le_one n).derivative 0
  simp only [lagQuot, eval_add, eval_mul, eval_C]
  positivity

private theorem roots_lagQuot_neg {beta : ℝ} (hbeta : 0 ≤ beta) (n : ℕ) :
    ∀ r ∈ (lagQuot beta n).roots, r < 0 := by
  intro r hr
  refine lt_of_le_of_ne (roots_nonpos_of_hasNonnegCoeffs (hasNonnegCoeffs_lagQuot hbeta n) r hr)
    ?_
  rintro rfl
  have hroot := (mem_roots (lagQuot_monic_natDegree beta n).1.ne_zero).mp hr
  exact (eval_zero_lagQuot_pos hbeta n).ne' hroot

private theorem splits_lagQuot {beta : ℝ} (hbeta : 0 ≤ beta) (n : ℕ) :
    (lagQuot beta n).Splits := by
  have hs := splits_derivativeLagFamily hbeta le_rfl (n + 1)
  rw [derivativeLagFamily_succ_zero] at hs
  exact hs.of_dvd (mul_ne_zero X_ne_zero (lagQuot_monic_natDegree beta n).1.ne_zero)
    (dvd_mul_left _ _)

/-- The quotient rows satisfy the recurrence obtained by cancelling `X`. -/
private theorem lagQuot_succ (beta : ℝ) (n : ℕ) :
    lagQuot beta (n + 1) =
      derivativeLagFamily beta (n + 1) 1 +
        C beta * (lagQuot beta n + X * (lagQuot beta n).derivative) +
          C (n + 1 : ℝ) * lagQuot beta n := by
  have h := derivativeLagFamily_succ_eq beta (n + 1) 0
  rw [derivativeLagFamily_succ_zero, derivativeLagFamily_succ_zero] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  rw [h, derivative_mul, derivative_X]
  norm_num
  ring

/-- At a root of a quotient row with simple roots, the next quotient row and
the derivative have strictly opposite signs. -/
private theorem lagQuot_flux_neg {beta : ℝ} (hbeta : 0 < beta) (n : ℕ)
    (hsimple : HasSimpleRoots (lagQuot beta n))
    {r : ℝ} (hr : (lagQuot beta n).IsRoot r) :
    (lagQuot beta (n + 1)).eval r * (lagQuot beta n).derivative.eval r < 0 := by
  have hneg : r < 0 := roots_lagQuot_neg hbeta.le n r
    ((mem_roots (lagQuot_monic_natDegree beta n).1.ne_zero).mpr hr)
  have hrF : (derivativeLagFamily beta (n + 1) 0).IsRoot r := by
    rw [derivativeLagFamily_succ_zero, IsRoot.def, eval_mul, hr.eq_zero, mul_zero]
  have hnonneg := StrictInterl.eval_mul_eval_derivative_nonneg
      (strictInterl_derivativeLagFamily_add_one hbeta.le le_rfl (n + 1))
      (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta (0 + 1) (n + 1)))
      (hasPosLeadingCoeff_of_monic (monic_derivativeLagFamily beta 0 (n + 1))) hrF
  rw [derivativeLagFamily_succ_zero, derivative_mul, derivative_X] at hnonneg
  have hder := hsimple.eval_derivative_ne_zero hr
  set A := (derivativeLagFamily beta (n + 1) 1).eval r
  set D := (lagQuot beta n).derivative.eval r
  have hA : (derivativeLagFamily beta (n + 1) (0 + 1)).eval r = A := by norm_num [A]
  simp only [eval_add, eval_mul, eval_one, eval_X, hr.eq_zero, hA] at hnonneg
  have hsucc : (lagQuot beta (n + 1)).eval r = A + beta * (r * D) := by
    simp [lagQuot_succ, A, D, hr.eq_zero]
  rw [hsucc]
  have h1 : A * D ≤ 0 := by nlinarith
  have h2 : r * (beta * (D * D)) < 0 :=
    mul_neg_of_neg_of_pos hneg (mul_pos hbeta (mul_self_pos.mpr hder))
  linarith [show (A + beta * (r * D)) * D = A * D + r * (beta * (D * D)) by ring]

private theorem hasSimpleRoots_lagQuot {beta : ℝ} (hbeta : 0 < beta) :
    ∀ n, HasSimpleRoots (lagQuot beta n)
  | 0 => by
      intro r hr
      simp [lagQuot] at hr
  | n + 1 => by
      have hsimple := hasSimpleRoots_lagQuot hbeta n
      exact hasSimpleRoots_of_eval_mul_derivative_neg
        (hasPosLeadingCoeff_of_monic (lagQuot_monic_natDegree beta n).1)
        (splits_lagQuot hbeta.le n) hsimple.roots_nodup
        (hasPosLeadingCoeff_of_monic (lagQuot_monic_natDegree beta (n + 1)).1)
        (by simp [(lagQuot_monic_natDegree beta _).2])
        (by simp [(lagQuot_monic_natDegree beta _).2])
        fun _ hr => lagQuot_flux_neg hbeta n hsimple hr

private theorem divByMonic_X_derivativeLagFamily (beta : ℝ) (n : ℕ) :
    derivativeLagFamily beta (n + 1) 0 /ₘ X = lagQuot beta n := by
  rw [derivativeLagFamily_succ_zero, mul_divByMonic_cancel_left _ monic_X]

/-- At parameter zero, removing the common root `0` gives the row identity
`F (n + 1) 0 = X * (F (n + 1) 0 /ₘ X)`. -/
theorem X_mul_divByMonic_X_derivativeLagFamily (beta : ℝ) (n : ℕ) :
    X * (derivativeLagFamily beta (n + 1) 0 /ₘ X) = derivativeLagFamily beta (n + 1) 0 := by
  rw [divByMonic_X_derivativeLagFamily, derivativeLagFamily_succ_zero]

/-- For positive `β`, the parameter-zero rows divided by `X` have simple roots. -/
theorem hasSimpleRoots_derivativeLagFamily_zero_divX {beta : ℝ} (hbeta : 0 < beta)
    (n : ℕ) : HasSimpleRoots (derivativeLagFamily beta (n + 1) 0 /ₘ X) := by
  rw [divByMonic_X_derivativeLagFamily]
  exact hasSimpleRoots_lagQuot hbeta n

/-- **Strict interlacing at parameter zero** (issue #2515, A307419 form): for
positive `β`, `F (n + 1) 0 / X` interlaces `F (n + 2) 0 / X` and the two
quotients are coprime. -/
theorem strictInterl_isCoprime_derivativeLagFamily_zero_divX {beta : ℝ}
    (hbeta : 0 < beta) (n : ℕ) :
    StrictInterl (derivativeLagFamily beta (n + 1) 0 /ₘ X)
        (derivativeLagFamily beta (n + 2) 0 /ₘ X) ∧
      IsCoprime (derivativeLagFamily beta (n + 1) 0 /ₘ X)
        (derivativeLagFamily beta (n + 2) 0 /ₘ X) := by
  rw [divByMonic_X_derivativeLagFamily, divByMonic_X_derivativeLagFamily]
  have hsimple := hasSimpleRoots_lagQuot hbeta n
  exact (strictInterl_isCoprime_iff_eval_mul_derivative_neg
    (hasPosLeadingCoeff_of_monic (lagQuot_monic_natDegree beta n).1)
    (splits_lagQuot hbeta.le n) hsimple.roots_nodup
    (hasPosLeadingCoeff_of_monic (lagQuot_monic_natDegree beta (n + 1)).1)
    (by simp [(lagQuot_monic_natDegree beta _).2])
    (by simp [(lagQuot_monic_natDegree beta _).2])).2
    fun _ hr => lagQuot_flux_neg hbeta n hsimple hr

/-- The A307419 specialization (`β = 1`, `a = 0`) of
`strictInterl_isCoprime_derivativeLagFamily_zero_divX`: `Q n / u ≺ Q (n + 1) / u`
strictly. -/
theorem strictInterl_isCoprime_A307419_divX (n : ℕ) :
    StrictInterl (derivativeLagFamily 1 (n + 1) 0 /ₘ X)
        (derivativeLagFamily 1 (n + 2) 0 /ₘ X) ∧
      IsCoprime (derivativeLagFamily 1 (n + 1) 0 /ₘ X)
        (derivativeLagFamily 1 (n + 2) 0 /ₘ X) :=
  strictInterl_isCoprime_derivativeLagFamily_zero_divX one_pos n

end RealRooted
