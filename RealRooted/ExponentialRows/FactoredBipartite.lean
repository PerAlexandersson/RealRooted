module

public import RealRooted.ExponentialRows.SingletonCoefficients
public import RealRooted.GarloffWagner.Algebra
public import RealRooted.SimpleRoots
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.GarloffWagner.SchurProductStrict
import RealRooted.MultiplierSequence.PolyaSchur.SchurSimple
import Mathlib.Tactic

/-!
# Factored bipartite exponential rows

We represent `exp(x + y + t B(x) D(y))` as
`exp(y) exp(x + t D(y) B(x))` in iterated formal series. Its factorial
coefficient is exactly the Schur factorial product of the two singleton rows.
For zero-constant parts of PF polynomials with positive linear coefficient,
it has degree `min m n` and simple negative roots. Increasing either
coordinate gives a directed, coprime interlacing pair, including degree plateaus.

Source: unpublished manuscript, the factored marked-series theorem,
https://github.com/PerAlexandersson/RealRooted/issues/2685.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.ExponentialRows

/-- The iterated formal series `exp(y) exp(x + t D(y) B(x))`. The outer
variable is `x`, the inner series variable is `y`, and the polynomial variable
is `t`. When both marked series have zero constant coefficient this is the
factored bipartite exponential `exp(x + y + t B(x) D(y))`. -/
def factoredBipartiteSeries (B D : PowerSeries ℝ) :
    PowerSeries (PowerSeries ℝ[X]) :=
  PowerSeries.C (PowerSeries.map C (PowerSeries.exp ℝ)) *
    (PowerSeries.exp (PowerSeries ℝ[X])).subst
      (PowerSeries.X + PowerSeries.C (PowerSeries.C X * PowerSeries.map C D) *
        PowerSeries.map (PowerSeries.C.comp C) B)

/-- The factorial-scaled bivariate coefficient
`m! n! [x^m y^n] exp(x + y + t B(x) D(y))`. -/
def factoredBipartiteRow (B D : PowerSeries ℝ) (m n : ℕ) : ℝ[X] :=
  C ((m.factorial : ℝ) * n.factorial) *
    PowerSeries.coeff n (PowerSeries.coeff m (factoredBipartiteSeries B D))

/-- Substitution of `t D(y)` for the parameter. -/
private def markedEvaluation (D : PowerSeries ℝ) : ℝ[X] →+* PowerSeries ℝ[X] :=
  eval₂RingHom (PowerSeries.C.comp C) (PowerSeries.C X * PowerSeries.map C D)

/-- Parameter evaluation commutes with the formal exponential. -/
private theorem map_singleton_exponential {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (D : PowerSeries ℝ) :
    PowerSeries.map (markedEvaluation D)
      ((PowerSeries.exp ℝ[X]).subst (PowerSeries.X + PowerSeries.C X * PowerSeries.map C B)) =
    (PowerSeries.exp (PowerSeries ℝ[X])).subst
      (PowerSeries.X + PowerSeries.C (PowerSeries.C X * PowerSeries.map C D) *
        PowerSeries.map (PowerSeries.C.comp C) B) := by
  have harg : PowerSeries.constantCoeff
      (PowerSeries.X + PowerSeries.C X * PowerSeries.map C B) = 0 := by
    simpa only [map_add, PowerSeries.constantCoeff_X, zero_add] using
      constantCoeff_kernelArgument hB
  change MvPowerSeries.map (markedEvaluation D) _ = _
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' harg),
    PowerSeries.map_exp]
  congr 1
  change (PowerSeries.map (markedEvaluation D))
    (PowerSeries.X + PowerSeries.C X * PowerSeries.map C B) = _
  rw [map_add, PowerSeries.map_X, map_mul, PowerSeries.map_C]
  have hmap : PowerSeries.map (markedEvaluation D) (PowerSeries.map C B) =
      PowerSeries.map (PowerSeries.C.comp C) B := by
    change ((PowerSeries.map (markedEvaluation D)).comp (PowerSeries.map C)) B = _
    rw [← PowerSeries.map_comp]
    have hcomp : (markedEvaluation D).comp C = PowerSeries.C.comp C := by
      apply RingHom.ext
      intro a
      change (C a : ℝ[X]).eval₂ _ _ = _
      rw [eval₂_C]
    rw [hcomp]
  rw [hmap]
  have hx : markedEvaluation D X = PowerSeries.C X * PowerSeries.map C D := by
    change X.eval₂ _ _ = _
    rw [eval₂_X]
  rw [hx]

/-- Coefficient extraction after parameter evaluation is the factorial
Hadamard product. This is a polynomial identity, without PF hypotheses. -/
private theorem coefficient_markedEvaluation {D : PowerSeries ℝ}
    (hD : PowerSeries.constantCoeff D = 0) (f : ℝ[X]) (n : ℕ) :
    C (n.factorial : ℝ) * PowerSeries.coeff n
      (PowerSeries.map C (PowerSeries.exp ℝ) * markedEvaluation D f) =
      factorialHadamardProduct f (singletonExponentialRow D n) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, map_add, mul_add, hf, hg, factorialHadamardProduct_add_left]
  | monomial k a =>
    have heval : markedEvaluation D (monomial k a) =
        PowerSeries.C (C a * X ^ k) * PowerSeries.map C (D ^ k) := by
      change (monomial k a).eval₂ _ _ = _
      simp only [eval₂_monomial, RingHom.comp_apply, mul_pow, ← map_pow]
      rw [← mul_assoc, ← map_mul]
    rw [heval, mul_left_comm, PowerSeries.coeff_C_mul, ← map_mul,
      PowerSeries.coeff_map]
    have heq : C (n.factorial : ℝ) * (C a * X ^ k *
        C (PowerSeries.coeff n (PowerSeries.exp ℝ * D ^ k))) =
        C ((n.factorial : ℝ) * a * PowerSeries.coeff n (PowerSeries.exp ℝ * D ^ k)) *
          X ^ k := by
      simp only [map_mul]
      ring
    rw [heq]
    ext j
    rw [coeff_C_mul_X_pow, coeff_factorialHadamardProduct, coeff_monomial]
    by_cases hj : k = j
    · subst j
      rw [ite_eq_left rfl, Finsupp.single_eq_same, coeff_singletonExponentialRow hD]
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hk]
    · simp only [ite_eq_right (Ne.symm hj), Finsupp.single_eq_of_ne (Ne.symm hj),
        mul_zero, zero_mul]

/-- The literal bipartite EGF coefficient equals the factorial Hadamard
product of the two literal singleton EGF rows. -/
theorem factoredBipartiteRow_eq_factorialHadamardProduct {B D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hD : PowerSeries.constantCoeff D = 0)
    (m n : ℕ) :
    factoredBipartiteRow B D m n =
      factorialHadamardProduct (singletonExponentialRow B m) (singletonExponentialRow D n) := by
  rw [← coefficient_markedEvaluation hD]
  rw [factoredBipartiteRow, factoredBipartiteSeries, ← map_singleton_exponential hB]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    singletonExponentialRow, map_mul]
  have heval : markedEvaluation D (C (m.factorial : ℝ)) =
      PowerSeries.C (C (m.factorial : ℝ)) := by
    change (C (m.factorial : ℝ)).eval₂ _ _ = _
    rw [eval₂_C, RingHom.comp_apply]
  rw [heval, mul_left_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul]
  ring

/-- Swapping the two vertex classes does not change the factorial EGF row. -/
theorem factoredBipartiteRow_swap {B D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hD : PowerSeries.constantCoeff D = 0)
    (m n : ℕ) : factoredBipartiteRow B D m n = factoredBipartiteRow D B n m := by
  rw [factoredBipartiteRow_eq_factorialHadamardProduct hB hD,
    factoredBipartiteRow_eq_factorialHadamardProduct hD hB, factorialHadamardProduct_comm]

/-- The constant coefficient of every factored bipartite row is one. -/
@[simp] theorem coeff_zero_factoredBipartiteRow {B D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hD : PowerSeries.constantCoeff D = 0)
    (m n : ℕ) : (factoredBipartiteRow B D m n).coeff 0 = 1 := by
  rw [factoredBipartiteRow_eq_factorialHadamardProduct hB hD]
  simp only [coeff_factorialHadamardProduct, coeff_zero_singletonExponentialRow hB,
    coeff_zero_singletonExponentialRow hD, Nat.factorial_zero, Nat.cast_one, mul_one]

/-- The row on the second coordinate axis is the constant polynomial one. -/
@[simp] theorem factoredBipartiteRow_zero_right {B D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hD : PowerSeries.constantCoeff D = 0)
    (m : ℕ) : factoredBipartiteRow B D m 0 = 1 := by
  rw [factoredBipartiteRow_eq_factorialHadamardProduct hB hD,
    singletonExponentialRow_zero hD]
  ext k
  cases k with
  | zero => simp [hB]
  | succ k => simp [coeff_one]

/-- The row on the first coordinate axis is the constant polynomial one. -/
@[simp] theorem factoredBipartiteRow_zero_left {B D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hD : PowerSeries.constantCoeff D = 0)
    (n : ℕ) : factoredBipartiteRow B D 0 n = 1 := by
  rw [factoredBipartiteRow_swap hB hD, factoredBipartiteRow_zero_right hD hB]

/-- Both positive linear marked activities give the exact degree `min m n`. -/
theorem natDegree_factoredBipartiteRow {B D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hD : PowerSeries.constantCoeff D = 0)
    (hBn : ∀ j, 0 ≤ PowerSeries.coeff j B) (hDn : ∀ j, 0 ≤ PowerSeries.coeff j D)
    (hB1 : 0 < PowerSeries.coeff 1 B) (hD1 : 0 < PowerSeries.coeff 1 D) (m n : ℕ) :
    (factoredBipartiteRow B D m n).natDegree = min m n := by
  rw [factoredBipartiteRow_eq_factorialHadamardProduct hB hD]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact le_min
      ((natDegree_factorialHadamardProduct_le_left _ _).trans
        (natDegree_singletonExponentialRow_le hB m))
      ((natDegree_factorialHadamardProduct_le_right _ _).trans
        (natDegree_singletonExponentialRow_le hD n))
  · rw [coeff_factorialHadamardProduct]
    exact mul_ne_zero (mul_ne_zero (by positivity)
      (coeff_singletonExponentialRow_pos hB hBn hB1 (min_le_left m n)).ne')
      (coeff_singletonExponentialRow_pos hD hDn hD1 (min_le_right m n)).ne'

/-- PF polynomial symbols give simple real-rooted bipartite rows, including
the constant rows on either coordinate axis. -/
theorem isSimpleRealRooted_factoredBipartiteRow {R S : ℝ[X]}
    (hR : IsPFPolynomial R) (hS : IsPFPolynomial S) (m n : ℕ) :
    IsSimpleRealRooted (factoredBipartiteRow
      ((R - C (R.coeff 0) : ℝ[X]) : PowerSeries ℝ)
      ((S - C (S.coeff 0) : ℝ[X]) : PowerSeries ℝ) m n) := by
  rw [factoredBipartiteRow_eq_factorialHadamardProduct
    (constantCoeff_polynomial_sub R) (constantCoeff_polynomial_sub S)]
  have hF := isPFPolynomial_singletonExponentialRow hR m
  have hG := isPFPolynomial_singletonExponentialRow hS n
  exact isSimpleRealRooted_factorialHadamardProduct hF.splits hG.splits
    (Or.inl hG.roots_nonpos) (by simp)
    (by simp)

/-- Increasing the first coordinate strictly separates the two rows. The
output degrees may agree because of truncation by the second coordinate. -/
theorem strictInterl_factoredBipartiteRow_succ_left {R S : ℝ[X]}
    (hR : IsPFPolynomial R) (hS : IsPFPolynomial S)
    (hR1 : 0 < R.coeff 1) (hS1 : 0 < S.coeff 1) (m n : ℕ) :
    let B : PowerSeries ℝ := ((R - C (R.coeff 0) : ℝ[X]) : PowerSeries ℝ)
    let D : PowerSeries ℝ := ((S - C (S.coeff 0) : ℝ[X]) : PowerSeries ℝ)
    StrictInterl (factoredBipartiteRow B D m n) (factoredBipartiteRow B D (m + 1) n) ∧
      IsCoprime (factoredBipartiteRow B D m n) (factoredBipartiteRow B D (m + 1) n) := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    rw [factoredBipartiteRow_zero_right (constantCoeff_polynomial_sub R)
      (constantCoeff_polynomial_sub S),
      factoredBipartiteRow_zero_right (constantCoeff_polynomial_sub R)
        (constantCoeff_polynomial_sub S)]
    exact ⟨StrictInterl.refl one_ne_zero (by simp), isCoprime_one_left⟩
  rw [factoredBipartiteRow_eq_factorialHadamardProduct
    (constantCoeff_polynomial_sub R) (constantCoeff_polynomial_sub S),
    factoredBipartiteRow_eq_factorialHadamardProduct
    (constantCoeff_polynomial_sub R) (constantCoeff_polynomial_sub S)]
  have hB1 : 0 < PowerSeries.coeff 1
      (((R - C (R.coeff 0) : ℝ[X]) : PowerSeries ℝ)) := by simpa using hR1
  have hD1 : 0 < PowerSeries.coeff 1
      (((S - C (S.coeff 0) : ℝ[X]) : PowerSeries ℝ)) := by simpa using hS1
  apply (strictInterl_singletonExponentialRow hR m).factorialHadamardProduct_right_of_natDegree_lt
    (isPFPolynomial_singletonExponentialRow hR m)
    (isPFPolynomial_singletonExponentialRow hR (m + 1))
    (isPFPolynomial_singletonExponentialRow hS n)
    (by simp) (by simp)
    (coeff_singletonExponentialRow_pos (constantCoeff_polynomial_sub S)
      hS.coeff_polynomial_sub_nonneg hD1 (by lia : 1 ≤ n)).ne'
  rw [natDegree_singletonExponentialRow (constantCoeff_polynomial_sub R)
    hR.coeff_polynomial_sub_nonneg hB1,
    natDegree_singletonExponentialRow (constantCoeff_polynomial_sub R)
      hR.coeff_polynomial_sub_nonneg hB1]
  exact Nat.lt_succ_self m

/-- Increasing the second coordinate gives the same strict separation,
including equal positive output degrees. -/
theorem strictInterl_factoredBipartiteRow_succ_right {R S : ℝ[X]}
    (hR : IsPFPolynomial R) (hS : IsPFPolynomial S)
    (hR1 : 0 < R.coeff 1) (hS1 : 0 < S.coeff 1) (m n : ℕ) :
    let B : PowerSeries ℝ := ((R - C (R.coeff 0) : ℝ[X]) : PowerSeries ℝ)
    let D : PowerSeries ℝ := ((S - C (S.coeff 0) : ℝ[X]) : PowerSeries ℝ)
    StrictInterl (factoredBipartiteRow B D m n) (factoredBipartiteRow B D m (n + 1)) ∧
      IsCoprime (factoredBipartiteRow B D m n) (factoredBipartiteRow B D m (n + 1)) := by
  dsimp only
  rw [factoredBipartiteRow_swap (constantCoeff_polynomial_sub R)
    (constantCoeff_polynomial_sub S) m n,
    factoredBipartiteRow_swap (constantCoeff_polynomial_sub R)
      (constantCoeff_polynomial_sub S) m (n + 1)]
  exact strictInterl_factoredBipartiteRow_succ_left hS hR hS1 hR1 n m

/-- The factored bipartite row has exactly `min m n` distinct negative
roots. The statement includes the empty root multisets on the axes. -/
theorem factoredBipartiteRow_roots {R S : ℝ[X]}
    (hR : IsPFPolynomial R) (hS : IsPFPolynomial S)
    (hR1 : 0 < R.coeff 1) (hS1 : 0 < S.coeff 1) (m n : ℕ) :
    let P := factoredBipartiteRow
      ((R - C (R.coeff 0) : ℝ[X]) : PowerSeries ℝ)
      ((S - C (S.coeff 0) : ℝ[X]) : PowerSeries ℝ) m n
    P.natDegree = min m n ∧ P.roots.card = min m n ∧ P.roots.Nodup ∧
      ∀ r ∈ P.roots, r < 0 := by
  let B : PowerSeries ℝ := ((R - C (R.coeff 0) : ℝ[X]) : PowerSeries ℝ)
  let D : PowerSeries ℝ := ((S - C (S.coeff 0) : ℝ[X]) : PowerSeries ℝ)
  have hB : PowerSeries.constantCoeff B = 0 := constantCoeff_polynomial_sub R
  have hD : PowerSeries.constantCoeff D = 0 := constantCoeff_polynomial_sub S
  have hs := isSimpleRealRooted_factoredBipartiteRow hR hS m n
  have hdeg : (factoredBipartiteRow B D m n).natDegree = min m n :=
    natDegree_factoredBipartiteRow hB hD hR.coeff_polynomial_sub_nonneg
      hS.coeff_polynomial_sub_nonneg (by simpa [B] using hR1) (by simpa [D] using hS1) m n
  have hpf : IsPFPolynomial (factoredBipartiteRow B D m n) := by
    apply IsPFPolynomial.of_realRooted_nonneg _ hs.2.1
    rw [factoredBipartiteRow_eq_factorialHadamardProduct hB hD]
    exact (isPFPolynomial_singletonExponentialRow hR m).hasNonnegCoeffs.factorialHadamardProduct
      (isPFPolynomial_singletonExponentialRow hS n).hasNonnegCoeffs
  refine ⟨hdeg, hs.2.1.natDegree_eq_card_roots.symm.trans hdeg, hs.2.2.roots_nodup, ?_⟩
  intro r hr
  apply lt_of_le_of_ne (hpf.roots_nonpos r hr)
  intro hr0
  subst r
  have hroot := (mem_roots hs.1).mp hr
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_zero_factoredBipartiteRow hB hD] at hroot
  exact one_ne_zero hroot

end RealRooted.ExponentialRows
