module

public import RealRooted.Interlacing.PencilPreserver
import RealRooted.IteratedDerivativeShift
import RealRooted.PFPolynomial.Closure
public import RealRooted.PFPolynomial
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Strict-to-weak closure for Pólya-frequency preservers

This module proves the finite-polynomial strict-to-weak transfer behind
Brändén, *Linear transformations preserving the Pólya frequency property*,
Corollary 3.5, arXiv:math/0403364.  Iterated nonnegative derivative shifts
approximate every Pólya-frequency polynomial by negative-simple polynomials,
so a linear map preserving the latter class preserves the former as well.
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted

/-- A linear map carries coefficientwise-convergent, uniformly degree-bounded
polynomial sequences to coefficientwise-convergent sequences. -/
theorem tendsto_coeff_linearMap_apply_of_coeff_tendsto
    (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    {p : ℕ → ℝ[X]} {p₀ : ℝ[X]} {d : ℕ}
    (hdeg : ∀ n, (p n).natDegree ≤ d)
    (hcoeff : ∀ i, Tendsto (fun n => (p n).coeff i) atTop
      (𝓝 (p₀.coeff i))) :
    ∀ j, Tendsto (fun n => (T (p n)).coeff j) atTop (𝓝 ((T p₀).coeff j)) := by
  have hdeg₀ : p₀.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    refine tendsto_nhds_unique (hcoeff i) ?_
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _) hi)]
  intro j
  have key {q : ℝ[X]} (hq : q.natDegree ≤ d) : (T q).coeff j =
      ∑ i ∈ Finset.range (d + 1), q.coeff i * (T (X ^ i)).coeff j := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)]
    simp [map_sum, ← Polynomial.smul_eq_C_mul]
  rw [show (fun n => (T (p n)).coeff j) = fun n => ∑ i ∈ Finset.range (d + 1),
    (p n).coeff i * (T (X ^ i)).coeff j from funext fun n => key (hdeg n), key hdeg₀]
  exact tendsto_finsetSum _ fun i _ => (hcoeff i).mul_const _

/-- A negative-simple polynomial is Pólya-frequency. -/
theorem IsNegativeSimple.isPFPolynomial {p : ℝ[X]}
    (hp : IsNegativeSimple p) : IsPFPolynomial p := by
  have hnn : HasNonnegCoeffs p :=
    ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hp.2.1).2
      ⟨hp.2.2.2.1, fun r hr => (hp.2.2.2.2 r hr).le⟩).1
  exact IsPFPolynomial.of_realRooted_nonneg hnn hp.2.1

/-- A linear map preserving negative-simple polynomials through a fixed degree
also preserves Pólya-frequency polynomials through that degree. -/
theorem isPFPolynomial_map_of_isNegativeSimple_of_natDegree_le
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {d : ℕ}
    (hT : ∀ {q : ℝ[X]}, IsNegativeSimple q ->
      q.natDegree ≤ d -> IsPFPolynomial (T q))
    {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hpdeg : p.natDegree ≤ d) :
    IsPFPolynomial (T p) := by
  by_cases hp₀ : p = 0
  · simpa [hp₀] using IsPFPolynomial.zero
  have hp_splits : p.Splits := hp.ne_zero_and_splits hp₀ |>.2
  let eps : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  let q : ℕ → ℝ[X] := fun k => iterateTDeriv (-(eps k)) p.natDegree p
  have heps_pos (n : ℕ) : 0 < eps n := Nat.one_div_pos_of_nat
  have hq_negative (n : ℕ) : IsNegativeSimple (q n) := by
    have hq_coeff_zero : 0 < (q n).coeff 0 :=
      coeff_zero_iterateTDeriv_neg_pos_of_natDegree_le
        (heps_pos n) hp.hasNonnegCoeffs hp₀ le_rfl
    refine ⟨iterateTDeriv_ne_zero hp₀, splits_iterateTDeriv_all hp_splits _,
      hasSimpleRoots_iterateTDeriv_neg_of_natDegree_le (heps_pos n) hp₀ hp_splits le_rfl,
      hasPosLeadingCoeff_iterateTDeriv.mpr (hp.hasNonnegCoeffs.pos_leadingCoeff hp₀),
      fun r hr => lt_of_le_of_ne (roots_nonpos_of_hasNonnegCoeffs
        (hp.hasNonnegCoeffs.iterateTDeriv_neg (heps_pos n).le _) r hr) ?_⟩
    rintro rfl
    have := isRoot_of_mem_roots hr
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero] at this
    exact hq_coeff_zero.ne' this
  have hq_degree : ∀ n, (q n).natDegree ≤ d := fun n => by simpa [q] using hpdeg
  have hneg_eps : Tendsto (fun n => -(eps n)) atTop (𝓝 0) := by
    simpa [eps, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hq_coeff : ∀ i, Tendsto (fun n => (q n).coeff i) atTop (𝓝 (p.coeff i)) := fun i => by
    simpa [Function.comp_def, iterateTDeriv_zero_eps, q] using
      (continuousAt_coeff_iterateTDeriv_zero p.natDegree p i).tendsto.comp hneg_eps
  apply IsPFPolynomial.of_coeff_tendsto (fun n => hT (hq_negative n) (hq_degree n))
  exact tendsto_coeff_linearMap_apply_of_coeff_tendsto T hq_degree hq_coeff

/-- A linear operator preserving every negative-simple polynomial preserves
every Pólya-frequency polynomial. -/
theorem isPFPolynomial_map_of_isNegativeSimple
    (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ {q : ℝ[X]}, IsNegativeSimple q → IsPFPolynomial (T q)) {p : ℝ[X]}
    (hp : IsPFPolynomial p) : IsPFPolynomial (T p) :=
  isPFPolynomial_map_of_isNegativeSimple_of_natDegree_le T
    (fun hq _ => hT hq) hp le_rfl

end RealRooted
