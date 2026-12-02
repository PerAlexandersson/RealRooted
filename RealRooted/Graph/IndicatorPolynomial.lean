module

public import Mathlib.Basic.Complex.Basic
public import RealRooted.Graph.IndependencePolynomial.Basic
import RealRooted.Graph.IndependencePolynomial.ClawFree
public import RealRooted.Graph.ClawFree
import RealRooted.Mathlib.Probability.CoeffDistribution

/-!
# Finite indicator generating polynomials

The indicator expansion in RealRooted issue #2694, equations (1), (3), and (4).
Finite configuration weights suffice; no probability measure is required.
Independent thinning is integrated out as a product of Bernoulli factors.

Source: [RealRooted issue #2694](https://github.com/PerAlexandersson/RealRooted/issues/2694).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Graph

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

/-- The probability generating polynomial of the size of a finite random set. -/
def indicatorPolynomial (mass : Ω → ℝ) (events : Ω → Finset V) : ℝ[X] :=
  ∑ ω, C (mass ω) * X ^ (events ω).card

/-- The total weight of configurations in which all specified events occur. -/
def indicatorJointWeight (mass : Ω → ℝ) (events : Ω → Finset V) (S : Finset V) : ℝ :=
  ∑ ω, if S ⊆ events ω then mass ω else 0

/-- Integrating independent retention of each occurring event gives these Bernoulli factors. -/
def thinnedIndicatorPolynomial (mass : Ω → ℝ) (events : Ω → Finset V)
    (r : V → ℝ) : ℝ[X] :=
  ∑ ω, C (mass ω) * ∏ v ∈ events ω, (C (1 - r v) + C (r v) * X)

omit [Fintype V] [DecidableEq V] in
/-- The coefficient of the count PGF is the probability mass of that count. -/
theorem indicatorPolynomial_coeff (mass : Ω → ℝ) (events : Ω → Finset V) (n : ℕ) :
    (indicatorPolynomial mass events).coeff n =
      ∑ ω, if (events ω).card = n then mass ω else 0 := by
  simp only [indicatorPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero, eq_comm]

omit [DecidableEq V] in
/-- The count degree is bounded by the size of its index set, even when weights vanish. -/
theorem indicatorPolynomial_natDegree_le (mass : Ω → ℝ) (events : Ω → Finset V) :
    (indicatorPolynomial mass events).natDegree ≤ Fintype.card V := by
  unfold indicatorPolynomial
  apply natDegree_sum_le_of_forall_le
  intro ω _
  apply (natDegree_C_mul_le _ _).trans
  simpa only [natDegree_X_pow] using (events ω).card_le_univ

omit [Fintype V] [DecidableEq V] in
/-- Complex evaluation is the finite weighted PGF sum. -/
theorem indicatorPolynomial_eval_map (mass : Ω → ℝ) (events : Ω → Finset V) (z : ℂ) :
    ((indicatorPolynomial mass events).map Complex.ofRealHom).eval z =
      ∑ ω, (mass ω : ℂ) * z ^ (events ω).card := by
  simp only [indicatorPolynomial, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- Keeping every event recovers the original count. -/
theorem thinnedIndicatorPolynomial_one (mass : Ω → ℝ) (events : Ω → Finset V) :
    thinnedIndicatorPolynomial mass events (fun _ => 1) = indicatorPolynomial mass events := by
  simp [thinnedIndicatorPolynomial, indicatorPolynomial]

/-- The joint-event expansion, including arbitrary independent thinning. -/
theorem thinnedIndicatorPolynomial_comp_X_add_one (mass : Ω → ℝ)
    (events : Ω → Finset V) (r : V → ℝ) :
    (thinnedIndicatorPolynomial mass events r).comp (X + C 1) =
      ∑ S : Finset V, C (indicatorJointWeight mass events S * ∏ v ∈ S, r v) * X ^ S.card := by
  classical
  have hfactor (v : V) :
      (C (1 - r v) + C (r v) * X).comp (X + C 1) = C (r v) * X + 1 := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    simp only [mul_add, C_1, mul_one]
    rw [C_sub, C_1]
    ring
  have hexpand (T : Finset V) :
      (∏ v ∈ T, (C (r v) * X + 1 : ℝ[X])) =
        ∑ S : Finset V, if S ⊆ T then C (∏ v ∈ S, r v) * X ^ S.card else 0 := by
    rw [Finset.prod_add_one, ← Finset.sum_filter]
    simp only [prod_mul_distrib, prod_const, ← map_prod]
    congr 1
    ext S
    simp
  simp only [thinnedIndicatorPolynomial, Polynomial.sum_comp, mul_comp, C_comp,
    Polynomial.prod_comp, hfactor, hexpand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [indicatorJointWeight, sum_mul, map_sum, map_mul, sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [mul_assoc]

/-- The unthinned indicator expansion. -/
theorem indicatorPolynomial_comp_X_add_one (mass : Ω → ℝ) (events : Ω → Finset V) :
    (indicatorPolynomial mass events).comp (X + C 1) =
      ∑ S : Finset V, C (indicatorJointWeight mass events S) * X ^ S.card := by
  simpa only [thinnedIndicatorPolynomial_one, prod_const_one, mul_one] using
    thinnedIndicatorPolynomial_comp_X_add_one mass events (fun _ => 1)

/-- Vanishing on conflicting sets and multiplicativity on independent sets give the
weighted independence polynomial. -/
theorem thinnedIndicatorPolynomial_comp_eq_weightedIndepPoly
    (G : SimpleGraph V) [DecidableRel G.Adj] (mass : Ω → ℝ)
    (events : Ω → Finset V) (q r : V → ℝ)
    (hjoint : ∀ S, indicatorJointWeight mass events S =
      if G.IsIndepSet (S : Set V) then ∏ v ∈ S, q v else 0) :
    (thinnedIndicatorPolynomial mass events r).comp (X + C 1) =
      weightedIndepPoly G (fun v => r v * q v) := by
  classical
  rw [thinnedIndicatorPolynomial_comp_X_add_one, weightedIndepPoly, weightedIndepPolyOn,
    indepSetsOn, powerset_univ, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [hjoint]
  split_ifs
  · simp only [map_mul, prod_mul_distrib, ← map_prod]
    ring
  · simp

omit [Fintype V] in
/-- The claw-free weighted independence theorem applies to any such finite indicator family. -/
theorem thinnedIndicatorPolynomial_splits_of_clawFree [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ClawFree G)
    (mass : Ω → ℝ) (events : Ω → Finset V) (q r : V → ℝ)
    (hq : ∀ v, 0 ≤ q v) (hr : ∀ v, 0 ≤ r v)
    (hjoint : ∀ S, indicatorJointWeight mass events S =
      if G.IsIndepSet (S : Set V) then ∏ v ∈ S, q v else 0) :
    (thinnedIndicatorPolynomial mass events r).Splits := by
  have : Fintype V := Fintype.ofFinite V
  apply (splits_iff_comp_splits_of_natDegree_eq_one
    (g := X + C 1) (by simp)).mpr
  rw [thinnedIndicatorPolynomial_comp_eq_weightedIndepPoly G mass events q r hjoint]
  exact clawFree_weightedIndepPoly_splits hG _ (fun v => mul_nonneg (hr v) (hq v))

omit [Fintype V] [DecidableEq V] in
/-- Nonnegative configuration weights and retention probabilities give nonnegative coefficients. -/
theorem thinnedIndicatorPolynomial_coeff_nonneg (mass : Ω → ℝ) (events : Ω → Finset V)
    (r : V → ℝ) (hmass : ∀ ω, 0 ≤ mass ω) (hr : ∀ v, r v ∈ Set.Icc 0 1) (n : ℕ) :
    0 ≤ (thinnedIndicatorPolynomial mass events r).coeff n := by
  rw [thinnedIndicatorPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro ω _
  apply (show HasNonnegCoeffs (C (mass ω) *
    ∏ v ∈ events ω, (C (1 - r v) + C (r v) * X)) from ?_)
  apply HasNonnegCoeffs.mul
  · exact hasNonnegCoeffs_C (hmass ω)
  · apply hasNonnegCoeffs_finsetProd
    intro v _
    exact (hasNonnegCoeffs_C (sub_nonneg.mpr (hr v).2)).add
      ((hasNonnegCoeffs_C (hr v).1).mul hasNonnegCoeffs_X)

omit [Fintype V] [DecidableEq V] in
/-- Normalized configuration weights give a normalized generating polynomial. -/
theorem thinnedIndicatorPolynomial_eval_one (mass : Ω → ℝ) (events : Ω → Finset V)
    (r : V → ℝ) (hmass : ∑ ω, mass ω = 1) :
    (thinnedIndicatorPolynomial mass events r).eval 1 = 1 := by
  simp only [thinnedIndicatorPolynomial, eval_finsetSum, eval_mul, eval_C, eval_prod,
    eval_add, eval_X, mul_one, sub_add_cancel, prod_const_one]
  exact hmass

/-- A normalized real-rooted nonnegative polynomial is a product of Bernoulli PGFs.
The parameters are in `(0,1]`; an empty root multiset gives the constant polynomial `1`. -/
theorem exists_bernoulli_factors {p : ℝ[X]} (hp : p.Splits)
    (hnn : ∀ n, 0 ≤ p.coeff n) (h1 : p.eval 1 = 1) :
    ∃ θ : Multiset ℝ, (∀ t ∈ θ, t ∈ Set.Ioc 0 1) ∧
      p = (θ.map fun t => C (1 - t) + C t * X).prod := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at h1
  refine ⟨p.roots.map (fun a => (1 - a)⁻¹), ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp ht
    have ha0 := roots_nonpos_of_coeff_nonneg hnn ha
    exact ⟨inv_pos.mpr (by linarith), (inv_le_one₀ (by linarith : 0 < 1 - a)).mpr
      (by linarith)⟩
  · apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    apply Polynomial.funext
    intro z
    have h := aeval_div_eval_one_eq_prod hp hnn hp0 z
    simpa only [h1, Complex.ofReal_one, div_one, eval_map_algebraMap,
      Multiset.map_map, map_multiset_prod, Function.comp_def, map_add, map_mul,
      aeval_C, aeval_X, Complex.coe_algebraMap] using h

end RealRooted.Graph
