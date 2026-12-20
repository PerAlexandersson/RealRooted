module

public import RealRooted.RankTwoMatching
import RealRooted.RankTwoMatching.Endpoint
import RealRooted.HeilmannLieb
public import RealRooted.PFPolynomial

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace RealRooted.Graph

/-- The binomial coefficient transform realized by a rank-two weighted
complete-graph matching model. -/
def rankTwoBinomialTransform (p : ℝ[X]) (M : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (M + 1),
    monomial k
      ((k.factorial : ℝ) *
        ∑ j ∈ Finset.range (p.natDegree + 1),
          p.coeff j * (Nat.choose j k : ℝ) * (Nat.choose (M - j) k : ℝ))

theorem coeff_rankTwoBinomialTransform (p : ℝ[X]) (M k : ℕ) :
    (rankTwoBinomialTransform p M).coeff k =
      if k ≤ M then
        (k.factorial : ℝ) *
          ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff j * (Nat.choose j k : ℝ) * (Nat.choose (M - j) k : ℝ)
      else 0 := by
  classical
  simp [rankTwoBinomialTransform, Polynomial.coeff_monomial, Finsupp.single_apply]

theorem natDegree_rankTwoBinomialTransform_le (p : ℝ[X]) (M : ℕ) :
    (rankTwoBinomialTransform p M).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_rankTwoBinomialTransform]
  by_cases hkM : k ≤ M
  · rw [ite_eq_left hkM]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ p.natDegree := by simpa using Finset.mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by lia)]
    simp
  · rw [ite_eq_right hkM]

/-- The rank-two binomial transform preserves PF polynomials with constant
coefficient one when the ambient size bounds the degree. -/
theorem rankTwoBinomialTransform_isPF
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hconst : p.coeff 0 = 1)
    {M : ℕ} (hdegree : p.natDegree ≤ M) :
    IsPFPolynomial (rankTwoBinomialTransform p M) := by
  classical
  obtain ⟨a, b, ha, hb, hmoment⟩ :=
    exists_nonneg_completeGraphRankTwoWeight_eq_coeff_sum hp hconst hdegree
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hconst
  have heval : 0 < p.eval 1 :=
    eval_pos_of_hasNonnegCoeffs hp.hasNonnegCoeffs hp0 one_pos
  suffices rankTwoBinomialTransform p M = C (p.eval 1) * weightedMatchingPolynomialByEdges
      (_root_.SimpleGraph.completeGraph (Fin M)) (completeGraphRankTwoWeight a b) by
    rw [this]
    exact (weightedMatchingPolynomialByEdges_isPFPolynomial _ _
      (completeGraphRankTwoWeight_nonneg a b ha hb)).const_mul heval
  ext k
  rw [coeff_rankTwoBinomialTransform, coeff_C_mul, coeff_weightedMatchingPolynomialByEdges,
    hmoment]
  split_ifs with hk
  · rfl
  · exact (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => by
      simp [Nat.choose_eq_zero_of_lt (show M - j < k by lia)])).symm

end RealRooted.Graph
