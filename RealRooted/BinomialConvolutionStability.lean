module

public import RealRooted.BinomialConvolution
public import RealRooted.BinomialConvolutionCoordinate
public import RealRooted.MultivariateStability
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Stability under binomial convolution

Substitute `t = a u + b v`, apply the two sequence maps with separate output
variables, and identify the outputs. The selected-variable hypothesis includes
spectator variables and is kept distinct from interval-only preservation.
Source: the derived closure argument in RealRooted #2360.
-/

public section

open Polynomial Finset

namespace RealRooted

noncomputable section

private def splitCoordinate {σ : Type*} [DecidableEq σ] (q : σ) (a b : ℝ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial (Option σ) ℝ :=
  MvPolynomial.aeval fun i => if i = q then
    MvPolynomial.C a * MvPolynomial.X (some q) + MvPolynomial.C b * MvPolynomial.X none
    else MvPolynomial.X (some i)

private lemma eval_complexify_eq_aeval {σ : Type*} (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    MvPolynomial.eval z (complexifyMv p) = MvPolynomial.aeval z p := by
  simp only [complexifyMv, MvPolynomial.eval_map, MvPolynomial.aeval_def,
    ]
  rfl

private theorem splitCoordinate_stable {σ : Type*} [DecidableEq σ]
    (q : σ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : MvPolynomial σ ℝ} (hp : MvRealStable p) :
    MvRealStable (splitCoordinate q a b p) := by
  intro z hz
  rw [eval_complexify_eq_aeval, splitCoordinate, MvPolynomial.comp_aeval_apply]
  have he : (fun i => MvPolynomial.aeval z
      (if i = q then MvPolynomial.C a * MvPolynomial.X (some q) +
        MvPolynomial.C b * MvPolynomial.X none else MvPolynomial.X (some i))) =
      fun i => if i = q then (a : ℂ) * z (some q) + (b : ℂ) * z none else z (some i) := by
    funext i
    split_ifs <;> simp
  rw [he, ← eval_complexify_eq_aeval]
  apply hp
  intro i
  split_ifs
  · change 0 < ((a : ℂ) * z (some q) + (b : ℂ) * z none).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact add_pos (mul_pos ha (hz (some q))) (mul_pos hb (hz none))
  · exact hz (some i)

private theorem splitCoordinate_monomial {σ : Type*} [DecidableEq σ]
    (q : σ) (a b : ℝ) (d : σ →₀ ℕ) (c : ℝ) :
    splitCoordinate q a b (MvPolynomial.monomial d c) =
      (MvPolynomial.C a * MvPolynomial.X (some q) +
          MvPolynomial.C b * MvPolynomial.X none) ^ (d q) *
        MvPolynomial.rename some (MvPolynomial.monomial (d.erase q) c) := by
  have hfactor : (MvPolynomial.monomial d c : MvPolynomial σ ℝ) =
      MvPolynomial.X q ^ (d q) * MvPolynomial.monomial (d.erase q) c := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, Finsupp.single_add_erase]
  rw [hfactor, map_mul, map_pow]
  have hx : splitCoordinate q a b (MvPolynomial.X q) =
      MvPolynomial.C a * MvPolynomial.X (some q) +
        MvPolynomial.C b * MvPolynomial.X none := by simp [splitCoordinate]
  rw [hx]
  congr 1
  rw [splitCoordinate, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  simp only [MvPolynomial.algebraMap_eq, map_mul, map_pow, map_prod,
    MvPolynomial.rename_C, MvPolynomial.rename_X, Finsupp.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hiq : i ≠ q := by
    intro h
    subst i
    simp at hi
  simp only [ite_eq_right hiq]

private theorem degreeOf_spectator {σ : Type*}
    (q : σ) (d : σ →₀ ℕ) {c : ℝ} (hc : c ≠ 0) :
    (MvPolynomial.rename some (MvPolynomial.monomial (d.erase q) c)).degreeOf (some q) = 0 ∧
      (MvPolynomial.rename some (MvPolynomial.monomial (d.erase q) c)).degreeOf none = 0 := by
  classical
  constructor
  · rw [MvPolynomial.degreeOf_rename_of_injective (Option.some_injective σ),
      MvPolynomial.degreeOf_monomial_eq _ _ hc, Finsupp.erase_same]
  · rw [MvPolynomial.rename_monomial, MvPolynomial.degreeOf_monomial_eq _ _ hc,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)]

private theorem degreeOf_splitCoordinate_le {σ : Type*} [DecidableEq σ]
    (q : σ) (a b : ℝ) (p : MvPolynomial σ ℝ) (r : Option σ)
    (hr : r = some q ∨ r = none) :
    (splitCoordinate q a b p).degreeOf r ≤ p.degreeOf q := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  have hc : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [splitCoordinate_monomial]
  have hs : (MvPolynomial.rename some (MvPolynomial.monomial (d.erase q)
      (p.coeff d))).degreeOf r = 0 := by
    rcases hr with rfl | rfl
    · exact (degreeOf_spectator q d hc).1
    · exact (degreeOf_spectator q d hc).2
  have hlin : (MvPolynomial.C a * MvPolynomial.X (some q) +
      MvPolynomial.C b * MvPolynomial.X (none : Option σ)).degreeOf r ≤ 1 := by
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le
    · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (by simp))
    · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (by simp))
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  rw [hs, add_zero]
  exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
    ((Nat.mul_le_mul_left _ hlin).trans (by
      simpa only [mul_one] using MvPolynomial.monomial_le_degreeOf q hd))

private theorem sequenceMapAt_pos_sum_pow {σ : Type*}
    (P Q : ℕ → ℝ[X]) (u v : σ) (huv : u ≠ v) (a b : ℝ) (n : ℕ) :
    sequenceMapAt Q v (sequenceMapAt P u
      ((MvPolynomial.C a * MvPolynomial.X u + MvPolynomial.C b * MvPolynomial.X v) ^ n)) =
      ∑ k ∈ range (n + 1), MvPolynomial.C ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) *
        polynomialAt u (P k) * polynomialAt v (Q (n - k)) := by
  classical
  have hx (B : ℕ → ℝ[X]) (i : σ) (j : ℕ) :
      sequenceMapAt B i (MvPolynomial.X i ^ j) = polynomialAt i (B j) := by
    simpa only [polynomialAt, map_pow, Polynomial.aeval_X, basisTransform_X_pow] using
      sequenceMapAt_polynomialAt B i (X ^ j)
  have hexp : (MvPolynomial.C a * MvPolynomial.X u + MvPolynomial.C b * MvPolynomial.X v) ^ n =
      ∑ k ∈ range (n + 1), MvPolynomial.C ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) *
        MvPolynomial.X u ^ k * MvPolynomial.X v ^ (n - k) := by
    rw [add_pow]
    apply sum_congr rfl
    intro k _
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [hexp, map_sum, map_sum]
  apply sum_congr rfl
  intro k _
  let c : ℝ := (n.choose k : ℝ) * a ^ k * b ^ (n - k)
  change sequenceMapAt Q v (sequenceMapAt P u
    (MvPolynomial.C c * MvPolynomial.X u ^ k * MvPolynomial.X v ^ (n - k))) = _
  rw [sequenceMapAt_mul P u _ _ (MvPolynomial.degreeOf_X_pow_of_ne _ huv)]
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, hx]
  rw [mul_comm (MvPolynomial.C c * polynomialAt u (P k)), sequenceMapAt_mul Q v]
  · rw [hx]
    ring
  · exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      (by rw [degreeOf_polynomialAt_of_ne u v huv.symm]))

private theorem rename_pos_sum_pow {σ : Type*}
    (P Q : ℕ → ℝ[X]) (q : σ) (a b : ℝ) (n : ℕ) :
    MvPolynomial.rename (fun i : Option σ => i.getD q)
      (sequenceMapAt Q none (sequenceMapAt P (some q)
        ((MvPolynomial.C a * MvPolynomial.X (some q) +
          MvPolynomial.C b * MvPolynomial.X none) ^ n))) =
      polynomialAt q (binomialConvolution P Q a b n) := by
  classical
  rw [sequenceMapAt_pos_sum_pow P Q (some q) none (by simp), map_sum,
    binomialConvolution, map_sum]
  apply sum_congr rfl
  intro k _
  simp only [map_mul, MvPolynomial.rename_C, rename_polynomialAt,
    Option.getD_some, Option.getD_none]
  simp only [polynomialAt, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- The selected-coordinate map of a binomial convolution is positive splitting,
then the two separate-coordinate maps, then diagonal variable identification. -/
theorem sequenceMapAt_binomialConvolution {σ : Type*} [DecidableEq σ]
    (P Q : ℕ → ℝ[X]) (q : σ) (a b : ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.rename (fun i : Option σ => i.getD q)
      (sequenceMapAt Q none (sequenceMapAt P (some q)
        (MvPolynomial.aeval (fun i => if i = q then
          MvPolynomial.C a * MvPolynomial.X (some q) + MvPolynomial.C b * MvPolynomial.X none
          else MvPolynomial.X (some i)) p))) =
      sequenceMapAt (binomialConvolution P Q a b) q p := by
  change MvPolynomial.rename _
    (sequenceMapAt Q none (sequenceMapAt P (some q) (splitCoordinate q a b p))) = _
  induction p using MvPolynomial.induction_on' with
  | add p t hp ht => rw [map_add, map_add, map_add, map_add, hp, ht, map_add]
  | monomial d c =>
      by_cases hc : c = 0
      · subst c
        simp
      have hs := degreeOf_spectator q d hc
      rw [splitCoordinate_monomial, sequenceMapAt_mul P (some q) _ _ hs.1,
        sequenceMapAt_mul Q none _ _ hs.2, map_mul, rename_pos_sum_pow,
        MvPolynomial.rename_rename]
      have he : (fun i : Option σ => i.getD q) ∘ some = id := rfl
      rw [he, MvPolynomial.rename_id, AlgHom.id_apply, sequenceMapAt_monomial]
      have hm : (MvPolynomial.monomial (d.erase q) c : MvPolynomial σ ℝ) =
          MvPolynomial.C c * MvPolynomial.monomial (d.erase q) 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hm]
      ring

/-- Positive weighted binomial convolution preserves selected-variable real
stability, allowing zero outputs, with arbitrary unchanged spectator variables.
Only degrees through `N` of the two source sequence maps are needed. -/
theorem PreservesStabilityAt.binomialConvolution {N : ℕ} {P Q : ℕ → ℝ[X]}
    (hP : PreservesStabilityAt N P) (hQ : PreservesStabilityAt N Q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PreservesStabilityAt N (binomialConvolution P Q a b) := by
  intro σ q p hdeg hp
  classical
  have hs := splitCoordinate_stable q ha hb hp
  have hPu := hP (Option σ) (some q) (splitCoordinate q a b p)
    ((degreeOf_splitCoordinate_le q a b p (some q) (Or.inl rfl)).trans hdeg) hs
  have hQv : MvRealStableOrZero
      (sequenceMapAt Q none (sequenceMapAt P (some q) (splitCoordinate q a b p))) := by
    rcases hPu with hz | hstable
    · rw [hz, map_zero]
      exact MvRealStableOrZero.zero
    · apply hQ (Option σ) none _ ?_ hstable
      exact (degreeOf_sequenceMapAt_le P (some q) none (by simp) _).trans
        ((degreeOf_splitCoordinate_le q a b p none (Or.inr rfl)).trans hdeg)
  have hout := hQv.rename (fun i : Option σ => i.getD q)
  rw [show splitCoordinate q a b p = MvPolynomial.aeval (fun i => if i = q then
      MvPolynomial.C a * MvPolynomial.X (some q) + MvPolynomial.C b * MvPolynomial.X none
      else MvPolynomial.X (some i)) p from rfl, sequenceMapAt_binomialConvolution] at hout
  exact hout

/-- Replacing one coordinate by a positive sum of two fresh coordinates
preserves real stability with all spectators unchanged. -/
theorem MvRealStable.substitute_pos_sum {σ : Type*} [DecidableEq σ]
    (q : σ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : MvPolynomial σ ℝ} (hp : MvRealStable p) :
    MvRealStable (MvPolynomial.aeval (fun i => if i = q then
      MvPolynomial.C a * MvPolynomial.X (some q) + MvPolynomial.C b * MvPolynomial.X none
      else MvPolynomial.X (some i)) p) :=
  splitCoordinate_stable q ha hb hp

end
end RealRooted
