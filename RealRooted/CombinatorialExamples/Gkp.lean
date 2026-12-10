module

public import RealRooted.MaWang.EndpointMultiplicity
public import RealRooted.RootLocation.Basic
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.MaWang.StrictStep

/-!
# Zeros of GKP linear combinations

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `Defs.lean`, `EventuallyConstantParams.lean`,
`LinearCombinationsOperators.lean`, and `LinearCombinationsZeros.lean`,
for Antonio J. Durán, Mario Pérez, and Juan L. Varona,
*Zeros of GKP sequences of polynomials*, arXiv:2607.06578v1.

We define the shifted sequences by their differential recurrence. Theorem 1.3(1)
is obtained from the Ma--Wang endpoint step, and the linear-combination identity
from the existing polynomial basis transform. No combinatorial identification
or conjecture is used.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Gkp

/-- The shifted GKP differential operator, with parameters in the paper's order. -/
def step (v u : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (C (2 * u) * X + C (u + v)) * p - C 2 * (X * (X + 1)) * p.derivative

/-- The shifted GKP sequence for a varying first parameter and constant `u`.
The first parameter is indexed from `1`. -/
def polynomial (φ : ℕ → ℝ) (u : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => step (φ (n + 1)) u (polynomial φ u n)

/-- The linear combination `q_n = ∑_{j=0}^K γ_j s_{n-j}^{v,u}(2X+1)`.
The shifted summands are defined directly by recurrence. -/
def linearCombination (v u : ℝ) (γ : ℕ → ℝ) (K n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (K + 1), C (γ j) * polynomial (fun _ ↦ v) u (n - j)

/-- The auxiliary polynomial with coefficients in descending order. -/
def auxiliaryPolynomial (γ : ℕ → ℝ) (K : ℕ) : ℝ[X] :=
  ∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)

private lemma step_C_mul (v u c : ℝ) (p : ℝ[X]) :
    step v u (C c * p) = C c * step v u p := by
  simp only [step, derivative_C_mul]
  ring

/-- The sign-normalized shifted operator is a Ma--Wang endpoint step. -/
theorem step_eq_C_mul_endpointStep (v u : ℝ) (p : ℝ[X]) :
    step v u p = C (-2) * MaWang.endpointStep 1 (-u) (-(u + v) / 2) p := by
  simp only [step, MaWang.endpointStep]
  have h : C (-(u + v) / 2) * C (2 : ℝ) = -C (u + v) := by
    rw [← map_mul, ← map_neg]
    congr 1
    ring
  rw [map_mul]
  simp only [map_neg, map_ofNat, map_one] at h ⊢
  linear_combination p * h

private lemma basisTransform_X_mul (v u : ℝ) (p : ℝ[X]) :
    basisTransform (polynomial (fun _ ↦ v) u) (X * p) =
      step v u (basisTransform (polynomial (fun _ ↦ v) u) p) := by
  have h := basisTransform_X_mul_of_succ_derivative (polynomial (fun _ ↦ v) u)
    (C (2 * u) * X + C (u + v)) (-C 2 * (X * (X + 1)))
    (fun _ ↦ by simp only [polynomial, step, neg_mul, sub_eq_add_neg]) p
  simpa only [step, neg_mul, sub_eq_add_neg] using h

private lemma basisTransform_X_sub_C_mul (v u t : ℝ) (p : ℝ[X]) :
    basisTransform (polynomial (fun _ ↦ v) u) ((X - C t) * p) =
      step (v - t) u (basisTransform (polynomial (fun _ ↦ v) u) p) := by
  have h := (basisTransformₗ (polynomial (fun _ ↦ v) u)).map_sub (X * p) (C t * p)
  change basisTransform _ (X * p - C t * p) = _ at h
  rw [sub_mul, h, basisTransformₗ_apply, basisTransformₗ_apply,
    basisTransform_X_mul, ← smul_eq_C_mul, basisTransform_smul]
  simp only [step, map_sub, map_add]
  ring

private lemma basisTransform_product (v u : ℝ) (θ : ℕ → ℝ) (K : ℕ) :
    basisTransform (polynomial (fun _ ↦ v) u)
      (∏ i ∈ Icc 1 K, (X - C (θ i))) =
        polynomial (fun i ↦ v - θ i) u K := by
  induction K with
  | zero =>
    simp only [Icc_eq_empty_of_lt (by lia : 0 < 1), prod_empty]
    rw [← C_1, basisTransform_C]
    simp only [polynomial, C_1, mul_one]
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by lia), mul_comm,
      basisTransform_X_sub_C_mul, ih]
    rfl

/-- Factorization of the auxiliary polynomial identifies the linear combination
with a sequence whose first `K` parameters are shifted by the auxiliary roots.
This is the valid identity of Remark 6.1; no reduction to `v = 0` is used. -/
theorem linearCombination_eq_polynomial {γ θ : ℕ → ℝ} {K n : ℕ}
    (hP : auxiliaryPolynomial γ K = ∏ i ∈ Icc 1 K, (X - C (θ i)))
    (v u : ℝ) (hn : K ≤ n) :
    linearCombination v u γ K n =
      polynomial (fun i ↦ if i ≤ K then v - θ i else v) u n := by
  let φ := fun i ↦ if i ≤ K then v - θ i else v
  have hprefix : ∀ m, m ≤ K → polynomial φ u m = polynomial (fun i ↦ v - θ i) u m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [polynomial, φ, ite_eq_left (show m + 1 ≤ K from hm), ih (by lia)]
  have htransform : ∀ m, K ≤ m →
      basisTransform (polynomial (fun _ ↦ v) u)
        (X ^ (m - K) * auxiliaryPolynomial γ K) = polynomial φ u m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, pow_zero, one_mul, hP, basisTransform_product]
      exact (hprefix K le_rfl).symm
    | succ m hm ih =>
      rw [show m + 1 - K = (m - K) + 1 by lia, pow_succ', mul_assoc,
        basisTransform_X_mul, ih]
      simp only [polynomial, φ, ite_eq_right (by lia : ¬ m + 1 ≤ K)]
  rw [← htransform n hn, auxiliaryPolynomial, Finset.mul_sum,
    basisTransform_finset_sum, linearCombination]
  apply Finset.sum_congr rfl
  intro j hj
  have hjK : j ≤ K := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [show X ^ (n - K) * (C (γ j) * X ^ (K - j)) =
      C (γ j) * X ^ (n - j) by
    rw [← mul_assoc, mul_comm (X ^ (n - K)), mul_assoc, ← pow_add,
      show n - K + (K - j) = n - j by lia], basisTransform_C_mul_X_pow]

private def normalized (φ : ℕ → ℝ) (u : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => MaWang.endpointStep 1 (-u) (-(u + φ (n + 1)) / 2) (normalized φ u n)

private lemma polynomial_eq_normalized (φ : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    polynomial φ u n = C ((-2 : ℝ) ^ n) * normalized φ u n := by
  induction n with
  | zero => simp [polynomial, normalized]
  | succ n ih =>
    rw [polynomial, ih, step_C_mul, step_eq_C_mul_endpointStep,
      normalized, pow_succ, map_mul]
    ring

private lemma endpointStep_roots (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {p : ℝ[X]} (hp : HasPosLeadingCoeff p) (hs : p.Splits)
    (hr : ∀ r ∈ p.roots, r ∈ Set.Ioo (-1 : ℝ) 0) :
    ∀ r ∈ (MaWang.endpointStep 1 a b p).roots, r ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hclosed : ∀ r ∈ p.roots, -1 ≤ r ∧ r < 0 :=
    fun r h ↦ ⟨(hr r h).1.le, (hr r h).2⟩
  have hnext := (MaWang.endpointStep_roots_mem_Ico_iff ha hb hp hs hclosed).mpr
    (show b ≤ 1 * (a + p.rootMultiplicity (-1)) by
      have := Nat.cast_nonneg (α := ℝ) (p.rootMultiplicity (-1))
      linarith)
  have hnonroot : ¬ p.IsRoot (-1) := by
    intro h
    exact (lt_irrefl (-1 : ℝ)) (hr (-1) ((mem_roots hp.ne_zero).mpr h)).1
  have heval : (MaWang.endpointStep 1 a b p).eval (-1) ≠ 0 := by
    simp only [MaWang.endpointStep, eval_add, eval_mul, eval_C, eval_X, map_one, eval_one]
    have hpval : p.eval (-1) ≠ 0 := hnonroot
    have hab : a * (-1) + b ≠ 0 := by linarith
    simpa only [neg_add_cancel, mul_zero, zero_mul, add_zero] using mul_ne_zero hab hpval
  intro r hroot
  have h := hnext r hroot
  refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
  intro heq
  subst r
  exact heval (isRoot_of_mem_roots hroot)

private lemma endpointStep_noCommonRoot {a b : ℝ} {p : ℝ[X]}
    (hp : HasSimpleRoots p)
    (hr : ∀ r ∈ p.roots, r ∈ Set.Ioo (-1 : ℝ) 0) :
    ∀ r, p.IsRoot r → ¬ (MaWang.endpointStep 1 a b p).IsRoot r := by
  intro r hroot hnext
  have hloc := hr r ((mem_roots hp.ne_zero).mpr hroot)
  have hder := hp.eval_derivative_ne_zero hroot
  have hprod : r * (r + 1) * p.derivative.eval r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_lt hloc.2) (by linarith [hloc.1])) hder
  apply hprod
  have hzero : p.eval r = 0 := hroot
  have hnext' : (MaWang.endpointStep 1 a b p).eval r = 0 := hnext
  simpa only [MaWang.endpointStep, eval_add, eval_mul, eval_C, eval_X,
    map_one, eval_one, hzero, mul_zero, zero_add] using hnext'

private lemma normalized_properties {φ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ i, 0 < i → |φ i| + u < 0) (n : ℕ) :
    HasPosLeadingCoeff (normalized φ u n) ∧
      (normalized φ u n).natDegree = n ∧
      IsRealRootedIn (Set.Ioo (-1 : ℝ) 0) (normalized φ u n) ∧
      HasSimpleRoots (normalized φ u n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [normalized, HasPosLeadingCoeff]
    · simp [normalized]
    · exact IsRealRootedIn.one
    · exact hasSimpleRoots_of_natDegree_le_one one_ne_zero (by simp [normalized])
  | succ n ih =>
    have habs := hφ (n + 1) (by lia)
    have hu : 0 < -u := by linarith [abs_nonneg (φ (n + 1))]
    have hb : 0 < -(u + φ (n + 1)) / 2 := by
      linarith [le_abs_self (φ (n + 1))]
    have hba : -(u + φ (n + 1)) / 2 < -u := by
      linarith [neg_abs_le (φ (n + 1))]
    have hclosed : ∀ r ∈ (normalized φ u n).roots, -1 ≤ r ∧ r < 0 :=
      fun r hr ↦ ⟨(ih.2.2.1.mem_of_mem_roots hr).1.le,
        (ih.2.2.1.mem_of_mem_roots hr).2⟩
    have hpack := MaWang.endpointStep_natDegree_eq_and_leadingCoeff_pos hu ih.1
      (c := 1) (b := -(u + φ (n + 1)) / 2)
    have hinter := MaWang.endpointStep_strictInterl hu ih.1 ih.2.2.1.splits hclosed
      (b := -(u + φ (n + 1)) / 2)
    have hsimple : HasSimpleRoots
        (MaWang.endpointStep 1 (-u) (-(u + φ (n + 1)) / 2) (normalized φ u n)) := by
      by_cases hn : (normalized φ u n).natDegree = 0
      · exact hasSimpleRoots_of_natDegree_le_one hpack.2.ne_zero (by lia)
      · apply (MaWang.strictInterl_and_hasSimpleRoots_of_eval_neg ih.2.2.1.splits
          ih.1 hpack.2 hn hpack.1 ih.2.2.2 rfl ?_).2
        intro r hr
        have hloc := ih.2.2.1.mem_of_isRoot hr
        simp only [eval_mul, eval_add, eval_X, map_one, eval_one]
        exact mul_neg_of_neg_of_pos hloc.2 (by linarith [hloc.1])
    exact ⟨hpack.2, hpack.1.trans (congrArg (· + 1) ih.2.1),
      ⟨hpack.2.ne_zero, hinter.2.1.2,
        endpointStep_roots _ _ hu hb hba ih.1 ih.2.2.1.splits ih.2.2.1.2.2⟩, hsimple⟩

/-- The parameter condition gives exact degree and simple roots in `(-1,0)`
for the recurrence, including the empty-root constant at index zero. -/
theorem polynomial_roots {φ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ i, 0 < i → |φ i| + u < 0) (n : ℕ) :
    (polynomial φ u n).natDegree = n ∧
      IsRealRootedIn (Set.Ioo (-1 : ℝ) 0) (polynomial φ u n) ∧
      HasSimpleRoots (polynomial φ u n) := by
  have h := normalized_properties hφ n
  have hc : (-2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [polynomial_eq_normalized]
  exact ⟨(natDegree_C_mul hc).trans h.2.1, h.2.2.1.C_mul hc, h.2.2.2.C_mul hc⟩

/-- Consecutive shifted GKP polynomials interlace and have no common root.
Together these conclusions express strict interlacing of their simple roots. -/
theorem polynomial_interlaces {φ : ℕ → ℝ} {u : ℝ}
    (hφ : ∀ i, 0 < i → |φ i| + u < 0) (n : ℕ) :
    Interlaces (polynomial φ u n) (polynomial φ u (n + 1)) ∧
      ∀ r, (polynomial φ u n).IsRoot r → ¬ (polynomial φ u (n + 1)).IsRoot r := by
  have h := normalized_properties hφ n
  have hu : 0 < -u := by
    have := hφ (n + 1) (by lia)
    linarith [abs_nonneg (φ (n + 1))]
  have hclosed : ∀ r ∈ (normalized φ u n).roots, -1 ≤ r ∧ r < 0 :=
    fun r hr ↦ ⟨(h.2.2.1.mem_of_mem_roots hr).1.le,
      (h.2.2.1.mem_of_mem_roots hr).2⟩
  have hinter := MaWang.endpointStep_strictInterl hu h.1 h.2.2.1.splits hclosed
    (b := -(u + φ (n + 1)) / 2)
  have hno := endpointStep_noCommonRoot (a := -u) (b := -(u + φ (n + 1)) / 2)
    h.2.2.2 h.2.2.1.2.2
  have hc : ∀ m, (-2 : ℝ) ^ m ≠ 0 := fun m ↦ pow_ne_zero m (by norm_num)
  refine ⟨?_, ?_⟩
  · apply StrictInterl.toInterlaces
    · rw [polynomial_eq_normalized, polynomial_eq_normalized]
      exact (hinter.C_mul_left (hc n)).C_mul_right (hc (n + 1))
    · rw [(polynomial_roots hφ n).1, (polynomial_roots hφ (n + 1)).1]
  · intro r hr hn
    rw [polynomial_eq_normalized] at hr hn
    have hr' : (normalized φ u n).IsRoot r := by
      simpa only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, hc, false_or] using hr
    have hn' : (normalized φ u (n + 1)).IsRoot r := by
      simpa only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, hc, false_or] using hn
    exact hno r hr' hn'

/-- Theorem 1.3(1) of Durán--Pérez--Varona: auxiliary roots in `(v+u,v-u)`
give degree `n`, simple roots in `(-1,0)`, and strict consecutive interlacing.
The auxiliary roots may repeat, and neither `K` nor `n` needs to be positive. -/
theorem linearCombination_roots {v u : ℝ} (h : |v| + u < 0)
    {γ θ : ℕ → ℝ} {K n : ℕ}
    (hP : auxiliaryPolynomial γ K = ∏ i ∈ Icc 1 K, (X - C (θ i)))
    (hθ : ∀ i ∈ Icc 1 K, θ i ∈ Set.Ioo (v + u) (v - u)) (hn : K ≤ n) :
    (linearCombination v u γ K n).natDegree = n ∧
      IsRealRootedIn (Set.Ioo (-1 : ℝ) 0) (linearCombination v u γ K n) ∧
      HasSimpleRoots (linearCombination v u γ K n) ∧
      Interlaces (linearCombination v u γ K n) (linearCombination v u γ K (n + 1)) ∧
      ∀ r, (linearCombination v u γ K n).IsRoot r →
        ¬ (linearCombination v u γ K (n + 1)).IsRoot r := by
  let φ := fun i ↦ if i ≤ K then v - θ i else v
  have hφ : ∀ i, 0 < i → |φ i| + u < 0 := by
    intro i hi
    dsimp only [φ]
    split_ifs with hiK
    · have hloc := hθ i (mem_Icc.mpr ⟨hi, hiK⟩)
      have : |v - θ i| < -u := abs_lt.mpr ⟨by linarith [hloc.2], by linarith [hloc.1]⟩
      linarith
    · exact h
  rw [linearCombination_eq_polynomial hP v u hn,
    linearCombination_eq_polynomial hP v u (by lia : K ≤ n + 1)]
  have hroots := polynomial_roots hφ n
  exact ⟨hroots.1, hroots.2.1, hroots.2.2, polynomial_interlaces hφ n⟩

end RealRooted.Gkp
