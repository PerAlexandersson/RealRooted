module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-!
# Root sums for generalized diamond products

The two highest coefficients of the generalized geometric transform give the root-sum
formula at every positive parameter. Source: the unpublished manuscript in RealRooted
issue #2369, equation (13). No root-location assumption is needed for the coefficient formula.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem geometric_degree_leadingCoeff {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (generalizedGeometricPolynomial β n).natDegree = n ∧
      (generalizedGeometricPolynomial β n).leadingCoeff = (ascPochhammer ℝ n).eval β := by
  induction n with
  | zero => simp only [generalizedGeometricPolynomial_zero, natDegree_one, leadingCoeff_one,
      ascPochhammer_zero, eval_one, and_self]
  | succ n ih =>
    have ht : (1 * ((generalizedGeometricPolynomial β n).natDegree : ℝ) + β) *
        (generalizedGeometricPolynomial β n).leadingCoeff ≠ 0 := by
      rw [ih.1, ih.2]
      exact mul_ne_zero (by positivity) (ascPochhammer_pos n β hβ).ne'
    have h := natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
      (generalizedGeometricPolynomial β n) 0 1 1 0 β (by simp) ht
    have heq : (C 1 * X + C 1 * X ^ 2) *
        (generalizedGeometricPolynomial β n).derivative +
          (C 0 + C β * X) * generalizedGeometricPolynomial β n + 0 =
            generalizedGeometricPolynomial β (n + 1) := by
      rw [generalizedGeometricPolynomial_succ]
      simp only [C_1, map_zero, one_mul, zero_add, add_zero]
      ring
    rw [heq, ih.1, ih.2] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, ascPochhammer_succ_eval]
    ring

private theorem coeff_geometric_succ (β : ℝ) (n k : ℕ) :
    (generalizedGeometricPolynomial β (n + 1)).coeff (k + 1) =
      (β + k) * (generalizedGeometricPolynomial β n).coeff k +
        ((k : ℝ) + 1) * (generalizedGeometricPolynomial β n).coeff (k + 1) := by
  rw [generalizedGeometricPolynomial_succ]
  have he (p : ℝ[X]) : C β * X * p + X * (1 + X) * p.derivative =
      X * (C β * p + p.derivative + X * p.derivative) := by ring
  rw [he, coeff_X_mul, coeff_add, coeff_add, coeff_C_mul, coeff_derivative,
    coeff_X_mul_derivative]
  ring

private theorem coeff_geometric_pred {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    2 * (generalizedGeometricPolynomial β (n + 1)).coeff n =
      (n : ℝ) * ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval β := by
  induction n with
  | zero => simp [generalizedGeometricPolynomial_succ, generalizedGeometricPolynomial_zero]
  | succ n ih =>
    rw [coeff_geometric_succ]
    have htop : (generalizedGeometricPolynomial β (n + 1)).coeff (n + 1) =
        (ascPochhammer ℝ (n + 1)).eval β := by
      simpa only [leadingCoeff, (geometric_degree_leadingCoeff hβ (n + 1)).1] using
        (geometric_degree_leadingCoeff hβ (n + 1)).2
    rw [htop, ascPochhammer_succ_eval]
    push_cast
    nlinarith [ih]

/-- The generalized geometric transform preserves the degree of every nonzero input. -/
theorem natDegree_betaTransform {β : ℝ} (hβ : 0 < β) {p : ℝ[X]} (hp : p ≠ 0) :
    (betaTransform β p).natDegree = p.natDegree := by
  apply basisTransform_natDegree_eq (fun n => (geometric_degree_leadingCoeff hβ n).1) ?_ hp
  intro n
  apply leadingCoeff_ne_zero.mp
  rw [(geometric_degree_leadingCoeff hβ n).2]
  exact (ascPochhammer_pos n β hβ).ne'

/-- The leading coefficient of the generalized geometric transform is scaled by `(β)_n`. -/
theorem leadingCoeff_betaTransform {β : ℝ} (hβ : 0 < β) {p : ℝ[X]} (hp : p ≠ 0) :
    (betaTransform β p).leadingCoeff = p.leadingCoeff * (ascPochhammer ℝ p.natDegree).eval β := by
  rw [leadingCoeff, natDegree_betaTransform hβ hp, betaTransform, coeff_basisTransform,
    Polynomial.sum_def, Finset.sum_eq_single p.natDegree]
  · rw [coeff_natDegree]
    congr 1
    simpa only [leadingCoeff, (geometric_degree_leadingCoeff hβ p.natDegree).1] using
      (geometric_degree_leadingCoeff hβ p.natDegree).2
  · intro k hk hkn
    rw [coeff_eq_zero_of_natDegree_lt (p := generalizedGeometricPolynomial β k) (by
      rw [(geometric_degree_leadingCoeff hβ k).1]
      exact lt_of_le_of_ne (le_natDegree_of_mem_supp k hk) hkn), mul_zero]
  · intro hn
    exact False.elim (hn (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp)))

private theorem coeff_betaTransform_pred {β : ℝ} (hβ : 0 < β) {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n + 1) :
    2 * (betaTransform β p).coeff n =
      (ascPochhammer ℝ n).eval β *
        (2 * p.coeff n + (n : ℝ) * ((n : ℝ) + 1) * p.coeff (n + 1)) := by
  rw [betaTransform, coeff_basisTransform,
    p.sum_over_range' (f := fun k a => a * (generalizedGeometricPolynomial β k).coeff n)
      (fun _ => zero_mul _) (n + 2) (by lia),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : (∑ k ∈ Finset.range n,
      p.coeff k * (generalizedGeometricPolynomial β k).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [coeff_eq_zero_of_natDegree_lt (p := generalizedGeometricPolynomial β k) (by
      rw [(geometric_degree_leadingCoeff hβ k).1]
      exact Finset.mem_range.mp hk), mul_zero]
  have htop : (generalizedGeometricPolynomial β n).coeff n = (ascPochhammer ℝ n).eval β := by
    simpa only [leadingCoeff, (geometric_degree_leadingCoeff hβ n).1] using
      (geometric_degree_leadingCoeff hβ n).2
  rw [hz, zero_add, htop]
  linear_combination p.coeff (n + 1) * coeff_geometric_pred hβ n

private theorem nextCoeff_betaTransform {β : ℝ} (hβ : 0 < β) {p : ℝ[X]} (hp : p ≠ 0) :
    2 * (β + p.natDegree - 1) * (betaTransform β p).nextCoeff * p.leadingCoeff =
      (betaTransform β p).leadingCoeff *
        (2 * p.nextCoeff + p.natDegree * ((p.natDegree : ℝ) - 1) * p.leadingCoeff) := by
  by_cases hd : p.natDegree = 0
  · simp only [nextCoeff, natDegree_betaTransform hβ hp, hd, ite_true, Nat.cast_zero,
      mul_zero, zero_mul, zero_add]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have he := coeff_betaTransform_pred hβ (p := p) (n := n) (by lia)
  rw [nextCoeff, natDegree_betaTransform hβ hp, hn, ite_eq_right (by lia), Nat.succ_sub_one,
    nextCoeff, hn, ite_eq_right (by lia), Nat.succ_sub_one,
    leadingCoeff_betaTransform hβ hp, hn, ascPochhammer_succ_eval]
  simp only [leadingCoeff, hn] at he ⊢
  push_cast
  linear_combination (β + n) * p.coeff (n + 1) * he

private theorem nextCoeff_div_leadingCoeff_betaTransform {β : ℝ} (hβ : 0 < β)
    {p : ℝ[X]} (hp : p ≠ 0) :
    (β + p.natDegree - 1) * ((betaTransform β p).nextCoeff / (betaTransform β p).leadingCoeff) =
      p.nextCoeff / p.leadingCoeff + p.natDegree * ((p.natDegree : ℝ) - 1) / 2 := by
  have h1 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have h2 : (betaTransform β p).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_betaTransform hβ hp]
    exact mul_ne_zero h1 (ascPochhammer_pos _ _ hβ).ne'
  have he := nextCoeff_betaTransform hβ hp
  field_simp
  nlinarith [he]

/-- The normalized next coefficient has the parameter-dependent degree weights, including
constant factors. The identity is algebraic and requires only nonzero inputs. -/
theorem nextCoeff_div_leadingCoeff_betaProduct {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (β + f.natDegree + g.natDegree - 1) *
        ((betaProduct β f g).nextCoeff / (betaProduct β f g).leadingCoeff) =
      (β + f.natDegree - 1) * (f.nextCoeff / f.leadingCoeff) +
        (β + g.natDegree - 1) * (g.nextCoeff / g.leadingCoeff) + f.natDegree * g.natDegree := by
  obtain ⟨u, rfl⟩ := betaTransform_surjective hβ f
  obtain ⟨v, rfl⟩ := betaTransform_surjective hβ g
  have hu : u ≠ 0 := fun h => hf (by rw [h]; exact basisTransform_zero _)
  have hv : v ≠ 0 := fun h => hg (by rw [h]; exact basisTransform_zero _)
  rw [← betaTransform_mul hβ, natDegree_betaTransform hβ hu, natDegree_betaTransform hβ hv]
  have h1 := nextCoeff_div_leadingCoeff_betaTransform hβ hu
  have h2 := nextCoeff_div_leadingCoeff_betaTransform hβ hv
  have h3 := nextCoeff_div_leadingCoeff_betaTransform hβ (mul_ne_zero hu hv)
  have hnext : (u * v).nextCoeff = u.nextCoeff * v.leadingCoeff + u.leadingCoeff * v.nextCoeff := by
    rw [← coeff_one_reverse, reverse_mul_of_domain, mul_coeff_one]
    simp only [coeff_one_reverse, coeff_zero_reverse]
    ring
  have hrat : (u * v).nextCoeff / (u * v).leadingCoeff =
      u.nextCoeff / u.leadingCoeff + v.nextCoeff / v.leadingCoeff := by
    rw [hnext, leadingCoeff_mul]
    field_simp [leadingCoeff_ne_zero.mpr hu, leadingCoeff_ne_zero.mpr hv]
  rw [natDegree_mul hu hv, hrat] at h3
  push_cast at h3
  nlinarith [h1, h2, h3]

/-- The exact two-factor root sum for every positive parameter, including constants. -/
theorem roots_sum_betaProduct {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) :
    (β + f.natDegree + g.natDegree - 1) * (betaProduct β f g).roots.sum =
      (β + f.natDegree - 1) * f.roots.sum +
        (β + g.natDegree - 1) * g.roots.sum - f.natDegree * g.natDegree := by
  have hout := betaProduct_isRealRootedIn_Icc hβ hf hg
  rw [hout.splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff
      (leadingCoeff_ne_zero.mpr hout.ne_zero),
    hf.splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff (leadingCoeff_ne_zero.mpr hf.ne_zero),
    hg.splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff (leadingCoeff_ne_zero.mpr hg.ne_zero)]
  have he := nextCoeff_div_leadingCoeff_betaProduct hβ hf.ne_zero hg.ne_zero
  simp only [neg_div] at ⊢
  linarith

/-- The two-factor root sum in the divided form of equation (13), with positive total degree. -/
theorem roots_sum_betaProduct_eq_div {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) (hN : f.natDegree + g.natDegree ≠ 0) :
    (betaProduct β f g).roots.sum =
      ((β + f.natDegree - 1) * f.roots.sum + (β + g.natDegree - 1) * g.roots.sum -
        f.natDegree * g.natDegree) / (β + f.natDegree + g.natDegree - 1) := by
  have hpos : 0 < β + f.natDegree + g.natDegree - 1 := by
    have hn : (1 : ℝ) ≤ f.natDegree + g.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith
  rw [eq_div_iff hpos.ne']
  simpa only [mul_comm] using roots_sum_betaProduct hβ hf hg

end RealRooted
