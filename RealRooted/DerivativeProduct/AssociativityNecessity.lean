module

public import RealRooted.DerivativeProduct.Associative
import RealRooted.Mathlib.Algebra.BigOperators.Group.Finset.Shift
import Mathlib.Tactic

/-!
# Necessity in the classification of associative derivative products

Associativity forces the quadratic weight and the coefficient recurrence, including the
ordinary-multiplication degeneracies. Source: the unpublished manuscript in RealRooted
issue #2369, Theorem 1.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted

private theorem derivProduct_X_sq_left (w : ℝ[X]) (c : ℕ → ℝ) (hc0 : c 0 = 1)
    (g : ℝ[X]) :
    derivProduct w c (X ^ 2) g = X ^ 2 * g + C (2 * c 1) * w * X * g.derivative +
      C (2 * c 2) * w ^ 2 * g.derivative.derivative := by
  rw [derivProduct, natDegree_X_pow, show 2 + 1 = 3 from rfl]
  simp only [sum_range_succ, sum_range_zero, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_succ_apply', derivative_X_pow, derivative_mul, derivative_C,
    pow_one, pow_zero, mul_one,
    zero_mul, one_mul, hc0, C_1, Nat.cast_ofNat]
  simp only [map_mul, map_ofNat]
  norm_num
  ring

/-- The full associator defect with a variable as the first argument. Its coefficients
are precisely the successor-recurrence defects in the classification. -/
theorem derivProduct_associator_X_left {w : ℝ[X]} {c : ℕ → ℝ}
    (hw : w.natDegree ≤ 2) (hc0 : c 0 = 1) (f g : ℝ[X]) :
    derivProduct w c (derivProduct w c X f) g -
        derivProduct w c X (derivProduct w c f g) =
      w * derivProduct w
        (fun j => ((j : ℝ) + 1) * (1 + c 1 * w.coeff 2 * j) * c (j + 1) - c 1 * c j)
        f g.derivative := by
  let M := f.natDegree + 2
  have hlt : (X * f + C (c 1) * w * f.derivative).natDegree < M + 1 := by
    have h1 : (X * f).natDegree ≤ 1 + f.natDegree :=
      natDegree_mul_le_of_le natDegree_X_le le_rfl
    have h2 : (C (c 1) * w * f.derivative).natDegree ≤ 2 + f.natDegree :=
      natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hw)
        ((natDegree_derivative_le f).trans (Nat.sub_le _ _))
    have h3 := natDegree_add_le_of_degree_le
      (h1.trans (by lia : 1 + f.natDegree ≤ 2 + f.natDegree)) h2
    dsimp [M]
    lia
  have hf : f.natDegree < M + 1 := by dsimp [M]; lia
  have hshift :
      (∑ k ∈ range (M + 1),
        C (c k * (k : ℝ) * (1 + c 1 * ((k : ℝ) - 1) * w.coeff 2)) *
          w ^ k * (derivative^[k - 1]) f * (derivative^[k]) g) =
      ∑ k ∈ range (M + 1),
        C (((k : ℝ) + 1) * (1 + c 1 * w.coeff 2 * k) * c (k + 1)) *
          w ^ (k + 1) * (derivative^[k]) f * (derivative^[k + 1]) g := by
    refine Finset.sum_range_shift M (by simp) ?_ fun j => ?_
    · rw [iterate_derivative_eq_zero (by dsimp [M]; lia : f.natDegree < M),
        mul_zero, zero_mul]
    · rw [Nat.add_sub_cancel]
      push_cast
      congr 3
      congr 1
      ring
  rw [derivProduct_X_left hc0, derivProduct_X_left hc0,
    derivProduct_eq_sum_range hlt, derivProduct_eq_sum_range hf,
    derivative_sum, derivProduct_eq_sum_range hf, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ range (M + 1),
      C (c k) * w ^ k * (derivative^[k]) (X * f + C (c 1) * w * f.derivative) *
          (derivative^[k]) g -
        (X * (C (c k) * w ^ k * (derivative^[k]) f * (derivative^[k]) g) +
          C (c 1) * w * derivative (C (c k) * w ^ k *
            (derivative^[k]) f * (derivative^[k]) g)) =
      C (c k * (k : ℝ) * (1 + c 1 * ((k : ℝ) - 1) * w.coeff 2)) * w ^ k *
          (derivative^[k - 1]) f * (derivative^[k]) g -
        C (c 1 * c k) * w ^ (k + 1) * (derivative^[k]) f *
          (derivative^[k + 1]) g := by
    intro k _
    rw [iterate_derivative_X_mul_add (c 1) (w.coeff 2)
      (derivative_derivative_eq_C_of_natDegree_le_two hw)]
    linear_combination derivProduct_associator_term (w := w) (c := c)
      (c 1) (w.coeff 2) f g k
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hshift,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Function.iterate_succ_apply, C_sub]
  ring

/-- Commuting a derivative product past multiplication by `X` shifts its coefficients.
This identity needs no degree restriction on the weight. -/
theorem derivProduct_X_mul_sub {w : ℝ[X]} {c : ℕ → ℝ} (f g : ℝ[X]) :
    derivProduct w c (X * f) g - X * derivProduct w c f g =
      w * derivProduct w (fun k => ((k : ℝ) + 1) * c (k + 1)) f g.derivative := by
  let M := f.natDegree + 1
  have hf : f.natDegree < M + 1 := by dsimp [M]; lia
  have hXf : (X * f).natDegree < M + 1 := by
    have := natDegree_mul_le (p := (X : ℝ[X])) (q := f)
    rw [natDegree_X] at this
    dsimp [M]
    lia
  have ht (k : ℕ) :
      C (c k) * w ^ k * (derivative^[k]) (X * f) * (derivative^[k]) g -
        X * (C (c k) * w ^ k * (derivative^[k]) f * (derivative^[k]) g) =
      C (c k * (k : ℝ)) * w ^ k * (derivative^[k - 1]) f * (derivative^[k]) g := by
    rw [mul_comm X f, iterate_derivative_mul_X, nsmul_eq_mul, C_mul, C_eq_natCast]
    ring
  rw [derivProduct_eq_sum_range hXf, derivProduct_eq_sum_range hf,
    derivProduct_eq_sum_range hf, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [ht]
  refine Finset.sum_range_shift M (by simp) ?_ fun j => ?_
  · rw [iterate_derivative_eq_zero (by dsimp [M]; lia : f.natDegree < M),
      mul_zero, zero_mul, mul_zero]
  · rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply, C_mul, C_mul]
    push_cast
    ring

/-- Associativity on `X, X, X²` forces the second-derivative identity for the weight. -/
theorem derivProduct_assoc_second_derivative {w : ℝ[X]} {c : ℕ → ℝ}
    (hw : w ≠ 0) (hc0 : c 0 = 1) (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) :
    C (c 2) * (2 + C (c 1) * w.derivative.derivative) = C (c 1 ^ 2) := by
  have h := hassoc X X (X ^ 2)
  rw [derivProduct_X_left hc0, derivProduct_X_left hc0, derivProduct_X_left hc0,
    derivative_X, mul_one, ← pow_two, derivProduct_add_left, derivProduct_C_mul_left,
    derivProduct_comm w c w (X ^ 2), derivProduct_X_sq_left w c hc0,
    derivProduct_X_sq_left w c hc0] at h
  simp only [derivative_X, derivative_X_pow, Nat.cast_ofNat, derivative_add,
    derivative_mul, derivative_C, zero_mul, one_mul, zero_add] at h
  norm_num at h
  simp only [map_ofNat] at h
  have he : (2 : ℝ[X]) * w ^ 2 *
      (C (c 2) * (2 + C (c 1) * w.derivative.derivative) - C (c 1 ^ 2)) = 0 := by
    simp only [map_pow] at ⊢
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)))

/-- A nonzero first coefficient forces an associative nonzero weight to be quadratic. -/
theorem natDegree_le_two_of_derivProduct_assoc {w : ℝ[X]} {c : ℕ → ℝ}
    (hw : w ≠ 0) (hc0 : c 0 = 1) (hc1 : c 1 ≠ 0)
    (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) : w.natDegree ≤ 2 := by
  have h := derivProduct_assoc_second_derivative hw hc0 hassoc
  have hc2 : c 2 ≠ 0 := by
    intro hz
    rw [hz, C_0, zero_mul] at h
    exact (pow_ne_zero 2 hc1) (C_eq_zero.mp h.symm)
  have hd := congrArg derivative h
  simp only [derivative_mul, derivative_C, derivative_add, derivative_ofNat,
    zero_mul, zero_add] at hd
  have hddd : w.derivative.derivative.derivative = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (C_ne_zero.mpr hc2))).resolve_left
      (C_ne_zero.mpr hc1)
  have he := derivative_eq_zero.mp hddd
  rw [natDegree_derivative, natDegree_derivative] at he
  lia

/-- The nonzero weight makes the coefficients of a vanishing derivative product uniquely
recoverable from monomial tests. -/
theorem eq_zero_of_derivProduct_derivative_eq_zero {w : ℝ[X]} {d : ℕ → ℝ}
    (hw : w ≠ 0) (h : ∀ f g : ℝ[X], derivProduct w d f g.derivative = 0) :
    ∀ j, d j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he := h (X ^ j) (X ^ (j + 1))
    rw [derivProduct, natDegree_X_pow, sum_eq_single j] at he
    · rw [← Function.iterate_succ_apply, iterate_derivative_X_pow_eq_C_mul,
        iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, Nat.sub_self,
        Nat.descFactorial_self, Nat.descFactorial_self, pow_zero, mul_one, mul_one] at he
      have hf : C (j.factorial : ℝ) ≠ 0 :=
        C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero j)
      have hg : C ((j + 1).factorial : ℝ) ≠ 0 :=
        C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero (j + 1))
      exact C_eq_zero.mp (((mul_eq_zero.mp
        (((mul_eq_zero.mp he).resolve_right hg))).resolve_right hf |> mul_eq_zero.mp).resolve_right
          (pow_ne_zero j hw))
    · intro k hk hkj
      have hklt : k < j := by simp only [mem_range] at hk; lia
      rw [ih k hklt, C_0, zero_mul, zero_mul, zero_mul]
    · exact fun hn => False.elim (hn (mem_range.mpr (Nat.lt_succ_self j)))

/-- Associativity forces every successor coefficient recurrence for a quadratic weight. -/
theorem derivProduct_coeff_recurrence {w : ℝ[X]} {c : ℕ → ℝ} (hw : w ≠ 0)
    (hw2 : w.natDegree ≤ 2) (hc0 : c 0 = 1)
    (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) (j : ℕ) :
    ((j : ℝ) + 1) * (1 + c 1 * w.coeff 2 * j) * c (j + 1) = c 1 * c j := by
  apply sub_eq_zero.mp
  refine (eq_zero_of_derivProduct_derivative_eq_zero
    (d := fun k => ((k : ℝ) + 1) * (1 + c 1 * w.coeff 2 * k) * c (k + 1) - c 1 * c k)
    hw ?_) j
  intro f g
  have he := derivProduct_associator_X_left hw2 hc0 f g
  rw [hassoc, sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hw

/-- Nonnegative associative coefficients with positive first coefficient are all positive,
and every factor in their recurrence is positive. -/
theorem derivProduct_coeff_pos_of_assoc {w : ℝ[X]} {c : ℕ → ℝ} (hw : w ≠ 0)
    (hc0 : c 0 = 1) (hc1 : 0 < c 1) (hc : ∀ j, 0 ≤ c j)
    (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) :
    ∀ j, 0 < c j ∧ 0 < 1 + c 1 * w.coeff 2 * j := by
  have hw2 := natDegree_le_two_of_derivProduct_assoc hw hc0 hc1.ne' hassoc
  have hp : ∀ j, 0 < c j := by
    intro j
    induction j with
    | zero => rw [hc0]; exact one_pos
    | succ j ih =>
      have ht : 0 < ((j : ℝ) + 1) * (1 + c 1 * w.coeff 2 * j) * c (j + 1) := by
        rw [derivProduct_coeff_recurrence hw hw2 hc0 hassoc]
        exact mul_pos hc1 ih
      rcases mul_pos_iff.mp ht with h | h
      · exact h.2
      · exact False.elim (not_lt_of_ge (hc _) h.2)
  intro j
  refine ⟨hp j, ?_⟩
  have ht : 0 < ((j : ℝ) + 1) * (1 + c 1 * w.coeff 2 * j) := by
    apply (mul_pos_iff_of_pos_right (hp (j + 1))).mp
    rw [derivProduct_coeff_recurrence hw hw2 hc0 hassoc]
    exact mul_pos hc1 (hp j)
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < (j : ℝ) + 1)).mp ht

/-- The quadratic coefficient of a nonzero associative weight is nonnegative. -/
theorem coeff_two_nonneg_of_derivProduct_assoc {w : ℝ[X]} {c : ℕ → ℝ} (hw : w ≠ 0)
    (hc0 : c 0 = 1) (hc1 : 0 < c 1) (hc : ∀ j, 0 ≤ c j)
    (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) : 0 ≤ w.coeff 2 := by
  by_contra hn
  have hneg : 0 < -(c 1 * w.coeff 2) := neg_pos.mpr (mul_neg_of_pos_of_neg hc1 (lt_of_not_ge hn))
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / -(c 1 * w.coeff 2))
  have hj' := (div_lt_iff₀ hneg).mp hj
  have hp := (derivProduct_coeff_pos_of_assoc hw hc0 hc1 hc hassoc j).2
  nlinarith

/-- Associativity determines the entire coefficient sequence by the closed product formula. -/
theorem derivProduct_coeff_eq_assocCoeff {w : ℝ[X]} {c : ℕ → ℝ} (hw : w ≠ 0)
    (hc0 : c 0 = 1) (hc1 : 0 < c 1) (hc : ∀ j, 0 ≤ c j)
    (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) : c = assocCoeff (c 1) (w.coeff 2) := by
  have hw2 := natDegree_le_two_of_derivProduct_assoc hw hc0 hc1.ne' hassoc
  have hA := coeff_two_nonneg_of_derivProduct_assoc hw hc0 hc1 hc hassoc
  funext j
  induction j with
  | zero => rw [hc0, assocCoeff_zero]
  | succ j ih =>
    have he := derivProduct_coeff_recurrence hw hw2 hc0 hassoc j
    have hs := assocCoeff_recurrence hc1.le hA j
    rw [ih] at he
    exact mul_left_cancel₀ (by positivity : ((j : ℝ) + 1) * (1 + c 1 * w.coeff 2 * j) ≠ 0)
      (he.trans hs.symm)

/-- The positive-first-coefficient classification is an equivalence, with no restriction
on the linear and constant coefficients of the nonzero weight. -/
theorem derivProduct_assoc_iff {w : ℝ[X]} {c : ℕ → ℝ} (hw : w ≠ 0)
    (hc0 : c 0 = 1) (hc1 : 0 < c 1) (hc : ∀ j, 0 ≤ c j) :
    (∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) ↔
      w.natDegree ≤ 2 ∧ 0 ≤ w.coeff 2 ∧ c = assocCoeff (c 1) (w.coeff 2) := by
  constructor
  · intro h
    exact ⟨natDegree_le_two_of_derivProduct_assoc hw hc0 hc1.ne' h,
      coeff_two_nonneg_of_derivProduct_assoc hw hc0 hc1 hc h,
      derivProduct_coeff_eq_assocCoeff hw hc0 hc1 hc h⟩
  · rintro ⟨hw2, hA, he⟩
    apply derivProduct_assoc hw2 hA hc0 hc
    intro j
    rw [he]
    simpa only [assocCoeff_one] using assocCoeff_recurrence hc1.le hA j

/-- If the first coefficient is zero, associativity forces every higher coefficient to
vanish, regardless of the degree of the nonzero weight. -/
theorem derivProduct_coeff_eq_zero_of_assoc {w : ℝ[X]} {c : ℕ → ℝ} (hw : w ≠ 0)
    (hc0 : c 0 = 1) (hc1 : c 1 = 0)
    (hassoc : ∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) {j : ℕ} (hj : j ≠ 0) : c j = 0 := by
  have hshift : ∀ k : ℕ, ((k : ℝ) + 1) * c (k + 1) = 0 := by
    apply eq_zero_of_derivProduct_derivative_eq_zero hw
    intro f g
    have he := hassoc X f g
    simp only [derivProduct_X_left hc0, hc1, C_0, zero_mul, add_zero] at he
    have hd := derivProduct_X_mul_sub (w := w) (c := c) f g
    rw [he, sub_self] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact (mul_eq_zero.mp (hshift k)).resolve_left (by positivity)

/-- A zero weight gives ordinary multiplication, independently of all higher weights. -/
theorem derivProduct_zero_weight {c : ℕ → ℝ} (hc0 : c 0 = 1) (f g : ℝ[X]) :
    derivProduct 0 c f g = f * g := by
  rw [derivProduct, Finset.sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, Finset.sum_const_zero,
    hc0, C_1, pow_zero, Function.iterate_zero, id_eq, one_mul, zero_add]

/-- Vanishing higher weights give ordinary multiplication for any polynomial weight. -/
theorem derivProduct_eq_mul_of_coeff_eq_zero {w : ℝ[X]} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hc : ∀ j, j ≠ 0 → c j = 0) (f g : ℝ[X]) :
    derivProduct w c f g = f * g := by
  rw [derivProduct, Finset.sum_range_succ']
  simp only [hc _ (Nat.succ_ne_zero _), C_0, zero_mul, Finset.sum_const_zero,
    hc0, C_1, pow_zero, Function.iterate_zero, id_eq, one_mul, zero_add]

/-- Complete nonnegative-weight classification, including both ordinary-multiplication
cases: a zero weight or vanishing higher coefficients. -/
theorem derivProduct_assoc_nonneg_iff {w : ℝ[X]} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hc : ∀ j, 0 ≤ c j) :
    (∀ f g h, derivProduct w c (derivProduct w c f g) h =
      derivProduct w c f (derivProduct w c g h)) ↔
      w = 0 ∨ (∀ j, j ≠ 0 → c j = 0) ∨
        (0 < c 1 ∧ w.natDegree ≤ 2 ∧ 0 ≤ w.coeff 2 ∧ c = assocCoeff (c 1) (w.coeff 2)) := by
  constructor
  · intro h
    by_cases hw : w = 0
    · exact Or.inl hw
    · right
      rcases (hc 1).eq_or_lt with hc1 | hc1
      · exact Or.inl (fun j hj => derivProduct_coeff_eq_zero_of_assoc hw hc0 hc1.symm h hj)
      · exact Or.inr ⟨hc1, (derivProduct_assoc_iff hw hc0 hc1 hc).mp h⟩
  · rintro (rfl | hz | ⟨hc1, hw2, hA, he⟩) f g h
    · simp only [derivProduct_zero_weight hc0, mul_assoc]
    · simp only [derivProduct_eq_mul_of_coeff_eq_zero hc0 hz, mul_assoc]
    · exact derivProduct_assoc hw2 hA hc0 hc (by
        intro j
        rw [he]
        simpa only [assocCoeff_one] using assocCoeff_recurrence hc1.le hA j) f g h

end RealRooted
