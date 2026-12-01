module

public import RealRooted.MultiplierSequence.Infinite
import RealRooted.MultiplierSequence.FiniteQuadratic
import RealRooted.QuadraticRoot
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Exact caps for quadratic PF multipliers

For falling-basis weights `A k (k - 1) + V k + c`, we classify finite PF
preservation under nonnegativity of the visible weights. We include degree
drops, zero weights, degrees zero and one, and equality of the discriminant.
Globally nonnegative weights have either an all-degree certificate or an exact
greatest natural cap. Positive integer weights can first fail at any successor.

Source: the unpublished manuscript, “Quadratic Jensen caps and the successor
no-cutoff theorem”, sections 1–2, recorded in RealRooted issue #1938:
<https://github.com/PerAlexandersson/RealRooted/issues/1938>.
The Jensen identity and finite Pólya–Schur theorem are reused from the library.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticMultiplier

/-- A quadratic diagonal weight written in the falling factorial basis. -/
def weight (A V c : ℝ) (k : ℕ) : ℝ :=
  A * (k : ℝ) * ((k : ℝ) - 1) + V * k + c

/-- Falling-basis weights act by a second-order Weyl differential operator. -/
theorem diagonalOperator_eq (A V c : ℝ) (p : ℝ[X]) :
    diagonalOperator (weight A V c) p =
      C A * X ^ 2 * p.derivative.derivative + C V * X * p.derivative + C c * p := by
  have hw : weight A V c = fun k : ℕ => A * (k : ℝ) ^ 2 + (V - A) * k + c := by
    funext k
    unfold weight
    ring
  rw [hw, diagonalOperator_quadratic_sequence, diagonalOperator_natCast_sq_eq_euler_sq,
    ← eulerOperator_eq_diagonalOperator_natCast]
  simp only [derivative_mul, derivative_X, one_mul, map_sub]
  ring

/-- The residual quadratic after removing the forced root at `-1`. -/
def residual (A V c : ℝ) (d : ℕ) : ℝ[X] :=
  C (c + d * V + (d : ℝ) * (d - 1) * A) * X ^ 2 + C (2 * c + d * V) * X + C c

/-- Falling-basis form of the existing quadratic Jensen factorization. -/
theorem jensenPolynomial_eq (A V c : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    jensenPolynomial d (weight A V c) = (X + 1) ^ (d - 2) * residual A V c d := by
  have hw : weight A V c = fun k : ℕ => A * (k : ℝ) ^ 2 + (V - A) * k + c := by
    funext k
    dsimp [weight]
    ring
  rw [hw, jensenPolynomial_quadratic_sequence_factor _ _ _ d hd]
  congr 1
  simp only [residual, map_add, map_mul, map_sub, map_ofNat, map_one]
  ring

/-- The residual discriminant is affine in the cap after division by the cap. -/
theorem residual_discrim (A V c : ℝ) (d : ℕ) :
    discrim (c + d * V + (d : ℝ) * (d - 1) * A) (2 * c + d * V) c =
      d * (4 * A * c + d * (V ^ 2 - 4 * A * c)) := by
  dsimp [discrim]
  ring

/-- Visible nonnegative weights suffice for nonnegative Jensen coefficients. -/
theorem hasNonnegCoeffs_jensenPolynomial {A V c : ℝ} {d : ℕ}
    (hw : ∀ k ≤ d, 0 ≤ weight A V c k) :
    HasNonnegCoeffs (jensenPolynomial d (weight A V c)) := by
  intro k
  rw [coeff_jensenPolynomial]
  split_ifs with hk
  · exact mul_nonneg (Nat.cast_nonneg _) (hw k hk)
  · exact le_rfl

/-- No leading-coefficient hypothesis is needed: the residual may be linear,
constant, or zero. -/
theorem residual_splits_iff (A V c : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    (residual A V c d).Splits ↔ 0 ≤ 4 * A * c + d * (V ^ 2 - 4 * A * c) := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by lia : 0 < d)
  constructor
  · intro hs
    have h := quadratic_disc_coeff_le_of_splits_natDegree_le_two
      (p := residual A V c d) (by unfold residual; compute_degree) hs
    norm_num only [residual, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      ite_true, ite_false, zero_add, add_zero, mul_zero, mul_one] at h
    have hdisc : 0 ≤ d * (4 * A * c + d * (V ^ 2 - 4 * A * c)) := by
      rw [← residual_discrim]
      dsimp [discrim]
      linarith
    exact nonneg_of_mul_nonneg_right hdisc hdpos
  · intro h
    apply quadraticPoly_splits_of_discrim_nonneg_or_linear
    rw [residual_discrim]
    exact mul_nonneg hdpos.le h

/-- The forced real factor introduces no additional splitting obstruction. -/
theorem jensenPolynomial_splits_iff (A V c : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    (jensenPolynomial d (weight A V c)).Splits ↔
      0 ≤ 4 * A * c + d * (V ^ 2 - 4 * A * c) := by
  have hne : (X + 1 : ℝ[X]) ^ (d - 2) ≠ 0 :=
    pow_ne_zero _ (by simpa only [C_1] using X_add_C_ne_zero (1 : ℝ))
  rw [jensenPolynomial_eq A V c hd,
    splits_mul_iff_right hne
      (isPFPolynomial_X_add_one.pow (d - 2)).splits,
    residual_splits_iff A V c hd]

/-- Exact fixed-cap criterion with only visible nonnegativity assumptions. -/
theorem isFinitePFMultiplierSequence_iff {A V c : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hw : ∀ k ≤ d, 0 ≤ weight A V c k) :
    IsFinitePFMultiplierSequence d (weight A V c) ↔
      0 ≤ 4 * A * c + d * (V ^ 2 - 4 * A * c) := by
  rw [isFinitePFMultiplierSequence_iff_jensen_isPF]
  exact ⟨fun h => (jensenPolynomial_splits_iff A V c hd).mp h.splits,
    fun h => IsPFPolynomial.of_realRooted_nonneg (hasNonnegCoeffs_jensenPolynomial hw)
      ((jensenPolynomial_splits_iff A V c hd).mpr h)⟩

/-- At caps zero and one, visible nonnegativity is the only obstruction. -/
theorem isFinitePFMultiplierSequence_of_le_one {A V c : ℝ} {d : ℕ} (hd : d ≤ 1)
    (hw : ∀ k ≤ d, 0 ≤ weight A V c k) :
    IsFinitePFMultiplierSequence d (weight A V c) := by
  apply isFinitePFMultiplierSequence_iff_jensen_isPF.mpr
  exact IsPFPolynomial.of_realRooted_nonneg (hasNonnegCoeffs_jensenPolynomial hw)
    (Splits.of_natDegree_le_one ((natDegree_jensenPolynomial_le _ _).trans hd))

/-- A complete fixed-cap test: visible nonnegativity and the discriminant are
both necessary, and the discriminant is unnecessary in degrees zero and one. -/
theorem isFinitePFMultiplierSequence_iff_visible (A V c : ℝ) (d : ℕ) :
    IsFinitePFMultiplierSequence d (weight A V c) ↔
      (∀ k ≤ d, 0 ≤ weight A V c k) ∧
        (d ≤ 1 ∨ 0 ≤ 4 * A * c + d * (V ^ 2 - 4 * A * c)) := by
  constructor
  · intro h
    have hw (k : ℕ) (hk : k ≤ d) : 0 ≤ weight A V c k := by
      have hp := h (isPFPolynomial_X.pow k) (by simpa only [natDegree_X_pow] using hk)
      simpa only [coeff_diagonalOperator, coeff_X_pow_self, mul_one] using hp.hasNonnegCoeffs k
    refine ⟨hw, ?_⟩
    by_cases hd : d ≤ 1
    · exact Or.inl hd
    · exact Or.inr ((isFinitePFMultiplierSequence_iff (by lia) hw).mp h)
  · rintro ⟨hw, hd | hdisc⟩
    · exact isFinitePFMultiplierSequence_of_le_one hd hw
    · by_cases hd : 2 ≤ d
      · exact (isFinitePFMultiplierSequence_iff hd hw).mpr hdisc
      · exact isFinitePFMultiplierSequence_of_le_one (by lia) hw

/-- Degree zero sees exactly the constant weight. -/
theorem isFinitePFMultiplierSequence_zero_iff (A V c : ℝ) :
    IsFinitePFMultiplierSequence 0 (weight A V c) ↔ 0 ≤ c := by
  rw [isFinitePFMultiplierSequence_iff_visible]
  simp [weight]

/-- Degree one sees exactly the two weights `c` and `V + c`. -/
theorem isFinitePFMultiplierSequence_one_iff (A V c : ℝ) :
    IsFinitePFMultiplierSequence 1 (weight A V c) ↔ 0 ≤ c ∧ 0 ≤ V + c := by
  rw [isFinitePFMultiplierSequence_iff_visible]
  simp only [le_refl, true_or, and_true]
  constructor
  · intro h
    exact ⟨by simpa [weight] using h 0 (by norm_num),
      by simpa [weight] using h 1 le_rfl⟩
  · rintro ⟨hc, hV⟩ k hk
    have : k = 0 ∨ k = 1 := by lia
    rcases this with rfl | rfl
    · simpa [weight] using hc
    · simpa [weight] using hV

/-- A negative discriminant rejects preservation with an explicit PF input;
this statement needs no sign assumptions on the weights. -/
theorem first_failed_jensen {A V c : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hdisc : 4 * A * c + d * (V ^ 2 - 4 * A * c) < 0) :
    IsPFPolynomial ((X + 1 : ℝ[X]) ^ d) ∧
      ¬ (diagonalOperator (weight A V c) ((X + 1) ^ d)).Splits := by
  refine ⟨isPFPolynomial_X_add_one.pow _, ?_⟩
  rw [← jensenPolynomial_eq_diagonalOperator_X_add_one_pow,
    jensenPolynomial_splits_iff A V c hd]
  exact not_le.mpr hdisc

/-- Nonnegative falling-basis coefficients give nonnegative weights at every index. -/
theorem weight_nonneg {A V c : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ weight A V c k := by
  cases k with
  | zero => simpa [weight] using hc
  | succ k =>
    unfold weight
    push_cast
    nlinarith [mul_nonneg hA (Nat.cast_nonneg k),
      mul_nonneg (mul_nonneg hA (Nat.cast_nonneg k)) (Nat.cast_nonneg k),
      mul_nonneg hV (Nat.cast_nonneg k)]

/-- Ergonomic fixed-cap criterion for nonnegative falling-basis coefficients. -/
theorem isFinitePFMultiplierSequence_iff_of_nonneg {A V c : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hc : 0 ≤ c) :
    IsFinitePFMultiplierSequence d (weight A V c) ↔
      0 ≤ 4 * A * c + d * (V ^ 2 - 4 * A * c) :=
  isFinitePFMultiplierSequence_iff hd (fun k _ => weight_nonneg hA hV hc k)

/-- With globally nonnegative weights, a single inequality classifies all degrees. -/
theorem isPFMultiplierSequence_iff {A V c : ℝ} (hw : ∀ k, 0 ≤ weight A V c k) :
    IsPFMultiplierSequence (weight A V c) ↔ 4 * A * c ≤ V ^ 2 := by
  constructor
  · intro h
    by_contra hn
    have hgap : 0 < 4 * A * c - V ^ 2 := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * A * c / (4 * A * c - V ^ 2))
    have hn' := (div_lt_iff₀ hgap).mp hn
    have hcap := (isFinitePFMultiplierSequence_iff (by lia : 2 ≤ n + 2)
      (fun k _ => hw k)).mp (h (n + 2))
    push_cast at hcap
    nlinarith
  · intro h d
    by_cases hd : 2 ≤ d
    · apply (isFinitePFMultiplierSequence_iff hd (fun k _ => hw k)).mpr
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by lia : 1 ≤ d)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr h), sq_nonneg V]
    · exact isFinitePFMultiplierSequence_of_le_one (by lia) (fun k _ => hw k)

/-- Division-free cap criterion, including the two low-degree caps. -/
theorem isFinitePFMultiplierSequence_iff_mul_le {A V c : ℝ}
    (hw : ∀ k, 0 ≤ weight A V c k) (hgap : V ^ 2 < 4 * A * c) (d : ℕ) :
    IsFinitePFMultiplierSequence d (weight A V c) ↔
      (d : ℝ) * (4 * A * c - V ^ 2) ≤ 4 * A * c := by
  by_cases hd : 2 ≤ d
  · rw [isFinitePFMultiplierSequence_iff hd (fun k _ => hw k)]
    constructor <;> intro h <;> nlinarith
  · have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (by lia : d ≤ 1)
    have hbound : (d : ℝ) * (4 * A * c - V ^ 2) ≤ 4 * A * c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hgap.le), sq_nonneg V]
    exact ⟨fun _ => hbound, fun _ =>
      isFinitePFMultiplierSequence_of_le_one (by lia) (fun k _ => hw k)⟩

/-- The floor of the discriminant threshold is the exact greatest valid natural cap. -/
theorem isFinitePFMultiplierSequence_iff_le_floor {A V c : ℝ}
    (hw : ∀ k, 0 ≤ weight A V c k) (hgap : V ^ 2 < 4 * A * c) (d : ℕ) :
    IsFinitePFMultiplierSequence d (weight A V c) ↔
      d ≤ ⌊4 * A * c / (4 * A * c - V ^ 2)⌋₊ := by
  rw [isFinitePFMultiplierSequence_iff_mul_le hw hgap,
    Nat.le_floor_iff (div_nonneg (by nlinarith [sq_nonneg V]) (sub_pos.mpr hgap).le),
    le_div_iff₀ (sub_pos.mpr hgap)]

/-- The threshold is the greatest element of the set of valid natural caps. -/
theorem isGreatest_cap {A V c : ℝ} (hw : ∀ k, 0 ≤ weight A V c k)
    (hgap : V ^ 2 < 4 * A * c) :
    IsGreatest {d : ℕ | IsFinitePFMultiplierSequence d (weight A V c)}
      ⌊4 * A * c / (4 * A * c - V ^ 2)⌋₊ := by
  refine ⟨(isFinitePFMultiplierSequence_iff_le_floor hw hgap _).mpr le_rfl, ?_⟩
  intro d hd
  exact (isFinitePFMultiplierSequence_iff_le_floor hw hgap d).mp hd

/-- The threshold cap is attained, and its successor has an explicit failed Jensen test. -/
theorem greatest_cap {A V c : ℝ} (hw : ∀ k, 0 ≤ weight A V c k)
    (hgap : V ^ 2 < 4 * A * c) :
    let m := ⌊4 * A * c / (4 * A * c - V ^ 2)⌋₊
    IsFinitePFMultiplierSequence m (weight A V c) ∧
      ¬ IsPFPolynomial (diagonalOperator (weight A V c) ((X + 1) ^ (m + 1))) := by
  dsimp only
  refine ⟨(isFinitePFMultiplierSequence_iff_le_floor hw hgap _).mpr le_rfl, ?_⟩
  rw [← jensenPolynomial_eq_diagonalOperator_X_add_one_pow,
    ← isFinitePFMultiplierSequence_iff_jensen_isPF,
    isFinitePFMultiplierSequence_iff_le_floor hw hgap]
  exact Nat.not_succ_le_self _

/-- Positive integral weights whose first failed cap can be prescribed. -/
def lateWeight (m k : ℕ) : ℤ :=
  (2 * (m : ℤ) - 1) * ((k : ℤ) ^ 2 + k) + (2 * m + 1)

/-- The integer witness is the claimed falling-basis quadratic. -/
theorem weight_eq_lateWeight (m k : ℕ) :
    weight (2 * m - 1) (2 * (2 * m - 1)) (2 * m + 1) k = (lateWeight m k : ℝ) := by
  simp only [weight, lateWeight, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
  ring

/-- All witness weights are strictly positive integers, including the constant weight. -/
theorem lateWeight_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : 0 < lateWeight m k := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hcoef : 0 ≤ 2 * (m : ℤ) - 1 := by lia
  have hpoly : 0 ≤ (k : ℤ) ^ 2 + k := by positivity
  have hprod := mul_nonneg hcoef hpoly
  unfold lateWeight
  lia

/-- Closed discriminant formula for every member of the integer family. -/
theorem lateWeight_discrim (m d : ℕ) :
    discrim (2 * m + 1 + d * (2 * (2 * m - 1)) +
        (d : ℝ) * (d - 1) * (2 * m - 1))
      (2 * (2 * m + 1) + d * (2 * (2 * m - 1))) (2 * m + 1) =
      4 * (d : ℝ) * (2 * m - 1) * (2 * m + 1 - 2 * d) := by
  rw [residual_discrim]
  ring

/-- The positive integer family preserves exactly the caps at most `m`. -/
theorem lateWeight_isFinitePFMultiplierSequence_iff {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    IsFinitePFMultiplierSequence d (fun k => (lateWeight m k : ℝ)) ↔ d ≤ m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hweight : (fun k => (lateWeight m k : ℝ)) =
      weight (2 * m - 1) (2 * (2 * m - 1)) (2 * m + 1) := by
    funext k
    exact (weight_eq_lateWeight m k).symm
  rw [hweight]
  by_cases hd : 2 ≤ d
  · rw [isFinitePFMultiplierSequence_iff hd (fun k _ =>
      (weight_eq_lateWeight m k).symm ▸ (Int.cast_nonneg (lateWeight_pos hm k).le))]
    have hfactor :
        4 * (2 * (m : ℝ) - 1) * (2 * m + 1) +
          d * ((2 * (2 * m - 1)) ^ 2 - 4 * (2 * m - 1) * (2 * m + 1)) =
        4 * (2 * m - 1) * (2 * m + 1 - 2 * d) := by ring
    rw [hfactor]
    have hpos : 0 < 4 * (2 * (m : ℝ) - 1) := by linarith
    rw [mul_nonneg_iff_of_pos_left hpos]
    constructor
    · intro h
      have : (d : ℝ) < (m + 1 : ℕ) := by push_cast; linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    · intro h
      have : (d : ℝ) ≤ m := by exact_mod_cast h
      linarith
  · exact ⟨fun _ => by lia, fun _ =>
      isFinitePFMultiplierSequence_of_le_one (by lia) (fun k _ =>
        (weight_eq_lateWeight m k).symm ▸ (Int.cast_nonneg (lateWeight_pos hm k).le))⟩

/-- The first failed input is the PF polynomial `(1 + X)^(m + 1)`. -/
theorem lateWeight_first_failure {m : ℕ} (hm : 1 ≤ m) :
    IsPFPolynomial ((X + 1 : ℝ[X]) ^ (m + 1)) ∧
      ¬ IsPFPolynomial (diagonalOperator (fun k => (lateWeight m k : ℝ))
        ((X + 1) ^ (m + 1))) := by
  refine ⟨isPFPolynomial_X_add_one.pow _, ?_⟩
  rw [← jensenPolynomial_eq_diagonalOperator_X_add_one_pow,
    ← isFinitePFMultiplierSequence_iff_jensen_isPF,
    lateWeight_isFinitePFMultiplierSequence_iff hm]
  exact Nat.not_succ_le_self _

/-- No proposed finite cap certifies all quadratic PF multipliers, even when
every weight is a strictly positive integer. -/
theorem no_uniform_cap (n : ℕ) :
    ∃ A V c : ℝ, 0 < A ∧ 0 < V ∧ 0 < c ∧
      (∀ k, ∃ z : ℤ, 0 < z ∧ weight A V c k = z) ∧
      IsFinitePFMultiplierSequence n (weight A V c) ∧
      ¬ IsPFMultiplierSequence (weight A V c) := by
  let m := n + 1
  have hm : 1 ≤ m := by dsimp [m]; lia
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hweight : weight (2 * m - 1) (2 * (2 * m - 1)) (2 * m + 1) =
      fun k => (lateWeight m k : ℝ) := funext (weight_eq_lateWeight m)
  refine ⟨2 * m - 1, 2 * (2 * m - 1), 2 * m + 1,
    by linarith, by linarith, by linarith,
    fun k => ⟨lateWeight m k, lateWeight_pos hm k, weight_eq_lateWeight m k⟩, ?_, ?_⟩
  · rw [hweight]
    exact (lateWeight_isFinitePFMultiplierSequence_iff hm n).mpr (by dsimp [m]; lia)
  · rw [hweight]
    intro h
    have hfail := (lateWeight_first_failure hm).2
    apply hfail
    exact h (m + 1) (isPFPolynomial_X_add_one.pow (m + 1)) (natDegree_X_add_one_pow_le _)

/-- The degree-four witness retains the exact published coefficients. -/
theorem lateWeight_three_image :
    diagonalOperator (fun k => (lateWeight 3 k : ℝ)) ((X + 1) ^ 4) =
      C 7 + C 68 * X + C 222 * X ^ 2 + C 268 * X ^ 3 + C 107 * X ^ 4 := by
  rw [← jensenPolynomial_eq_diagonalOperator_X_add_one_pow]
  have hw : (fun k => (lateWeight 3 k : ℝ)) = weight 5 10 7 := by
    funext k
    convert (weight_eq_lateWeight 3 k).symm using 1
    norm_num
  rw [hw, jensenPolynomial_eq _ _ _ (by norm_num : 2 ≤ 4)]
  norm_num [residual, C_ofNat]
  ring

/-- Its residual is `7 + 54 X + 107 X²`, with negative discriminant `-80`. -/
theorem lateWeight_three_residual :
    residual 5 10 7 4 = C 107 * X ^ 2 + C 54 * X + C 7 ∧
      discrim (107 : ℝ) 54 7 = -80 := by
  norm_num [residual, discrim]

end RealRooted.QuadraticMultiplier
