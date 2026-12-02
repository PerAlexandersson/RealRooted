module

public import RealRooted.DerivativeRecurrence.HalfStepLag
public import RealRooted.EulerOperator.Shift
import RealRooted.DerivativeRecurrence.RealEulerLag
import RealRooted.CommonInterleaver.RootDesc
import RealRooted.Interlacing.WindowInduction
import RealRooted.Linear
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Weighted Euler half-step lag windows

For `a > 0`, `b ≥ 0`, positive constant seeds and positive current weights,
the recurrence `P (q + k) = r q • (a + b θ) P (q + k - 1) + c q • X P q`
with nonnegative lag weights has negative real roots and directed interlacing
through the full lag. The abstract window argument uses a fixed operator
preserving directed PF interlacing and lying above its inputs. This includes
zero Euler coefficient and zero lag weights.

Source: unpublished manuscript, general Euler half-step lag windows;
[RealRooted issue #2678](https://github.com/PerAlexandersson/RealRooted/issues/2678).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The affine Euler operator `a + b X d/dX`. -/
def affineEulerOperator (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C a * p + C b * theta p

/-- The affine Euler operator acts diagonally on coefficients. -/
@[simp] theorem coeff_affineEulerOperator (a b : ℝ) (p : ℝ[X]) (j : ℕ) :
    (affineEulerOperator a b p).coeff j = (a + b * j) * p.coeff j := by
  simp only [affineEulerOperator, coeff_add, coeff_C_mul, coeff_theta]
  ring

/-- At zero Euler coefficient the affine operator is positive scalar multiplication. -/
@[simp] theorem affineEulerOperator_zero (a : ℝ) (p : ℝ[X]) :
    affineEulerOperator a 0 p = C a * p := by
  simp [affineEulerOperator]

/-- The original half-step operator is the affine Euler operator with unit parameters. -/
@[simp] theorem affineEulerOperator_one_one (p : ℝ[X]) :
    affineEulerOperator 1 1 p = thetaPlusOne p := by
  simp [affineEulerOperator, thetaPlusOne, add_comm]

/-- Nonnegative affine Euler operators preserve coefficient nonnegativity. -/
theorem HasNonnegCoeffs.affineEulerOperator {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : HasNonnegCoeffs p) : HasNonnegCoeffs (affineEulerOperator a b p) := by
  intro j
  rw [coeff_affineEulerOperator]
  exact mul_nonneg (by positivity) (hp j)

/-- An affine Euler operator does not increase degree. -/
theorem natDegree_affineEulerOperator_le (a b : ℝ) (p : ℝ[X]) :
    (affineEulerOperator a b p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_affineEulerOperator, coeff_eq_zero_of_natDegree_lt hj, mul_zero]

/-- Positive diagonal factors preserve the degree of every nonzero polynomial. -/
theorem natDegree_affineEulerOperator {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : p ≠ 0) : (affineEulerOperator a b p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_affineEulerOperator_le a b p)
  rw [coeff_affineEulerOperator]
  exact mul_ne_zero (add_pos_of_pos_of_nonneg ha (by positivity)).ne'
    (leadingCoeff_ne_zero.mpr hp)

/-- Positive diagonal factors prevent the affine Euler image from vanishing. -/
theorem affineEulerOperator_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : p ≠ 0) : affineEulerOperator a b p ≠ 0 := by
  intro hzero
  have hc := congrArg (fun q : ℝ[X] ↦ q.coeff p.natDegree) hzero
  rw [coeff_affineEulerOperator, coeff_zero] at hc
  exact (mul_ne_zero (add_pos_of_pos_of_nonneg ha (by positivity)).ne'
    (leadingCoeff_ne_zero.mpr hp)) hc

/-- For positive Euler coefficient the affine operator is a scaled real Euler shift. -/
theorem affineEulerOperator_eq_C_mul_eulerShift (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (p : ℝ[X]) : affineEulerOperator a b p = C b * eulerShift (a / b) p := by
  ext j
  simp only [coeff_affineEulerOperator, coeff_C_mul, coeff_eulerShift]
  field_simp
  ring

/-- The affine Euler operator preserves PF polynomials, including `b = 0`. -/
theorem IsPFPolynomial.affineEulerOperator {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p : ℝ[X]} (hp : IsPFPolynomial p) : IsPFPolynomial (affineEulerOperator a b p) := by
  rcases hb.eq_or_lt with rfl | hb
  · simpa only [RealRooted.affineEulerOperator, C_0, zero_mul, add_zero] using hp.const_mul ha
  · rw [affineEulerOperator_eq_C_mul_eulerShift a hb.ne']
    exact (hp.eulerShift_of_nonneg (div_nonneg ha.le hb.le)).const_mul hb

/-- Every nonzero PF polynomial precedes its affine Euler image. -/
theorem IsPFPolynomial.strictInterl_affineEulerOperator {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : p ≠ 0) :
    StrictInterl p (RealRooted.affineEulerOperator a b p) := by
  apply Interl.toStrictInterl_of_ne (hf := hp0)
    (hg := affineEulerOperator_ne_zero ha hb hp0)
  rcases hb.eq_or_lt with rfl | hb
  · simpa only [RealRooted.affineEulerOperator, C_0, zero_mul, add_zero] using
      hp.interl_self.C_mul_right_of_nonneg ha.le
  · rw [affineEulerOperator_eq_C_mul_eulerShift a hb.ne']
    exact (hp.interl_eulerShift (div_nonneg ha.le hb.le)).C_mul_right_of_nonneg hb.le

/-- Affine Euler operators preserve directed interlacing of nonzero PF inputs. -/
theorem StrictInterl.affineEulerOperator {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {p q : ℝ[X]} (h : StrictInterl p q) (hp : HasNonnegCoeffs p)
    (hq : HasNonnegCoeffs q) :
    StrictInterl (affineEulerOperator a b p) (affineEulerOperator a b q) := by
  apply Interl.toStrictInterl_of_ne
    (hf := affineEulerOperator_ne_zero ha hb h.1.1)
    (hg := affineEulerOperator_ne_zero ha hb h.2.1.1)
  rcases hb.eq_or_lt with rfl | hb
  · simpa only [RealRooted.affineEulerOperator, C_0, zero_mul, add_zero] using
      (h.toInterl.C_mul_left_of_nonneg ha.le).C_mul_right_of_nonneg ha.le
  · rw [affineEulerOperator_eq_C_mul_eulerShift a hb.ne',
      affineEulerOperator_eq_C_mul_eulerShift a hb.ne']
    have he := (eulerShift_orderedPF (div_nonneg ha.le hb.le)
      (IsPFPolynomial.of_realRooted_nonneg hp h.1.2)
      (IsPFPolynomial.of_realRooted_nonneg hq h.2.1.2) h.toInterl).2.2
    exact (he.C_mul_left_of_nonneg hb.le).C_mul_right_of_nonneg hb.le

/-- A positive current weight and a nonnegative `X` lag preserve a common left interleaver. -/
theorem StrictInterl.C_mul_add_mul_X_of_common_left {p u v : ℝ[X]} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hu : StrictInterl p u) (hv : StrictInterl p (X * v))
    (hupos : HasPosLeadingCoeff u) (hvpos : HasPosLeadingCoeff (X * v)) :
    StrictInterl p (C r * u + C c * X * v) := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa only [C_0, zero_mul, add_zero] using hu.C_mul_right hr.ne'
  · exact StrictInterl.add_mul_X_of_common_left hc (hu.C_mul_right hr.ne') hv
      (hasPosLeadingCoeff_C_mul hr hupos) hvpos

/-- Sliding the existing half-step window with a fixed preserving operator and weighted lags. -/
theorem HalfStepWindow.succ_of_nonneg_X_lag {H : ℕ → ℝ[X]} {k : ℕ}
    {L : ℝ[X] → ℝ[X]} {r c : ℕ → ℝ} (hk : k ≠ 0)
    (hodd : ∀ m, H (2 * m + 1) = L (H (2 * m)))
    (heven : ∀ q, H (2 * (q + k)) =
      C (r q) * H (2 * (q + k) - 1) + C (c q) * X * H (2 * q))
    (hr : ∀ q, 0 < r q) (hc : ∀ q, 0 ≤ c q)
    (hnn : ∀ n, HasNonnegCoeffs (H n))
    (hself : ∀ p, p ≠ 0 → p.Splits → HasNonnegCoeffs p → StrictInterl p (L p))
    (hpres : ∀ p q, StrictInterl p q → HasNonnegCoeffs p → HasNonnegCoeffs q →
      StrictInterl (L p) (L q)) {n : ℕ} (h : HalfStepWindow H k n) :
    HalfStepWindow H k (n + 1) := by
  have hpos (i : ℕ) (h1 : n ≤ i) (h2 : i ≤ n + 2 * k) : HasPosLeadingCoeff (H i) :=
    (hnn i).pos_leadingCoeff (h i i h1 le_rfl h2).1.1
  have key : StrictInterl (H (n + 2 * k)) (H (n + 2 * k + 1)) ∧
      StrictInterl (H (n + 1)) (H (n + 1 + 2 * k)) := by
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hE : 2 * t + 2 * k = 2 * (t + k) := by ring
      have hE' : 2 * t + 1 + 2 * k = 2 * (t + k) + 1 := by ring
      have hend := hpres _ _
        (h (2 * t) (2 * (t + k)) (by lia) (by lia) (by lia)) (hnn _) (hnn _)
      have hs := h (2 * (t + k)) (2 * (t + k)) (by lia) le_rfl (by lia)
      refine ⟨?_, ?_⟩
      · rw [hE, hodd]
        exact hself _ hs.1.1 hs.1.2 (hnn _)
      · rw [hE', hodd, hodd]
        exact hend
    · have heq := heven (t + 1)
      rw [show 2 * (t + 1 + k) - 1 = 2 * t + 1 + 2 * k by lia,
        show 2 * (t + 1 + k) = 2 * t + 1 + 2 * k + 1 by lia,
        show 2 * (t + 1) = 2 * t + 1 + 1 by lia] at heq
      have hvu := h (2 * t + 1 + 1) (2 * t + 1 + 2 * k) (by lia) (by lia) le_rfl
      have hvv := h (2 * t + 1 + 1) (2 * t + 1 + 1) (by lia) le_rfl (by lia)
      have huu := h (2 * t + 1 + 2 * k) (2 * t + 1 + 2 * k) (by lia) le_rfl (by lia)
      have hvXv := strictInterl_mul_X_of_strictInterl_of_nonneg hvv (hnn _) (hnn _)
      have huXv := strictInterl_mul_X_of_strictInterl_of_nonneg hvu (hnn _) (hnn _)
      have hupos := hpos (2 * t + 1 + 2 * k) (by lia) le_rfl
      have hvpos := (hpos (2 * t + 1 + 1) (by lia) (by lia)).X_mul
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact huu.C_mul_add_mul_X_of_common_left (hr _) (hc _) huXv hupos hvpos
      · rw [show 2 * t + 1 + 1 + 2 * k = 2 * t + 1 + 2 * k + 1 by ring, heq]
        exact hvu.C_mul_add_mul_X_of_common_left (hr _) (hc _) hvXv hupos hvpos
  intro i j hi hij hj
  refine strictInterl_chain_of_consecutive_of_endpoint H (n + 1) (n + 1 + 2 * k) ?_ key.2
    i j hi hij hj
  intro i h1 h2
  by_cases hle : i + 1 ≤ n + 2 * k
  · exact h i (i + 1) (by lia) (by lia) hle
  · obtain rfl : i = n + 2 * k := by lia
    exact key.1

/-- The abstract weighted half-step window theorem, including vanishing lag weights. -/
theorem halfStepWindow_of_nonneg_X_lag {H : ℕ → ℝ[X]} {k : ℕ}
    {L : ℝ[X] → ℝ[X]} {r c : ℕ → ℝ} (hk : k ≠ 0)
    (hbase : HalfStepWindow H k 0)
    (hodd : ∀ m, H (2 * m + 1) = L (H (2 * m)))
    (heven : ∀ q, H (2 * (q + k)) =
      C (r q) * H (2 * (q + k) - 1) + C (c q) * X * H (2 * q))
    (hr : ∀ q, 0 < r q) (hc : ∀ q, 0 ≤ c q)
    (hnn : ∀ n, HasNonnegCoeffs (H n))
    (hself : ∀ p, p ≠ 0 → p.Splits → HasNonnegCoeffs p → StrictInterl p (L p))
    (hpres : ∀ p q, StrictInterl p q → HasNonnegCoeffs p → HasNonnegCoeffs q →
      StrictInterl (L p) (L q)) : ∀ n, HalfStepWindow H k n := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact ih.succ_of_nonneg_X_lag hk hodd heven hr hc hnn hself hpres

/-- Positive constant seeds and weighted affine Euler steps at a fixed positive lag. -/
structure GeneralHalfStepRows (P : ℕ → ℝ[X]) (k : ℕ) (a b : ℝ)
    (s r c : ℕ → ℝ) : Prop where
  /-- The lag is positive. -/
  k_ne_zero : k ≠ 0
  /-- The identity coefficient is positive. -/
  identity_pos : 0 < a
  /-- The Euler coefficient is nonnegative. -/
  euler_nonneg : 0 ≤ b
  /-- Every seed used in the prefix is positive. -/
  seed_pos : ∀ m, m < k → 0 < s m
  /-- The initial rows are the prescribed constants. -/
  seed : ∀ m, m < k → P m = C (s m)
  /-- Every current weight is positive. -/
  current_pos : ∀ q, 0 < r q
  /-- Lag weights may vanish. -/
  lag_nonneg : ∀ q, 0 ≤ c q
  /-- The weighted affine Euler recurrence. -/
  step : ∀ q, P (q + k) = C (r q) * affineEulerOperator a b (P (q + k - 1)) +
    C (c q) * X * P q

/-- Interleave a row sequence with its images under a fixed operator. -/
def operatorHalfStepSeq (L : ℝ[X] → ℝ[X]) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  if n % 2 = 0 then P (n / 2) else L (P (n / 2))

/-- The existing half-step sequence is the specialization to `thetaPlusOne`. -/
theorem operatorHalfStepSeq_thetaPlusOne (P : ℕ → ℝ[X]) :
    operatorHalfStepSeq thetaPlusOne P = halfStepSeq P := by
  rfl

/-- The even half-steps are the original rows. -/
@[simp] theorem operatorHalfStepSeq_two_mul (L : ℝ[X] → ℝ[X]) (P : ℕ → ℝ[X]) (m : ℕ) :
    operatorHalfStepSeq L P (2 * m) = P m := by
  simp [operatorHalfStepSeq]

/-- The odd half-steps are the operator images. -/
@[simp] theorem operatorHalfStepSeq_two_mul_add_one (L : ℝ[X] → ℝ[X])
    (P : ℕ → ℝ[X]) (m : ℕ) : operatorHalfStepSeq L P (2 * m + 1) = L (P m) := by
  have h1 : (2 * m + 1) % 2 = 1 := by lia
  have h2 : (2 * m + 1) / 2 = m := by lia
  simp [operatorHalfStepSeq, h1, h2]

namespace GeneralHalfStepRows

variable {P : ℕ → ℝ[X]} {k : ℕ} {a b : ℝ} {s r c : ℕ → ℝ}

/-- All rows have nonnegative coefficients. -/
theorem hasNonnegCoeffs (h : GeneralHalfStepRows P k a b s r c) (m : ℕ) :
    HasNonnegCoeffs (P m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < k
    · rw [h.seed m hm]
      exact (IsPFPolynomial.of_C_nonneg (h.seed_pos m hm).le).hasNonnegCoeffs
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + k := ⟨m - k, by lia⟩
      have hk := h.k_ne_zero
      rw [h.step q, mul_assoc (C (c q))]
      exact (hasNonnegCoeffs_C_mul (h.current_pos q).le
        ((ih (q + k - 1) (by lia)).affineEulerOperator h.identity_pos.le h.euler_nonneg)).add
        (hasNonnegCoeffs_C_mul (h.lag_nonneg q)
          (hasNonnegCoeffs_X.mul (ih q (by lia))))

/-- The recurrence has a positive constant coefficient in every row. -/
theorem coeff_zero_pos (h : GeneralHalfStepRows P k a b s r c) (m : ℕ) :
    0 < (P m).coeff 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < k
    · simpa only [h.seed m hm, coeff_C, ite_true] using h.seed_pos m hm
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + k := ⟨m - k, by lia⟩
      have hk := h.k_ne_zero
      rw [h.step q]
      simpa only [coeff_add, coeff_C_mul, coeff_affineEulerOperator, Nat.cast_zero,
        mul_zero, add_zero, mul_assoc, coeff_X_mul_zero] using
        mul_pos (h.current_pos q) (mul_pos h.identity_pos (ih (q + k - 1) (by lia)))

/-- Evaluation at zero evolves by the positive current and identity coefficients. -/
theorem coeff_zero_step (h : GeneralHalfStepRows P k a b s r c) (q : ℕ) :
    (P (q + k)).coeff 0 = r q * a * (P (q + k - 1)).coeff 0 := by
  rw [h.step q]
  simp only [coeff_add, coeff_C_mul, coeff_affineEulerOperator, Nat.cast_zero,
    mul_zero, add_zero, mul_assoc, coeff_X_mul_zero]

/-- No row can vanish because its constant coefficient is positive. -/
theorem ne_zero (h : GeneralHalfStepRows P k a b s r c) (m : ℕ) : P m ≠ 0 := by
  intro hm
  have := h.coeff_zero_pos m
  simp only [hm, coeff_zero, lt_self_iff_false] at this

/-- The entire half-step sequence has nonnegative coefficients. -/
theorem hasNonnegCoeffs_operatorHalfStepSeq (h : GeneralHalfStepRows P k a b s r c)
    (n : ℕ) : HasNonnegCoeffs (operatorHalfStepSeq (affineEulerOperator a b) P n) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [operatorHalfStepSeq_two_mul]
    exact h.hasNonnegCoeffs m
  · rw [operatorHalfStepSeq_two_mul_add_one]
    exact (h.hasNonnegCoeffs m).affineEulerOperator h.identity_pos.le h.euler_nonneg

/-- Every half-step before the first recurrence step is a positive constant. -/
theorem exists_pos_constant (h : GeneralHalfStepRows P k a b s r c) {i : ℕ}
    (hi : i < 2 * k) : ∃ d : ℝ, 0 < d ∧
      operatorHalfStepSeq (affineEulerOperator a b) P i = C d := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact ⟨s m, h.seed_pos m (by lia), by
      rw [operatorHalfStepSeq_two_mul, h.seed m (by lia)]⟩
  · refine ⟨a * s m, mul_pos h.identity_pos (h.seed_pos m (by lia)), ?_⟩
    rw [operatorHalfStepSeq_two_mul_add_one, h.seed m (by lia)]
    simp [affineEulerOperator, theta]

/-- Any two nonzero constants interlace. -/
private theorem strictInterl_constants {d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) :
    StrictInterl (C d) (C e) := by
  simpa only [mul_one] using
    ((StrictInterl.refl (f := (1 : ℝ[X])) one_ne_zero Splits.one).C_mul_left hd).C_mul_right he

/-- The first inclusive half-step window interlaces for arbitrary positive seed constants. -/
theorem halfStepWindow_zero (h : GeneralHalfStepRows P k a b s r c) :
    HalfStepWindow (operatorHalfStepSeq (affineEulerOperator a b) P) k 0 := by
  let H := operatorHalfStepSeq (affineEulerOperator a b) P
  have hk := h.k_ne_zero
  obtain ⟨u, hu, hequ⟩ := h.exists_pos_constant (i := 2 * k - 1) (by lia)
  obtain ⟨v, hv, heqv⟩ := h.exists_pos_constant (i := 0) (by lia)
  have heq : H (2 * k) = C (r 0) * C u + C (c 0) * X * C v := by
    change operatorHalfStepSeq (affineEulerOperator a b) P (2 * k) = _
    rw [operatorHalfStepSeq_two_mul, ← zero_add k, h.step 0, zero_add]
    have hequ' : affineEulerOperator a b (P (k - 1)) = C u := by
      have he := hequ
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by lia,
        operatorHalfStepSeq_two_mul_add_one] at he
      exact he
    rw [hequ', ← operatorHalfStepSeq_two_mul (affineEulerOperator a b) P 0, heqv]
  have hedge (d : ℝ) (hd : 0 < d) : StrictInterl (C d) (H (2 * k)) := by
    rw [heq]
    have hdu := strictInterl_constants hd.ne' hu.ne'
    have hvd := strictInterl_constants hv.ne' hd.ne'
    have hvnn := (IsPFPolynomial.of_C_nonneg hv.le).hasNonnegCoeffs
    have hdnn := (IsPFPolynomial.of_C_nonneg hd.le).hasNonnegCoeffs
    exact hdu.C_mul_add_mul_X_of_common_left (h.current_pos 0) (h.lag_nonneg 0)
      (strictInterl_mul_X_of_strictInterl_of_nonneg hvd hvnn hdnn)
      (by simpa only [HasPosLeadingCoeff, leadingCoeff_C] using hu)
      ((by simpa only [HasPosLeadingCoeff, leadingCoeff_C] using hv) :
        HasPosLeadingCoeff (C v)).X_mul
  intro i j _ hij hj
  change StrictInterl (H i) (H j)
  by_cases hjk : j < 2 * k
  · obtain ⟨d, hd, heqd⟩ := h.exists_pos_constant (i := i) (by lia)
    obtain ⟨e, he, heqe⟩ := h.exists_pos_constant hjk
    change StrictInterl (operatorHalfStepSeq (affineEulerOperator a b) P i)
      (operatorHalfStepSeq (affineEulerOperator a b) P j)
    rw [heqd, heqe]
    exact strictInterl_constants hd.ne' he.ne'
  · obtain rfl : j = 2 * k := by lia
    by_cases hik : i < 2 * k
    · obtain ⟨d, hd, heqd⟩ := h.exists_pos_constant hik
      change StrictInterl (operatorHalfStepSeq (affineEulerOperator a b) P i) (H (2 * k))
      rw [heqd]
      exact hedge d hd
    · obtain rfl : i = 2 * k := by lia
      exact StrictInterl.refl (hedge u hu).2.1.1 (hedge u hu).2.1.2

/-- Every inclusive half-step window is pairwise interlacing. -/
theorem halfStepWindow (h : GeneralHalfStepRows P k a b s r c) (n : ℕ) :
    HalfStepWindow (operatorHalfStepSeq (affineEulerOperator a b) P) k n := by
  refine halfStepWindow_of_nonneg_X_lag h.k_ne_zero h.halfStepWindow_zero
    (fun m ↦ by rw [operatorHalfStepSeq_two_mul_add_one, operatorHalfStepSeq_two_mul]) ?_
    h.current_pos h.lag_nonneg h.hasNonnegCoeffs_operatorHalfStepSeq ?_ ?_ n
  · intro q
    have hk := h.k_ne_zero
    rw [operatorHalfStepSeq_two_mul,
      show 2 * (q + k) - 1 = 2 * (q + k - 1) + 1 by lia,
      operatorHalfStepSeq_two_mul_add_one, operatorHalfStepSeq_two_mul, h.step q]
  · intro p hp hs hnn
    exact (IsPFPolynomial.of_realRooted_nonneg hnn hs).strictInterl_affineEulerOperator
      h.identity_pos h.euler_nonneg hp
  · intro p q hpq hp hq
    exact hpq.affineEulerOperator h.identity_pos h.euler_nonneg hp hq

/-- Every pair of rows at distance at most the full lag interlaces. -/
theorem strictInterl_add_of_le (h : GeneralHalfStepRows P k a b s r c)
    (n : ℕ) {j : ℕ} (hj : j ≤ k) : StrictInterl (P n) (P (n + j)) := by
  have := h.halfStepWindow (2 * n) (2 * n) (2 * (n + j)) le_rfl (by lia) (by lia)
  rwa [operatorHalfStepSeq_two_mul, operatorHalfStepSeq_two_mul] at this

/-- The full inclusive window of `k + 1` rows is pairwise interlacing. -/
theorem strictInterl_window (h : GeneralHalfStepRows P k a b s r c) (n : ℕ)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) : StrictInterl (P (n + i)) (P (n + j)) := by
  have he := h.strictInterl_add_of_le (n + i) (j := j - i) (by lia)
  simpa only [Nat.add_sub_of_le hi, Nat.add_assoc] using he

/-- Every row is nonzero and splits over the reals. -/
theorem ne_zero_and_splits (h : GeneralHalfStepRows P k a b s r c) (n : ℕ) :
    P n ≠ 0 ∧ (P n).Splits :=
  (h.strictInterl_add_of_le n (j := 0) (Nat.zero_le k)).1

/-- Every row is a PF polynomial. -/
theorem isPFPolynomial (h : GeneralHalfStepRows P k a b s r c) (n : ℕ) :
    IsPFPolynomial (P n) :=
  IsPFPolynomial.of_realRooted_nonneg (h.hasNonnegCoeffs n) (h.ne_zero_and_splits n).2

/-- Every root is strictly negative, since the constant coefficient never vanishes. -/
theorem roots_neg (h : GeneralHalfStepRows P k a b s r c) (n : ℕ) :
    ∀ x ∈ (P n).roots, x < 0 :=
  roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne (h.hasNonnegCoeffs n) (h.coeff_zero_pos n).ne'

/-- Every row has positive leading coefficient. -/
theorem hasPosLeadingCoeff (h : GeneralHalfStepRows P k a b s r c) (n : ℕ) :
    HasPosLeadingCoeff (P n) :=
  (h.hasNonnegCoeffs n).pos_leadingCoeff (h.ne_zero n)

/-- The degree recurrence records precisely which lag weights vanish. -/
theorem natDegree_step (h : GeneralHalfStepRows P k a b s r c) (q : ℕ) :
    (P (q + k)).natDegree = if c q = 0 then (P (q + k - 1)).natDegree
      else max (P (q + k - 1)).natDegree ((P q).natDegree + 1) := by
  have hnn := (h.hasNonnegCoeffs (q + k - 1)).affineEulerOperator
    h.identity_pos.le h.euler_nonneg
  have hpos := hasNonnegCoeffs_C_mul (h.current_pos q).le hnn
  have hcur0 := mul_ne_zero (C_ne_zero.mpr (h.current_pos q).ne')
    (affineEulerOperator_ne_zero h.identity_pos h.euler_nonneg (h.ne_zero (q + k - 1)))
  rw [h.step q]
  split_ifs with hc
  · rw [hc, C_0, zero_mul, zero_mul, add_zero, natDegree_C_mul (h.current_pos q).ne',
      natDegree_affineEulerOperator h.identity_pos h.euler_nonneg (h.ne_zero _)]
  · have hlag0 : C (c q) * X * P q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero) (h.ne_zero q)
    have hlagnn : HasNonnegCoeffs (C (c q) * X * P q) := by
      rw [mul_assoc]
      exact hasNonnegCoeffs_C_mul (h.lag_nonneg q)
        (hasNonnegCoeffs_X.mul (h.hasNonnegCoeffs q))
    rw [((hpos.pos_leadingCoeff hcur0).add_and_natDegree
      (hlagnn.pos_leadingCoeff hlag0)).2,
      natDegree_C_mul (h.current_pos q).ne',
      natDegree_affineEulerOperator h.identity_pos h.euler_nonneg (h.ne_zero _),
      mul_assoc, natDegree_C_mul hc, natDegree_X_mul (h.ne_zero q)]

/-- Nonnegative lag weights give the degree envelope `n / k`. -/
theorem natDegree_le_div (h : GeneralHalfStepRows P k a b s r c) (n : ℕ) :
    (P n).natDegree ≤ n / k := by
  have hk := h.k_ne_zero
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · rw [h.seed n hn, natDegree_C, Nat.div_eq_of_lt hn]
    · obtain ⟨q, rfl⟩ : ∃ q, n = q + k := ⟨n - k, by lia⟩
      have hdiv : (q + k) / k = q / k + 1 := Nat.add_div_right q (Nat.pos_of_ne_zero hk)
      rw [h.step q]
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans
          ((natDegree_affineEulerOperator_le _ _ _).trans
            ((ih _ (by lia)).trans (Nat.div_le_div_right (by lia))))
      · rw [mul_assoc, hdiv]
        exact (natDegree_C_mul_le _ _).trans
          (by
            rw [natDegree_X_mul (h.ne_zero q)]
            exact Nat.add_le_add_right (ih q (by lia)) 1)

/-- Strictly positive lag weights attain the degree envelope in every row. -/
theorem natDegree_eq_div (h : GeneralHalfStepRows P k a b s r c)
    (hc : ∀ q, 0 < c q) (n : ℕ) : (P n).natDegree = n / k := by
  have hk := h.k_ne_zero
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · rw [h.seed n hn, natDegree_C, Nat.div_eq_of_lt hn]
    · obtain ⟨q, rfl⟩ : ∃ q, n = q + k := ⟨n - k, by lia⟩
      have hdiv : (q + k) / k = q / k + 1 := Nat.add_div_right q (Nat.pos_of_ne_zero hk)
      rw [h.natDegree_step, ite_eq_right (hc q).ne', ih q (by lia), hdiv]
      exact max_eq_right ((h.natDegree_le_div (q + k - 1)).trans
        (hdiv ▸ Nat.div_le_div_right (by lia)))

end GeneralHalfStepRows

/-- The previously proved unit-seed recurrence is a specialization of the weighted theorem. -/
theorem HalfStepRows.generalHalfStepRows {P : ℕ → ℝ[X]} {k : ℕ} {c : ℕ → ℝ}
    (h : HalfStepRows P k c) :
    GeneralHalfStepRows P k 1 1 (fun _ ↦ 1) (fun _ ↦ 1) c := by
  refine ⟨h.k_ne_zero, zero_lt_one, zero_le_one, fun _ _ ↦ zero_lt_one,
    ?_, fun _ ↦ zero_lt_one, fun q ↦ (h.pos q).le, ?_⟩
  · intro m hm
    simpa only [C_1] using h.seed m hm
  · intro q
    simpa only [C_1, one_mul, affineEulerOperator_one_one] using h.step q

end RealRooted
