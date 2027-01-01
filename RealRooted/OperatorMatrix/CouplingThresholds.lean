module

public import RealRooted.OperatorMatrix.LocalToGlobal
import RealRooted.Mathlib.Algebra.QuadraticDiscriminant

/-!
# Exact coupling thresholds for first-order operator blocks

This module formalizes the scalar ray criterion from issue #2150.  It gives a
square-root-free interface, proves its equivalence with the two-sided radical
inequality, eliminates the ray quantifier on the boundary of the quadratic
parameter cone, and records the dependence on the degree cap.

The bridge identifying this scalar criterion with bounded ordered-PF
preservation is not yet available in the library; the results here are the
unconditional algebraic core of that classification.
-/

@[expose] public section

noncomputable section

namespace RealRooted.OperatorMatrix

/-- The four nonnegative parameters of a diagonal first-order operator
`a I + b theta + X (c I + e (N I - theta))`. -/
structure CouplingDiagonal where
  /-- The coefficient of the identity. -/
  a : ℝ
  /-- The coefficient of `theta`. -/
  b : ℝ
  /-- The coefficient of `X I`. -/
  c : ℝ
  /-- The coefficient of `X (N I - theta)`. -/
  e : ℝ

/-- The derivative weight `b + e t` on the negative ray `x = -t`. -/
def CouplingDiagonal.derivativeWeight (p : CouplingDiagonal) (t : ℝ) : ℝ :=
  p.b + p.e * t

/-- The diagonal evaluation `a - (c + N e) t` on the negative ray. -/
def CouplingDiagonal.diagonalEval (p : CouplingDiagonal) (N : ℕ) (t : ℝ) : ℝ :=
  p.a - (p.c + N * p.e) * t

/-- The positive quadratic `J = k₁ k₂` in the coupling criterion. -/
def couplingJ (p₁ p₂ : CouplingDiagonal) (t : ℝ) : ℝ :=
  p₁.derivativeWeight t * p₂.derivativeWeight t

/-- The signed quadratic `S = ell₂ k₁ - ell₁ k₂` in the coupling criterion. -/
def couplingS (N : ℕ) (p₁ p₂ : CouplingDiagonal) (t : ℝ) : ℝ :=
  p₂.diagonalEval N t * p₁.derivativeWeight t -
    p₁.diagonalEval N t * p₂.derivativeWeight t

/-- The exact polynomial ray predicate from issue #2150.  The first disjunction
measures violation of `0 ≤ S`; the second measures violation of `S ≤ J`. -/
def CouplingRayCriterion (J S : ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ t, 0 < t →
    (0 ≤ S t ∨ (S t) ^ 2 ≤ 4 * w * t * J t) ∧
      (S t ≤ J t ∨ (J t - S t) ^ 2 ≤ 4 * w * t * J t)

/-- One side of the square-root-free ray criterion for quadratic data. -/
def QuadraticRaySide (j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ) : Prop :=
  ∀ t, 0 < t →
    0 ≤ p₀ + p₁ * t + p₂ * t ^ 2 ∨
      (p₀ + p₁ * t + p₂ * t ^ 2) ^ 2 ≤
        4 * w * t * (j₀ + j₁ * t + j₂ * t ^ 2)

/-- Distance from `s` to the interval `[0, j]`, in the explicit form used by
the boundary coupling formula. -/
def couplingIntervalDistance (s j : ℝ) : ℝ :=
  max 0 (max (-s) (s - j))

/-- The interval distance to the right of the interval `[0, j]`. -/
theorem couplingIntervalDistance_of_le {c h : ℝ} (hc : h ≤ c) (hh : 0 ≤ h) :
    couplingIntervalDistance c h = c - h := by
  unfold couplingIntervalDistance
  rw [max_eq_right (show -c ≤ c - h by linarith), max_eq_right (sub_nonneg.2 hc)]

/-- The interval distance to the left of the interval `[0, j]`. -/
theorem couplingIntervalDistance_of_nonpos {c h : ℝ} (hc : c ≤ 0) (hh : 0 ≤ h) :
    couplingIntervalDistance c h = -c := by
  unfold couplingIntervalDistance
  rw [max_eq_left (show c - h ≤ -c by linarith), max_eq_right (neg_nonneg.2 hc)]

/-- `-2 √q ≤ s` is equivalent to the square-root-free `0 ≤ s ∨ s² ≤ 4 q`. -/
theorem neg_two_mul_sqrt_le_iff {q s : ℝ} (hq : 0 ≤ q) :
    -2 * Real.sqrt q ≤ s ↔ 0 ≤ s ∨ s ^ 2 ≤ 4 * q := by
  have hsqrt : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsqrt_sq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
  constructor
  · intro h
    by_cases hs : 0 ≤ s
    · exact Or.inl hs
    · right
      nlinarith
  · rintro (hs | hs)
    · nlinarith
    · nlinarith

/-- Elimination of a positive scalar from a quadratic with nonnegative end coefficients. -/
theorem forall_pos_quadratic_nonneg_iff {A B C₀ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C₀) :
    (∀ r : ℝ, 0 < r → 0 ≤ A + B * r + C₀ * r ^ 2) ↔
      0 ≤ B ∨ B ^ 2 ≤ 4 * A * C₀ := by
  refine ⟨fun h => (le_or_gt 0 B).imp_right fun hB => ?_, ?_⟩
  · have hd := discrim_le_zero (a := C₀) (b := B) (c := A) fun r => by
      rcases lt_or_ge 0 r with hr | hr
      · nlinarith [h r hr]
      · nlinarith [mul_nonneg hC (sq_nonneg r), mul_nonneg_of_nonpos_of_nonpos hB.le hr]
    dsimp [discrim] at hd
    nlinarith
  · rintro (hB | hB) r hr
    · positivity
    · have hd : discrim C₀ B A ≤ 0 := by
        dsimp [discrim]
        nlinarith
      nlinarith [Quadratic.nonneg_of_nonneg_of_discrim_nonpos hC hA hd r]

/-- A positive rescaling of one scalar side of the ray test can be cancelled. -/
theorem raySide_of_pos_rescaling {p h w t : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p * t ∨ (p * t) ^ 2 ≤ 4 * w * t * (h * t)) :
    0 ≤ p ∨ p ^ 2 ≤ 4 * w * h := by
  rcases hp with hp | hp
  · left
    exact nonneg_of_mul_nonneg_left hp ht
  · right
    have hmul : t ^ 2 * p ^ 2 ≤ t ^ 2 * (4 * w * h) := by convert hp using 1 <;> ring
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos ht)

/-- The polynomial ray predicate is exactly the original two-sided radical
inequality whenever its radicand is nonnegative. -/
theorem couplingRayCriterion_iff_sqrt_bounds (J S : ℝ → ℝ) (w : ℝ)
    (hrad : ∀ t, 0 < t → 0 ≤ w * t * J t) :
    CouplingRayCriterion J S w ↔
      ∀ t, 0 < t →
        -2 * Real.sqrt (w * t * J t) ≤ S t ∧
          S t ≤ J t + 2 * Real.sqrt (w * t * J t) := by
  have hs (t : ℝ) (ht : 0 < t) (s : ℝ) :
      -2 * Real.sqrt (w * t * J t) ≤ s ↔ 0 ≤ s ∨ s ^ 2 ≤ 4 * w * t * J t := by
    rw [neg_two_mul_sqrt_le_iff (hrad t ht)]
    simp only [mul_assoc]
  refine forall_congr' fun t => imp_congr_right fun ht => ?_
  rw [← hs t ht, ← sub_nonneg (a := J t) (b := S t), ← hs t ht (J t - S t)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩

private theorem quadraticRaySide_of_middle
    {j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ}
    (hw : 0 ≤ w) (hj₀ : 0 ≤ j₀) (hj₂ : 0 ≤ j₂)
    (hp₀ : 0 ≤ p₀) (hp₂ : 0 ≤ p₂)
    (hmiddle : 0 ≤ p₁ ∨ p₁ ^ 2 ≤ 4 * w * j₁) :
    QuadraticRaySide j₀ j₁ j₂ p₀ p₁ p₂ w := by
  intro t ht
  rcases hmiddle with hp₁ | hp₁
  · exact .inl (by positivity)
  refine (le_or_gt 0 _).imp_right fun hp => ?_
  have hb : -(p₀ + p₁ * t + p₂ * t ^ 2) ≤ -p₁ * t := by
    nlinarith [mul_nonneg hp₂ (sq_nonneg t)]
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ -(p₀ + p₁ * t + p₂ * t ^ 2)) hb 2,
    mul_nonneg hw (mul_nonneg ht.le hj₀),
    mul_nonneg hw (mul_nonneg (mul_nonneg ht.le (sq_nonneg t)) hj₂)]

/-- Inverting the positive parameter exchanges the constant and quadratic terms. -/
theorem QuadraticRaySide.reverse {j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ}
    (h : QuadraticRaySide j₀ j₁ j₂ p₀ p₁ p₂ w) :
    QuadraticRaySide j₂ j₁ j₀ p₂ p₁ p₀ w := by
  intro t ht
  have rev (a b c : ℝ) : c + b * t + a * t ^ 2 = t ^ 2 * (a + b * t⁻¹ + c * t⁻¹ ^ 2) := by
    field_simp
    ring
  rw [rev p₀ p₁ p₂, rev j₀ j₁ j₂]
  refine (h t⁻¹ (inv_pos.mpr ht)).imp (mul_nonneg (sq_nonneg t)) fun hp => ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_
  field_simp

private theorem quadraticRaySide_middle_of_const_zero
    {j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ}
    (hj₀ : j₀ = 0) (hp₀ : p₀ = 0)
    (hside : QuadraticRaySide j₀ j₁ j₂ p₀ p₁ p₂ w) :
    0 ≤ p₁ ∨ p₁ ^ 2 ≤ 4 * w * j₁ := by
  by_cases hp₁ : 0 ≤ p₁
  · exact Or.inl hp₁
  refine Or.inr (not_lt.1 fun hlt => ?_)
  subst hj₀ hp₀
  have hc : Continuous fun t : ℝ => p₁ + p₂ * t := by fun_prop
  have hq : Continuous fun t : ℝ => (p₁ + p₂ * t) ^ 2 := by fun_prop
  have hd : Continuous fun t : ℝ => 4 * w * (j₁ + j₂ * t) := by fun_prop
  have h1 := (hc.continuousAt (x := 0)).eventually_lt (continuousAt_const (y := (0 : ℝ)))
    (by simpa using lt_of_not_ge hp₁)
  have h2 := (hd.continuousAt (x := 0)).eventually_lt hq.continuousAt (by simpa using hlt)
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  rcases hside t ht with hs | hs
  · nlinarith [mul_neg_of_pos_of_neg ht h1]
  · nlinarith [mul_pos (pow_pos ht 2) (sub_pos.2 h2)]

/-- On a boundary face of `J`, a quadratic violates the interval only through
its middle coefficient.  This is the one-sided form of Theorem 8 in the note. -/
theorem quadraticRaySide_iff_middle_of_boundary
    {j₀ j₁ j₂ p₀ p₁ p₂ w : ℝ}
    (hw : 0 ≤ w) (hj₀ : 0 ≤ j₀) (hj₂ : 0 ≤ j₂)
    (hp₀ : 0 ≤ p₀) (hp₀j : p₀ ≤ j₀) (hp₂ : 0 ≤ p₂) (hp₂j : p₂ ≤ j₂)
    (hboundary : j₀ * j₂ = 0) :
    QuadraticRaySide j₀ j₁ j₂ p₀ p₁ p₂ w ↔
      0 ≤ p₁ ∨ p₁ ^ 2 ≤ 4 * w * j₁ := by
  refine ⟨fun hside => ?_, quadraticRaySide_of_middle hw hj₀ hj₂ hp₀ hp₂⟩
  rcases mul_eq_zero.mp hboundary with hj₀z | hj₂z
  · exact quadraticRaySide_middle_of_const_zero hj₀z (by linarith) hside
  · exact quadraticRaySide_middle_of_const_zero hj₂z (by linarith) hside.reverse

/-- Complete polynomial boundary criterion; the issue's nonconstant boundary
branch specializes this theorem with `j₁ > 0`. -/
theorem couplingRayCriterion_quadratic_iff_of_boundary
    {j₀ j₁ j₂ s₀ s₁ s₂ w : ℝ}
    (hw : 0 ≤ w) (hj₀ : 0 ≤ j₀) (hj₂ : 0 ≤ j₂)
    (hs₀ : 0 ≤ s₀) (hs₀j : s₀ ≤ j₀) (hs₂ : 0 ≤ s₂) (hs₂j : s₂ ≤ j₂)
    (hboundary : j₀ * j₂ = 0) :
    CouplingRayCriterion
        (fun t ↦ j₀ + j₁ * t + j₂ * t ^ 2)
        (fun t ↦ s₀ + s₁ * t + s₂ * t ^ 2) w ↔
      (0 ≤ s₁ ∨ s₁ ^ 2 ≤ 4 * w * j₁) ∧
        (s₁ ≤ j₁ ∨ (j₁ - s₁) ^ 2 ≤ 4 * w * j₁) := by
  have h1 := quadraticRaySide_iff_middle_of_boundary (j₁ := j₁) (p₁ := s₁) hw hj₀ hj₂ hs₀ hs₀j
    hs₂ hs₂j hboundary
  have h2 := quadraticRaySide_iff_middle_of_boundary (j₁ := j₁) (p₁ := j₁ - s₁) hw hj₀ hj₂
    (sub_nonneg.2 hs₀j) (by linarith) (sub_nonneg.2 hs₂j) (by linarith) hboundary
  rw [sub_nonneg] at h2
  rw [← h1, ← h2]
  simp only [CouplingRayCriterion, QuadraticRaySide, imp_and, forall_and]
  refine and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => or_congr ?_ ?_)
  · constructor <;> intro h <;> linarith
  · ring_nf

private theorem middle_criterion_iff_distance_sq {s j w : ℝ}
    (hw : 0 ≤ w) (hj : 0 ≤ j) :
    (0 ≤ s ∨ s ^ 2 ≤ 4 * w * j) ∧
        (s ≤ j ∨ (j - s) ^ 2 ≤ 4 * w * j) ↔
      couplingIntervalDistance s j ^ 2 ≤ 4 * w * j := by
  have hnn : 0 ≤ 4 * w * j := by positivity
  unfold couplingIntervalDistance
  rcases lt_or_ge s 0 with hs | hs
  · rw [max_eq_left (by linarith : s - j ≤ -s), max_eq_right (by linarith : 0 ≤ -s)]
    simp [hs.not_ge, show s ≤ j by linarith]
  rcases le_or_gt s j with hsj | hsj
  · rw [max_eq_left (max_le (by linarith) (by linarith))]
    simp [hs, hsj, hnn]
  · rw [max_eq_right (by linarith : -s ≤ s - j), max_eq_right (by linarith : 0 ≤ s - j),
      show (j - s) ^ 2 = (s - j) ^ 2 by ring]
    simp [hs, hsj.not_ge]

/-- On the nonconstant boundary `j₁ > 0`, the least allowed coupling is
the squared distance of `s₁` from `[0, j₁]`, divided by `4j₁`. -/
theorem couplingRayCriterion_quadratic_iff_distance_of_boundary
    {j₀ j₁ j₂ s₀ s₁ s₂ w : ℝ}
    (hw : 0 ≤ w) (hj₀ : 0 ≤ j₀) (hj₁ : 0 < j₁) (hj₂ : 0 ≤ j₂)
    (hs₀ : 0 ≤ s₀) (hs₀j : s₀ ≤ j₀) (hs₂ : 0 ≤ s₂) (hs₂j : s₂ ≤ j₂)
    (hboundary : j₀ * j₂ = 0) :
    CouplingRayCriterion
        (fun t ↦ j₀ + j₁ * t + j₂ * t ^ 2)
        (fun t ↦ s₀ + s₁ * t + s₂ * t ^ 2) w ↔
      couplingIntervalDistance s₁ j₁ ^ 2 / (4 * j₁) ≤ w := by
  rw [couplingRayCriterion_quadratic_iff_of_boundary hw hj₀ hj₂ hs₀ hs₀j hs₂ hs₂j hboundary,
    middle_criterion_iff_distance_sq hw hj₁.le, div_le_iff₀' (by positivity), mul_right_comm]

/-- If the middle coefficient of `J` vanishes on its boundary, the ray
criterion has no coupling restriction precisely when `s₁ = 0`. -/
theorem couplingRayCriterion_quadratic_iff_middle_eq_zero
    {j₀ j₂ s₀ s₁ s₂ w : ℝ}
    (hw : 0 ≤ w) (hj₀ : 0 ≤ j₀) (hj₂ : 0 ≤ j₂)
    (hs₀ : 0 ≤ s₀) (hs₀j : s₀ ≤ j₀) (hs₂ : 0 ≤ s₂) (hs₂j : s₂ ≤ j₂)
    (hboundary : j₀ * j₂ = 0) :
    CouplingRayCriterion
        (fun t ↦ j₀ + j₂ * t ^ 2)
        (fun t ↦ s₀ + s₁ * t + s₂ * t ^ 2) w ↔
      s₁ = 0 := by
  rw [show (fun t ↦ j₀ + j₂ * t ^ 2) =
      (fun t ↦ j₀ + 0 * t + j₂ * t ^ 2) by funext t; ring,
    couplingRayCriterion_quadratic_iff_of_boundary hw hj₀ hj₂ hs₀ hs₀j
      hs₂ hs₂j hboundary]
  refine ⟨?_, ?_⟩
  · rintro ⟨hlower | hlower, hupper | hupper⟩ <;> nlinarith [sq_nonneg s₁]
  · rintro rfl
    simp

/-- The signed quadratic changes affinely with the degree cap. -/
theorem couplingS_cap_add (N d : ℕ) (p₁ p₂ : CouplingDiagonal) (t : ℝ) :
    couplingS (N + d) p₁ p₂ t = couplingS N p₁ p₂ t +
      d * (p₂.b * p₁.e - p₁.b * p₂.e) * t := by
  simp [couplingS, CouplingDiagonal.diagonalEval,
    CouplingDiagonal.derivativeWeight]
  ring

/-- Proportional derivative weights make the exact ray test independent of the cap. -/
theorem couplingRayCriterion_cap_add_of_proportional (N d : ℕ)
    (p₁ p₂ : CouplingDiagonal) (w : ℝ)
    (hprop : p₂.b * p₁.e = p₁.b * p₂.e) :
    CouplingRayCriterion (couplingJ p₁ p₂) (couplingS (N + d) p₁ p₂) w ↔
      CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) w := by
  rw [show couplingS (N + d) p₁ p₂ = couplingS N p₁ p₂ by
    funext t
    rw [couplingS_cap_add, hprop, sub_self, mul_zero, zero_mul, add_zero]]

/-- For `T₁ = theta` and `T₂ = X (N - theta)`, the ray criterion is exactly
`N² ≤ 4uv`. -/
theorem rayCriterion_theta_polar_iff (N : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    CouplingRayCriterion (fun t ↦ t) (fun t ↦ -(N : ℝ) * t) w ↔
      (N : ℝ) ^ 2 ≤ 4 * w := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  constructor
  · intro h
    rcases (h 1 zero_lt_one).1 with h1 | h1 <;> nlinarith
  · intro h t ht
    have := mul_le_mul_of_nonneg_right h (sq_nonneg t)
    exact ⟨Or.inr (by nlinarith), Or.inl (by nlinarith)⟩

/-- Reversing the elementary diagonal operators gives the threshold
`(N - 1)² ≤ 4uv` (with subtraction in `ℝ`). -/
theorem rayCriterion_polar_theta_iff (N : ℕ) (w : ℝ) (hw : 0 ≤ w) (hN : 1 ≤ N) :
    CouplingRayCriterion (fun t ↦ t) (fun t ↦ (N : ℝ) * t) w ↔
      ((N : ℝ) - 1) ^ 2 ≤ 4 * w := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · intro h
    rcases (h 1 zero_lt_one).2 with hle | hsq
    · have heq : (N : ℝ) = 1 := by linarith
      simp [heq, hw]
    · nlinarith
  · intro h t ht
    refine ⟨Or.inl (by positivity), ?_⟩
    by_cases hN : (N : ℝ) ≤ 1
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)])

end RealRooted.OperatorMatrix
