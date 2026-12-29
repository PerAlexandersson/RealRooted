module

public import RealRooted.OperatorMatrix.CouplingOperators
import RealRooted.OperatorMatrix.CouplingPreservation
import RealRooted.OperatorMatrix.CommonInput
import RealRooted.OperatorMatrix.Directed
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.WagnerX.AffineFactors
import RealRooted.WagnerX.ListInterlacing
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.Mathlib.Algebra.QuadraticDiscriminant

/-!
# Exact coupling thresholds: inactive diagonals and small caps

For nonnegative diagonal parameters `T_i = a_i I + b_i theta + X (c_i I + e_i (N I - theta))`
and nonnegative couplings `u, v`, the block `[[T₂, v I], [u X, T₁]]` acts on ordered PF pairs
`(g, f)` of degree at most `N`.  `CouplingPreservation` proves that, for `N ≥ 3` and an active
first diagonal (`b₁ + e₁ > 0`), preservation is equivalent to `CouplingRayCriterion`.  This file
treats the remaining branches of issue #2150.

* **First diagonal inactive, second active** (`b₁ + e₁ = 0 < b₂ + e₂`): for `N ≥ 2`,
  preservation holds iff `T₁ = 0`, that is `a₁ = c₁ = 0`
  (`preservesOrderedPFPairUpTo_coupling_iff_of_first_inactive`).  This is again equivalent to
  the ray criterion, so for `N ≥ 3` the equivalence holds as soon as one diagonal is active
  (`preservesOrderedPFPairUpTo_coupling_iff_of_active`).  When only the second diagonal is
  inactive, the criterion says exactly `T₂ = 0`
  (`preservesOrderedPFPairUpTo_coupling_iff_of_second_inactive`).
* **Both diagonals inactive** (`T_i = a_i I + c_i X`): for `N ≥ 1`, preservation holds iff
  `(√(a₂ c₁) - √(a₁ c₂))² ≤ u v` (`preservesOrderedPFPairUpTo_coupling_iff_of_inactive`), or
  equivalently `det M(-t) = (a₂ - c₂ t)(a₁ - c₁ t) + u v t ≥ 0` for all `t ≥ 0`.  Here the ray
  criterion is vacuous (`couplingRayCriterion_of_inactive`), so this branch needs its own
  threshold.  The zero-root boundary required by issue #1779 is derived from the threshold
  (`first_a_eq_zero_of_inactive_threshold`).
* **Small caps.**  Necessity of the ray criterion fails for every cap `N ≤ 2`, even with both
  diagonals active (`exists_preserves_not_couplingRayCriterion_of_le_two`).  For example, at
  cap two `T₁ = X (2 I - theta)`, `T₂ = theta` and `u = v = 0` preserve ordered PF pairs, while
  the criterion requires `1 ≤ 4 u v` (`preservesOrderedPFPairUpTo_polar_theta_two`).

The necessity proofs use explicit inputs `X + t`, `X (X + t)`, `1`, `r`, `r` and `X`, and the
sign of an interlacer at a simple root of its partner.  Sufficiency in the multiplication branch
uses the common-input reduction, in which every test reduces to two linear polynomials.

Source: unpublished manuscript, `independent-coupled-operators.md`, Sections 9--10, at revision
`d86187d` of `real-zero-preservers`; RealRooted issues #2150 and #1779.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.OperatorMatrix

/-! ### Linear polynomials and common factors -/

/-- A linear polynomial with nonnegative coefficients is PF. -/
private theorem isPF_linear {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsPFPolynomial (C α * X + C β) :=
  IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
    (((IsPFPolynomial.of_C_nonneg hα).mul isPFPolynomial_X).hasNonnegCoeffs.add
      (IsPFPolynomial.of_C_nonneg hβ).hasNonnegCoeffs)
    (Or.inr (Splits.of_natDegree_le_one natDegree_linear_le))

/-- Directed interlacing of two linear polynomials with nonnegative coefficients, including
constants and zero: `Interl (α X + β) (γ X + δ)` iff `α δ ≤ β γ`. -/
theorem interl_linear_iff {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) :
    Interl (C α * X + C β) (C γ * X + C δ) ↔ α * δ ≤ β * γ := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hαδ : 0 < α * δ := lt_of_le_of_lt (mul_nonneg hβ hγ) hlt
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp at hαδ
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      simp at hαδ
    have hL0 : C α * X + C β ≠ 0 := fun h0 => hα0 (by
      simpa using congrArg (fun p => p.coeff 1) h0)
    have hR0 : C γ * X + C δ ≠ 0 := fun h0 => hδ0 (by
      simpa using congrArg (fun p => p.coeff 0) h0)
    have hs := h.toStrictInterl_of_ne hL0 hR0
    rcases hγ.eq_or_lt with rfl | hγp
    · have hdeg := hs.natDegree_le
      rw [natDegree_linear hα0] at hdeg
      simp at hdeg
    · have hroot : (C γ * X + C δ).IsRoot (-δ / γ) := by
        simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_X]
        field_simp
        ring
      have hsign := hs.eval_mul_eval_derivative_nonneg
        ((isPF_linear hα hβ).hasNonnegCoeffs.pos_leadingCoeff hL0)
        ((isPF_linear hγ hδ).hasNonnegCoeffs.pos_leadingCoeff hR0) hroot
      have hval : (C α * X + C β).eval (-δ / γ) * (C γ * X + C δ).derivative.eval (-δ / γ) =
          β * γ - α * δ := by
        simp only [eval_add, eval_mul, eval_C, eval_X, derivative_add, derivative_mul,
          derivative_C, derivative_X, zero_mul, zero_add, mul_one, add_zero]
        field_simp
        ring
      linarith
  · intro hle
    rcases hα.eq_or_lt with rfl | hαp
    · have h1 : Interl 1 (C γ * X + C δ) := by
        rcases hγ.eq_or_lt with rfl | hγp
        · simpa using interl_one_one.C_mul_right_of_nonneg hδ
        · exact (interlaces_one_linear (natDegree_linear hγp.ne')).toStrictInterl.toInterl
      simpa using h1.C_mul_left_of_nonneg hβ
    · rcases hγ.eq_or_lt with rfl | hγp
      · have hδ0 : δ = 0 := by nlinarith
        subst hδ0
        simp [interl_zero_right]
      · have key : Interl (X + C (β / α)) (X + C (δ / γ)) :=
          Interl.X_add_C_iff.mpr (by rw [div_le_div_iff₀ hγp hαp]; linarith)
        have h := (key.C_mul_left_of_nonneg hα).C_mul_right_of_nonneg hγ
        rwa [mul_add, mul_add, ← C_mul, ← C_mul, mul_div_cancel₀ _ hαp.ne',
          mul_div_cancel₀ _ hγp.ne'] at h

/-- Multiplying both members by a common PF polynomial preserves zero-aware interlacing. -/
private theorem interl_mul_right {p q h : ℝ[X]} (hpq : Interl p q) (hh : IsPFPolynomial h) :
    Interl (p * h) (q * h) := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp [interl_zero_left]
  rcases hpq with rfl | rfl | hs
  · simp [interl_zero_left]
  · simp [interl_zero_right]
  · simpa [mul_comm] using (hs.mul_common_factor h0 hh.splits).toInterl

/-- A diagonal without derivative terms is multiplication by `c X + a`. -/
theorem CouplingDiagonal.linearMap_of_inactive {p : CouplingDiagonal} (hb : p.b = 0)
    (he : p.e = 0) (N : ℕ) (q : ℝ[X]) :
    p.linearMap N q = (C p.c * X + C p.a) * q := by
  rw [CouplingDiagonal.linearMap_apply, hb, he]
  simp only [mul_zero, add_zero, map_zero, zero_mul, sub_zero]
  ring

/-- An interlacer has the sign of the derivative at a root of its partner, so a negative value
at a simple increasing root rules out directed interlacing. -/
private theorem not_interl_of_eval {G F : ℝ[X]} (hG : HasNonnegCoeffs G)
    (hF : HasNonnegCoeffs F) {x : ℝ} (hGx : G.eval x < 0) (hFx : F.eval x = 0)
    (hdF : 0 < F.derivative.eval x) : ¬ Interl G F := by
  intro h
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp at hGx
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hdF
  have hsign := (h.toStrictInterl_of_ne hG0 hF0).eval_mul_eval_derivative_nonneg
    (hG.pos_leadingCoeff hG0) (hF.pos_leadingCoeff hF0) hFx
  nlinarith

/-- Evaluation of a diagonal on `X + t` at its root. -/
private theorem eval_linearMap_X_add_C (p : CouplingDiagonal) (N : ℕ) (t : ℝ) :
    (p.linearMap N (X + C t)).eval (-t) = -t * p.derivativeWeight t := by
  rw [CouplingDiagonal.eval_linearMap]
  simp only [eval_add, eval_X, eval_C, derivative_add, derivative_X, derivative_C, add_zero,
    eval_one, CouplingDiagonal.derivativeWeight]
  ring

/-- The derivative of `(X + t) Q` at `-t` is `Q(-t)`. -/
private theorem eval_derivative_X_add_C_mul (t : ℝ) (Q : ℝ[X]) :
    ((X + C t) * Q).derivative.eval (-t) = Q.eval (-t) := by
  simp only [derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    eval_add, eval_mul, eval_X, eval_C]
  ring

/-! ### The first diagonal inactive -/

/-- If the first diagonal vanishes identically, the coupled block preserves ordered PF pairs at
every cap, for every nonnegative second diagonal and all nonnegative couplings. -/
theorem preservesOrderedPFPairUpTo_coupling_of_first_eq_zero {N : ℕ}
    {p₁ p₂ : CouplingDiagonal} (hp₂ : p₂.Nonneg) (ha : p₁.a = 0) (hb : p₁.b = 0)
    (hc : p₁.c = 0) (he : p₁.e = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) := by
  have hp₁ : p₁.Nonneg := ⟨ha.ge, hb.ge, hc.ge, he.ge⟩
  intro g f hg hf hgf hgN hfN
  obtain ⟨hG, hF⟩ := coupling_outputs_isPFPolynomial hp₁ hp₂ hu hv hg hf hgf hgN hfN
  simp only [LinearMap.mulLeft_apply]
  refine ⟨hG, hF, ?_⟩
  rw [p₁.linearMap_of_inactive hb he, ha, hc]
  simp only [map_zero, zero_mul, add_zero]
  have hright := interl_add_left_of_common_right_of_nonneg
    (p₂.interl_linearMap hp₂ hg hgN).2
    (((interl_iff_interl_X_mul hg hf).mp hgf).C_mul_left_of_nonneg hv)
    (p₂.hasNonnegCoeffs_linearMap hp₂ hg.hasNonnegCoeffs hgN)
    (hasNonnegCoeffs_C_mul hv hf.hasNonnegCoeffs)
  rw [mul_assoc]
  exact hright.C_mul_right_of_nonneg hu

/-- With the first diagonal inactive and the second active, the proportional input
`(X + t, X + t)` forces `a₁ = 0`. -/
private theorem first_a_eq_zero {N : ℕ} (hN : 1 ≤ N) {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hb : p₁.b = 0) (he : p₁.e = 0)
    (hact : 0 < p₂.b + p₂.e) {u v : ℝ} (hu : 0 ≤ u)
    (hpres : PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N)) :
    p₁.a = 0 := by
  by_contra ha
  have hapos : 0 < p₁.a := lt_of_le_of_ne hp₁.1 (Ne.symm ha)
  have hden : 0 < u + p₁.c + 1 := by linarith [hp₁.2.2.1]
  obtain ⟨t, ht, hlt⟩ : ∃ t : ℝ, 0 < t ∧ (u + p₁.c) * t < p₁.a :=
    ⟨p₁.a / (u + p₁.c + 1), div_pos hapos hden, by
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith⟩
  have hh := isPFPolynomial_X_add_C ht.le
  have hhN : (X + C t).natDegree ≤ N := by rw [natDegree_X_add_C]; exact hN
  obtain ⟨hG, hF, hGF⟩ := hpres _ _ hh hh hh.interl_self hhN hhN
  simp only [LinearMap.mulLeft_apply] at hG hF hGF
  have hFeq : C u * X * (X + C t) + p₁.linearMap N (X + C t) =
      (X + C t) * (C (u + p₁.c) * X + C p₁.a) := by
    rw [p₁.linearMap_of_inactive hb he]
    simp only [map_add]
    ring
  rw [hFeq] at hF hGF
  refine not_interl_of_eval hG.hasNonnegCoeffs hF.hasNonnegCoeffs (x := -t) ?_ ?_ ?_ hGF
  · have hk := p₂.derivativeWeight_pos hp₂ hact ht
    rw [eval_add, eval_linearMap_X_add_C]
    simp only [eval_mul, eval_C, eval_add, eval_X, neg_add_cancel, mul_zero, add_zero]
    nlinarith
  · simp
  · rw [eval_derivative_X_add_C_mul]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    linarith

/-- With the first diagonal inactive and the second active, the successor input
`(X + t, X (X + t))` forces `c₁ = 0`. -/
private theorem first_c_eq_zero {N : ℕ} (hN : 2 ≤ N) {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hb : p₁.b = 0) (he : p₁.e = 0)
    (hact : 0 < p₂.b + p₂.e) {u v : ℝ} (hu : 0 ≤ u)
    (hpres : PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N)) :
    p₁.c = 0 := by
  by_contra hc
  have hcpos : 0 < p₁.c := lt_of_le_of_ne hp₁.2.2.1 (Ne.symm hc)
  obtain ⟨t, ht, hlt⟩ : ∃ t : ℝ, 0 < t ∧ u + p₁.a < p₁.c * t :=
    ⟨(u + p₁.a) / p₁.c + 1, by have := hp₁.1; positivity, by
      rw [mul_add, mul_div_cancel₀ _ hcpos.ne']
      linarith⟩
  have hh := isPFPolynomial_X_add_C ht.le
  have hhN : (X + C t).natDegree ≤ N := by rw [natDegree_X_add_C]; lia
  have hXhN : (X * (X + C t)).natDegree ≤ N := by
    rw [natDegree_X_mul (X_add_C_ne_zero t), natDegree_X_add_C]
    lia
  obtain ⟨hG, hF, hGF⟩ := hpres _ _ hh hh.X_mul
    ((interl_iff_interl_X_mul hh hh).mp hh.interl_self) hhN hXhN
  simp only [LinearMap.mulLeft_apply] at hG hF hGF
  have hFeq : C u * X * (X + C t) + p₁.linearMap N (X * (X + C t)) =
      (X + C t) * (X * (C p₁.c * X + C (p₁.a + u))) := by
    rw [p₁.linearMap_of_inactive hb he]
    simp only [map_add]
    ring
  rw [hFeq] at hF hGF
  refine not_interl_of_eval hG.hasNonnegCoeffs hF.hasNonnegCoeffs (x := -t) ?_ ?_ ?_ hGF
  · have hk := p₂.derivativeWeight_pos hp₂ hact ht
    rw [eval_add, eval_linearMap_X_add_C]
    simp only [eval_mul, eval_C, eval_add, eval_X, neg_add_cancel, mul_zero, add_zero]
    nlinarith
  · simp
  · rw [eval_derivative_X_add_C_mul]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    nlinarith

/-- **First diagonal inactive** (issue #2150).  If `b₁ + e₁ = 0` and `b₂ + e₂ > 0`, then for
`N ≥ 2` the block preserves ordered PF pairs exactly when the whole first diagonal vanishes;
the couplings are otherwise arbitrary nonnegative reals. -/
theorem preservesOrderedPFPairUpTo_coupling_iff_of_first_inactive {N : ℕ} (hN : 2 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hin : p₁.b + p₁.e = 0)
    (hact : 0 < p₂.b + p₂.e) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔ p₁.a = 0 ∧ p₁.c = 0 := by
  have hb : p₁.b = 0 := by linarith [hp₁.2.1, hp₁.2.2.2]
  have he : p₁.e = 0 := by linarith [hp₁.2.1, hp₁.2.2.2]
  refine ⟨fun hpres => ⟨first_a_eq_zero (by lia) hp₁ hp₂ hb he hact hu hpres,
    first_c_eq_zero hN hp₁ hp₂ hb he hact hu hpres⟩, fun ⟨ha, hc⟩ => ?_⟩
  exact preservesOrderedPFPairUpTo_coupling_of_first_eq_zero hp₂ ha hb hc he hu hv

/-- When the positive quadratic vanishes on the positive ray, the ray criterion says exactly
that the signed quadratic vanishes there; the coupling is irrelevant. -/
theorem couplingRayCriterion_iff_of_eq_zero {J S : ℝ → ℝ} {w : ℝ}
    (hJ : ∀ t, 0 < t → J t = 0) :
    CouplingRayCriterion J S w ↔ ∀ t, 0 < t → S t = 0 := by
  refine forall_congr' fun t => imp_congr_right fun ht => ?_
  rw [hJ t ht]
  constructor
  · rintro ⟨h₁, h₂⟩
    have e₁ : 0 ≤ S t := by rcases h₁ with h₁ | h₁ <;> nlinarith
    have e₂ : S t ≤ 0 := by rcases h₂ with h₂ | h₂ <;> nlinarith
    linarith
  · intro h
    simp [h]

/-- Pointwise vanishing of `(a - c t) k` on the positive ray, with `k > 0`, forces `a = c = 0`. -/
private theorem eq_zero_of_forall_mul_eq_zero {a c : ℝ} {k : ℝ → ℝ} (hk : ∀ t, 0 < t → 0 < k t)
    (h : ∀ t, 0 < t → (a - c * t) * k t = 0) : a = 0 ∧ c = 0 := by
  have h₁ := (mul_eq_zero.mp (h 1 one_pos)).resolve_right (hk 1 one_pos).ne'
  have h₂ := (mul_eq_zero.mp (h 2 two_pos)).resolve_right (hk 2 two_pos).ne'
  constructor <;> linarith

/-- With the first diagonal inactive and the second active, the ray criterion holds exactly when
the whole first diagonal vanishes. -/
theorem couplingRayCriterion_iff_of_first_inactive {N : ℕ} {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hin : p₁.b + p₁.e = 0) (hact : 0 < p₂.b + p₂.e)
    (w : ℝ) :
    CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) w ↔ p₁.a = 0 ∧ p₁.c = 0 := by
  have hb : p₁.b = 0 := by linarith [hp₁.2.1, hp₁.2.2.2]
  have he : p₁.e = 0 := by linarith [hp₁.2.1, hp₁.2.2.2]
  have hk (t : ℝ) : p₁.derivativeWeight t = 0 := by
    simp [CouplingDiagonal.derivativeWeight, hb, he]
  rw [couplingRayCriterion_iff_of_eq_zero fun t _ => by simp [couplingJ, hk]]
  have hS (t : ℝ) : couplingS N p₁ p₂ t = -((p₁.a - p₁.c * t) * p₂.derivativeWeight t) := by
    simp only [couplingS, hk, CouplingDiagonal.diagonalEval, he]
    ring
  simp only [hS, neg_eq_zero]
  refine ⟨eq_zero_of_forall_mul_eq_zero fun t ht => p₂.derivativeWeight_pos hp₂ hact ht, ?_⟩
  rintro ⟨ha, hc⟩ t _
  simp [ha, hc]

/-- With the second diagonal inactive and the first active, the ray criterion holds exactly when
the whole second diagonal vanishes. -/
theorem couplingRayCriterion_iff_of_second_inactive {N : ℕ} {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hin : p₂.b + p₂.e = 0) (hact : 0 < p₁.b + p₁.e)
    (w : ℝ) :
    CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) w ↔ p₂.a = 0 ∧ p₂.c = 0 := by
  have hb : p₂.b = 0 := by linarith [hp₂.2.1, hp₂.2.2.2]
  have he : p₂.e = 0 := by linarith [hp₂.2.1, hp₂.2.2.2]
  have hk (t : ℝ) : p₂.derivativeWeight t = 0 := by
    simp [CouplingDiagonal.derivativeWeight, hb, he]
  rw [couplingRayCriterion_iff_of_eq_zero fun t _ => by simp [couplingJ, hk]]
  have hS (t : ℝ) : couplingS N p₁ p₂ t = (p₂.a - p₂.c * t) * p₁.derivativeWeight t := by
    simp only [couplingS, hk, CouplingDiagonal.diagonalEval, he]
    ring
  simp only [hS]
  refine ⟨eq_zero_of_forall_mul_eq_zero fun t ht => p₁.derivativeWeight_pos hp₁ hact ht, ?_⟩
  rintro ⟨ha, hc⟩ t _
  simp [ha, hc]

/-- **Second diagonal inactive** (issue #2150).  If `b₂ + e₂ = 0` and `b₁ + e₁ > 0`, then for
`N ≥ 3` the block preserves ordered PF pairs exactly when the whole second diagonal vanishes. -/
theorem preservesOrderedPFPairUpTo_coupling_iff_of_second_inactive {N : ℕ} (hN : 3 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hin : p₂.b + p₂.e = 0)
    (hact : 0 < p₁.b + p₁.e) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔ p₂.a = 0 ∧ p₂.c = 0 := by
  rw [preservesOrderedPFPairUpTo_coupling_iff hN hp₁ hp₂ hact hu hv]
  exact couplingRayCriterion_iff_of_second_inactive hp₁ hp₂ hin hact _

/-- **Exact coupling theorem with one active diagonal** (issue #2150).  For `N ≥ 3`, if at
least one diagonal has a derivative term, bounded ordered-PF preservation is equivalent to the
square-root-free ray criterion. -/
theorem preservesOrderedPFPairUpTo_coupling_iff_of_active {N : ℕ} (hN : 3 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg)
    (hact : 0 < p₁.b + p₁.e ∨ 0 < p₂.b + p₂.e) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔
      CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) (u * v) := by
  rcases lt_or_ge 0 (p₁.b + p₁.e) with h₁ | h₁
  · exact preservesOrderedPFPairUpTo_coupling_iff hN hp₁ hp₂ h₁ hu hv
  · have hin : p₁.b + p₁.e = 0 := le_antisymm h₁ (add_nonneg hp₁.2.1 hp₁.2.2.2)
    have h₂ := hact.resolve_left (not_lt.mpr h₁)
    rw [preservesOrderedPFPairUpTo_coupling_iff_of_first_inactive (by lia) hp₁ hp₂ hin h₂ hu hv,
      couplingRayCriterion_iff_of_first_inactive hp₁ hp₂ hin h₂]

/-! ### Both diagonals inactive: the multiplication block -/

/-- Elimination of a positive scalar from a quadratic with nonnegative end coefficients.
Copied from the private lemma of the same name in `CouplingOperators`. -/
private theorem quadratic_nonneg_pos_iff {A B C₀ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C₀) :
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

/-- One side of the multiplication-block test, after taking square roots. -/
private theorem side_iff_sqrt {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    (0 ≤ p ^ 2 + s ^ 2 - q ^ 2 ∨ (p ^ 2 + s ^ 2 - q ^ 2) ^ 2 ≤ 4 * (p ^ 2 * s ^ 2)) ↔
      q ≤ p + s := by
  constructor
  · rintro (h | h)
    · nlinarith [mul_nonneg hp hs]
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : 2 * (p * s) < q ^ 2 - p ^ 2 - s ^ 2 := by nlinarith
      nlinarith [mul_nonneg hp hs]
  · intro h
    by_cases h0 : 0 ≤ p ^ 2 + s ^ 2 - q ^ 2
    · exact Or.inl h0
    · right
      have h1 : q ^ 2 - p ^ 2 - s ^ 2 ≤ 2 * (p * s) := by nlinarith
      nlinarith [mul_nonneg hp hs]

/-- The determinant test of the multiplication block, after taking square roots. -/
private theorem det_iff_sqrt {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (0 ≤ s ^ 2 - p ^ 2 - q ^ 2 ∨ (s ^ 2 - p ^ 2 - q ^ 2) ^ 2 ≤ 4 * (p ^ 2 * q ^ 2)) ↔
      (p - q) ^ 2 ≤ s ^ 2 := by
  constructor
  · rintro (h | h)
    · nlinarith [mul_nonneg hp hq]
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : 2 * (p * q) < p ^ 2 + q ^ 2 - s ^ 2 := by nlinarith
      nlinarith [mul_nonneg hp hq]
  · intro h
    by_cases h0 : 0 ≤ s ^ 2 - p ^ 2 - q ^ 2
    · exact Or.inl h0
    · right
      have h1 : p ^ 2 + q ^ 2 - s ^ 2 ≤ 2 * (p * q) := by nlinarith
      nlinarith [mul_nonneg hp hq]

/-- The two scalar tests of the multiplication block are equivalent to the threshold
`(√(a₂ c₁) - √(a₁ c₂))² ≤ u v`. -/
private theorem tests_iff_sqrt {a₁ a₂ c₁ c₂ u v : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((∀ r : ℝ, 0 < r → c₂ * (a₁ * r) ≤ (a₂ + v * r) * (u + c₁ * r)) ∧
      ∀ r : ℝ, 0 < r → c₁ * (a₂ * r) ≤ (a₁ + u * r) * (c₂ * r + v)) ↔
      (Real.sqrt (a₂ * c₁) - Real.sqrt (a₁ * c₂)) ^ 2 ≤ u * v := by
  have hp := Real.sqrt_nonneg (a₂ * c₁)
  have hq := Real.sqrt_nonneg (a₁ * c₂)
  have hs := Real.sqrt_nonneg (u * v)
  have hp2 := Real.sq_sqrt (mul_nonneg ha₂ hc₁)
  have hq2 := Real.sq_sqrt (mul_nonneg ha₁ hc₂)
  have hs2 := Real.sq_sqrt (mul_nonneg hu hv)
  set p := Real.sqrt (a₂ * c₁)
  set q := Real.sqrt (a₁ * c₂)
  set s := Real.sqrt (u * v)
  have e₁ : (∀ r : ℝ, 0 < r → c₂ * (a₁ * r) ≤ (a₂ + v * r) * (u + c₁ * r)) ↔
      q ≤ p + s := by
    rw [← side_iff_sqrt hp hq hs]
    have hq' := quadratic_nonneg_pos_iff (B := a₂ * c₁ + u * v - a₁ * c₂)
      (mul_nonneg ha₂ hu) (mul_nonneg hv hc₁)
    rw [show 4 * (a₂ * u) * (v * c₁) = 4 * (p ^ 2 * s ^ 2) by rw [hp2, hs2]; ring,
      show a₂ * c₁ + u * v - a₁ * c₂ = p ^ 2 + s ^ 2 - q ^ 2 by rw [hp2, hq2, hs2]] at hq'
    rw [← hq']
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [hp2, hq2, hs2]
    constructor <;> intro h <;> nlinarith
  have e₂ : (∀ r : ℝ, 0 < r → c₁ * (a₂ * r) ≤ (a₁ + u * r) * (c₂ * r + v)) ↔
      p ≤ q + s := by
    rw [← side_iff_sqrt hq hp hs]
    have hq' := quadratic_nonneg_pos_iff (B := a₁ * c₂ + u * v - a₂ * c₁)
      (mul_nonneg ha₁ hv) (mul_nonneg hu hc₂)
    rw [show 4 * (a₁ * v) * (u * c₂) = 4 * (q ^ 2 * s ^ 2) by rw [hq2, hs2]; ring,
      show a₁ * c₂ + u * v - a₂ * c₁ = q ^ 2 + s ^ 2 - p ^ 2 by rw [hp2, hq2, hs2]] at hq'
    rw [← hq']
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [hp2, hq2, hs2]
    constructor <;> intro h <;> nlinarith
  rw [e₁, e₂, ← hs2]
  constructor
  · rintro ⟨h₁, h₂⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

/-- **Determinant form of the multiplication threshold.**  For nonnegative data,
`(√(a₂ c₁) - √(a₁ c₂))² ≤ w` iff `(a₂ - c₂ t)(a₁ - c₁ t) + w t ≥ 0` for every `t ≥ 0`, the
negative-axis determinant test of issue #1779 for `[[c₂ X + a₂, v], [u X, c₁ X + a₁]]`. -/
theorem inactive_threshold_iff_det_nonneg {a₁ a₂ c₁ c₂ w : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hw : 0 ≤ w) :
    (Real.sqrt (a₂ * c₁) - Real.sqrt (a₁ * c₂)) ^ 2 ≤ w ↔
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (a₂ - c₂ * t) * (a₁ - c₁ * t) + w * t := by
  have hp := Real.sqrt_nonneg (a₂ * c₁)
  have hq := Real.sqrt_nonneg (a₁ * c₂)
  have hs := Real.sqrt_nonneg w
  have hp2 := Real.sq_sqrt (mul_nonneg ha₂ hc₁)
  have hq2 := Real.sq_sqrt (mul_nonneg ha₁ hc₂)
  have hs2 := Real.sq_sqrt hw
  set p := Real.sqrt (a₂ * c₁)
  set q := Real.sqrt (a₁ * c₂)
  set s := Real.sqrt w
  have hpos : (∀ t : ℝ, 0 ≤ t → 0 ≤ (a₂ - c₂ * t) * (a₁ - c₁ * t) + w * t) ↔
      ∀ t : ℝ, 0 < t → 0 ≤ a₂ * a₁ + (w - a₂ * c₁ - a₁ * c₂) * t + c₂ * c₁ * t ^ 2 := by
    constructor
    · intro h t ht
      nlinarith [h t ht.le]
    · intro h t ht
      rcases ht.eq_or_lt with rfl | ht
      · simp only [mul_zero, sub_zero, add_zero]
        positivity
      · nlinarith [h t ht]
  have hq' := quadratic_nonneg_pos_iff (B := w - a₂ * c₁ - a₁ * c₂)
    (mul_nonneg ha₂ ha₁) (mul_nonneg hc₂ hc₁)
  rw [show 4 * (a₂ * a₁) * (c₂ * c₁) = 4 * (p ^ 2 * q ^ 2) by rw [hp2, hq2]; ring,
    show w - a₂ * c₁ - a₁ * c₂ = s ^ 2 - p ^ 2 - q ^ 2 by rw [hp2, hq2, hs2],
    det_iff_sqrt hp hq, hs2] at hq'
  rw [hpos, ← hq', hp2, hq2]

/-- The two linear-test inequalities of the multiplication block characterize preservation at
every cap `N ≥ 1`; sufficiency holds even without a cap. -/
private theorem preserves_iff_tests_of_inactive {N : ℕ} (hN : 1 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hb₁ : p₁.b = 0)
    (he₁ : p₁.e = 0) (hb₂ : p₂.b = 0) (he₂ : p₂.e = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔
      ((∀ r : ℝ, 0 < r → p₂.c * (p₁.a * r) ≤ (p₂.a + v * r) * (u + p₁.c * r)) ∧
        ∀ r : ℝ, 0 < r → p₁.c * (p₂.a * r) ≤ (p₁.a + u * r) * (p₂.c * r + v)) := by
  obtain ⟨ha₁, -, hc₁, -⟩ := hp₁
  obtain ⟨ha₂, -, hc₂, -⟩ := hp₂
  have hT₁ := p₁.linearMap_of_inactive hb₁ he₁ N
  have hT₂ := p₂.linearMap_of_inactive hb₂ he₂ N
  constructor
  · intro hpres
    constructor
    · intro r hr
      have h1r : Interl 1 (C r) := by simpa using interl_one_one.C_mul_right_of_nonneg hr.le
      have h := (hpres 1 (C r) IsPFPolynomial.one (IsPFPolynomial.of_C_nonneg hr.le) h1r
        (by simp) (by simp)).2.2
      simp only [LinearMap.mulLeft_apply, hT₁, hT₂] at h
      rw [show (C p₂.c * X + C p₂.a) * 1 + C v * C r = C p₂.c * X + C (p₂.a + v * r) by
          simp only [map_add, map_mul]; ring,
        show C u * X * 1 + (C p₁.c * X + C p₁.a) * C r =
          C (u + p₁.c * r) * X + C (p₁.a * r) by simp only [map_add, map_mul]; ring] at h
      exact (interl_linear_iff hc₂ (by positivity) (by positivity) (by positivity)).mp h
    · intro r hr
      have hr1 : Interl (C r) X := by simpa using interl_one_X.C_mul_left_of_nonneg hr.le
      have h := (hpres (C r) X (IsPFPolynomial.of_C_nonneg hr.le) isPFPolynomial_X hr1
        (by simp) (by simpa using hN)).2.2
      simp only [LinearMap.mulLeft_apply, hT₁, hT₂] at h
      rw [show (C p₂.c * X + C p₂.a) * C r + C v * X = C (p₂.c * r + v) * X + C (p₂.a * r) by
          simp only [map_add, map_mul]; ring,
        show C u * X * C r + (C p₁.c * X + C p₁.a) * X =
          X * (C p₁.c * X + C (p₁.a + u * r)) by simp only [map_add, map_mul]; ring] at h
      have h' := (interl_iff_interl_X_mul (isPF_linear hc₁ (by positivity))
        (isPF_linear (by positivity) (by positivity))).mpr h
      exact (interl_linear_iff hc₁ (by positivity) (by positivity) (by positivity)).mp h'
  · rintro ⟨hP, hX⟩
    refine PreservesOrderedPFPair.upTo ?_ N
    rw [PreservesOrderedPFPair.iff_commonInput]
    refine ⟨fun h hh => ?_, fun h hh r hr => ?_, fun h hh r hr => ?_⟩ <;>
      simp only [LinearMap.mulLeft_apply, hT₁, hT₂]
    · have hcol₁ := interl_mul_right ((interl_linear_iff hc₂ ha₂ hu le_rfl).mpr
        (by simp only [mul_zero]; positivity)) hh
      have hcol₂ := interl_mul_right ((interl_linear_iff le_rfl hv hc₁ ha₁).mpr
        (by simp only [zero_mul]; positivity)) hh
      simp only [map_zero, add_zero, zero_mul, zero_add] at hcol₁ hcol₂
      refine ⟨⟨(isPF_linear hc₂ ha₂).mul hh, ?_, hcol₁⟩,
        ⟨(IsPFPolynomial.of_C_nonneg hv).mul hh, (isPF_linear hc₁ ha₁).mul hh, hcol₂⟩⟩
      rw [mul_assoc]
      exact (IsPFPolynomial.of_C_nonneg hu).mul hh.X_mul
    · rw [show (C p₂.c * X + C p₂.a) * h + C r * (C v * h) =
          (C p₂.c * X + C (p₂.a + v * r)) * h by simp only [map_add, map_mul]; ring,
        show C u * X * h + C r * ((C p₁.c * X + C p₁.a) * h) =
          (C (u + p₁.c * r) * X + C (p₁.a * r)) * h by simp only [map_add, map_mul]; ring]
      refine ⟨(isPF_linear hc₂ (by positivity)).mul hh,
        (isPF_linear (by positivity) (by positivity)).mul hh, interl_mul_right ?_ hh⟩
      exact (interl_linear_iff hc₂ (by positivity) (by positivity) (by positivity)).mpr
        (hP r hr)
    · rw [show C r * ((C p₂.c * X + C p₂.a) * h) + C v * (X * h) =
          (C (p₂.c * r + v) * X + C (p₂.a * r)) * h by simp only [map_add, map_mul]; ring,
        show C r * (C u * X * h) + (C p₁.c * X + C p₁.a) * (X * h) =
          X * ((C p₁.c * X + C (p₁.a + u * r)) * h) by simp only [map_add, map_mul]; ring]
      have hL₁ : IsPFPolynomial ((C p₁.c * X + C (p₁.a + u * r)) * h) :=
        (isPF_linear hc₁ (by positivity)).mul hh
      have hL₂ : IsPFPolynomial ((C (p₂.c * r + v) * X + C (p₂.a * r)) * h) :=
        (isPF_linear (by positivity) (by positivity)).mul hh
      refine ⟨hL₂, hL₁.X_mul, (interl_iff_interl_X_mul hL₁ hL₂).mp (interl_mul_right ?_ hh)⟩
      exact (interl_linear_iff hc₁ (by positivity) (by positivity) (by positivity)).mpr
        (hX r hr)

/-- **Both diagonals inactive** (issue #2150).  If `b₁ + e₁ = b₂ + e₂ = 0`, so that
`T_i = a_i I + c_i X`, then for `N ≥ 1` the block preserves ordered PF pairs exactly when
`u v ≥ (√(a₂ c₁) - √(a₁ c₂))²`. -/
theorem preservesOrderedPFPairUpTo_coupling_iff_of_inactive {N : ℕ} (hN : 1 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (h₁ : p₁.b + p₁.e = 0)
    (h₂ : p₂.b + p₂.e = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔
      (Real.sqrt (p₂.a * p₁.c) - Real.sqrt (p₁.a * p₂.c)) ^ 2 ≤ u * v := by
  rw [preserves_iff_tests_of_inactive hN hp₁ hp₂ (by linarith [hp₁.2.1, hp₁.2.2.2])
    (by linarith [hp₁.2.1, hp₁.2.2.2]) (by linarith [hp₂.2.1, hp₂.2.2.2])
    (by linarith [hp₂.2.1, hp₂.2.2.2]) hu hv]
  exact tests_iff_sqrt hp₁.1 hp₂.1 hp₁.2.2.1 hp₂.2.2.1 hu hv

/-- The multiplication branch in determinant form: for `N ≥ 1` the block preserves ordered PF
pairs exactly when `det M(-t) = (a₂ - c₂ t)(a₁ - c₁ t) + u v t ≥ 0` for every `t ≥ 0`. -/
theorem preservesOrderedPFPairUpTo_coupling_iff_det_of_inactive {N : ℕ} (hN : 1 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (h₁ : p₁.b + p₁.e = 0)
    (h₂ : p₂.b + p₂.e = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (p₂.a - p₂.c * t) * (p₁.a - p₁.c * t) + u * v * t := by
  rw [preservesOrderedPFPairUpTo_coupling_iff_of_inactive hN hp₁ hp₂ h₁ h₂ hu hv]
  exact inactive_threshold_iff_det_nonneg hp₁.1 hp₂.1 hp₁.2.2.1 hp₂.2.2.1 (mul_nonneg hu hv)

/-- **Zero-root boundary** (issue #1779, condition 4, for the multiplication block).  The
threshold forces the bottom-right constant term to vanish when the top row
`(c₂ X + a₂, v)` has no constant terms and a positive slope. -/
theorem first_a_eq_zero_of_inactive_threshold {a₁ a₂ c₁ c₂ u v : ℝ} (ha₁ : 0 ≤ a₁)
    (hc₂ : 0 < c₂) (h : (Real.sqrt (a₂ * c₁) - Real.sqrt (a₁ * c₂)) ^ 2 ≤ u * v)
    (ha₂ : a₂ = 0) (hv : v = 0) : a₁ = 0 := by
  subst ha₂ hv
  rw [zero_mul, Real.sqrt_zero, zero_sub, neg_sq, mul_zero,
    Real.sq_sqrt (mul_nonneg ha₁ hc₂.le)] at h
  nlinarith

/-- The zero-root boundary at the operator level: if both diagonals are inactive, `a₂ = v = 0`
and `c₂ > 0`, then preservation forces `a₁ = 0`. -/
theorem first_a_eq_zero_of_preserves_inactive {N : ℕ} (hN : 1 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (h₁ : p₁.b + p₁.e = 0)
    (h₂ : p₂.b + p₂.e = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpres : PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N))
    (ha₂ : p₂.a = 0) (hv0 : v = 0) (hc₂ : 0 < p₂.c) : p₁.a = 0 :=
  first_a_eq_zero_of_inactive_threshold hp₁.1 hc₂
    ((preservesOrderedPFPairUpTo_coupling_iff_of_inactive hN hp₁ hp₂ h₁ h₂ hu hv).mp hpres)
    ha₂ hv0

/-- In the multiplication branch the ray criterion is vacuous: both ray quadratics vanish.
Hence `preservesOrderedPFPairUpTo_coupling_iff_of_inactive` is a genuinely separate test. -/
theorem couplingRayCriterion_of_inactive {N : ℕ} {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (h₁ : p₁.b + p₁.e = 0) (h₂ : p₂.b + p₂.e = 0)
    (w : ℝ) : CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) w := by
  have hk₁ (t : ℝ) : p₁.derivativeWeight t = 0 := by
    simp [CouplingDiagonal.derivativeWeight, show p₁.b = 0 by linarith [hp₁.2.1, hp₁.2.2.2],
      show p₁.e = 0 by linarith [hp₁.2.1, hp₁.2.2.2]]
  have hk₂ (t : ℝ) : p₂.derivativeWeight t = 0 := by
    simp [CouplingDiagonal.derivativeWeight, show p₂.b = 0 by linarith [hp₂.2.1, hp₂.2.2.2],
      show p₂.e = 0 by linarith [hp₂.2.1, hp₂.2.2.2]]
  rw [couplingRayCriterion_iff_of_eq_zero fun t _ => by simp [couplingJ, hk₁]]
  intro t _
  simp [couplingS, hk₁, hk₂]

/-- Regression: for `T₂ = X` and `T₁ = I` the block preserves ordered PF pairs through any cap
`N ≥ 1` exactly when `u v ≥ 1`; with `u = v = 0` the input `(1, 1)` goes to `(X, 1)`. -/
theorem preservesOrderedPFPairUpTo_X_one_iff {N : ℕ} (hN : 1 ≤ N) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N ((⟨0, 0, 1, 0⟩ : CouplingDiagonal).linearMap N)
      (LinearMap.mulLeft ℝ (C v)) (LinearMap.mulLeft ℝ (C u * X))
      ((⟨1, 0, 0, 0⟩ : CouplingDiagonal).linearMap N) ↔ 1 ≤ u * v := by
  rw [preservesOrderedPFPairUpTo_coupling_iff_of_inactive hN
    ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, zero_le_one, le_rfl⟩ (by norm_num)
    (by norm_num) hu hv]
  norm_num

/-! ### Small caps: necessity of the ray criterion fails for `N ≤ 2` -/

/-- With zero couplings, coordinatewise order of the diagonal outputs suffices. -/
private theorem preserves_diag {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg)
    (h : ∀ g f : ℝ[X], IsPFPolynomial g → IsPFPolynomial f → Interl g f →
      g.natDegree ≤ N → f.natDegree ≤ N → Interl (p₂.linearMap N g) (p₁.linearMap N f)) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C 0))
      (LinearMap.mulLeft ℝ (C 0 * X)) (p₁.linearMap N) := by
  intro g f hg hf hgf hgN hfN
  obtain ⟨hG, hF⟩ := coupling_outputs_isPFPolynomial hp₁ hp₂ le_rfl le_rfl hg hf hgf hgN hfN
  simp only [LinearMap.mulLeft_apply, map_zero, zero_mul, add_zero, zero_add] at hG hF ⊢
  exact ⟨hG, hF, h g f hg hf hgf hgN hfN⟩

/-- A polynomial of degree at most two in coefficient form. -/
private theorem eq_quadratic {g : ℝ[X]} (hg : g.natDegree ≤ 2) :
    g = C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [coeff_eq_zero_of_natDegree_lt (by lia)]
    simp

/-- Vieta's root sum for a polynomial of exact degree `d + 1`.  Copied from the private lemma of
the same name in `GeneralizedSnakePosets/Narayana/RootSums`. -/
private theorem sum_roots_eq_neg_coeff_div_of_natDegree_eq {p : ℝ[X]} (hp : p.Splits) {d : ℕ}
    (hd : p.natDegree = d + 1) : p.roots.sum = -p.coeff d / p.coeff (d + 1) := by
  rw [hp.sum_roots_eq_neg_nextCoeff_div_leadingCoeff (leadingCoeff_ne_zero.2 (by
    rintro rfl; simp at hd)), nextCoeff_of_natDegree_pos (by lia), leadingCoeff, hd,
    Nat.add_sub_cancel]

/-- For ordered PF inputs of degree at most two, `4 g₂ f₀ ≤ g₁ f₁`: the root of `g'` lies left
of the root of the cap-two polar derivative `2 f - X f'`. -/
private theorem quadratic_interl_coeff {g f : ℝ[X]} (hg : IsPFPolynomial g)
    (hf : IsPFPolynomial f) (hgf : Interl g f) (hg2 : g.natDegree ≤ 2) (hf2 : f.natDegree ≤ 2) :
    4 * g.coeff 2 * f.coeff 0 ≤ g.coeff 1 * f.coeff 1 := by
  have hg1 := hg.hasNonnegCoeffs 1
  have hf1 := hf.hasNonnegCoeffs 1
  rcases (hg.hasNonnegCoeffs 2).eq_or_lt with hg20 | hg2p
  · rw [← hg20]
    simp only [mul_zero, zero_mul]
    positivity
  rcases (hf.hasNonnegCoeffs 0).eq_or_lt with hf00 | hf0p
  · rw [← hf00]
    simp only [mul_zero]
    positivity
  have hg0 : g ≠ 0 := fun h => by simp [h] at hg2p
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf0p
  have hgdeg : g.natDegree = 2 := le_antisymm hg2 (le_natDegree_of_ne_zero hg2p.ne')
  have hs := hgf.toStrictInterl_of_ne hg0 hf0
  have hfdeg : f.natDegree = 2 := le_antisymm hf2 (hgdeg ▸ hs.natDegree_le)
  have hf2p : 0 < f.coeff 2 := by
    have := hf.hasNonnegCoeffs.pos_leadingCoeff hf0
    rwa [HasPosLeadingCoeff, leadingCoeff, hfdeg] at this
  have hsum := hs.roots_sum_le_of_sameDegree (hgdeg.trans hfdeg.symm)
  rw [sum_roots_eq_neg_coeff_div_of_natDegree_eq hg.splits (d := 1) hgdeg,
    sum_roots_eq_neg_coeff_div_of_natDegree_eq hf.splits (d := 1) hfdeg,
    div_le_div_iff₀ hg2p hf2p] at hsum
  obtain ⟨x, hx⟩ := hf.splits.exists_eval_eq_zero
    (by rw [degree_eq_natDegree hf0, hfdeg]; norm_num)
  rw [eq_quadratic hf2] at hx
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
  have hdisc : f.coeff 1 ^ 2 - 4 * f.coeff 2 * f.coeff 0 = (2 * f.coeff 2 * x + f.coeff 1) ^ 2 := by
    linear_combination (-4 * f.coeff 2) * hx
  have h₁ : g.coeff 2 * (4 * f.coeff 2 * f.coeff 0) ≤ g.coeff 2 * f.coeff 1 ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * f.coeff 2 * x + f.coeff 1)])
      hg2p.le
  have h₂ : f.coeff 1 * (f.coeff 1 * g.coeff 2) ≤ f.coeff 1 * (g.coeff 1 * f.coeff 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hf1
  exact le_of_mul_le_mul_left (by linarith) hf2p

/-- **Cap-two counterexample to necessity.**  At cap two, `T₁ = X (2 I - theta)` and
`T₂ = theta` with zero couplings preserve ordered PF pairs.  The ray criterion would require
`1 ≤ 4 u v` (`rayCriterion_polar_theta_iff`), so it is not necessary at this cap. -/
theorem preservesOrderedPFPairUpTo_polar_theta_two :
    PreservesOrderedPFPairUpTo 2 ((⟨0, 1, 0, 0⟩ : CouplingDiagonal).linearMap 2)
      (LinearMap.mulLeft ℝ (C 0)) (LinearMap.mulLeft ℝ (C 0 * X))
      ((⟨0, 0, 0, 1⟩ : CouplingDiagonal).linearMap 2) := by
  refine preserves_diag ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩ fun g f hg hf hgf hgN hfN => ?_
  have hG : (⟨0, 1, 0, 0⟩ : CouplingDiagonal).linearMap 2 g =
      X * (C (2 * g.coeff 2) * X + C (g.coeff 1)) := by
    conv_lhs => rw [eq_quadratic hgN]
    simp only [CouplingDiagonal.linearMap_apply, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, map_add, map_mul, map_zero, map_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hF : (⟨0, 0, 0, 1⟩ : CouplingDiagonal).linearMap 2 f =
      X * (C (f.coeff 1) * X + C (2 * f.coeff 0)) := by
    conv_lhs => rw [eq_quadratic hfN]
    simp only [CouplingDiagonal.linearMap_apply, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, map_add, map_mul, map_zero, map_one, Nat.cast_ofNat, map_ofNat]
    ring
  rw [hG, hF]
  refine Interl.mul_X_both ((interl_linear_iff (by have := hg.hasNonnegCoeffs 2; positivity)
    (hg.hasNonnegCoeffs 1) (hf.hasNonnegCoeffs 1)
    (by have := hf.hasNonnegCoeffs 0; positivity)).mpr ?_)
  nlinarith [quadratic_interl_coeff hg hf hgf hgN hfN]

/-- The ray criterion fails at cap two for the block of
`preservesOrderedPFPairUpTo_polar_theta_two`. -/
private theorem not_criterion_two :
    ¬ CouplingRayCriterion (couplingJ ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩)
      (couplingS 2 ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩) (0 * 0) := by
  intro h
  have := (h 1 one_pos).2
  norm_num [couplingJ, couplingS, CouplingDiagonal.derivativeWeight,
    CouplingDiagonal.diagonalEval] at this

/-- Cap one: `T₁ = X (I - theta)` and `T₂ = I + theta` with zero couplings. -/
private theorem preserves_cap_one :
    PreservesOrderedPFPairUpTo 1 ((⟨1, 1, 0, 0⟩ : CouplingDiagonal).linearMap 1)
      (LinearMap.mulLeft ℝ (C 0)) (LinearMap.mulLeft ℝ (C 0 * X))
      ((⟨0, 0, 0, 1⟩ : CouplingDiagonal).linearMap 1) := by
  refine preserves_diag ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩
    ⟨zero_le_one, zero_le_one, le_rfl, le_rfl⟩ fun g f hg hf _ hgN hfN => ?_
  have hG : (⟨1, 1, 0, 0⟩ : CouplingDiagonal).linearMap 1 g =
      C (2 * g.coeff 1) * X + C (g.coeff 0) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hgN]
    simp only [CouplingDiagonal.linearMap_apply, derivative_C_mul_X, derivative_C, map_add,
      map_mul, map_zero, map_one, map_ofNat]
    ring
  have hF : (⟨0, 0, 0, 1⟩ : CouplingDiagonal).linearMap 1 f = C (f.coeff 0) * X + C 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hfN]
    simp only [CouplingDiagonal.linearMap_apply, derivative_C_mul_X, derivative_C, map_add,
      map_mul, map_zero, map_one, Nat.cast_one]
    ring
  rw [hG, hF]
  exact (interl_linear_iff (by have := hg.hasNonnegCoeffs 1; positivity)
    (hg.hasNonnegCoeffs 0) (hf.hasNonnegCoeffs 0) le_rfl).mpr
    (by simpa using mul_nonneg (hg.hasNonnegCoeffs 0) (hf.hasNonnegCoeffs 0))

/-- Cap zero: `T₁ = I + theta` and `T₂ = theta` with zero couplings. -/
private theorem preserves_cap_zero :
    PreservesOrderedPFPairUpTo 0 ((⟨0, 1, 0, 0⟩ : CouplingDiagonal).linearMap 0)
      (LinearMap.mulLeft ℝ (C 0)) (LinearMap.mulLeft ℝ (C 0 * X))
      ((⟨1, 1, 0, 0⟩ : CouplingDiagonal).linearMap 0) := by
  refine preserves_diag ⟨zero_le_one, zero_le_one, le_rfl, le_rfl⟩
    ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩ fun g f _ _ _ hgN _ => ?_
  have hG : (⟨0, 1, 0, 0⟩ : CouplingDiagonal).linearMap 0 g = 0 := by
    rw [eq_C_of_natDegree_le_zero hgN]
    simp [CouplingDiagonal.linearMap_apply]
  rw [hG]
  exact interl_zero_left _

/-- **Necessity fails at every cap `N ≤ 2`** (issue #2150).  For each such cap there are
nonnegative diagonals, both with a derivative term, for which the block with zero couplings
preserves ordered PF pairs while the ray criterion fails.  Hence the hypothesis `N ≥ 3` of
`preservesOrderedPFPairUpTo_coupling_iff` cannot be dropped; sufficiency holds at every cap. -/
theorem exists_preserves_not_couplingRayCriterion_of_le_two {N : ℕ} (hN : N ≤ 2) :
    ∃ p₁ p₂ : CouplingDiagonal, p₁.Nonneg ∧ p₂.Nonneg ∧ 0 < p₁.b + p₁.e ∧ 0 < p₂.b + p₂.e ∧
      PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C 0))
        (LinearMap.mulLeft ℝ (C 0 * X)) (p₁.linearMap N) ∧
      ¬ CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) (0 * 0) := by
  interval_cases N
  · refine ⟨⟨1, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨zero_le_one, zero_le_one, le_rfl, le_rfl⟩,
      ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩, by norm_num, by norm_num, preserves_cap_zero, ?_⟩
    intro h
    have := (h 1 one_pos).1
    norm_num [couplingJ, couplingS, CouplingDiagonal.derivativeWeight,
      CouplingDiagonal.diagonalEval] at this
  · refine ⟨⟨0, 0, 0, 1⟩, ⟨1, 1, 0, 0⟩, ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩,
      ⟨zero_le_one, zero_le_one, le_rfl, le_rfl⟩, by norm_num, by norm_num, preserves_cap_one, ?_⟩
    intro h
    have := (h 1 one_pos).2
    norm_num [couplingJ, couplingS, CouplingDiagonal.derivativeWeight,
      CouplingDiagonal.diagonalEval] at this
  · exact ⟨⟨0, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩, by norm_num, by norm_num,
      preservesOrderedPFPairUpTo_polar_theta_two, not_criterion_two⟩

end RealRooted.OperatorMatrix
