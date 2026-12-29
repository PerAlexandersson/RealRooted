module

public import RealRooted.EulerBidiagonal.QuadraticEulerStep
import RealRooted.PFPolynomial.Closure
import RealRooted.PFPolynomial.PreserverClosure
import RealRooted.Wronskian.Algebra

/-!
# Euler steps with an arbitrary quadratic

The operator `quadraticStep κ s m u v = κ (θ² + s θ + m) + X (u + v θ)` preserves Pólya-frequency
polynomials if `κ > 0`, `s, m ≥ 0`, the raising coefficients `u + v k` are nonnegative on the
degrees `k ≤ deg p`, and the defect `κ m + u x - (κ (s + 1) + v x)² / (4 κ)` is nonpositive for
`x ≤ 0` (`isPFPolynomial_quadraticStep`).  The library step `generalStep` treats the case where the
quadratic has real zeros `-a, -b`; the argument at the zeros of the comparison polynomial only
uses their sum and product, so it also covers nonreal zeros.  A limit `κ → 0` gives the
first-order operators `σ θ + μ + X (u + v θ)` with `v ≤ 0` (`isPFPolynomial_firstOrderStep`).

* `quadraticDefect_nonpos_of_nonneg`, `quadraticDefect_nonpos_of_sq_le`: two sufficient tests
  for the defect condition.
* `isPFPolynomial_secondOrderStep`: one step of `(μ + u X) p + X (κ + σ + v X) p' + κ X² p''`,
  under either the first-order or the quadratic conditions.
* `isPFPolynomial_of_secondOrderStep_rec`, `splits_of_secondOrderStep_rec`: rows of the row
  recurrence `P (n + 1) = (κ θ² + σ θ + μ + X (u + v θ)) P n` stay Pólya-frequency from a
  Pólya-frequency row on.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowQuadraticStep.lean`).
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted.EulerBidiagonal

/-- The operator `κ (θ ^ 2 + s θ + m) + X (u + v θ)`.  The quadratic may have nonreal zeros. -/
def quadraticStep (κ s m u v : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  generalStepLinearMap κ (s / 2) (s / 2) u v + (κ * (m - s ^ 2 / 4)) • LinearMap.id

/-- The quadratic step is a general Euler step with the double zero `-s / 2` plus a constant. -/
theorem quadraticStep_apply (κ s m u v : ℝ) (p : ℝ[X]) :
    quadraticStep κ s m u v p =
      generalStep κ (s / 2) (s / 2) u v p + C (κ * (m - s ^ 2 / 4)) * p := by
  simp [quadraticStep, smul_eq_C_mul]

/-- The constant coefficient of the quadratic step. -/
theorem coeff_zero_quadraticStep (κ s m u v : ℝ) (p : ℝ[X]) :
    (quadraticStep κ s m u v p).coeff 0 = κ * m * p.coeff 0 := by
  rw [quadraticStep_apply, coeff_add, coeff_zero_generalStep, coeff_C_mul]
  ring

/-- The coefficients of the quadratic step. -/
theorem coeff_quadraticStep (κ s m u v : ℝ) (p : ℝ[X]) (k : ℕ) :
    (quadraticStep κ s m u v p).coeff (k + 1) =
      κ * (((k : ℝ) + 1) ^ 2 + s * ((k : ℝ) + 1) + m) * p.coeff (k + 1) +
        (u + v * k) * p.coeff k := by
  rw [quadraticStep_apply, coeff_add, coeff_generalStep, coeff_C_mul]
  push_cast
  ring

/-- Differential form of the quadratic step. -/
theorem quadraticStep_eq_second_derivative (κ s m u v : ℝ) (p : ℝ[X]) :
    quadraticStep κ s m u v p = (C (κ * m) + C u * X) * p +
      X * (C (κ * (s + 1)) + C v * X) * derivative p +
      C κ * X ^ 2 * derivative (derivative p) := by
  rw [quadraticStep_apply, generalStep_eq_second_derivative]
  refine Polynomial.funext fun x => ?_
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- The sign condition at the zeros of the comparison polynomial. -/
def quadraticDefect (κ s m u v x : ℝ) : ℝ :=
  κ * m + u * x - (κ * (s + 1) + v * x) ^ 2 / (4 * κ)

private theorem isNegativeSimple_quadraticStep {κ s m u v : ℝ} {q : ℝ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hq : IsNegativeSimple q) (hqd : q.natDegree = d) (hκ : 0 < κ) (hs : 0 < s) (hm : 0 < m)
    (hraise : ∀ k ≤ d, 0 < u + v * k) (hdefect : ∀ x ≤ 0, quadraticDefect κ s m u v x < 0) :
    IsNegativeSimple (quadraticStep κ s m u v q) := by
  have hq0 := eval_zero_pos_of_isNegativeSimple hq
  have hcoeff := hq.isPFPolynomial.hasNonnegCoeffs
  have hs2 : 0 < s / 2 := by linarith
  -- The comparison polynomial does not depend on `u`, so any large value locates its zeros.
  set w := |(s + 1) * v|
  have hQ : ∀ t ≤ 0, comparisonDefect κ (s / 2) (s / 2) w v t < 0 :=
    comparisonDefect_neg_of_two_mul_u_ge κ _ _ w v hκ hs2 hs2 (by
      rw [show s / 2 + s / 2 + 1 = s + 1 by ring]
      have h1 : (s + 1) * v ≤ w := le_abs_self _
      have h2 : 0 ≤ w := abs_nonneg _
      linarith)
  obtain ⟨_, A, _, _, _, hAlen, hAlt, hAneg, hAroot, _, _, hAsign⟩ :=
    exists_comparison_data κ (s / 2) (s / 2) w v q d hd hq hqd hκ hs2 hs2 hQ
  -- The step has the sign opposite to `q`, as the real quadratic does.
  have hsame : ∀ x ∈ A, 0 < (quadraticStep κ s m u v q).eval x *
      (generalStep κ (s / 2) (s / 2) w v q).eval x := by
    intro x hx
    have hneg := generalStep_eval_mul_neg_of_generalComparison_root κ (s / 2) (s / 2) w v q x hκ
      hq hQ (hAroot x hx) (hAneg x hx)
    have hid := eval_mul_generalStep_of_generalComparison_eval_eq_zero κ (s / 2) (s / 2) u v x q
      hκ.ne' (hAroot x hx).eq_zero
    have hlag := laguerre_form_nonneg hq.2.1 x
    have hqx : q.eval x ≠ 0 := by rintro h; simp [h] at hneg
    have hsq : 0 < q.eval x ^ 2 := by positivity
    have hstep : q.eval x * (quadraticStep κ s m u v q).eval x < 0 := by
      rw [quadraticStep_apply, eval_add, eval_mul, eval_C, mul_add, hid]
      have h1 : κ * x ^ 2 * (q.eval x * q.derivative.derivative.eval x -
          q.derivative.eval x ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h2 : comparisonDefect κ (s / 2) (s / 2) u v x + κ * (m - s ^ 2 / 4) < 0 := by
        convert hdefect x (hAneg x hx).le using 1
        unfold comparisonDefect quadraticDefect
        field_simp
        ring
      nlinarith [mul_neg_of_neg_of_pos h2 hsq]
    have := mul_pos_of_neg_of_neg hstep hneg
    rw [mul_mul_mul_comm] at this
    exact pos_of_mul_pos_right this (mul_self_nonneg _)
  have hz : ∀ k, d < k → q.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt (by lia)
  have htop : (quadraticStep κ s m u v q).coeff (d + 1) = (u + v * d) * q.leadingCoeff := by
    rw [coeff_quadraticStep, hz _ (by lia), leadingCoeff, hqd]
    ring
  have hpos : 0 < (quadraticStep κ s m u v q).coeff (d + 1) := by
    rw [htop]
    exact mul_pos (hraise d le_rfl) hq.2.2.2.1
  have hle : (quadraticStep κ s m u v q).natDegree ≤ d + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_ | k) hk
    · lia
    · rw [coeff_quadraticStep, hz _ (by lia), hz _ (by lia)]
      ring
  have hdeg : (quadraticStep κ s m u v q).natDegree = d + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle hpos.ne'
  have hT0 : 0 < (quadraticStep κ s m u v q).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_quadraticStep, coeff_zero_eq_eval_zero]
    positivity
  have hnonneg : HasNonnegCoeffs (quadraticStep κ s m u v q) := by
    rintro (_ | k)
    · rw [coeff_zero_quadraticStep]
      exact mul_nonneg (by positivity) (hcoeff 0)
    · rw [coeff_quadraticStep]
      refine add_nonneg (mul_nonneg (by positivity) (hcoeff _)) ?_
      by_cases hk : k ≤ d
      · exact mul_nonneg (hraise k hk).le (hcoeff k)
      · rw [hz k (by lia), mul_zero]
  set L : List ℝ := A ++ [0] with hL
  have hLlen : L.length = d + 1 := by simp [hL, hAlen]
  have hLlt : L.Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hAlt, by simp, by simpa using hAneg⟩
  have hsign : ∀ (i : ℕ) (hi : i < d + 1),
      0 < (-1 : ℝ) ^ (d - i) * (quadraticStep κ s m u v q).eval (L[i]'(by lia)) := by
    intro i hi
    rcases Nat.lt_or_ge i d with h | h
    · have hi' : i < A.length := by lia
      rw [show L[i]'(by lia) = A[i] from List.getElem_append_left _]
      have h1 := hAsign i hi'
      have h2 := hsame _ (List.getElem_mem hi')
      have h3 := mul_pos h1 h2
      have h4 : 0 < (generalStep κ (s / 2) (s / 2) w v q).eval A[i] ^ 2 := by
        have : (generalStep κ (s / 2) (s / 2) w v q).eval A[i] ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h2
          exact h2.false
        positivity
      refine pos_of_mul_pos_left
        (b := (generalStep κ (s / 2) (s / 2) w v q).eval A[i] ^ 2) ?_ h4.le
      nlinarith
    · obtain rfl : i = d := by lia
      have : L[i]'(by lia) = 0 := by simp [hL, hAlen]
      rw [this]
      simpa using hT0
  refine isNegativeSimple_of_sign_changes_nonneg (d := d + 1) (by lia)
    (fun h => by simp [h] at hT0) hdeg (by rw [leadingCoeff, hdeg]; exact hpos) hnonneg hT0
    (fun i => L[i.1]'(by rw [hLlen]; exact i.2)) ?_ ?_ ?_
  · exact fun i j hij => List.pairwise_iff_getElem.mp hLlt i.1 j.1 _ _ hij
  · have h0 := hsign 0 (by lia)
    simp only [Nat.sub_zero] at h0
    rw [pow_succ]
    nlinarith
  · intro k hk
    have h1 := hsign k (by lia)
    have h2 := hsign (k + 1) hk
    rw [show d - k = (d - (k + 1)) + 1 by lia, pow_succ] at h1
    have hee : ((-1 : ℝ) ^ (d - (k + 1))) * ((-1 : ℝ) ^ (d - (k + 1))) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨_, rfl⟩
    generalize (-1 : ℝ) ^ (d - (k + 1)) = e at h1 h2 hee
    nlinarith [mul_pos h2 (by nlinarith [h1] :
      0 < -(e * (quadraticStep κ s m u v q).eval (L[k]'(by lia))))]

private theorem isPFPolynomial_quadraticStep_strict {κ s m u v : ℝ} {q : ℝ[X]} {d : ℕ}
    (hq : IsNegativeSimple q) (hqd : q.natDegree ≤ d) (hκ : 0 < κ) (hs : 0 < s) (hm : 0 < m)
    (hraise : ∀ k ≤ d, 0 < u + v * k) (hdefect : ∀ x ≤ 0, quadraticDefect κ s m u v x < 0) :
    IsPFPolynomial (quadraticStep κ s m u v q) := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · have hc : 0 < q.coeff 0 := by
      rw [coeff_zero_eq_eval_zero]
      exact eval_zero_pos_of_isNegativeSimple hq
    have hform : quadraticStep κ s m u v q = C (u * q.coeff 0) * X + C (κ * m * q.coeff 0) := by
      ext (_ | _ | k)
      · rw [coeff_zero_quadraticStep]
        simp
      · rw [coeff_quadraticStep, coeff_eq_zero_of_natDegree_lt (p := q) (n := 0 + 1) (by lia)]
        simp
      · rw [coeff_quadraticStep, coeff_eq_zero_of_natDegree_lt (p := q) (n := k + 1 + 1) (by lia),
          coeff_eq_zero_of_natDegree_lt (p := q) (n := k + 1) (by lia)]
        simp
    have hu : 0 < u := by simpa using hraise 0 (Nat.zero_le _)
    rw [hform]
    exact IsPFPolynomial.of_realRooted_nonneg
      ((hasNonnegCoeffs_C_mul (by positivity) hasNonnegCoeffs_X).add
        (hasNonnegCoeffs_C (by positivity)))
      (Splits.of_natDegree_le_one (by compute_degree))
  · exact (isNegativeSimple_quadraticStep h0 hq rfl hκ hs hm
      (fun k hk => hraise k (hk.trans hqd)) hdefect).isPFPolynomial

/-- The quadratic step preserves Pólya-frequency polynomials whose degree keeps the raising
coefficients nonnegative, if the defect is nonpositive on `x ≤ 0`.  The quadratic
`θ ^ 2 + s θ + m` may have nonreal zeros. -/
theorem isPFPolynomial_quadraticStep {κ s m u v : ℝ} {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hκ : 0 < κ) (hs : 0 ≤ s) (hm : 0 ≤ m) (hraise : 0 ≤ u ∧ 0 ≤ u + v * p.natDegree)
    (hdefect : ∀ x ≤ 0, quadraticDefect κ s m u v x ≤ 0) :
    IsPFPolynomial (quadraticStep κ s m u v p) := by
  set e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with he_def
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ j, 0 < e j := fun j => by
    simp only [he_def]
    positivity
  have hone : ∀ j, e j ≤ 1 := fun j => by
    simp only [he_def]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hv : 0 ≤ max v 0 ∧ v ≤ max v 0 := ⟨le_max_right _ _, le_max_left _ _⟩
  have hk0 : ∀ k : ℕ, k ≤ p.natDegree → 0 ≤ u + v * k := fun k hk => by
    have hk' : (k : ℝ) ≤ p.natDegree := Nat.cast_le.mpr hk
    rcases le_total 0 v with h | h
    · nlinarith [mul_nonneg h (Nat.cast_nonneg k : (0 : ℝ) ≤ k), hraise.1]
    · nlinarith [mul_le_mul_of_nonpos_left hk' h, hraise.2]
  refine IsPFPolynomial.of_coeff_tendsto
    (p := fun j => quadraticStep κ (s + e j) (m * (1 - e j) + e j / 8)
      (u + e j * (1 + max v 0)) v p) (fun j => ?_) (fun i => ?_)
  · refine isPFPolynomial_map_of_isNegativeSimple_of_natDegree_le _ (fun hq hqd => ?_) hp le_rfl
    have h1 := hpos j
    have h2 := hone j
    refine isPFPolynomial_quadraticStep_strict hq hqd hκ (by linarith) ?_ (fun k hk => ?_) ?_
    · nlinarith [mul_nonneg hm (sub_nonneg.mpr h2)]
    · nlinarith [hk0 k hk, mul_pos h1 (by linarith : 0 < 1 + max v 0)]
    · intro x hx
      have h3 := hdefect x hx
      have h4 : quadraticDefect κ (s + e j) (m * (1 - e j) + e j / 8)
          (u + e j * (1 + max v 0)) v x =
          quadraticDefect κ s m u v x + e j * (κ * (1 / 8 - m - (s + 1) / 2 - e j / 4) +
            (1 + max v 0 - v / 2) * x) := by
        unfold quadraticDefect
        field_simp
        ring
      rw [h4]
      have h5 : κ * (1 / 8 - m - (s + 1) / 2 - e j / 4) < 0 :=
        mul_neg_of_pos_of_neg hκ (by linarith)
      have h6 : (1 + max v 0 - v / 2) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
      nlinarith [mul_neg_of_pos_of_neg h1 (by linarith :
        κ * (1 / 8 - m - (s + 1) / 2 - e j / 4) + (1 + max v 0 - v / 2) * x < 0)]
  · have hs' : Tendsto (fun j => s + e j) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).add he
    have hm' : Tendsto (fun j => m * (1 - e j) + e j / 8) atTop (𝓝 m) := by
      simpa using ((tendsto_const_nhds (x := m)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub he)).add (he.div_const 8)
    have hu' : Tendsto (fun j => u + e j * (1 + max v 0)) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).add (he.mul_const (1 + max v 0))
    cases i with
    | zero =>
      simp only [coeff_zero_quadraticStep]
      exact (hm'.const_mul κ).mul_const _
    | succ k =>
      simp only [coeff_quadraticStep]
      exact (((((hs'.mul_const _).const_add _).add hm').const_mul κ).mul_const _).add
        ((hu'.add_const _).mul_const _)

/-- The defect condition holds if `4 m ≤ (s + 1) ^ 2` and its linear coefficient is
nonnegative. -/
theorem quadraticDefect_nonpos_of_nonneg {κ s m u v : ℝ} (hκ : 0 < κ)
    (hmid : 4 * m ≤ (s + 1) ^ 2) (hB : (s + 1) * v ≤ 2 * u) :
    ∀ x ≤ 0, quadraticDefect κ s m u v x ≤ 0 := by
  intro x hx
  have h : quadraticDefect κ s m u v x = (κ ^ 2 * (4 * m - (s + 1) ^ 2) +
      2 * κ * ((2 * u - (s + 1) * v) * x) - v ^ 2 * x ^ 2) / (4 * κ) := by
    unfold quadraticDefect
    field_simp
    ring
  rw [h]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg κ) (sub_nonneg.mpr hmid), sq_nonneg (v * x),
    mul_nonneg hκ.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hB) hx)]

/-- The defect condition holds if `4 m ≤ (s + 1) ^ 2` and its discriminant is nonpositive. -/
theorem quadraticDefect_nonpos_of_sq_le {κ s m u v : ℝ} (hκ : 0 < κ)
    (hmid : 4 * m ≤ (s + 1) ^ 2)
    (hB : (2 * u - (s + 1) * v) ^ 2 ≤ v ^ 2 * ((s + 1) ^ 2 - 4 * m)) :
    ∀ x ≤ 0, quadraticDefect κ s m u v x ≤ 0 := by
  intro x hx
  rcases eq_or_ne v 0 with rfl | hv
  · exact quadraticDefect_nonpos_of_nonneg hκ hmid (by nlinarith) x hx
  have h : quadraticDefect κ s m u v x = (κ ^ 2 * ((2 * u - (s + 1) * v) ^ 2 -
      v ^ 2 * ((s + 1) ^ 2 - 4 * m)) - (v ^ 2 * x - κ * (2 * u - (s + 1) * v)) ^ 2) /
        (4 * κ * v ^ 2) := by
    unfold quadraticDefect
    field_simp
    ring
  rw [h]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg κ) (sub_nonneg.mpr hB),
    sq_nonneg (v ^ 2 * x - κ * (2 * u - (s + 1) * v))]

/-- First-order operators `σ θ + μ + X (u + v θ)` preserve Pólya-frequency polynomials if
`σ, μ ≥ 0`, `v ≤ 0` and the raising coefficients are nonnegative.  They are limits of quadratic
steps with a small `κ`. -/
theorem isPFPolynomial_firstOrderStep {σ μ u v : ℝ} {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hv : v ≤ 0) (hraise : 0 ≤ u ∧ 0 ≤ u + v * p.natDegree) :
    IsPFPolynomial ((C μ + C u * X) * p + X * (C σ + C v * X) * derivative p) := by
  set e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with he_def
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ j, 0 < e j := fun j => by
    simp only [he_def]
    positivity
  have hone : ∀ j, e j ≤ 1 := fun j => by
    simp only [he_def]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set κ : ℕ → ℝ := fun j => e j ^ 2 / (4 * (μ + 1)) with hκ_def
  have hκ : ∀ j, 0 < κ j := fun j => by
    have := hpos j
    simp only [hκ_def]
    positivity
  have hκe : ∀ j, κ j ≤ e j := fun j => by
    simp only [hκ_def]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hpos j, hone j, mul_nonneg (hpos j).le hμ]
  have hlim : Tendsto κ atTop (𝓝 0) := by
    simpa using (he.pow 2).div_const (4 * (μ + 1))
  have hs : ∀ j, κ j * ((σ + e j) / κ j - 1) = σ + e j - κ j := fun j => by
    have := (hκ j).ne'
    field_simp
  have hm : ∀ j, κ j * (μ / κ j) = μ := fun j => mul_div_cancel₀ _ (hκ j).ne'
  refine IsPFPolynomial.of_coeff_tendsto
    (p := fun j => quadraticStep (κ j) ((σ + e j) / κ j - 1) (μ / κ j) u v p)
    (fun j => ?_) (fun i => ?_)
  · have h0 := hκ j
    have h1 := hpos j
    refine isPFPolynomial_quadraticStep hp h0 ?_ (div_nonneg hμ h0.le) hraise fun x hx => ?_
    · rw [sub_nonneg, one_le_div h0]
      linarith [hκe j]
    · unfold quadraticDefect
      rw [hm, sub_add_cancel, mul_div_cancel₀ _ h0.ne', sub_nonpos, le_div_iff₀ (by positivity)]
      have h2 : 4 * κ j * (μ + 1) = e j ^ 2 := by
        simp only [hκ_def]
        field_simp
      have h3 : 0 ≤ v * x := mul_nonneg_of_nonpos_of_nonpos hv hx
      have h4 : u * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hraise.1 hx
      have h5 : e j ^ 2 ≤ (σ + e j + v * x) ^ 2 := pow_le_pow_left₀ h1.le (by linarith) 2
      nlinarith [mul_nonneg h0.le (neg_nonneg.mpr h4)]
  · cases i with
    | zero =>
      simp only [coeff_zero_quadraticStep, hm]
      have : ((C μ + C u * X) * p + X * (C σ + C v * X) * derivative p).coeff 0 =
          μ * p.coeff 0 := by simp [mul_assoc, add_mul]
      rw [this]
      exact tendsto_const_nhds
    | succ k =>
      have h1 : ((C μ + C u * X) * p + X * (C σ + C v * X) * derivative p).coeff (k + 1) =
          (σ * ((k : ℝ) + 1) + μ) * p.coeff (k + 1) + (u + v * k) * p.coeff k := by
        have hcase : (X * (C v * X) * derivative p).coeff (k + 1) = v * k * p.coeff k := by
          rcases k with _ | k
          · simp [mul_assoc]
          · rw [show X * (C v * X) * derivative p = X * (X * (C v * derivative p)) by ring,
              coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_derivative]
            push_cast
            ring
        rw [show (C μ + C u * X) * p + X * (C σ + C v * X) * derivative p =
            C μ * p + X * (C u * p) + X * (C σ * derivative p) + X * (C v * X) * derivative p by
          ring, coeff_add, hcase]
        simp only [coeff_add, coeff_X_mul, coeff_C_mul, coeff_derivative]
        ring
      have h2 : ∀ j, (quadraticStep (κ j) ((σ + e j) / κ j - 1) (μ / κ j) u v p).coeff (k + 1) =
          (κ j * ((k : ℝ) + 1) ^ 2 + (σ + e j - κ j) * ((k : ℝ) + 1) + μ) * p.coeff (k + 1) +
            (u + v * k) * p.coeff k := fun j => by
        rw [coeff_quadraticStep]
        linear_combination ((k : ℝ) + 1) * p.coeff (k + 1) * hs j + p.coeff (k + 1) * hm j
      rw [h1]
      simp only [h2]
      have h3 : Tendsto (fun j => κ j * ((k : ℝ) + 1) ^ 2 + (σ + e j - κ j) * ((k : ℝ) + 1) + μ)
          atTop (𝓝 (σ * ((k : ℝ) + 1) + μ)) := by
        simpa using ((hlim.mul_const (((k : ℝ) + 1) ^ 2)).add
          (((he.const_add σ).sub hlim).mul_const ((k : ℝ) + 1))).add_const μ
      exact (h3.mul_const _).add_const _

/-- One step of `(μ + u X) p + X (κ + σ + v X) p' + κ X² p''`, that is of
`κ θ² + σ θ + μ + X (u + v θ)`, preserves a Pólya-frequency polynomial `p` if `σ, μ, u ≥ 0`,
`u + v deg p ≥ 0`, and either `κ = 0` and `v ≤ 0`, or `κ > 0`, `4 κ μ ≤ (σ + κ) ²` and
`B = 2 κ u - (σ + κ) v` satisfies `B ≥ 0` or `B² ≤ v² ((σ + κ)² - 4 κ μ)`. -/
theorem isPFPolynomial_secondOrderStep {κ σ μ u v : ℝ} {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hu : 0 ≤ u) (hraise : 0 ≤ u + v * p.natDegree)
    (hcoef : (κ = 0 ∧ v ≤ 0) ∨ (0 < κ ∧ 4 * (κ * μ) ≤ (σ + κ) ^ 2 ∧
      (0 ≤ 2 * (κ * u) - (σ + κ) * v ∨
        (2 * (κ * u) - (σ + κ) * v) ^ 2 ≤ v ^ 2 * ((σ + κ) ^ 2 - 4 * (κ * μ))))) :
    IsPFPolynomial ((C μ + C u * X) * p + X * (C (κ + σ) + C v * X) * derivative p +
      C κ * X ^ 2 * derivative (derivative p)) := by
  rcases hcoef with ⟨rfl, hv⟩ | ⟨hκ, hmid, hB⟩
  · simpa using isPFPolynomial_firstOrderStep hp hσ hμ hv ⟨hu, hraise⟩
  have hsum : σ / κ + 1 = (σ + κ) / κ := div_add_one hκ.ne'
  have heq := quadraticStep_eq_second_derivative κ (σ / κ) (μ / κ) u v p
  rw [mul_div_cancel₀ _ hκ.ne', hsum, mul_div_cancel₀ _ hκ.ne'] at heq
  rw [add_comm κ σ, ← heq]
  refine isPFPolynomial_quadraticStep hp hκ (div_nonneg hσ hκ.le) (div_nonneg hμ hκ.le)
    ⟨hu, hraise⟩ ?_
  have hquad : 4 * (μ / κ) ≤ (σ / κ + 1) ^ 2 := by
    rw [hsum, div_pow, mul_div_assoc', div_le_div_iff₀ hκ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmid hκ.le]
  have hlinear : 2 * u - (σ / κ + 1) * v = (2 * (κ * u) - (σ + κ) * v) / κ := by
    rw [hsum]
    field_simp
  rcases hB with hB | hB
  · refine quadraticDefect_nonpos_of_nonneg hκ hquad (sub_nonneg.mp ?_)
    rw [hlinear]
    exact div_nonneg hB hκ.le
  · refine quadraticDefect_nonpos_of_sq_le hκ hquad ?_
    have hright : v ^ 2 * ((σ / κ + 1) ^ 2 - 4 * (μ / κ)) =
        v ^ 2 * ((σ + κ) ^ 2 - 4 * (κ * μ)) / κ ^ 2 := by
      rw [hsum]
      field_simp
    rw [hlinear, div_pow, hright]
    exact div_le_div_of_nonneg_right hB (by positivity)

/-- Rows of `P (n + 1) = (κ θ² + σ θ + μ + X (u + v θ)) P n`, with row-dependent coefficients,
are Pólya-frequency from a Pólya-frequency row `P start` on, if from `start` on the coefficients
satisfy the conditions of `isPFPolynomial_secondOrderStep`. -/
theorem isPFPolynomial_of_secondOrderStep_rec {P : ℕ → ℝ[X]} {κ σ μ u v : ℕ → ℝ} {start : ℕ}
    (hrec : ∀ n, start ≤ n → P (n + 1) = (C (μ n) + C (u n) * X) * P n +
      X * (C (κ n + σ n) + C (v n) * X) * derivative (P n) +
      C (κ n) * X ^ 2 * derivative (derivative (P n)))
    (hbase : IsPFPolynomial (P start)) (hσ : ∀ n, start ≤ n → 0 ≤ σ n)
    (hμ : ∀ n, start ≤ n → 0 ≤ μ n) (hu : ∀ n, start ≤ n → 0 ≤ u n)
    (hraise : ∀ n, start ≤ n → 0 ≤ u n + v n * (P n).natDegree)
    (hcoef : ∀ n, start ≤ n → (κ n = 0 ∧ v n ≤ 0) ∨ (0 < κ n ∧ 4 * (κ n * μ n) ≤ (σ n + κ n) ^ 2 ∧
      (0 ≤ 2 * (κ n * u n) - (σ n + κ n) * v n ∨
        (2 * (κ n * u n) - (σ n + κ n) * v n) ^ 2 ≤
          v n ^ 2 * ((σ n + κ n) ^ 2 - 4 * (κ n * μ n)))))
    {n : ℕ} (hn : start ≤ n) : IsPFPolynomial (P n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hk : start ≤ start + m := by lia
    rw [← add_assoc, hrec _ hk]
    exact isPFPolynomial_secondOrderStep (ih hk) (hσ _ hk) (hμ _ hk) (hu _ hk) (hraise _ hk)
      (hcoef _ hk)

/-- Every row of `P (n + 1) = (κ θ² + σ θ + μ + X (u + v θ)) P n` splits if the rows before
`start` split and the hypotheses of `isPFPolynomial_of_secondOrderStep_rec` hold. -/
theorem splits_of_secondOrderStep_rec {P : ℕ → ℝ[X]} {κ σ μ u v : ℕ → ℝ} {start : ℕ}
    (hrec : ∀ n, start ≤ n → P (n + 1) = (C (μ n) + C (u n) * X) * P n +
      X * (C (κ n + σ n) + C (v n) * X) * derivative (P n) +
      C (κ n) * X ^ 2 * derivative (derivative (P n)))
    (hprefix : ∀ n < start, (P n).Splits)
    (hbase : IsPFPolynomial (P start)) (hσ : ∀ n, start ≤ n → 0 ≤ σ n)
    (hμ : ∀ n, start ≤ n → 0 ≤ μ n) (hu : ∀ n, start ≤ n → 0 ≤ u n)
    (hraise : ∀ n, start ≤ n → 0 ≤ u n + v n * (P n).natDegree)
    (hcoef : ∀ n, start ≤ n → (κ n = 0 ∧ v n ≤ 0) ∨ (0 < κ n ∧ 4 * (κ n * μ n) ≤ (σ n + κ n) ^ 2 ∧
      (0 ≤ 2 * (κ n * u n) - (σ n + κ n) * v n ∨
        (2 * (κ n * u n) - (σ n + κ n) * v n) ^ 2 ≤
          v n ^ 2 * ((σ n + κ n) ^ 2 - 4 * (κ n * μ n)))))
    (n : ℕ) : (P n).Splits := by
  rcases lt_or_ge n start with hn | hn
  · exact hprefix n hn
  · exact (isPFPolynomial_of_secondOrderStep_rec hrec hbase hσ hμ hu hraise hcoef hn).splits

end RealRooted.EulerBidiagonal
