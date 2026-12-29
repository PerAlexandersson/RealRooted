module

public import RealRooted.BasisTransform.AffineOrderTwoInterlacer
import RealRooted.Wronskian.Algebra
import RealRooted.BalancedArrays.Closure

/-!
# Source necessity and the `n - 2` count for an affine order-two basis map

This continues `RealRooted.BasisTransform.AffineOrderTwoInterlacer` (issue #2187).  For
`β, s ∈ ℝ`, `K > 0` and `η ≥ 0` let `U` be the basis map of
`Q 0 = 1`, `Q 1 = η y + s`, `Q (n + 2) = y Q (n + 1) + (β y + β ^ 2 - K) Q n`, and write
`E = [-β - √K, -β + √K]`, `I = [-2β - 2√K, -2β + 2√K]`.

* `affineOrderTwoMap_exists_not_splits_pow`: if an open interval of positive length avoids `E`,
  some repeated input `(u - x) ^ n` with `x` in it has a non-real-rooted output;
* `affineOrderTwoMap_splits_iff_subset_Icc`: **item 1**, for an interval `J` of positive
  length, `U` maps every real-rooted input with roots in `J` to a real-rooted polynomial (or
  zero) if and only if `J ⊆ E`;
* `affineOrderTwoMap_strictInterl_of_closedDisk`: the common interlacer `V_p ≪ U(p)` for monic
  inputs with roots in the closed disk `|u + β| ≤ √K` and `η > 0`;
* `affineOrderTwoMap_natDegree_le_card_roots_Icc` (disk inputs) and
  `affineOrderTwoMap_natDegree_le_card_roots_Icc_of_Icc` (inputs with roots in `E`): **item 4**,
  for `η > 0` at least `deg p - 2` roots of `U(p)` lie in `I`, for every `s`.

For necessity we follow the issue.  With `h = r - β`, `v = h ^ 2 - K > 0` and
`τ = s + (1 - 2η) r`, the outputs `H n = U((u + r) ^ n)` satisfy
`H (n + 2) = (y + 2r) H (n + 1) - (h y + r ^ 2 - β ^ 2 + K) H n`, so the values of `H n`, `H n'`
and `H n''` at `y = -2r` have closed forms, and the Laguerre form `H' ^ 2 - H H''` there is
`v ^ (2j - 2) (j ^ 2 (τ ^ 2 - v) + j ((1 - 2η) v + h ^ 2 - 2τh))` for `n = 2j` and
`v ^ (2j - 2) ((j + η) ^ 2 v ^ 2 - τ ^ 2 j (j + 1) v + τ ^ 2 j h ^ 2)` for `n = 2j + 1`.  Unless
`τ ^ 2 = v`, one of them is negative for large `j`, contradicting Laguerre's inequality.  The
exceptional equation `τ ^ 2 = v` is a nonzero quadratic equation in `r` because `K > 0`, so it
fails somewhere on every interval.

For item 4 the common interlacer passes from the open disk to the closed disk by coefficient
limits (`BalancedArrays.strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff`).  The `n - 1`
roots of `V_p` lie in `I`, and all roots of `U(p)` except the two extreme ones lie between the
extreme roots of `V_p`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### The repeated inputs `(u + r) ^ n` -/

/-- A basis transform whose basis satisfies `B (n + 2) = X B (n + 1) + c B n` turns
multiplication by `X ^ 2` into this recurrence. -/
private theorem basisTransform_X_sq_mul {B : ℕ → ℝ[X]} {c : ℝ[X]}
    (hB : ∀ n, B (n + 2) = X * B (n + 1) + c * B n) (p : ℝ[X]) :
    basisTransform B (X ^ 2 * p) = X * basisTransform B (X * p) + c * basisTransform B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, basisTransform_add, hp, hq]; ring
  | monomial n a =>
      rw [X_mul_monomial, X_pow_mul_monomial, basisTransform_monomial, basisTransform_monomial,
        basisTransform_monomial, hB]
      ring

private theorem basisTransform_C_mul (B : ℕ → ℝ[X]) (a : ℝ) (p : ℝ[X]) :
    basisTransform B (C a * p) = C a * basisTransform B p := by
  rw [← smul_eq_C_mul, basisTransform_smul]

/-- The outputs `H n = U((u + r) ^ n)` satisfy a three-term recurrence centred at `-2r`. -/
private theorem affineOrderTwoMap_pow_add_two (β K η s r : ℝ) (n : ℕ) :
    affineOrderTwoMap β K η s ((X + C r) ^ (n + 2)) =
      (X + C (2 * r)) * affineOrderTwoMap β K η s ((X + C r) ^ (n + 1)) -
        (C (r - β) * X + C (r ^ 2 - β ^ 2 + K)) *
          affineOrderTwoMap β K η s ((X + C r) ^ n) := by
  have hsq := basisTransform_X_sq_mul (affineOrderTwoBasis_add_two β K η s) ((X + C r) ^ n)
  have hX : (X + C r) ^ (n + 1) = X * (X + C r) ^ n + C r * (X + C r) ^ n := by
    rw [pow_succ']
    ring
  have h2 : (X + C r) ^ (n + 2) = X ^ 2 * (X + C r) ^ n + C (2 * r) * (X * (X + C r) ^ n) +
      C (r ^ 2) * (X + C r) ^ n := by
    rw [pow_add, map_mul, map_pow, map_ofNat]
    ring
  simp only [affineOrderTwoMap]
  rw [h2, hX, basisTransform_add, basisTransform_add, basisTransform_add, basisTransform_C_mul,
    basisTransform_C_mul, basisTransform_C_mul, hsq]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
  ring

/-- Values of `H n`, `H n'` and `H n''` at `-2r`, in closed form.  Here `h = r - β`,
`v = h ^ 2 - K` and `τ = s + (1 - 2η) r`. -/
private theorem affineOrderTwoMap_pow_jets (β K η s r : ℝ) (j : ℕ) :
    let H := fun n => affineOrderTwoMap β K η s ((X + C r) ^ n)
    let y := -2 * r
    let h := r - β
    let v := h ^ 2 - K
    let τ := s + (1 - 2 * η) * r
    (H (2 * j)).eval y = v ^ j ∧ (H (2 * j + 1)).eval y = τ * v ^ j ∧
      v * (derivative (H (2 * j))).eval y = j * (τ - h) * v ^ j ∧
      v * (derivative (H (2 * j + 1))).eval y = ((j + η) * v - j * h * τ) * v ^ j ∧
      v ^ 2 * (derivative (derivative (H (2 * j)))).eval y =
        j * ((j - 1 + 2 * η) * v + (j - 1) * h * (h - 2 * τ)) * v ^ j ∧
      v ^ 2 * (derivative (derivative (H (2 * j + 1)))).eval y =
        j * ((τ * (j + 1) - 2 * h * (j + η)) * v + τ * h ^ 2 * (j - 1)) * v ^ j := by
  intro H y h v τ
  have hrec (n : ℕ) := affineOrderTwoMap_pow_add_two β K η s r n
  have hA (n : ℕ) : (H (n + 2)).eval y = v * (H n).eval y := by
    simp only [H, hrec n, eval_sub, eval_mul, eval_add, eval_X, eval_C, y, v, h]
    ring
  have hB (n : ℕ) : (derivative (H (n + 2))).eval y =
      (H (n + 1)).eval y - h * (H n).eval y + v * (derivative (H n)).eval y := by
    simp only [H, hrec n, derivative_sub, derivative_mul, derivative_add, derivative_X,
      derivative_C, eval_sub, eval_mul, eval_add, eval_X, eval_C, eval_one, eval_zero, y, v, h]
    ring
  have hC (n : ℕ) : (derivative (derivative (H (n + 2)))).eval y =
      2 * (derivative (H (n + 1))).eval y - 2 * h * (derivative (H n)).eval y +
        v * (derivative (derivative (H n))).eval y := by
    simp only [H, hrec n, derivative_sub, derivative_mul, derivative_add, derivative_X,
      derivative_C, derivative_one, derivative_zero, eval_sub, eval_mul, eval_add, eval_X, eval_C,
      eval_one, eval_zero, y, v, h]
    ring
  have h0 : H 0 = 1 := by
    simp only [H, pow_zero, affineOrderTwoMap]
    rw [← C_1, basisTransform_C, affineOrderTwoBasis_zero, mul_one]
  have h1 : H 1 = C η * X + C (s + r) := by
    have hX : basisTransform (affineOrderTwoBasis β K η s) X = C η * X + C s := by
      exact (by simpa using basisTransform_X_pow (affineOrderTwoBasis β K η s) 1 :
        _ = affineOrderTwoBasis β K η s 1).trans rfl
    simp only [H, pow_one, affineOrderTwoMap, basisTransform_add, basisTransform_C, hX,
      affineOrderTwoBasis_zero, mul_one, map_add]
    ring
  induction j with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, y, τ] <;> ring
  | succ j ih =>
      obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ih
      have hA0 := hA (2 * j)
      have hA1 := hA (2 * j + 1)
      have hB0 := hB (2 * j)
      have hB1 := hB (2 * j + 1)
      have hC0 := hC (2 * j)
      have hC1 := hC (2 * j + 1)
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at hB1 hC1
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination hA0 + v * a0
      · linear_combination hA1 + v * a1
      · linear_combination v * hB0 + v * a1 - h * v * a0 + v * b0
      · linear_combination v * hB1 + v * hA0 + v * v * a0 - h * v * a1 + v * b1
      · linear_combination v ^ 2 * hC0 + 2 * v * b1 - 2 * h * v * b0 + v * c0
      · linear_combination v ^ 2 * hC1 + 2 * v ^ 2 * hB0 + 2 * v ^ 2 * a1 -
          2 * h * v ^ 2 * a0 + 2 * v ^ 2 * b0 - 2 * h * v * b1 + v * c1

/-- **Laguerre defects.** For `v = (r - β) ^ 2 - K > 0` and `τ = s + (1 - 2η) r` with
`τ ^ 2 ≠ v`, some output `U((u + r) ^ n)` is not real-rooted: at `y = -2r` its Laguerre form
is `v ^ (2j - 2) (j ^ 2 (τ ^ 2 - v) + j ((1 - 2η) v + h ^ 2 - 2τh))` for `n = 2j` and
`v ^ (2j - 2) ((j + η) ^ 2 v ^ 2 - τ ^ 2 j (j + 1) v + τ ^ 2 j h ^ 2)` for `n = 2j + 1`, and one
of them is eventually negative. -/
private theorem exists_not_splits_affineOrderTwoMap_pow {β K η s r : ℝ}
    (hv : K < (r - β) ^ 2) (hτ : (s + (1 - 2 * η) * r) ^ 2 ≠ (r - β) ^ 2 - K) :
    ∃ n, ¬ (affineOrderTwoMap β K η s ((X + C r) ^ n)).Splits := by
  have hjets := affineOrderTwoMap_pow_jets β K η s r
  dsimp only at hjets
  set h := r - β
  set v := h ^ 2 - K
  set τ := s + (1 - 2 * η) * r
  have hv0 : 0 < v := by simp only [v]; linarith
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · -- even inputs
    set W := (1 - 2 * η) * v + h ^ 2 - 2 * τ * h
    obtain ⟨j, hj⟩ := exists_nat_gt (max 1 (W / (v - τ ^ 2)))
    have hj1 : (1 : ℝ) < j := (le_max_left _ _).trans_lt hj
    have hjW : W < j * (v - τ ^ 2) := by
      have := (le_max_right _ _).trans_lt hj
      rwa [div_lt_iff₀ (by linarith)] at this
    refine ⟨2 * j, fun hs => ?_⟩
    have hL := laguerre_form_nonneg hs (-2 * r)
    obtain ⟨a0, -, b0, -, c0, -⟩ := hjets j
    set A := (affineOrderTwoMap β K η s ((X + C r) ^ (2 * j))).eval (-2 * r)
    set B := (derivative (affineOrderTwoMap β K η s ((X + C r) ^ (2 * j)))).eval (-2 * r)
    set D := (derivative (derivative (affineOrderTwoMap β K η s ((X + C r) ^ (2 * j))))).eval
      (-2 * r)
    have key : v ^ 2 * (B ^ 2 - A * D) = v ^ j * v ^ j * (j * (j * (τ ^ 2 - v) + W)) := by
      linear_combination (v * B + j * (τ - h) * v ^ j) * b0 - v ^ 2 * D * a0 - v ^ j * c0
    have hjW' : j * (τ ^ 2 - v) + W < 0 := by
      linarith [show (j : ℝ) * (τ ^ 2 - v) = -(j * (v - τ ^ 2)) by ring]
    have hneg : v ^ j * v ^ j * (j * (j * (τ ^ 2 - v) + W)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by linarith) hjW')
    linarith [mul_nonneg (pow_pos hv0 2).le hL]
  · -- odd inputs
    set L := 2 * η * v ^ 2 - τ ^ 2 * v + τ ^ 2 * h ^ 2
    set δ := v * (τ ^ 2 - v)
    have hδ : 0 < δ := mul_pos hv0 (by linarith)
    obtain ⟨j, hj⟩ := exists_nat_gt (max 1 ((|L| + η ^ 2 * v ^ 2) / δ))
    have hj1 : (1 : ℝ) < j := (le_max_left _ _).trans_lt hj
    have hjL : |L| + η ^ 2 * v ^ 2 < δ * j := by
      have := (le_max_right _ _).trans_lt hj
      rw [div_lt_iff₀ hδ] at this
      linarith
    refine ⟨2 * j + 1, fun hs => ?_⟩
    have hL := laguerre_form_nonneg hs (-2 * r)
    obtain ⟨-, a1, -, b1, -, c1⟩ := hjets j
    set A := (affineOrderTwoMap β K η s ((X + C r) ^ (2 * j + 1))).eval (-2 * r)
    set B := (derivative (affineOrderTwoMap β K η s ((X + C r) ^ (2 * j + 1)))).eval (-2 * r)
    set D := (derivative (derivative (affineOrderTwoMap β K η s ((X + C r) ^ (2 * j + 1))))).eval
      (-2 * r)
    have key : v ^ 2 * (B ^ 2 - A * D) =
        v ^ j * v ^ j * (-δ * j ^ 2 + L * j + η ^ 2 * v ^ 2) := by
      linear_combination (v * B + ((j + η) * v - j * h * τ) * v ^ j) * b1 -
        v ^ 2 * D * a1 - τ * v ^ j * c1
    have hj0 : (0 : ℝ) < j := by linarith
    have hLj : L * j ≤ |L| * j := mul_le_mul_of_nonneg_right (le_abs_self L) hj0.le
    have hc : η ^ 2 * v ^ 2 ≤ η ^ 2 * v ^ 2 * j := le_mul_of_one_le_right (by positivity) hj1.le
    have hδj : (|L| + η ^ 2 * v ^ 2) * j < δ * j * j := mul_lt_mul_of_pos_right hjL hj0
    have hO : -δ * j ^ 2 + L * j + η ^ 2 * v ^ 2 < 0 := by
      linarith [show (j : ℝ) ^ 2 = j * j from sq _]
    have hneg : v ^ j * v ^ j * (-δ * j ^ 2 + L * j + η ^ 2 * v ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hO
    linarith [mul_nonneg (pow_pos hv0 2).le hL]

/-- The exceptional equation `τ ^ 2 = v` is a nonzero polynomial equation in `r`, so it cannot
hold on an interval of positive length. -/
private theorem exists_mem_Ioo_ne_exceptional {β K η s : ℝ} (hK : 0 < K) {a b : ℝ}
    (hab : a < b) : ∃ r ∈ Set.Ioo a b, (s + (1 - 2 * η) * r) ^ 2 ≠ (r - β) ^ 2 - K := by
  by_contra hall
  push Not at hall
  set P : ℝ[X] := (C s + C (1 - 2 * η) * X) ^ 2 - ((X - C β) ^ 2 - C K)
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
    (Set.Ioo_infinite hab).mono fun r hr => by
      simp only [Set.mem_ofPred_eq, IsRoot.def, P, eval_sub, eval_pow, eval_add, eval_mul, eval_C,
        eval_X]
      rw [hall r hr]
      ring
  have ev (x : ℝ) : (s + (1 - 2 * η) * x) ^ 2 - ((x - β) ^ 2 - K) = 0 := by
    have := congrArg (eval x) hP
    simpa [P] using this
  have e0 := ev 0
  have e1 := ev 1
  have e2 := ev (-1)
  have : K = 0 := by
    linear_combination (1 - s ^ 2) * e0 + (s ^ 2 / 2 - (s * (1 - 2 * η) - β) / 4) * e1 +
      (s ^ 2 / 2 + (s * (1 - 2 * η) - β) / 4) * e2
  linarith

/-- A point outside `[e₁, e₂]` together with another point of an order-connected set `J` gives
an open interval of positive length inside `J` and outside `[e₁, e₂]`. -/
private theorem exists_Ioo_subset_of_not_mem_Icc {J : Set ℝ} (hJ : J.OrdConnected)
    {e₁ e₂ x z : ℝ} (hx : x ∈ J) (hz : z ∈ J) (hxz : x ≠ z) (hxe : x ∉ Set.Icc e₁ e₂) :
    ∃ a b, a < b ∧ Set.Ioo a b ⊆ J ∧ ∀ y ∈ Set.Ioo a b, y ∉ Set.Icc e₁ e₂ := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxe
  have hxzJ := hJ.out hx hz
  have hzxJ := hJ.out hz hx
  rcases lt_or_gt_of_ne hxz with hlt | hgt <;> rcases hxe with he | he
  · exact ⟨x, min z e₁, lt_min hlt he, fun y hy => hxzJ ⟨hy.1.le, hy.2.le.trans (min_le_left _ _)⟩,
      fun y hy h => by linarith [hy.2.trans_le (min_le_right _ _), h.1]⟩
  · exact ⟨x, z, hlt, fun y hy => hxzJ ⟨hy.1.le, hy.2.le⟩, fun y hy h => by linarith [hy.1, h.2]⟩
  · exact ⟨z, x, hgt, fun y hy => hzxJ ⟨hy.1.le, hy.2.le⟩, fun y hy h => by linarith [hy.2, h.1]⟩
  · exact ⟨max z e₂, x, max_lt hgt he, fun y hy => hzxJ ⟨(le_max_left _ _).trans hy.1.le, hy.2.le⟩,
      fun y hy h => by linarith [(le_max_right z e₂).trans_lt hy.1, h.2]⟩

/-- **Source necessity, local form.** If an open interval `(a, b)` of positive length avoids
`E = [-β - √K, -β + √K]`, then some repeated input `(u - x) ^ n` with `x ∈ (a, b)` has an output
that is not real-rooted. -/
theorem affineOrderTwoMap_exists_not_splits_pow {β K η s : ℝ} (hK : 0 < K) {a b : ℝ}
    (hab : a < b) (hout : ∀ x ∈ Set.Ioo a b, x ∉ Set.Icc (-β - √K) (-β + √K)) :
    ∃ x ∈ Set.Ioo a b, ∃ n, ¬ (affineOrderTwoMap β K η s ((X - C x) ^ n)).Splits := by
  obtain ⟨r, hr, hτ⟩ := exists_mem_Ioo_ne_exceptional (β := β) (η := η) (s := s) hK
    (neg_lt_neg hab)
  have hx : -r ∈ Set.Ioo a b := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hv : K < (r - β) ^ 2 := by
    have hs := Real.sqrt_nonneg K
    have hsq := Real.sq_sqrt hK.le
    have h := hout _ hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h <;> nlinarith
  obtain ⟨n, hn⟩ := exists_not_splits_affineOrderTwoMap_pow hv hτ
  refine ⟨-r, hx, n, ?_⟩
  rwa [map_neg, sub_neg_eq_add]

/-- **Source interval criterion (issue #2187, item 1).** Let `K > 0`, `η ≥ 0` and let `J` be a
real interval of positive length (an order-connected set containing two distinct points). The
basis map sends every real-rooted input with roots in `J` to a real-rooted polynomial (or zero)
if and only if `J ⊆ E = [-β - √K, -β + √K]`. -/
theorem affineOrderTwoMap_splits_iff_subset_Icc {β K η s : ℝ} (hK : 0 < K) (hη : 0 ≤ η)
    {J : Set ℝ} (hJ : J.OrdConnected) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    (∀ p : ℝ[X], p.Splits → (∀ x ∈ p.roots, x ∈ J) → (affineOrderTwoMap β K η s p).Splits) ↔
      J ⊆ Set.Icc (-β - √K) (-β + √K) := by
  refine ⟨fun h => ?_, fun hJE p hp hroots =>
    affineOrderTwoMap_splits_of_roots_mem_Icc s hK hη hp fun x hx => hJE (hroots x hx)⟩
  intro x hx
  by_contra hxE
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ J, x ≠ z := by
    rcases eq_or_ne x a with rfl | hxa
    · exact ⟨b, hb, hab.ne⟩
    · exact ⟨a, ha, hxa⟩
  obtain ⟨a', b', hab', hsub, hout⟩ := exists_Ioo_subset_of_not_mem_Icc hJ hx hz hxz hxE
  obtain ⟨y, hy, n, hn⟩ := affineOrderTwoMap_exists_not_splits_pow (η := η) (s := s) hK hab' hout
  refine hn (h _ ((Splits.X_sub_C y).pow n) fun w hw => ?_)
  rw [roots_pow, roots_X_sub_C, Multiset.mem_nsmul] at hw
  rw [Multiset.mem_singleton.1 hw.2]
  exact hsub hy

/-! ### At least `n - 2` output roots in the target interval -/

/-- Coefficientwise convergence in bounded degree passes through a basis transform. -/
private theorem tendsto_coeff_basisTransform (B : ℕ → ℝ[X]) {q : ℕ → ℝ[X]} {p : ℝ[X]} {N : ℕ}
    (hdeg : ∀ m, (q m).natDegree ≤ N) (hp : p.natDegree ≤ N)
    (hq : ∀ k, Filter.Tendsto (fun m => (q m).coeff k) Filter.atTop (nhds (p.coeff k)))
    (j : ℕ) :
    Filter.Tendsto (fun m => (basisTransform B (q m)).coeff j) Filter.atTop
      (nhds ((basisTransform B p).coeff j)) := by
  have hsum (f : ℝ[X]) (hf : f.natDegree ≤ N) : (basisTransform B f).coeff j =
      ∑ n ∈ Finset.range (N + 1), f.coeff n * (B n).coeff j := by
    rw [coeff_basisTransform, sum_over_range' _ (fun n => zero_mul _) (N + 1) (by lia)]
  simp only [hsum _ (hdeg _), hsum p hp]
  exact tendsto_finsetSum _ fun n _ => (hq n).mul_const _

private theorem tendsto_coeff_linear_pow {r b : ℕ → ℝ} {r₀ b₀ : ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds r₀))
    (hb : Filter.Tendsto b Filter.atTop (nhds b₀)) (n k : ℕ) :
    Filter.Tendsto (fun m => ((C (r m) * X + C (b m)) ^ n).coeff k) Filter.atTop
      (nhds (((C r₀ * X + C b₀) ^ n).coeff k)) := by
  have hcoeff (r b : ℝ) (f : ℝ[X]) (k : ℕ) :
      (f * (C r * X + C b)).coeff k = r * (f * X).coeff k + b * f.coeff k := by
    rw [mul_add, coeff_add, ← mul_assoc, mul_comm f (C r), mul_assoc, coeff_C_mul, coeff_mul_C]
    ring
  induction n generalizing k with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
      simp only [pow_succ, hcoeff]
      rcases k with _ | k
      · simp only [coeff_mul_X_zero, mul_zero, zero_add]
        exact hb.mul (ih 0)
      · simp only [coeff_mul_X]
        exact (hr.mul (ih k)).add (hb.mul (ih (k + 1)))

private theorem tendsto_coeff_comp_linear {r b : ℕ → ℝ} {r₀ b₀ : ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds r₀))
    (hb : Filter.Tendsto b Filter.atTop (nhds b₀)) (p : ℝ[X]) (k : ℕ) :
    Filter.Tendsto (fun m => (p.comp (C (r m) * X + C (b m))).coeff k) Filter.atTop
      (nhds ((p.comp (C r₀ * X + C b₀)).coeff k)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [add_comp, coeff_add] using hp.add hq
  | monomial n a =>
      simpa only [monomial_comp, coeff_C_mul] using
        (tendsto_coeff_linear_pow hr hb n k).const_mul a

/-- A monic input with roots in the closed disk is a coefficientwise limit of monic inputs of
the same degree with roots in the open disk. -/
private theorem exists_openDisk_approx {β K : ℝ} (hK : 0 < K) {p : ℝ[X]} (hpm : p.Monic)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) :
    ∃ q : ℕ → ℝ[X], (∀ m, (q m).Monic ∧ (q m).natDegree = p.natDegree ∧
      ∀ z ∈ ((q m).map (algebraMap ℝ ℂ)).roots, ‖z + β‖ < √K) ∧
      ∀ k, Filter.Tendsto (fun m => (q m).coeff k) Filter.atTop (nhds (p.coeff k)) := by
  set t : ℕ → ℝ := fun m => 1 + 1 / ((m : ℝ) + 1) with htdef
  have ht : Filter.Tendsto t Filter.atTop (nhds 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rwa [add_zero] at h
  have ht1 (m : ℕ) : 1 < t m := by
    simp only [htdef]
    linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]
  have htb : Filter.Tendsto (fun m => (t m - 1) * β) Filter.atTop (nhds 0) := by
    simpa using (ht.sub_const 1).mul_const β
  have ht0 (m : ℕ) : t m ≠ 0 := by linarith [ht1 m]
  have hc (m : ℕ) : (t m ^ p.natDegree)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (ht0 m))
  have hL (m : ℕ) : (C (t m) * X + C ((t m - 1) * β)).natDegree = 1 := natDegree_linear (ht0 m)
  refine ⟨fun m => C (t m ^ p.natDegree)⁻¹ * p.comp (C (t m) * X + C ((t m - 1) * β)),
    fun m => ⟨?_, ?_, ?_⟩, fun k => ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [hL]; exact one_ne_zero), hpm.leadingCoeff,
      leadingCoeff_linear (ht0 m), one_mul, inv_mul_cancel₀ (pow_ne_zero _ (ht0 m))]
  · rw [natDegree_C_mul (hc m), natDegree_comp, hL, mul_one]
  · intro z hz
    rw [Polynomial.map_mul, map_C, roots_C_mul _ (by simpa using hc m)] at hz
    set w := aeval z (C (t m) * X + C ((t m - 1) * β)) with hwdef
    have hw_eq : w + β = (t m : ℂ) * (z + β) := by
      simp only [hwdef, map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      push_cast
      ring
    have hw : w ∈ (p.map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hpm.ne_zero),
        IsRoot.def, eval_map_algebraMap, hwdef, ← aeval_comp]
      have := isRoot_of_mem_roots hz
      rwa [IsRoot.def, eval_map_algebraMap] at this
    have h := hroots w hw
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht1 m])] at h
    by_contra hge
    push Not at hge
    nlinarith [Real.sqrt_pos.2 hK, ht1 m]
  · have h := tendsto_coeff_comp_linear ht htb p k
    rw [map_one, one_mul, map_zero, add_zero, comp_X] at h
    have hinv : Filter.Tendsto (fun m => (t m ^ p.natDegree)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (ht.pow p.natDegree).inv₀ (by norm_num)
    simpa only [coeff_C_mul, one_mul] using hinv.mul h

/-- For a monic input of positive degree and `η > 0`, `U(p)` has degree `deg p` and positive
leading coefficient `η`. -/
private theorem affineOrderTwoMap_posLeading {β K η s : ℝ} (hη : 0 < η) {p : ℝ[X]}
    (hpm : p.Monic) (hp : 0 < p.natDegree) :
    HasPosLeadingCoeff (affineOrderTwoMap β K η s p) ∧
      (affineOrderTwoMap β K η s p).natDegree = p.natDegree := by
  have hcoeff := affineOrderTwoMap_coeff_natDegree β K η s hpm hp
  have hUdeg : (affineOrderTwoMap β K η s p).natDegree = p.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (affineOrderTwoMap_natDegree_le β K η s p)
      (by rw [hcoeff]; exact hη.ne')
  refine ⟨?_, hUdeg⟩
  rw [HasPosLeadingCoeff, leadingCoeff, hUdeg, hcoeff]
  exact hη

/-- **Common interlacer, closed disk.** For a monic input of degree `n ≥ 1` with roots in the
closed disk `|u + β| ≤ √K` and `η > 0`, the divided difference `V_p` interlaces `U(p)`. -/
theorem affineOrderTwoMap_strictInterl_of_closedDisk {β K η : ℝ} (s : ℝ) (hK : 0 < K)
    (hη : 0 < η) {p : ℝ[X]} (hpm : p.Monic) (hp : 0 < p.natDegree)
    (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) :
    StrictInterl (affineOrderTwoV β K p) (affineOrderTwoMap β K η s p) := by
  obtain ⟨q, hq, hlim⟩ := exists_openDisk_approx hK hpm hroots
  have hqp (m : ℕ) : 0 < (q m).natDegree := (hq m).2.1 ▸ hp
  refine BalancedArrays.strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff (l := Filter.atTop)
    (N := p.natDegree) (fun m => ?_) (fun m => ?_) (fun k => ?_) (fun k => ?_)
    (Filter.Eventually.of_forall fun m =>
      (affineOrderTwoMap_strictInterl s hK hη (hq m).1 (hqp m) (hq m).2.2).1)
    (Filter.Eventually.of_forall fun m =>
      hasPosLeadingCoeff_of_monic (affineOrderTwoV_monic β K (hq m).1 (hqp m)).1)
    (Filter.Eventually.of_forall fun m => (affineOrderTwoMap_posLeading hη (hq m).1 (hqp m)).1)
    (hasPosLeadingCoeff_of_monic (affineOrderTwoV_monic β K hpm hp).1)
    (affineOrderTwoMap_posLeading hη hpm hp).1 (Or.inr ?_)
  · rw [(affineOrderTwoV_monic β K (hq m).1 (hqp m)).2, (hq m).2.1]
    lia
  · exact (affineOrderTwoMap_natDegree_le β K η s _).trans (hq m).2.1.le
  · exact tendsto_coeff_basisTransform _ (fun m => natDegree_divX_le.trans (hq m).2.1.le)
      natDegree_divX_le (fun k => by simpa only [coeff_divX] using hlim (k + 1)) k
  · exact tendsto_coeff_basisTransform _ (fun m => (hq m).2.1.le) le_rfl hlim k
  · rw [(affineOrderTwoMap_posLeading hη hpm hp).2, (affineOrderTwoV_monic β K hpm hp).2]
    lia

/-- Counting step: in a differ-by-one interlacing whose left list lies in `[a, b]`, every right
root except possibly the last one, from the first right root `≥ a` on, lies in `[a, b]`. -/
private theorem length_le_countP_add_one {a b : ℝ} :
    ∀ {ss rs : List ℝ} {r : ℝ}, ListInterlaces ss (r :: rs) → (∀ x ∈ ss, x ∈ Set.Icc a b) →
      a ≤ r → (r :: rs).length ≤ (r :: rs).countP (fun x => decide (x ∈ Set.Icc a b)) + 1
  | [], [], _, _, _, _ => by simp
  | [], _ :: _, _, h, _, _ => by simp [ListInterlaces] at h
  | _ :: _, [], _, h, _, _ => by simp [ListInterlaces] at h
  | s :: ss, r₂ :: rs, r, h, hss, har => by
      obtain ⟨hrs, hsr₂, htail⟩ := h
      have hs := hss s (by simp)
      have ih := length_le_countP_add_one htail (fun x hx => hss x (by simp [hx]))
        (hs.1.trans hsr₂)
      have hr : r ∈ Set.Icc a b := ⟨har, hrs.trans hs.2⟩
      rw [List.countP_cons_of_pos (by simpa using hr)]
      simp only [List.length_cons] at ih ⊢
      lia

/-- Differ-by-one interlacing: all right roots but the extreme two lie in `[a, b]`. -/
private theorem length_le_countP_add_two_of_interlaces {a b : ℝ} :
    ∀ {ss rs : List ℝ}, ListInterlaces ss rs → (∀ x ∈ ss, x ∈ Set.Icc a b) →
      rs.length ≤ rs.countP (fun x => decide (x ∈ Set.Icc a b)) + 2
  | [], [], _, _ => by simp
  | [], [_], _, _ => by simp
  | [], _ :: _ :: _, h, _ => by simp [ListInterlaces] at h
  | _ :: _, [], h, _ => by simp [ListInterlaces] at h
  | _ :: _, [_], h, _ => by simp [ListInterlaces] at h
  | s :: ss, r₁ :: r₂ :: rs, h, hss => by
      obtain ⟨-, hsr₂, htail⟩ := h
      have hs := hss s (by simp)
      have ih := length_le_countP_add_one htail (fun x hx => hss x (by simp [hx]))
        (hs.1.trans hsr₂)
      rw [List.countP_cons]
      simp only [List.length_cons] at ih ⊢
      split_ifs <;> lia

/-- Same-degree interlacing: all right roots but the last one lie in `[a, b]`. -/
private theorem length_le_countP_add_two_of_alternates {a b : ℝ} :
    ∀ {ss rs : List ℝ}, ListAlternates ss rs → (∀ x ∈ ss, x ∈ Set.Icc a b) →
      rs.length ≤ rs.countP (fun x => decide (x ∈ Set.Icc a b)) + 2
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp [ListAlternates] at h
  | _ :: _, [], h, _ => by simp [ListAlternates] at h
  | s :: ss, r :: rs, h, hss => by
      obtain ⟨hsr, htail⟩ := h
      have := length_le_countP_add_one htail (fun x hx => hss x (by simp [hx]))
        ((hss s (by simp)).1.trans hsr)
      lia

/-- Normalizing a nonconstant input to be monic. -/
private theorem exists_monic_normalization {β : ℝ} {p : ℝ[X]} (hp : 0 < p.natDegree)
    {S : ℝ → Prop} (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, S ‖z + β‖) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = p.natDegree ∧ C p.leadingCoeff * q = p ∧
      ∀ z ∈ (q.map (algebraMap ℝ ℂ)).roots, S ‖z + β‖ := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  refine ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp0,
    natDegree_mul_C (inv_ne_zero hlc), ?_, fun z hz => hroots z ?_⟩
  · rw [mul_comm, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
  · rwa [Polynomial.map_mul, map_C, mul_comm, roots_C_mul _ (by simpa using inv_ne_zero hlc)]
      at hz

/-- **At least `n - 2` roots in the target interval (issue #2187, item 4).** For `η > 0` and an
input of degree `n` whose complex roots lie in the closed disk `|u + β| ≤ √K`, at least `n - 2`
roots of `U(p)` (counted with multiplicity) lie in `I = [-2β - 2√K, -2β + 2√K]`, whatever `s`
is. -/
theorem affineOrderTwoMap_natDegree_le_card_roots_Icc {β K η s : ℝ} (hK : 0 < K) (hη : 0 < η)
    {p : ℝ[X]} (hroots : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, ‖z + β‖ ≤ √K) :
    p.natDegree ≤ ((affineOrderTwoMap β K η s p).roots.filter
      (· ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K))).card + 2 := by
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
  · rw [hp]
    exact Nat.zero_le _
  obtain ⟨q, hqm, hqd, hqp, hqroots⟩ := exists_monic_normalization (S := fun x => x ≤ √K) hp hroots
  have hq : 0 < q.natDegree := hqd ▸ hp
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hp)
  have hU : (affineOrderTwoMap β K η s p).roots = (affineOrderTwoMap β K η s q).roots := by
    rw [← hqp, affineOrderTwoMap, ← smul_eq_C_mul, basisTransform_smul, roots_C_mul _ hlc]
    rfl
  obtain ⟨-, ⟨-, hUs⟩, ss, rs, -, -, hss, hrs, hshape⟩ :=
    affineOrderTwoMap_strictInterl_of_closedDisk s hK hη hqm hq hqroots
  have hmem : ∀ x ∈ ss, x ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K) := fun x hx =>
    affineOrderTwoV_isRoot_mem_Icc hK hq hqroots
      (isRoot_of_mem_roots (by rw [← hss]; exact Multiset.mem_coe.2 hx))
  have hcount : rs.length ≤ rs.countP
      (fun x => decide (x ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K))) + 2 := by
    rcases hshape with ⟨-, h⟩ | ⟨-, h⟩
    · exact length_le_countP_add_two_of_interlaces h hmem
    · exact length_le_countP_add_two_of_alternates h hmem
  have hlen : rs.length = p.natDegree := by
    rw [← Multiset.coe_card, hrs, ← hUs.natDegree_eq_card_roots,
      (affineOrderTwoMap_posLeading hη hqm hq).2, hqd]
  rw [hU, ← hrs, Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter, ← hlen]
  exact hcount

/-- **Item 4 for interval inputs.** For `η > 0` and a real-rooted input of degree `n` with roots
in `E = [-β - √K, -β + √K]`, at least `n - 2` roots of `U(p)` lie in `I`. -/
theorem affineOrderTwoMap_natDegree_le_card_roots_Icc_of_Icc {β K η s : ℝ} (hK : 0 < K)
    (hη : 0 < η) {p : ℝ[X]} (hp : p.Splits)
    (hroots : ∀ r ∈ p.roots, r ∈ Set.Icc (-β - √K) (-β + √K)) :
    p.natDegree ≤ ((affineOrderTwoMap β K η s p).roots.filter
      (· ∈ Set.Icc (-2 * β - 2 * √K) (-2 * β + 2 * √K))).card + 2 :=
  affineOrderTwoMap_natDegree_le_card_roots_Icc hK hη (norm_add_le_of_roots_mem_Icc hp hroots)

end RealRooted
