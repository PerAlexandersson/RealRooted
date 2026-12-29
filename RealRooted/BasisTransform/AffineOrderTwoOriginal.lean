module

public import RealRooted.BasisTransform.AffineOrderTwoInterlacer
public import RealRooted.PFPolynomial
import RealRooted.BasisTransform.AffineOrderTwoSource
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Affine order-two bases in the original variables

For `a ≥ 0`, `b, d, m > 0`, `c ≤ a b / d` and `ℓ ∈ ℝ`, issue #2187 considers the rows
`P 0 = 1`, `P 1 = ℓ + m x`, `P (n + 2) = (a + d x) P (n + 1) + (b x + c) P n`
(`affineOrderTwoRows`) and the basis map `u ^ n ↦ P n`.  With `β = b / d`,
`K = β ^ 2 + a β - c` and `R* = β + √K`:

* `affineOrderTwoRows_eq_comp`, `basisTransform_affineOrderTwoRows`: `P n (x) = Q n (a + d x)` for
  the normalized basis of `RealRooted.BasisTransform.AffineOrderTwoInterlacer` with `η = m / d`
  and `s = ℓ - m a / d`, so the basis map is the normalized map followed by `y = a + d x`;
* `affineOrderTwoRows_splits_iff`: the basis map preserves real-rootedness on the source
  `[-R, 0]` if and only if `R ≤ R*`;
* `affineOrderTwoRows_eval_pos`: under `c ≥ -a ^ 2 / 4` and `ℓ ≥ max 0 ((a - √(a ^ 2 + 4c)) / 2)`
  every row is positive on `(0, ∞)`;
* `affineOrderTwoRows_isPF_iff`: the basis map sends PF inputs supported in `[-R, 0]` to PF
  polynomials if and only if `R ≤ R*`, `c ≥ -a ^ 2 / 4` and
  `ℓ ≥ max 0 ((a - √(a ^ 2 + 4c)) / 2)`.

The source criterion is item 1 of the issue (`affineOrderTwoMap_splits_iff_subset_Icc`), since
`[-R, 0] ⊆ [-β - √K, -β + √K]` exactly when `R ≤ R*` (the right end uses `c ≤ a β`).  For the PF
criterion, the rows at `x = 0` satisfy `z (n + 2) = a z (n + 1) + c z n`, `z 0 = 1`, `z 1 = ℓ`;
nonnegativity of all `z n` forces the two scalar conditions by a ratio-descent argument.
Conversely, with `θ = max 0 ((a - √(a ^ 2 + 4c)) / 2)` the invariant
`0 < P n (x)`, `θ P n (x) < P (n + 1) (x)` propagates for `x > 0` because
`θ ^ 2 - (a + d x) θ - (b x + c) < 0`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The rows `P 0 = 1`, `P 1 = m x + ℓ`, `P (n + 2) = (d x + a) P (n + 1) + (b x + c) P n` of
issue #2187 in the original variables. -/
@[expose] def affineOrderTwoRows (a b c d ℓ m : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C m * X + C ℓ
  | n + 2 => (C d * X + C a) * affineOrderTwoRows a b c d ℓ m (n + 1) +
      (C b * X + C c) * affineOrderTwoRows a b c d ℓ m n

/-- The zeroth row. -/
@[simp] theorem affineOrderTwoRows_zero (a b c d ℓ m : ℝ) : affineOrderTwoRows a b c d ℓ m 0 = 1 :=
  rfl

/-- The first row. -/
@[simp] theorem affineOrderTwoRows_one (a b c d ℓ m : ℝ) :
    affineOrderTwoRows a b c d ℓ m 1 = C m * X + C ℓ := rfl

/-- The recurrence of the rows. -/
theorem affineOrderTwoRows_add_two (a b c d ℓ m : ℝ) (n : ℕ) :
    affineOrderTwoRows a b c d ℓ m (n + 2) =
      (C d * X + C a) * affineOrderTwoRows a b c d ℓ m (n + 1) +
        (C b * X + C c) * affineOrderTwoRows a b c d ℓ m n := rfl

/-- **Normalization.** `P n (x) = Q n (a + d x)` for the normalized basis with `β = b / d`,
`K = β ^ 2 + a β - c`, `η = m / d` and `s = ℓ - m a / d`. -/
theorem affineOrderTwoRows_eq_comp {a b c d ℓ m : ℝ} (hd : d ≠ 0) (n : ℕ) :
    affineOrderTwoRows a b c d ℓ m n =
      (affineOrderTwoBasis (b / d) ((b / d) ^ 2 + a * (b / d) - c) (m / d) (ℓ - m * a / d)
        n).comp (C d * X + C a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      have h1 : C (m / d) * C d = C m := by rw [← C_mul, div_mul_cancel₀ m hd]
      have h2 : C (m / d) * C a + C (ℓ - m * a / d) = C ℓ := by
        rw [← C_mul, ← C_add]
        congr 1
        ring
      rw [affineOrderTwoRows_one, show affineOrderTwoBasis (b / d) ((b / d) ^ 2 + a * (b / d) - c)
        (m / d) (ℓ - m * a / d) 1 = C (m / d) * X + C (ℓ - m * a / d) from rfl]
      simp only [add_comp, mul_comp, C_comp, X_comp]
      linear_combination -X * h1 - h2
  | more n ih ih' =>
      have h1 : C (b / d) * C d = C b := by rw [← C_mul, div_mul_cancel₀ b hd]
      have h2 : C (b / d) * C a + C ((b / d) ^ 2 - ((b / d) ^ 2 + a * (b / d) - c)) = C c := by
        rw [← C_mul, ← C_add]
        congr 1
        ring
      rw [affineOrderTwoRows_add_two, affineOrderTwoBasis_add_two, ih, ih']
      simp only [add_comp, mul_comp, C_comp, X_comp]
      linear_combination (-(affineOrderTwoBasis (b / d) ((b / d) ^ 2 + a * (b / d) - c) (m / d)
        (ℓ - m * a / d) n).comp (C d * X + C a)) * (X * h1 + h2)

/-- The basis map of the original rows is the normalized map followed by `y = a + d x`. -/
theorem basisTransform_affineOrderTwoRows {a b c d ℓ m : ℝ} (hd : d ≠ 0) (p : ℝ[X]) :
    basisTransform (affineOrderTwoRows a b c d ℓ m) p =
      (affineOrderTwoMap (b / d) ((b / d) ^ 2 + a * (b / d) - c) (m / d) (ℓ - m * a / d)
        p).comp (C d * X + C a) := by
  rw [affineOrderTwoMap, ← basisTransform_comp]
  congr 1
  funext n
  exact affineOrderTwoRows_eq_comp hd n

/-- Real-rootedness of the two basis maps agrees. -/
private theorem splits_basisTransform_affineOrderTwoRows_iff {a b c d ℓ m : ℝ} (hd : d ≠ 0)
    (p : ℝ[X]) : (basisTransform (affineOrderTwoRows a b c d ℓ m) p).Splits ↔
      (affineOrderTwoMap (b / d) ((b / d) ^ 2 + a * (b / d) - c) (m / d) (ℓ - m * a / d)
        p).Splits := by
  rw [basisTransform_affineOrderTwoRows hd]
  exact (splits_iff_comp_splits_of_natDegree_eq_one (natDegree_linear hd)).symm

/-- The normalized parameters: `K > 0` and `β ≤ √K`. -/
private theorem affineOrderTwoRows_params {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hc : c ≤ a * b / d) :
    0 < (b / d) ^ 2 + a * (b / d) - c ∧ b / d ≤ √((b / d) ^ 2 + a * (b / d) - c) := by
  have hβ : 0 < b / d := div_pos hb hd
  have haβ : c ≤ a * (b / d) := by rwa [← mul_div_assoc]
  refine ⟨by nlinarith, (Real.le_sqrt hβ.le (by nlinarith)).2 (by linarith)⟩

/-- Inputs with roots in `[-R, 0]` with `R ≤ R*` have real-rooted outputs. -/
private theorem affineOrderTwoRows_splits_of_le {a b c d ℓ m R : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hm : 0 ≤ m) (hc : c ≤ a * b / d) (hR : R ≤ b / d + √((b / d) ^ 2 + a * (b / d) - c))
    {p : ℝ[X]} (hp : p.Splits) (hroots : ∀ x ∈ p.roots, x ∈ Set.Icc (-R) 0) :
    (basisTransform (affineOrderTwoRows a b c d ℓ m) p).Splits := by
  obtain ⟨hK, hβK⟩ := affineOrderTwoRows_params hb hd hc
  refine (splits_basisTransform_affineOrderTwoRows_iff hd.ne' p).2
    (affineOrderTwoMap_splits_of_roots_mem_Icc _ hK (div_nonneg hm hd.le) hp fun x hx => ?_)
  obtain ⟨h1, h2⟩ := hroots x hx
  constructor <;> linarith

/-- For `R > R*`, some repeated input `(u - x) ^ n` with `-R < x < -R*` has an output that is
not real-rooted. -/
private theorem affineOrderTwoRows_exists_not_splits {a b c d ℓ m R : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hc : c ≤ a * b / d) (hR : b / d + √((b / d) ^ 2 + a * (b / d) - c) < R) :
    ∃ x ∈ Set.Ioo (-R) (-(b / d + √((b / d) ^ 2 + a * (b / d) - c))), ∃ n,
      ¬ (basisTransform (affineOrderTwoRows a b c d ℓ m) ((X - C x) ^ n)).Splits := by
  obtain ⟨hK, -⟩ := affineOrderTwoRows_params hb hd hc
  obtain ⟨x, hx, n, hn⟩ := affineOrderTwoMap_exists_not_splits_pow (β := b / d) (η := m / d)
    (s := ℓ - m * a / d) hK (neg_lt_neg hR) fun y hy hyE => by linarith [hy.2, hyE.1]
  exact ⟨x, hx, n, fun h => hn ((splits_basisTransform_affineOrderTwoRows_iff hd.ne' _).1 h)⟩

private theorem mem_roots_X_sub_C_pow {x w : ℝ} {n : ℕ} (hw : w ∈ ((X - C x) ^ n).roots) :
    w = x := by
  rw [roots_pow, roots_X_sub_C, Multiset.mem_nsmul] at hw
  exact Multiset.mem_singleton.1 hw.2

/-- **Source criterion in the original variables (issue #2187).** For `b, d > 0`, `m ≥ 0` and
`c ≤ a b / d`, the basis map `u ^ n ↦ P n` sends every real-rooted input with roots in `[-R, 0]`
to a real-rooted polynomial (or zero) if and only if `R ≤ R* = β + √K`. -/
theorem affineOrderTwoRows_splits_iff {a b c d ℓ m R : ℝ} (hb : 0 < b) (hd : 0 < d) (hm : 0 ≤ m)
    (hc : c ≤ a * b / d) :
    (∀ p : ℝ[X], p.Splits → (∀ x ∈ p.roots, x ∈ Set.Icc (-R) 0) →
      (basisTransform (affineOrderTwoRows a b c d ℓ m) p).Splits) ↔
      R ≤ b / d + √((b / d) ^ 2 + a * (b / d) - c) := by
  refine ⟨fun h => ?_, fun hR p hp hroots => affineOrderTwoRows_splits_of_le hb hd hm hc hR hp
    hroots⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, n, hn⟩ := affineOrderTwoRows_exists_not_splits (ℓ := ℓ) (m := m) hb hd hc hlt
  have hs := Real.sqrt_nonneg ((b / d) ^ 2 + a * (b / d) - c)
  have hβ : 0 < b / d := div_pos hb hd
  refine hn (h _ ((Splits.X_sub_C x).pow n) fun w hw => ?_)
  rw [mem_roots_X_sub_C_pow hw]
  exact ⟨hx.1.le, by linarith [hx.2]⟩

/-- **Positive rows.** If `a ≥ 0`, `b, d, m > 0`, `c ≥ -a ^ 2 / 4` and
`ℓ ≥ θ = max 0 ((a - √(a ^ 2 + 4c)) / 2)`, then for every `x > 0` and every `n`,
`0 < P n (x)` and `θ P n (x) < P (n + 1) (x)`. -/
theorem affineOrderTwoRows_eval_pos {a b c d ℓ m : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (hm : 0 < m) (hc : -(a ^ 2 / 4) ≤ c) (hℓ : max 0 ((a - √(a ^ 2 + 4 * c)) / 2) ≤ ℓ)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (affineOrderTwoRows a b c d ℓ m n).eval x ∧
      max 0 ((a - √(a ^ 2 + 4 * c)) / 2) * (affineOrderTwoRows a b c d ℓ m n).eval x <
        (affineOrderTwoRows a b c d ℓ m (n + 1)).eval x := by
  set θ := max 0 ((a - √(a ^ 2 + 4 * c)) / 2) with hθ
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hD := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * c by linarith)
  have hsD := Real.sqrt_nonneg (a ^ 2 + 4 * c)
  have hθa : θ ≤ a := max_le ha (by linarith)
  -- `θ ^ 2 - a θ - c ≤ 0`
  have hg0 : θ ^ 2 - a * θ - c ≤ 0 := by
    rcases le_total ((a - √(a ^ 2 + 4 * c)) / 2) 0 with h | h
    · rw [hθ, max_eq_left h]
      have : a ≤ √(a ^ 2 + 4 * c) := by linarith
      nlinarith
    · rw [hθ, max_eq_right h]
      nlinarith
  have hg : θ ^ 2 - (a + d * x) * θ - (b * x + c) < 0 := by
    nlinarith [mul_nonneg hd.le hθ0, mul_pos hb hx]
  induction n with
  | zero =>
      simp only [affineOrderTwoRows_zero, affineOrderTwoRows_one, eval_one, eval_add, eval_mul,
        eval_C, eval_X, mul_one, zero_add]
      exact ⟨one_pos, by nlinarith⟩
  | succ n ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨by nlinarith, ?_⟩
      rw [affineOrderTwoRows_add_two]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      nlinarith [mul_pos (show 0 < a + d * x - θ by nlinarith) (show 0 <
        (affineOrderTwoRows a b c d ℓ m (n + 1)).eval x -
          θ * (affineOrderTwoRows a b c d ℓ m n).eval x by linarith)]

/-- A split polynomial that is positive on `(0, ∞)` has nonnegative coefficients. -/
private theorem hasNonnegCoeffs_of_splits_of_eval_pos {P : ℝ[X]} (hP : P.Splits)
    (hpos : ∀ x : ℝ, 0 < x → 0 < P.eval x) : HasNonnegCoeffs P := by
  have hroots : ∀ r ∈ P.roots, r ≤ 0 := fun r hr => by
    by_contra h
    push Not at h
    exact (hpos r h).ne' (isRoot_of_mem_roots hr)
  have h1 := hpos 1 one_pos
  rw [hP.eq_prod_roots, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h1
  have hprod : 0 < (P.roots.map ((fun f => f.eval 1) ∘ fun r => X - C r)).prod :=
    Multiset.prod_pos fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
      linarith [hroots r hr]
  exact ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hP).2
    ⟨(pos_iff_pos_of_mul_pos h1).2 hprod, hroots⟩).1

/-- Ratio descent: a positive solution of `z (n + 2) = a z (n + 1) + c z n` with `c < 0` cannot
start below a level `T₀` on which `T ^ 2 - a T - c ≥ ε > 0`. -/
private theorem rows_ratio_descent {a c T₀ ε : ℝ} {z : ℕ → ℝ}
    (hz : ∀ n, z (n + 2) = a * z (n + 1) + c * z n) (hc : c < 0) (hpos : ∀ n, 0 < z n)
    (hT₀ : 0 < T₀) (hε : 0 < ε) (h1 : z 1 ≤ T₀ * z 0)
    (hg : ∀ T, 0 < T → T ≤ T₀ → ε ≤ T ^ 2 - a * T - c) : False := by
  set δ := ε / T₀
  have hδ : 0 < δ := div_pos hε hT₀
  have hδT : δ * T₀ = ε := div_mul_cancel₀ ε hT₀.ne'
  have key (n : ℕ) : 0 < T₀ - n * δ ∧ z (n + 1) ≤ (T₀ - n * δ) * z n := by
    induction n with
    | zero => simpa using ⟨hT₀, h1⟩
    | succ n ih =>
        obtain ⟨hT, hzT⟩ := ih
        set T := T₀ - n * δ
        have hTle : T ≤ T₀ := by simp only [T]; nlinarith [n.cast_nonneg (α := ℝ)]
        have hgT := hg T hT hTle
        have hz2 := hz n
        have hn1 := hpos (n + 1)
        have hn2 := hpos (n + 2)
        have hstep : T * z (n + 2) ≤ T * ((T - δ) * z (n + 1)) := by
          nlinarith [mul_le_mul_of_nonneg_left hTle hδ.le, mul_nonneg (le_of_lt (neg_pos.2 hc))
            (sub_nonneg.2 hzT)]
        have hz' : z (n + 2) ≤ (T - δ) * z (n + 1) := le_of_mul_le_mul_left hstep hT
        have hTδ : 0 < T - δ := by
          by_contra h
          push Not at h
          nlinarith
        push_cast
        refine ⟨by simp only [T] at hTδ; linarith, ?_⟩
        simp only [T] at hz'
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (T₀ / δ)
  have := (key N).1
  rw [div_lt_iff₀ hδ] at hN
  linarith

/-- If all rows are nonnegative at `0`, the scalar PF conditions hold. -/
private theorem rows_conditions_of_nonneg {a c ℓ : ℝ} {z : ℕ → ℝ}
    (hz : ∀ n, z (n + 2) = a * z (n + 1) + c * z n) (hz0 : z 0 = 1) (hz1 : z 1 = ℓ)
    (hnn : ∀ n, 0 ≤ z n) : -(a ^ 2 / 4) ≤ c ∧ max 0 ((a - √(a ^ 2 + 4 * c)) / 2) ≤ ℓ := by
  have hℓ : 0 ≤ ℓ := hz1 ▸ hnn 1
  have hpos (hc : c < 0) : ∀ n, 0 < z n := by
    intro n
    induction n with
    | zero => rw [hz0]; exact one_pos
    | succ n ih =>
        refine (hnn (n + 1)).lt_of_ne fun h => ?_
        have := hnn (n + 2)
        rw [hz n, ← h] at this
        nlinarith
  have hc4 : -(a ^ 2 / 4) ≤ c := by
    by_contra h
    push Not at h
    have hc : c < 0 := by nlinarith
    refine rows_ratio_descent hz hc (hpos hc) (by linarith : (0 : ℝ) < ℓ + 1)
      (by linarith : 0 < -(c + a ^ 2 / 4)) (by rw [hz0, hz1]; linarith) fun T _ _ => ?_
    nlinarith [sq_nonneg (T - a / 2)]
  refine ⟨hc4, max_le hℓ ?_⟩
  by_contra hlt
  push Not at hlt
  set D := a ^ 2 + 4 * c
  have hD := Real.sq_sqrt (show 0 ≤ D by simp only [D]; linarith)
  have hsD := Real.sqrt_nonneg D
  have hc : c < 0 := by nlinarith
  have hℓ0 : 0 < ℓ := by
    refine hℓ.lt_of_ne fun h => ?_
    have := hnn 2
    rw [hz 0, hz1, ← h, hz0] at this
    linarith
  refine rows_ratio_descent hz hc (hpos hc) hℓ0
    (by nlinarith : 0 < ℓ ^ 2 - a * ℓ - c) (by rw [hz0, hz1]; linarith) fun T hT hTℓ => ?_
  nlinarith

/-- **PF criterion in the original variables (issue #2187).** For `a ≥ 0`, `b, d, m > 0`,
`c ≤ a b / d` and `R ≥ 0`, the basis map `u ^ n ↦ P n` sends every PF input with roots in
`[-R, 0]` to a PF polynomial if and only if `R ≤ R* = β + √K`, `c ≥ -a ^ 2 / 4` and
`ℓ ≥ max 0 ((a - √(a ^ 2 + 4c)) / 2)`. -/
theorem affineOrderTwoRows_isPF_iff {a b c d ℓ m R : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (hm : 0 < m) (hc : c ≤ a * b / d) (hR : 0 ≤ R) :
    (∀ p : ℝ[X], IsPFPolynomial p → (∀ x ∈ p.roots, x ∈ Set.Icc (-R) 0) →
      IsPFPolynomial (basisTransform (affineOrderTwoRows a b c d ℓ m) p)) ↔
      R ≤ b / d + √((b / d) ^ 2 + a * (b / d) - c) ∧ -(a ^ 2 / 4) ≤ c ∧
        max 0 ((a - √(a ^ 2 + 4 * c)) / 2) ≤ ℓ := by
  have hX (n : ℕ) : ∀ x ∈ (X ^ n : ℝ[X]).roots, x ∈ Set.Icc (-R) 0 := fun x hx => by
    rw [roots_X_pow, Multiset.mem_nsmul, Multiset.mem_singleton] at hx
    rw [hx.2]
    exact ⟨by linarith, le_rfl⟩
  constructor
  · intro h
    refine ⟨?_, rows_conditions_of_nonneg (z := fun n => (affineOrderTwoRows a b c d ℓ m n).eval 0)
      (fun n => by simp [affineOrderTwoRows_add_two]) (by simp) (by simp) fun n => ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨x, hx, n, hn⟩ := affineOrderTwoRows_exists_not_splits (ℓ := ℓ) (m := m) hb hd hc hlt
      have hs := Real.sqrt_nonneg ((b / d) ^ 2 + a * (b / d) - c)
      have hβ : 0 < b / d := div_pos hb hd
      have hx0 : x < 0 := by linarith [hx.2]
      have hpf : IsPFPolynomial ((X - C x) ^ n) := by
        have := (isPFPolynomial_X_add_C (show 0 ≤ -x by linarith)).pow n
        rwa [map_neg, ← sub_eq_add_neg] at this
      refine hn (h _ hpf fun w hw => ?_).splits
      rw [mem_roots_X_sub_C_pow hw]
      exact ⟨hx.1.le, hx0.le⟩
    · have := (h _ (isPFPolynomial_X_pow n) (hX n)).hasNonnegCoeffs 0
      rwa [basisTransform_X_pow, coeff_zero_eq_eval_zero] at this
  · rintro ⟨hR', hc4, hℓ⟩ p hp hroots
    have hPnn (n : ℕ) : HasNonnegCoeffs (affineOrderTwoRows a b c d ℓ m n) := by
      have hs := affineOrderTwoRows_splits_of_le (ℓ := ℓ) hb hd hm.le hc hR'
        (Splits.X_pow n) (hX n)
      rw [basisTransform_X_pow] at hs
      exact hasNonnegCoeffs_of_splits_of_eval_pos hs fun x hx =>
        (affineOrderTwoRows_eval_pos ha hb hd hm hc4 hℓ hx n).1
    refine IsPFPolynomial.of_realRooted_nonneg (fun j => ?_)
      (affineOrderTwoRows_splits_of_le hb hd hm.le hc hR' hp.splits hroots)
    rw [coeff_basisTransform, Polynomial.sum_def]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (hp.hasNonnegCoeffs n) (hPnn n j)

end RealRooted
