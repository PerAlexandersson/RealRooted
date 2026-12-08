module

public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.RootDistance
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaDiameter
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.MinMax
import Mathlib.Tactic

/-!
# Parameter and degree bounds for the sharp generalized diamond diameter

We package the already proved sharp diameter and bound its normalized parameter and
largest factor degree. These finite inequalities are the algebraic part of Theorem 4
of the unpublished root-distribution note in RealRooted #2370, equations (9)--(10).
Zero-degree factors may be retained; the total degree must be positive.
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- The sharp normalized ordered-root diameter for a prescribed list of factor degrees. -/
def betaDegreeDiameter (β : ℝ) (ds : List ℕ) : ℝ :=
  ((ds.sum : ℝ) * (β - 1) + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum) /
    (ds.sum * (β + ds.sum - 1))

private theorem degree_square_sum_bounds (ds : List ℕ) :
    (ds.sum : ℝ) ≤ (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum ∧
      (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum ≤ (ds.sum : ℝ) ^ 2 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      by_cases hz : d = 0
      · simp [hz]
      · have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hz
        nlinarith
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    constructor
    · linarith [ih.1]
    · nlinarith [ih.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
        (Nat.cast_nonneg (α := ℝ) ds.sum)]

private theorem degree_square_sum_le (ds : List ℕ) {D : ℕ}
    (hD : ∀ d ∈ ds, d ≤ D) :
    (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum ≤ (D : ℝ) * ds.sum := by
  calc
    _ ≤ (ds.map fun d : ℕ => (D : ℝ) * d).sum := by
      apply List.sum_le_sum
      intro d hd
      have h : (d : ℝ) ≤ D := by exact_mod_cast hD d hd
      nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]
    _ = _ := by rw [List.sum_map_mul_left, ← Nat.cast_list_sum]

private theorem diameter_den_pos {β : ℝ} (hβ : 0 < β) {ds : List ℕ}
    (hN : ds.sum ≠ 0) : 0 < β + ds.sum - 1 := by
  have : (1 : ℝ) ≤ ds.sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  linarith

/-- The degree-list diameter is nonnegative, including at arbitrarily small parameters. -/
theorem betaDegreeDiameter_nonneg {β : ℝ} (hβ : 0 < β) {ds : List ℕ}
    (hN : ds.sum ≠ 0) : 0 ≤ betaDegreeDiameter β ds := by
  apply div_nonneg _ (le_of_lt (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hN)
    (diameter_den_pos hβ hN)))
  nlinarith [(degree_square_sum_bounds ds).1,
    mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) ds.sum)]

/-- All normalized product distances satisfy the sharp degree-list diameter bound. -/
theorem rootDistance_betaProductList_le_betaDegreeDiameter {β : ℝ} (hβ : 0 < β)
    {fs hs : List ℝ[X]} {ds : List ℕ} (hfdeg : fs.map natDegree = ds)
    (hhdeg : hs.map natDegree = ds)
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : ∀ h ∈ hs, IsRealRootedIn (Icc (-1 : ℝ) 0) h) (hN : ds.sum ≠ 0) :
    rootDistance (betaProductList β fs) (betaProductList β hs) / ds.sum ≤
      betaDegreeDiameter β ds :=
  rootDistance_betaProductList_div_le hβ hfdeg hhdeg hf hh hN

/-- The normalized form of the sharp diameter, with `b = β / N` and `q = ∑ dᵢ² / N²`. -/
theorem betaDegreeDiameter_eq_normalized {β : ℝ} {ds : List ℕ} (hN : ds.sum ≠ 0) :
    betaDegreeDiameter β ds =
      (β / ds.sum + (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 -
        1 / ds.sum) / (1 + β / ds.sum - 1 / ds.sum) := by
  have hn : (ds.sum : ℝ) ≠ 0 := by exact_mod_cast hN
  unfold betaDegreeDiameter
  field_simp
  ring

/-- A bound on each factor degree gives the uniform finite error `(β + D - 1)/(β + N - 1)`. -/
theorem betaDegreeDiameter_le {β : ℝ} (hβ : 0 < β) {ds : List ℕ} {D : ℕ}
    (hN : ds.sum ≠ 0) (hD : ∀ d ∈ ds, d ≤ D) :
    betaDegreeDiameter β ds ≤ (β + D - 1) / (β + ds.sum - 1) := by
  have hn : (0 : ℝ) < ds.sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hd := diameter_den_pos hβ hN
  unfold betaDegreeDiameter
  rw [div_le_div_iff₀ (mul_pos hn hd) hd]
  nlinarith [mul_le_mul_of_nonneg_right (degree_square_sum_le ds hD) hd.le]

/-- The normalized squared degrees are bounded by the diameter plus the inverse total degree. -/
theorem sum_sq_div_le_betaDegreeDiameter {β : ℝ} (hβ : 0 < β) {ds : List ℕ}
    (hN : ds.sum ≠ 0) :
    (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 ≤
      betaDegreeDiameter β ds + 1 / ds.sum := by
  have hn : (0 : ℝ) < ds.sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hb : 0 ≤ β / ds.sum := (div_pos hβ hn).le
  have he : 0 ≤ 1 / (ds.sum : ℝ) := by positivity
  have hq : (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hn)).mpr (degree_square_sum_bounds ds).2
  have hqe : 1 / (ds.sum : ℝ) ≤
      (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hn (sq_pos_of_pos hn)]
    nlinarith [mul_le_mul_of_nonneg_left (degree_square_sum_bounds ds).1 hn.le]
  have hd : 0 < 1 + β / ds.sum - 1 / ds.sum := by
    have := div_pos (diameter_den_pos hβ hN) hn
    simpa only [add_div, sub_div, div_self hn.ne', add_comm β] using this
  rw [betaDegreeDiameter_eq_normalized hN, ← sub_le_iff_le_add, le_div_iff₀ hd]
  nlinarith [mul_nonneg hb (show 0 ≤ 1 -
      (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 + 1 / ds.sum by linarith),
    mul_nonneg he (sub_nonneg.mpr hqe)]

/-- If the diameter is smaller than one, it quantitatively controls the normalized parameter. -/
theorem div_total_le_betaDegreeDiameter {β : ℝ} (hβ : 0 < β) {ds : List ℕ}
    (hN : ds.sum ≠ 0) (hδ : betaDegreeDiameter β ds < 1) :
    β / ds.sum ≤ (betaDegreeDiameter β ds + 1 / ds.sum) /
      (1 - betaDegreeDiameter β ds) := by
  have hn : (0 : ℝ) < ds.sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hd : 0 < 1 + β / ds.sum - 1 / ds.sum := by
    have := div_pos (diameter_den_pos hβ hN) hn
    simpa only [add_div, sub_div, div_self hn.ne', add_comm β] using this
  have he := (eq_div_iff hd.ne').mp (betaDegreeDiameter_eq_normalized (β := β) hN)
  have hq : 0 ≤ (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 := by
    apply div_nonneg _ (sq_nonneg _)
    exact List.sum_nonneg (fun d hd => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
      positivity)
  rw [le_div_iff₀ (sub_pos.mpr hδ)]
  nlinarith [mul_nonneg (betaDegreeDiameter_nonneg hβ hN)
    (show 0 ≤ 1 / (ds.sum : ℝ) by positivity)]

/-- Every factor degree is small when the sharp diameter is small,
with an explicit squared bound. -/
theorem sq_div_total_le_betaDegreeDiameter {β : ℝ} (hβ : 0 < β) {ds : List ℕ}
    {D : ℕ} (hN : ds.sum ≠ 0) (hD : D ∈ ds) :
    ((D : ℝ) / ds.sum) ^ 2 ≤ betaDegreeDiameter β ds + 1 / ds.sum := by
  apply le_trans _ (sum_sq_div_le_betaDegreeDiameter hβ hN)
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact List.single_le_sum (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
    _ (List.mem_map.mpr ⟨D, hD, rfl⟩)

/-- The sum-of-squares ratio is at most the largest factor degree divided by the total. -/
theorem sum_sq_div_le_max_div {ds : List ℕ} (hN : ds.sum ≠ 0) :
    (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 ≤
      ((ds.foldr max 0 : ℕ) : ℝ) / ds.sum := by
  have hn : (0 : ℝ) < ds.sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hb := degree_square_sum_le ds (fun d hd => List.le_max_of_le hd le_rfl)
  change (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum ≤
    ((ds.foldr max 0 : ℕ) : ℝ) * ds.sum at hb
  rw [div_le_div_iff₀ (sq_pos_of_pos hn) hn]
  nlinarith [mul_le_mul_of_nonneg_right hb hn.le]

/-- The square of the largest-degree ratio is at most the sum-of-squares ratio. -/
theorem sq_max_div_le_sum_sq_div (ds : List ℕ) :
    (((ds.foldr max 0 : ℕ) : ℝ) / ds.sum) ^ 2 ≤
      (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum / (ds.sum : ℝ) ^ 2 := by
  have hb : ((ds.foldr max 0 : ℕ) : ℝ) ^ 2 ≤
      (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rcases le_total d (ds.foldr max 0) with h | h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg (d : ℝ)]
      · rw [max_eq_left h]
        have hs : 0 ≤ (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum := by
          exact List.sum_nonneg (fun x hx => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            positivity)
        linarith
  rw [div_pow]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

end RealRooted
