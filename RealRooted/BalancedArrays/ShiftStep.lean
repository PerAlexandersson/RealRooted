module

public import RealRooted.BalancedArrays.Claims
import Mathlib.Algebra.Polynomial.Splits
import RealRooted.Derivative.Algebra
import RealRooted.Derivative.Interlacing
import RealRooted.Wagner.LeftSum
import RealRooted.WagnerX.AffineFactors
import RealRooted.WagnerX.NonnegativeRoots

/-!
# The column-shift comparison for balanced arrays

For a board `B` satisfying `Board.Good` whose smaller boards satisfy `Board.Claims`, we prove
the `shift` field of `Board.Claims` for `B`: `F_a ⪯ F_{a + e_i}` whenever both are nonzero,
assuming only that the nonzero `F_a` of `B` are real-rooted.

Write `f = F_a`, `g = F_{a + e_i}` and `N = rootCount · x`.

* **Lower bound** `N f ≤ N g` (`Board.rootCount_le_of_shift`). If `U = a i`, the degree of `f`
  is below the trailing degree of `g`. Otherwise write `f = X ^ (a i) * p` with `p`
  nonconstant. Rolle's theorem gives `f ⪯ X ^ (a i) * (X * p') = X f' - a_i f`, which by the
  theta identity is the positive combination `∑_e c_e f_e` over the cells `e` of column `i`.
  Deleting `e` splits `g` into the part omitting `e` and `c_e` times the part using `e`; each
  `f_e` is interlaced by both parts (the `row` and `shift` claims of the smaller boards), hence
  by `g`. So `∑_e c_e f_e ⪯ g`.
* **Upper bound** `N g ≤ N f + 1`. Shift the remaining columns one at a time to reach `a + 1`,
  using the lower bound at each step; `F_{a + 1} = X f` has one more root above `x < 0`. If
  some intermediate offset is infeasible, the degree of `g` is at most the trailing degree
  of `f`.
-/

/-
Skeleton.
1. Root-count helpers: `rootCount_le_natDegree`, `natTrailingDegree_le_rootCount`,
   `StrictInterl.C_mul_right_of_ne_zero`.
2. Level helpers: `le_lowLevel`, `lowLevel_le_add_one`, `highLevel_mono`.
3. Board helpers: `Good.eraseCell`, `Good.shiftRow`, `Good.hasNonnegCoeffs`,
   `shiftRow_withRowWeight_self`.
4. Rolle step: `X_mul_derivative_X_pow_mul`, `strictInterl_X_pow_mul_theta`.
5. Cell step: `strictInterl_poly_eraseCell_shiftRow` (`f_e ⪯ F_b` from the smaller boards).
6. Lower bound `rootCount_le_of_shift`.
7. Target `shift_of_smaller`.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.BalancedArrays

/-! ### Root-count helpers -/

/-- A root count is at most the degree. -/
theorem rootCount_le_natDegree (f : ℝ[X]) (x : ℝ) : rootCount f x ≤ f.natDegree :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_roots' f)

/-- Below `0`, the root count is at least the multiplicity of the root `0`. -/
theorem natTrailingDegree_le_rootCount (f : ℝ[X]) {x : ℝ} (hx : x < 0) :
    f.natTrailingDegree ≤ rootCount f x := by
  classical
  rw [← rootMultiplicity_eq_natTrailingDegree', ← count_roots, rootCount,
    ← Multiset.count_filter_of_pos (p := fun r => x < r) hx]
  exact Multiset.count_le_card _ _

/-- A nonzero scalar multiple of the right polynomial keeps strict interlacing. -/
theorem StrictInterl.C_mul_right_of_ne_zero {f g : ℝ[X]} (h : StrictInterl f g) {c : ℝ}
    (hc : c ≠ 0) : StrictInterl f (C c * g) :=
  strictInterl_of_rootCount_bounds h.1.1 h.1.2 (mul_ne_zero (C_ne_zero.2 hc) h.2.1.1)
    (h.2.1.2.C_mul c) fun x => by
      rw [rootCount_C_mul hc]
      exact rootCount_bounds_of_strictInterl h x

/-! ### Levels -/

variable {ρ κ : Type*} [Fintype κ]

/-- Every offset is at most the lowest level. -/
theorem le_lowLevel (a : κ → ℕ) (i : κ) : a i ≤ lowLevel a :=
  Finset.le_sup (f := a) (mem_univ i)

/-- Raising each offset by at most one raises the lowest level by at most one. -/
theorem lowLevel_le_add_one {b c : κ → ℕ} (h : ∀ j, c j ≤ b j + 1) :
    lowLevel c ≤ lowLevel b + 1 :=
  Finset.sup_le fun j _ => (h j).trans (Nat.add_le_add_right (le_lowLevel b j) 1)

namespace Board

/-- The highest level is monotone in the offsets. -/
theorem highLevel_mono [Nonempty κ] [DecidableEq κ] (B : Board ρ κ) {b c : κ → ℕ}
    (h : ∀ j, b j ≤ c j) : B.highLevel b ≤ B.highLevel c :=
  Finset.le_inf' _ _ fun j _ =>
    (Finset.inf'_le _ (mem_univ j)).trans (Nat.add_le_add_right (h j) _)

/-! ### Good boards -/

variable [DecidableEq ρ] [DecidableEq κ] {B : Board ρ κ}

omit [Fintype κ] in
/-- Erasing a cell keeps a board good. -/
theorem Good.eraseCell (hB : B.Good) (e : ρ × κ) : (B.eraseCell e).Good := by
  obtain ⟨hc, hr, hl⟩ := hB
  exact ⟨hc.eraseCell e, hr.eraseCell e, hl.eraseCell e⟩

omit [Fintype κ] [DecidableEq κ] in
/-- Shifting a row keeps a board good. -/
theorem Good.shiftRow (hB : B.Good) (h : ρ) : (B.shiftRow h).Good := by
  obtain ⟨hc, hr, hl⟩ := hB
  exact ⟨hc.shiftRow h, hr.shiftRow h, hl.shiftRow h⟩

/-- A good board has polynomials with nonnegative coefficients. -/
theorem Good.hasNonnegCoeffs [Fintype ρ] [Nonempty κ] (hB : B.Good) (a : κ → ℕ) :
    HasNonnegCoeffs (B.poly a) := by
  obtain ⟨hc, hr, -⟩ := hB
  exact B.coeff_poly_nonneg (fun e he => (hc e he).le) (fun h s => (hr h s).le) a

omit [Fintype κ] [DecidableEq κ] in
/-- Restoring the original weights of a shifted row gives back the board. -/
@[simp] theorem shiftRow_withRowWeight_self (B : Board ρ κ) (h : ρ) :
    (B.shiftRow h).withRowWeight h (B.rowWeight h) = B := by
  ext <;> simp [withRowWeight, shiftRow]

end Board

/-! ### The Rolle step -/

/-- The Euler operator shifted by `n` on `X ^ n * p`. -/
theorem X_mul_derivative_X_pow_mul (n : ℕ) (p : ℝ[X]) :
    X * derivative (X ^ n * p) - C (n : ℝ) * (X ^ n * p) = X ^ n * (X * derivative p) := by
  rw [derivative_mul, derivative_X_pow]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

/-- **Rolle step.** If `X ^ n * p` is real-rooted with nonnegative coefficients and `p` is
nonconstant, then `X ^ n * p ⪯ X (X ^ n p)' - n X ^ n p`. -/
theorem strictInterl_X_pow_mul_theta {n : ℕ} {p : ℝ[X]} (hps : p.Splits)
    (hpnn : HasNonnegCoeffs p) (hdeg : p.natDegree ≠ 0) :
    StrictInterl (X ^ n * p) (X * derivative (X ^ n * p) - C (n : ℝ) * (X ^ n * p)) := by
  rw [X_mul_derivative_X_pow_mul]
  have h1 : StrictInterl (derivative p) p :=
    (derivative_interlaces_of_natDegree_ne_zero hps hdeg).toStrictInterl
  exact (strictInterl_mul_X_of_strictInterl_of_nonneg h1 hpnn.derivative hpnn).mul_common_factor
    (pow_ne_zero n X_ne_zero) (Splits.X_pow n)

namespace Board

variable [Fintype ρ] [DecidableEq ρ] [DecidableEq κ]

/-! ### The cell step -/

/-- **Cell step.** For an allowed cell `e = (h, j)` of a good board whose smaller boards
satisfy the claims, the part of `F_b` using `e` (without its weight) is interlaced by `F_b`:
deleting `e` splits `F_b` into the part omitting `e`, compared by the `row` claim (the row
weights `w (s + 1)` versus `w s`), and `c_e` times the part using `e`, compared by the `shift`
claim. -/
theorem strictInterl_poly_eraseCell_shiftRow [Nonempty κ] (B : Board ρ κ) (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims) {e : ρ × κ}
    (he : e ∈ B.cells) (b : κ → ℕ) (hfe : ((B.eraseCell e).shiftRow e.1).poly b ≠ 0) :
    StrictInterl (((B.eraseCell e).shiftRow e.1).poly b) (B.poly b) := by
  obtain ⟨hc, hr, hl⟩ := id hB
  set E := B.eraseCell e with hEdef
  set P := E.shiftRow e.1 with hPdef
  have hE : E.Good := hB.eraseCell e
  have hP : P.Good := hE.shiftRow e.1
  have hcard : #P.cells < #B.cells := B.card_eraseCell_lt he
  have hclaims := ih P hP hcard
  have hratio : RatioMono (P.rowWeight e.1) (B.rowWeight e.1) := fun i j hij => by
    simpa [hPdef, hEdef] using hl e.1 i j hij
  have hrow : StrictInterl (P.poly b) (E.poly b) := by
    have := hclaims.row b e.1 (B.rowWeight e.1) (hr e.1) (fun i j hij => hl e.1 i j hij)
      hratio hfe
    have hPE : P.withRowWeight e.1 (B.rowWeight e.1) = E := E.shiftRow_withRowWeight_self e.1
    rwa [hPE] at this
  rw [B.poly_cell_deletion he b]
  by_cases hz : P.poly (b + Pi.single e.2 1) = 0
  · rw [hz, mul_zero, add_zero]
    exact hrow
  · have hshift := StrictInterl.C_mul_right_of_ne_zero (hclaims.shift b e.2 hfe hz)
      (hc e he).ne'
    exact hrow.add_of_left hshift ((hE.hasNonnegCoeffs b).pos_leadingCoeff hrow.2.1.1)
      (hasPosLeadingCoeff_C_mul (hc e he)
        ((hP.hasNonnegCoeffs _).pos_leadingCoeff hz))

/-! ### The lower bound -/

/-- **Lower bound for the column shift.** On a good board whose smaller boards satisfy the
claims and whose nonzero polynomials are real-rooted, `rootCount F_a x ≤ rootCount F_{a+e_i} x`
whenever both polynomials are nonzero. -/
theorem rootCount_le_of_shift [Nonempty κ] (B : Board ρ κ) (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims)
    (hsplit : ∀ a, B.poly a ≠ 0 → (B.poly a).Splits) (a : κ → ℕ) (i : κ)
    (hf : B.poly a ≠ 0) (hg : B.poly (a + Pi.single i 1) ≠ 0) (x : ℝ) :
    rootCount (B.poly a) x ≤ rootCount (B.poly (a + Pi.single i 1)) x := by
  obtain ⟨hc, hr, -⟩ := id hB
  have hLU := (poly_ne_zero_iff hc hr a).1 hf
  rcases le_or_gt 0 x with hx | hx
  · rw [rootCount_eq_zero_of_hasNonnegCoeffs (hB.hasNonnegCoeffs a) hx]
    exact Nat.zero_le _
  rcases le_or_gt (B.highLevel a) (a i) with hdeg | hdeg
  · -- `f` has degree `a i`, below the trailing degree of `g`.
    have h1 := rootCount_le_natDegree (B.poly a) x
    have h2 := natTrailingDegree_le_rootCount (B.poly (a + Pi.single i 1)) hx
    rw [natDegree_poly hc hr hLU] at h1
    rw [natTrailingDegree_poly hc hr ((poly_ne_zero_iff hc hr _).1 hg)] at h2
    have h3 := le_lowLevel (a + Pi.single i 1) i
    simp only [Pi.add_apply, Pi.single_eq_same] at h3
    lia
  -- Write `f = X ^ (a i) * p` with `p` nonconstant.
  have hdvd : X ^ a i ∣ B.poly a := X_pow_dvd_iff.2 fun d hd =>
    (coeff_poly_eq_zero_iff hc hr a d).2 fun h => by have := le_lowLevel a i; lia
  obtain ⟨p, hfp⟩ := hdvd
  have hfnn := hB.hasNonnegCoeffs a
  have hpnn : HasNonnegCoeffs p := fun k => by
    have := hfnn (k + a i)
    rwa [hfp, coeff_X_pow_mul] at this
  have hps : p.Splits := (hsplit a hf).of_dvd hf ⟨X ^ a i, by rw [hfp, mul_comm]⟩
  have hpdeg : p.natDegree ≠ 0 := fun h0 => by
    have h1 : (B.poly a).natDegree ≤ a i := by
      rw [hfp]
      exact natDegree_mul_le.trans (by simp [h0])
    rw [natDegree_poly hc hr hLU] at h1
    lia
  -- Rolle: `f ⪯ X f' - a_i f`.
  have hθ := strictInterl_X_pow_mul_theta (n := a i) hps hpnn hpdeg
  rw [← hfp] at hθ
  -- Theta identity and the cell step: `X f' - a_i f ⪯ g`.
  have hθg : StrictInterl (X * derivative (B.poly a) - C (a i : ℝ) * B.poly a)
      (B.poly (a + Pi.single i 1)) := by
    have hS := hθ.2.1.1
    rw [B.theta_identity a i] at hS ⊢
    refine (strictInterl_sum_of_strictInterl_right (B.colCells i) (fun e he => hc e
      (mem_filter.1 he).1) (fun e he hfe => ?_) hS).1
    obtain ⟨heB, rfl⟩ := mem_filter.1 he
    exact ⟨B.strictInterl_poly_eraseCell_shiftRow hB ih heB _ hfe,
      ((hB.eraseCell e).shiftRow e.1).hasNonnegCoeffs _ |>.pos_leadingCoeff hfe⟩
  exact (rootCount_bounds_of_strictInterl hθ x).1.trans (rootCount_bounds_of_strictInterl hθg x).1

/-! ### The column-shift comparison -/

/-- **Column shift.** On a good board whose smaller boards satisfy the claims and whose
nonzero polynomials are real-rooted, `F_a ⪯ F_{a + e_i}` whenever both are nonzero. This is
the `shift` field of `Board.Claims`. -/
theorem shift_of_smaller [Nonempty κ] (B : Board ρ κ) (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims)
    (hsplit : ∀ a, B.poly a ≠ 0 → (B.poly a).Splits) :
    ∀ a i, B.poly a ≠ 0 → B.poly (a + Pi.single i 1) ≠ 0 →
      StrictInterl (B.poly a) (B.poly (a + Pi.single i 1)) := by
  intro a i hf hg
  have hlow := B.rootCount_le_of_shift hB ih hsplit
  obtain ⟨hc, hr, -⟩ := id hB
  have hLU := (poly_ne_zero_iff hc hr a).1 hf
  refine (strictInterl_iff_rootCount_bounds hf (hsplit a hf) hg (hsplit _ hg)).2 fun x =>
    ⟨hlow a i hf hg x, ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [rootCount_eq_zero_of_hasNonnegCoeffs (hB.hasNonnegCoeffs _) hx]
    exact Nat.zero_le _
  rcases le_or_gt (B.highLevel (a + Pi.single i 1)) (lowLevel a) with hdeg | hdeg
  · -- The degree of `g` is at most the trailing degree of `f`.
    have h1 := rootCount_le_natDegree (B.poly (a + Pi.single i 1)) x
    have h2 := natTrailingDegree_le_rootCount (B.poly a) hx
    rw [natDegree_poly hc hr ((poly_ne_zero_iff hc hr _).1 hg)] at h1
    rw [natTrailingDegree_poly hc hr hLU] at h2
    lia
  -- Shift the remaining columns one at a time.
  let c : Finset κ → κ → ℕ := fun T j => a j + if j = i ∨ j ∈ T then 1 else 0
  have hc0 : c ∅ = a + Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [c]
    · simp [c, hj]
  have hcne : ∀ T, B.poly (c T) ≠ 0 := fun T => by
    rw [poly_ne_zero_iff hc hr]
    have h1 : lowLevel (c T) ≤ lowLevel a + 1 := lowLevel_le_add_one fun j => by
      simp only [c]
      split_ifs <;> lia
    have h2 : B.highLevel (a + Pi.single i 1) ≤ B.highLevel (c T) := B.highLevel_mono fun j => by
      by_cases hj : j = i
      · subst hj
        simp [c]
      · simp [c, hj]
    lia
  have key : ∀ T, rootCount (B.poly (a + Pi.single i 1)) x ≤ rootCount (B.poly (c T)) x := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [hc0]
    | insert j T hjT IH =>
      by_cases hji : j = i
      · have : c (insert j T) = c T := by
          funext k
          subst hji
          by_cases hk : k = j <;> simp [c, hk]
        rwa [this]
      · have : c (insert j T) = c T + Pi.single j 1 := by
          funext k
          by_cases hk : k = j
          · subst hk
            simp [c, hji, hjT]
          · simp [c, hk]
        rw [this]
        exact IH.trans (hlow (c T) j (hcne T) (this ▸ hcne _) x)
  have hcu : c univ = a + 1 := by
    funext j
    simp [c]
  have := key univ
  rwa [hcu, B.poly_add_one, rootCount_X_mul hf hx] at this

end Board

end RealRooted.BalancedArrays
