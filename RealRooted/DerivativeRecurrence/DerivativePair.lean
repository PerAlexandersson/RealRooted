module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import RealRooted.Basic.Coefficients
import RealRooted.Interlacing.Residue
import RealRooted.Interlacing.InsertedRoot
import RealRooted.Interlacing.Multiplicity
import RealRooted.Wronskian.PolarLaguerre
import RealRooted.Derivative.Algebra

/-!
# Second-order recurrences with derivatives of both earlier rows

Let `P (n + 2) = a P (n + 1) + φ P' (n + 1) + S (P n)`, where `S` is a first-order operator with
no sign condition.  The induction keeps the statement that `κ φ P' (n + 1) + S (P n)` has the sign
of `-P' (n + 1)` at the roots of `P (n + 1)`, for a constant `κ < 1`.  The remaining part of the
derivative term makes the next row interlace strictly.  At a root of the next row, partial
fractions bound the quotient of its derivative by `P (n + 1)` from below
(`leadingSlope_mul_sq_le_of_eval_mul_derivative_nonpos`), and the inequality
`f' ^ 2 ≤ deg f * (f' ^ 2 - f f'')` bounds the second derivative.  A scalar condition remains
(`splits_of_derivativePair_rec`).  `derivativePair_weight_of_discriminant` and
`derivativePair_weight_of_balance` give polynomial sufficient conditions for it, and
`eval_zero_pos_of_derivativePair_rec` the positivity of the constant terms.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowDerivativePair.lean`).
-/

public section

open Polynomial

namespace RealRooted

/-- A polynomial whose values at the simple roots of `f` have the sign of `-f'` has a quotient
by `f` with derivative at least its leading slope. -/
theorem leadingSlope_mul_sq_le_of_eval_mul_derivative_nonpos {f F : ℝ[X]} (hf : f.Splits)
    (hnd : f.roots.Nodup)
    (hlc : HasPosLeadingCoeff f) (hd : 1 ≤ f.natDegree) (hF : F.natDegree ≤ f.natDegree + 1)
    (hs : ∀ r, f.IsRoot r → F.eval r * f.derivative.eval r ≤ 0) (x : ℝ) :
    F.coeff (f.natDegree + 1) / f.leadingCoeff * f.eval x ^ 2 ≤
      F.derivative.eval x * f.eval x - F.eval x * f.derivative.eval x := by
  have hlc' : f.leadingCoeff ≠ 0 := ne_of_gt hlc
  set s := F.coeff (f.natDegree + 1) / f.leadingCoeff
  set c := (F - C s * X * f).coeff f.natDegree / f.leadingCoeff
  set G := F - (C s * X + C c) * f with hG
  have hfd : f.coeff f.natDegree = f.leadingCoeff := rfl
  have hdeg : G.degree < f.natDegree := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases Nat.lt_or_ge (f.natDegree + 1) m with h | h
    · have h1 : F.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      have h2 : ((C s * X + C c) * f).coeff m = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        refine natDegree_mul_le.trans_lt ?_
        have : (C s * X + C c).natDegree ≤ 1 := by compute_degree
        lia
      rw [hG, coeff_sub, h1, h2, sub_zero]
    · rcases Nat.lt_or_ge f.natDegree m with h' | h'
      · obtain rfl : m = f.natDegree + 1 := by lia
        have h1 : f.coeff (f.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
        rw [hG, coeff_sub, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul,
          h1, hfd]
        simp only [s]
        field_simp
        ring
      · obtain rfl : m = f.natDegree := by lia
        rw [hG, add_mul, ← sub_sub, coeff_sub, coeff_C_mul, hfd]
        simp only [c]
        field_simp
        ring
  have hroot : ∀ r, f.IsRoot r → G.eval r = F.eval r := by
    intro r hr
    simp [hG, hr.eq_zero]
  have hrep := lagInterp_eq_g hf hnd hd hdeg
  have hcross : G.derivative.eval x * f.eval x - G.eval x * f.derivative.eval x =
      ∑ r ∈ f.roots.toFinset,
        -(G.eval r / f.derivative.eval r) * (f /ₘ (X - C r)).eval x ^ 2 := by
    conv_lhs => rw [← hrep]
    simp only [lagInterp, derivative_sum, eval_finsetSum, derivative_mul, derivative_C, zero_mul,
      zero_add, eval_mul, eval_C, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : f.IsRoot r := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
    have hfac : (X - C r) * (f /ₘ (X - C r)) = f := mul_divByMonic_eq_iff_isRoot.mpr hr'
    have h1 : f.eval x = (x - r) * (f /ₘ (X - C r)).eval x := by
      conv_lhs => rw [← hfac]
      simp
    have h2 : f.derivative.eval x = (f /ₘ (X - C r)).eval x +
        (x - r) * (f /ₘ (X - C r)).derivative.eval x := by
      conv_lhs => rw [← hfac]
      simp [derivative_mul]
    rw [h1, h2]
    ring
  have hnonneg : 0 ≤ G.derivative.eval x * f.eval x - G.eval x * f.derivative.eval x := by
    rw [hcross]
    refine Finset.sum_nonneg fun r hr => mul_nonneg ?_ (sq_nonneg _)
    have hr' : f.IsRoot r := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
    rw [hroot r hr']
    have h := hs r hr'
    rw [neg_nonneg]
    rcases eq_or_ne (f.derivative.eval r) 0 with h0 | h0
    · simp [h0]
    · rw [div_eq_mul_inv]
      have : F.eval r * (f.derivative.eval r)⁻¹ =
          F.eval r * f.derivative.eval r * ((f.derivative.eval r)⁻¹) ^ 2 := by field_simp
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  have hsplit : F = G + (C s * X + C c) * f := by rw [hG]; ring
  have hF' : F.eval x = G.eval x + (s * x + c) * f.eval x := by
    conv_lhs => rw [hsplit]
    simp
  have hF'' : F.derivative.eval x =
      G.derivative.eval x + s * f.eval x + (s * x + c) * f.derivative.eval x := by
    conv_lhs => rw [hsplit]
    simp [derivative_mul]
    ring
  rw [hF', hF'']
  nlinarith

/-- Simple negative roots and positive leading coefficient. -/
private structure Good (f : ℝ[X]) (d : ℕ) : Prop where
  natDegree : f.natDegree = d
  lead : HasPosLeadingCoeff f
  splits : f.Splits
  nodup : f.roots.Nodup
  neg : ∀ r, f.IsRoot r → r < 0

/-- One step: `Q = (a₁ X + a₀) W + (1 - κ) X (p - p₁ X) W' + E`, where the values of `E` at
the roots of `W` have the sign of `-W'`. At a root of `Q`, the last estimate bounds `Q' W`. -/
private theorem step {W E Q : ℝ[X]} {d : ℕ} {a₀ a₁ p p₁ κ : ℝ} (hW : Good W d) (hd : 1 ≤ d)
    (hp : 0 < p) (hp₁ : 0 ≤ p₁) (hκ : κ < 1) (hE : E.natDegree ≤ d + 1)
    (hsign : ∀ r, W.IsRoot r → E.eval r * W.derivative.eval r ≤ 0)
    (hQ : Q = (C a₁ * X + C a₀) * W +
      C (1 - κ) * (X * (C p - C p₁ * X)) * W.derivative + E)
    (hdeg : Q.natDegree = d + 1) (hlead : HasPosLeadingCoeff Q) (hzero : 0 < Q.eval 0) :
    Good Q (d + 1) ∧ ∀ x, Q.IsRoot x → 0 < Q.derivative.eval x * W.eval x ∧
      ∀ l, 0 ≤ l → l ≤ 1 →
        (a₁ + E.coeff (d + 1) / W.leadingCoeff - (1 - l) * (1 - κ) * p₁ * d) * W.eval x ^ 2 +
          l * (1 - κ) * ((p - 2 * p₁ * x) * W.eval x * W.derivative.eval x -
            x * (p - p₁ * x) * (W.derivative.eval x ^ 2 -
              W.eval x * W.derivative.derivative.eval x)) ≤
        Q.derivative.eval x * W.eval x := by
  have hd' := hW.natDegree
  have hstrict : ∀ r, W.IsRoot r → Q.eval r * W.derivative.eval r < 0 := by
    intro r hr
    have hr0 := hW.neg r hr
    have hW' : W.derivative.eval r ≠ 0 := by
      refine eval_derivative_ne_zero_of_rootMultiplicity_eq_one hr ?_
      rw [← count_roots]
      exact Multiset.count_eq_one_of_mem hW.nodup ((mem_roots hW.lead.ne_zero).mpr hr)
    have hsq := sq_pos_of_ne_zero hW'
    have hval : Q.eval r * W.derivative.eval r =
        -((1 - κ) * -r * (p - p₁ * r) * W.derivative.eval r ^ 2) +
          E.eval r * W.derivative.eval r := by
      rw [hQ]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, hr.eq_zero]
      ring
    have h1 : 0 < p - p₁ * r := by nlinarith
    have h2 : 0 < (1 - κ) * -r * (p - p₁ * r) * W.derivative.eval r ^ 2 := by
      have : 0 < 1 - κ := by linarith
      have : 0 < -r := by linarith
      positivity
    rw [hval]
    linarith [hsign r hr]
  obtain ⟨hint, hno⟩ := strictInterl_and_no_common_of_eval_mul_derivative_neg hW.splits hW.lead
    hlead (by lia) (by lia) (by lia) hstrict
  have hQnd : Q.roots.Nodup := by
    by_contra h
    obtain ⟨r, h1, h2⟩ := exists_common_root_of_not_nodup hint h
    exact hno r (isRoot_of_mem_roots h2) (isRoot_of_mem_roots h1)
  have hgood : Good Q (d + 1) := by
    refine ⟨hdeg, hlead, hint.2.1.2, hQnd, ?_⟩
    exact StrictInterl.roots_neg_of_eval_zero_pos hint hlead hzero hW.neg
  refine ⟨hgood, fun x hx => ⟨?_, fun l hl hl1 => ?_⟩⟩
  · have hx' : ¬ W.IsRoot x := fun h => hno x h hx
    have := residue_sign_pos hint hlead hW.lead hQnd hW.nodup x
      ((mem_roots hlead.ne_zero).mpr hx) (fun h => hx' (isRoot_of_mem_roots h))
    linarith
  · have hE' := leadingSlope_mul_sq_le_of_eval_mul_derivative_nonpos hW.splits hW.nodup hW.lead
      (by lia) (by rw [hd']; exact hE) hsign x
    rw [hd'] at hE'
    have hR := leadingSlope_mul_sq_le_of_eval_mul_derivative_nonpos
      (F := X * (C p - C p₁ * X) * W.derivative) hW.splits hW.nodup hW.lead (by lia) ?_ ?_ x
    · have hcoeff : (X * (C p - C p₁ * X) * W.derivative).coeff (W.natDegree + 1) =
          -(p₁ * d) * W.leadingCoeff := by
        obtain ⟨e, he⟩ : ∃ e, W.natDegree = e + 1 := ⟨W.natDegree - 1, by lia⟩
        have h1 : W.derivative.coeff (e + 1) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have := natDegree_derivative_le W
          lia
        have h2 : W.derivative.coeff e = W.leadingCoeff * d := by
          rw [coeff_derivative, leadingCoeff, he, ← hd', he]
          push_cast
          ring
        rw [show X * (C p - C p₁ * X) * W.derivative =
          X * (C p * W.derivative) - X * (X * (C p₁ * W.derivative)) by ring, coeff_sub,
          coeff_X_mul, he, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_C_mul, h1, h2]
        ring
      rw [hcoeff, mul_div_assoc, div_self (ne_of_gt hW.lead), mul_one] at hR
      have hQ' : Q.derivative.eval x * W.eval x - Q.eval x * W.derivative.eval x =
          a₁ * W.eval x ^ 2 + (1 - κ) * ((X * (C p - C p₁ * X) * W.derivative).derivative.eval x *
              W.eval x - (X * (C p - C p₁ * X) * W.derivative).eval x * W.derivative.eval x) +
            (E.derivative.eval x * W.eval x - E.eval x * W.derivative.eval x) := by
        rw [hQ]
        simp [derivative_mul]
        ring
      have hform : (X * (C p - C p₁ * X) * W.derivative).derivative.eval x * W.eval x -
          (X * (C p - C p₁ * X) * W.derivative).eval x * W.derivative.eval x =
          (p - 2 * p₁ * x) * W.eval x * W.derivative.eval x - x * (p - p₁ * x) *
            (W.derivative.eval x ^ 2 - W.eval x * W.derivative.derivative.eval x) := by
        simp [derivative_mul]
        ring
      rw [hx.eq_zero, zero_mul, sub_zero] at hQ'
      have hκ' : 0 ≤ (1 - l) * (1 - κ) := mul_nonneg (by linarith) (by linarith)
      have h := mul_le_mul_of_nonneg_left hR hκ'
      rw [hQ']
      rw [hform] at h ⊢
      nlinarith
    · refine natDegree_mul_le.trans ?_
      have h1 : (X * (C p - C p₁ * X)).natDegree ≤ 2 := by compute_degree
      have h2 := natDegree_derivative_le W
      lia
    · intro r hr
      have hr0 := hW.neg r hr
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      have h1 : 0 < p - p₁ * r := by nlinarith
      have h2 : 0 ≤ -r * (p - p₁ * r) * W.derivative.eval r ^ 2 := by
        have : 0 < -r := by linarith
        positivity
      nlinarith

/-- The recurrence `P (n + 2) = (a₁ X + a₀) P (n + 1) + X (p - p₁ X) P' (n + 1) +
(c₁ X + c₀) P n + X (e₁ X + e₀) P' n`. The constant `κ` and the weight `l` split the derivative
term; `l` may depend on the row and on `x`. The scalar condition has to hold for all `x < 0` and
all values `w`, `v`, `T` with `v ^ 2 ≤ (n + 1) T`. -/
theorem splits_of_derivativePair_rec {P : ℕ → ℝ[X]} {a₀ a₁ p p₁ c₀ c₁ e₀ e₁ : ℕ → ℝ} (κ : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ : κ < 1)
    (h0 : ∃ b, 0 < b ∧ P 0 = C b)
    (h1 : ∃ b₀ b₁, 0 < b₀ ∧ 0 < b₁ ∧ P 1 = C b₁ * X + C b₀)
    (hP : ∀ n, P (n + 2) = (C (a₁ n) * X + C (a₀ n)) * P (n + 1) +
      X * (C (p n) - C (p₁ n) * X) * derivative (P (n + 1)) +
      ((C (c₁ n) * X + C (c₀ n)) * P n + X * (C (e₁ n) * X + C (e₀ n)) * derivative (P n)))
    (hp : ∀ n, 0 < p n) (hp₁ : ∀ n, 0 ≤ p₁ n)
    (hlead : ∀ n, 0 < a₁ n - p₁ n * (n + 1))
    (hconst : ∀ n, 0 < (P n).eval 0)
    (hbase : ∀ x, (P 1).IsRoot x → (κ * (x * (p 0 - p₁ 0 * x)) * (P 1).derivative.eval x +
      (c₁ 0 * x + c₀ 0) * (P 0).eval x) * (P 1).derivative.eval x ≤ 0)
    (hstep : ∀ (n : ℕ) (x : ℝ), x < 0 → ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      ∀ w v T : ℝ, v ^ 2 ≤ (n + 1) * T →
      κ * (x * (p (n + 1) - p₁ (n + 1) * x)) *
          ((a₁ n - κ * p₁ n * (n + 1) - (1 - l) * (1 - κ) * p₁ n * (n + 1)) * w ^ 2 +
            l * (1 - κ) * ((p n - 2 * p₁ n * x) * w * v - x * (p n - p₁ n * x) * T)) +
        (c₁ (n + 1) * x + c₀ (n + 1)) * w ^ 2 +
        x * (e₁ (n + 1) * x + e₀ (n + 1)) * w * v ≤ 0)
    (n : ℕ) : (P n).Splits := by
  set S : ℕ → ℝ[X] := fun n => (C (c₁ n) * X + C (c₀ n)) * P n +
    X * (C (e₁ n) * X + C (e₀ n)) * derivative (P n) with hS
  set E : ℕ → ℝ[X] := fun n =>
    C κ * (X * (C (p n) - C (p₁ n) * X)) * derivative (P (n + 1)) + S n with hE
  have hdeg : ∀ n, (P n).natDegree ≤ n ∧ 0 < (P n).coeff n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => obtain ⟨b, hb, h⟩ := h0; rw [h]; simpa using hb
    | one =>
      obtain ⟨b₀, b₁, -, hb, h⟩ := h1
      rw [h]
      refine ⟨by compute_degree, ?_⟩
      simpa [coeff_C] using hb
    | more n ih0 ih1 =>
      have hd0 := natDegree_derivative_le (P n)
      have hd1 := natDegree_derivative_le (P (n + 1))
      have z1 : (P (n + 1)).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      have z2 : (P n).coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      have z3 : (P n).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      constructor
      · rw [hP]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le ?_ ?_)) ((natDegree_add_le _ _).trans (max_le ?_ ?_)))
        · refine natDegree_mul_le.trans ?_
          have : (C (a₁ n) * X + C (a₀ n)).natDegree ≤ 1 := by compute_degree
          lia
        · refine natDegree_mul_le.trans ?_
          have : (X * (C (p n) - C (p₁ n) * X)).natDegree ≤ 2 := by compute_degree
          lia
        · refine natDegree_mul_le.trans ?_
          have : (C (c₁ n) * X + C (c₀ n)).natDegree ≤ 1 := by compute_degree
          lia
        · rcases Nat.eq_zero_or_pos n with rfl | hn
          · have : derivative (P 0) = 0 := by
              obtain ⟨b, -, h⟩ := h0
              simp [h]
            simp [this]
          · refine natDegree_mul_le.trans ?_
            have : (X * (C (e₁ n) * X + C (e₀ n))).natDegree ≤ 2 := by compute_degree
            lia
      · have hc : (P (n + 2)).coeff (n + 2) =
            (a₁ n - p₁ n * (n + 1)) * (P (n + 1)).coeff (n + 1) := by
          rw [hP, show (C (a₁ n) * X + C (a₀ n)) * P (n + 1) +
              X * (C (p n) - C (p₁ n) * X) * derivative (P (n + 1)) +
              ((C (c₁ n) * X + C (c₀ n)) * P n +
                X * (C (e₁ n) * X + C (e₀ n)) * derivative (P n)) =
            X * (C (a₁ n) * P (n + 1)) + C (a₀ n) * P (n + 1) +
              X * (C (p n) * derivative (P (n + 1))) -
              X * (X * (C (p₁ n) * derivative (P (n + 1)))) +
              X * (C (c₁ n) * P n) + C (c₀ n) * P n +
              X * (X * (C (e₁ n) * derivative (P n))) + X * (C (e₀ n) * derivative (P n)) by ring]
          simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, z1, z2, z3]
          push_cast
          ring
        rw [hc]
        exact mul_pos (hlead n) ih1.2
  have hnat : ∀ n, (P n).natDegree = n := fun n =>
    le_antisymm (hdeg n).1 (le_natDegree_of_ne_zero (hdeg n).2.ne')
  have hpos : ∀ n, HasPosLeadingCoeff (P n) := fun n => by
    rw [HasPosLeadingCoeff, leadingCoeff, hnat]
    exact (hdeg n).2
  have hEdeg : ∀ n, (E n).natDegree ≤ n + 2 ∧
      (E n).coeff (n + 2) = -(κ * p₁ n * (n + 1)) * (P (n + 1)).leadingCoeff := by
    intro n
    have hd0 := natDegree_derivative_le (P n)
    have hd1 := natDegree_derivative_le (P (n + 1))
    rw [hnat] at hd0 hd1
    have z2 : (P n).coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hnat]; lia)
    have z3 : (P n).coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hnat]; lia)
    have z1 : (P (n + 1)).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hnat]; lia)
    constructor
    · refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_add_le _ _).trans
        (max_le ?_ ?_)))
      · refine natDegree_mul_le.trans ?_
        have : (C κ * (X * (C (p n) - C (p₁ n) * X))).natDegree ≤ 2 := by compute_degree
        lia
      · refine natDegree_mul_le.trans ?_
        have : (C (c₁ n) * X + C (c₀ n)).natDegree ≤ 1 := by compute_degree
        rw [hnat]
        lia
      · refine natDegree_mul_le.trans ?_
        have : (X * (C (e₁ n) * X + C (e₀ n))).natDegree ≤ 2 := by compute_degree
        lia
    · rw [leadingCoeff, hnat, show E n =
          X * (C (κ * p n) * derivative (P (n + 1))) -
          X * (X * (C (κ * p₁ n) * derivative (P (n + 1)))) +
          X * (C (c₁ n) * P n) + C (c₀ n) * P n +
          X * (X * (C (e₁ n) * derivative (P n))) + X * (C (e₀ n) * derivative (P n)) by
        simp only [hE, hS, C_mul]; ring]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, z1, z2, z3]
      push_cast
      ring
  have hrow : ∀ n, P (n + 2) = (C (a₁ n) * X + C (a₀ n)) * P (n + 1) +
      C (1 - κ) * (X * (C (p n) - C (p₁ n) * X)) * derivative (P (n + 1)) + E n := by
    intro n
    rw [hP]
    simp only [hE, hS, map_sub, C_1]
    ring
  have key : ∀ n, Good (P (n + 1)) (n + 1) ∧ ∀ r, (P (n + 1)).IsRoot r →
      (E n).eval r * (P (n + 1)).derivative.eval r ≤ 0 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨b₀, b₁, hb₀, hb₁, h⟩ := h1
      refine ⟨⟨hnat 1, hpos 1, Splits.of_natDegree_le_one (hnat 1).le, ?_, fun r hr => ?_⟩,
        fun r hr => ?_⟩
      · refine Multiset.nodup_iff_count_le_one.mpr fun a => ?_
        refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (hnat 1).le)
      · rw [h] at hr
        have : b₁ * r + b₀ = 0 := by simpa using hr
        by_contra hr0
        rw [not_lt] at hr0
        nlinarith [mul_nonneg hb₁.le hr0]
      · have hz : derivative (P 0) = 0 := by
          obtain ⟨b, -, h⟩ := h0
          simp [h]
        have := hbase r hr
        simpa [hE, hS, hz] using this
    | succ n ih =>
      obtain ⟨hgood, hsign⟩ := ih
      have hstep' := step hgood (by lia) (hp n) (hp₁ n) hκ
        (by rw [show n + 1 + 1 = n + 2 from rfl]; exact (hEdeg n).1) hsign (hrow n) (hnat (n + 2))
        (hpos _) (by simpa using hconst (n + 2))
      refine ⟨hstep'.1, fun x hx => ?_⟩
      have hx0 := hstep'.1.neg x hx
      obtain ⟨hsgn, hbound⟩ := hstep'.2 x hx
      obtain ⟨l, hl₀, hl, hs⟩ := hstep n x hx0
      have hb := hbound l hl₀ hl
      have hWl : (P (n + 1)).leadingCoeff ≠ 0 := ne_of_gt (hpos _)
      rw [show n + 1 + 1 = n + 2 from rfl, (hEdeg n).2, mul_div_assoc, div_self hWl, mul_one] at hb
      push_cast at hb
      have hT : (P (n + 1)).derivative.eval x ^ 2 ≤ ((n : ℝ) + 1) *
          ((P (n + 1)).derivative.eval x ^ 2 -
            (P (n + 1)).eval x * (P (n + 1)).derivative.derivative.eval x) := by
        have h := derivative_sq_le_natDegree_mul_laguerreForm hgood.splits x
        rw [hnat] at h
        simpa [laguerreForm, sq] using h
      have hs := hs ((P (n + 1)).eval x) ((P (n + 1)).derivative.eval x) _ hT
      have hΦ : κ * (x * (p (n + 1) - p₁ (n + 1) * x)) ≤ 0 := by
        have h1 : 0 < p (n + 1) - p₁ (n + 1) * x := by nlinarith [hp (n + 1), hp₁ (n + 1)]
        exact mul_nonpos_of_nonneg_of_nonpos hκ₀ (mul_nonpos_of_nonpos_of_nonneg hx0.le h1.le)
      have hm := mul_le_mul_of_nonpos_left hb hΦ
      have hEx : (E (n + 1)).eval x * (P (n + 1)).eval x ≤ 0 := by
        have hval : (E (n + 1)).eval x * (P (n + 1)).eval x =
            κ * (x * (p (n + 1) - p₁ (n + 1) * x)) *
              ((P (n + 2)).derivative.eval x * (P (n + 1)).eval x) +
            (c₁ (n + 1) * x + c₀ (n + 1)) * (P (n + 1)).eval x ^ 2 +
            x * (e₁ (n + 1) * x + e₀ (n + 1)) * (P (n + 1)).eval x *
              (P (n + 1)).derivative.eval x := by
          simp [hE, hS]
          ring
        rw [hval]
        refine le_trans ?_ hs
        have : ∀ A B c d : ℝ, A ≤ B → A + c + d ≤ B + c + d := fun A B c d h => by linarith
        refine this _ _ _ _ (hm.trans (le_of_eq ?_))
        ring
      by_contra hcon
      rw [not_le] at hcon
      have hw2 := mul_pos hcon hsgn
      have : (E (n + 1)).eval x * (P (n + 1 + 1)).derivative.eval x *
          ((P (n + 1 + 1)).derivative.eval x * (P (n + 1)).eval x) =
          (E (n + 1)).eval x * (P (n + 1)).eval x * (P (n + 1 + 1)).derivative.eval x ^ 2 := by
        ring
      rw [this] at hw2
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hEx
        (sq_nonneg ((P (n + 1 + 1)).derivative.eval x))]
  match n with
  | 0 => obtain ⟨b, -, h⟩ := h0; rw [h]; exact Splits.C _
  | n + 1 => exact (key n).1.splits

/-- A quadratic form with nonnegative discriminant condition, in the variables of the step. -/
theorem derivativePair_form_nonneg {d A B D u w v T : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hdisc : d * B ^ 2 ≤ 4 * A * D) (hT : v ^ 2 ≤ d * T) :
    0 ≤ A * w ^ 2 + u * B * w * v + u ^ 2 * D * T := by
  have h1 : u ^ 2 * D * v ^ 2 ≤ u ^ 2 * D * (d * T) :=
    mul_le_mul_of_nonneg_left hT (mul_nonneg (sq_nonneg _) hD)
  have h2 : 0 ≤ d * (A * w ^ 2 + u * B * w * v) + u ^ 2 * D * v ^ 2 := by
    rcases hA.eq_or_lt with hz | hpos
    · have hB : B = 0 := by
        have : d * B ^ 2 ≤ 0 := by rw [← hz] at hdisc; linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.mp
          (le_antisymm (nonpos_of_mul_nonpos_right this hd) (sq_nonneg _))
      rw [← hz, hB]
      have : 0 ≤ u ^ 2 * D * v ^ 2 := by positivity
      linarith
    · have h3 : 0 ≤ (2 * d * A * w + d * u * B * v) ^ 2 := sq_nonneg _
      have h4 : d * (u * v) ^ 2 * (d * B ^ 2) ≤ d * (u * v) ^ 2 * (4 * A * D) :=
        mul_le_mul_of_nonneg_left hdisc (by positivity)
      have h5 : 0 ≤ 4 * d * A * (d * (A * w ^ 2 + u * B * w * v) + u ^ 2 * D * v ^ 2) := by
        nlinarith
      exact nonneg_of_mul_nonneg_right h5 (by positivity)
  have h3 : 0 ≤ d * (A * w ^ 2 + u * B * w * v + u ^ 2 * D * T) := by nlinarith
  exact nonneg_of_mul_nonneg_right h3 hd

/-- The scalar condition with a constant weight `l`. All hypotheses are polynomial inequalities
in the row and in `u = -x`. -/
theorem derivativePair_weight_of_discriminant {d κ l p p₁ q q₁ a₁ c₀ c₁ e₀ e₁ x : ℝ} (hd : 0 < d)
    (hl₀ : 0 ≤ l) (hl : l ≤ 1)
    (hA : 0 ≤ -x * (κ * (q + q₁ * -x)) *
      (a₁ - κ * p₁ * d - (1 - l) * (1 - κ) * p₁ * d) + c₁ * -x - c₀)
    (hD : 0 ≤ κ * (q + q₁ * -x) * (l * (1 - κ)) * (p + p₁ * -x))
    (hdisc : d * (κ * (q + q₁ * -x) * (l * (1 - κ)) * (p + 2 * p₁ * -x) + (e₀ - e₁ * -x)) ^ 2 ≤
      4 * (-x * (κ * (q + q₁ * -x)) *
        (a₁ - κ * p₁ * d - (1 - l) * (1 - κ) * p₁ * d) + c₁ * -x - c₀) *
          (κ * (q + q₁ * -x) * (l * (1 - κ)) * (p + p₁ * -x))) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ w v T : ℝ, v ^ 2 ≤ d * T →
      κ * (x * (q - q₁ * x)) * ((a₁ - κ * p₁ * d - (1 - l) * (1 - κ) * p₁ * d) * w ^ 2 +
          l * (1 - κ) * ((p - 2 * p₁ * x) * w * v - x * (p - p₁ * x) * T)) +
        (c₁ * x + c₀) * w ^ 2 + x * (e₁ * x + e₀) * w * v ≤ 0 := by
  refine ⟨l, hl₀, hl, fun w v T hT => ?_⟩
  have h := derivativePair_form_nonneg (u := -x) (w := w) hd hA hD hdisc hT
  linarith

/-- The weight that cancels the mixed term. -/
theorem derivativePair_weight_of_balance {d κ p p₁ q q₁ a₁ c₀ c₁ e₀ e₁ x : ℝ} (hd : 0 < d)
    (hx : x < 0)
    (hκ₀ : 0 < κ) (hκ : κ < 1) (hp : 0 < p) (hp₁ : 0 ≤ p₁) (hq : 0 < q) (hq₁ : 0 ≤ q₁)
    (hlow : 0 ≤ e₁ * -x - e₀)
    (hhigh : e₁ * -x - e₀ ≤ (1 - κ) * κ * (q + q₁ * -x) * (p + 2 * p₁ * -x))
    (hA : 0 ≤ (-x * (κ * (q + q₁ * -x)) * (a₁ - p₁ * d) + c₁ * -x - c₀) * (p + 2 * p₁ * -x) +
      -x * p₁ * d * (e₁ * -x - e₀)) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ w v T : ℝ, v ^ 2 ≤ d * T →
      κ * (x * (q - q₁ * x)) * ((a₁ - κ * p₁ * d - (1 - l) * (1 - κ) * p₁ * d) * w ^ 2 +
          l * (1 - κ) * ((p - 2 * p₁ * x) * w * v - x * (p - p₁ * x) * T)) +
        (c₁ * x + c₀) * w ^ 2 + x * (e₁ * x + e₀) * w * v ≤ 0 := by
  have hu : 0 < -x := by linarith
  have hκ' : 0 < 1 - κ := by linarith
  have hK : 0 < κ * (q + q₁ * -x) := by positivity
  have hR : 0 < p + 2 * p₁ * -x := by positivity
  set K := κ * (q + q₁ * -x) with hKdef
  set R := p + 2 * p₁ * -x with hRdef
  have hden : 0 < (1 - κ) * K * R := by positivity
  have hmain : K * ((e₁ * -x - e₀) / ((1 - κ) * K * R) * (1 - κ)) * R = e₁ * -x - e₀ := by
    field_simp
  refine derivativePair_weight_of_discriminant (l := (e₁ * -x - e₀) / ((1 - κ) * K * R)) hd
    (div_nonneg hlow hden.le) ((div_le_one hden).mpr (by rw [hKdef]; linarith)) ?_ ?_ ?_
  · rw [← hKdef]
    have hval : (-x * K * (a₁ - κ * p₁ * d - (1 - (e₁ * -x - e₀) / ((1 - κ) * K * R)) *
        (1 - κ) * p₁ * d) + c₁ * -x - c₀) * R =
        (-x * K * (a₁ - p₁ * d) + c₁ * -x - c₀) * R +
          -x * p₁ * d * (K * ((e₁ * -x - e₀) / ((1 - κ) * K * R) * (1 - κ)) * R) := by ring
    rw [hmain] at hval
    exact nonneg_of_mul_nonneg_left (by rw [hval]; exact hA) hR
  · rw [← hKdef]
    have h1 : 0 ≤ (e₁ * -x - e₀) / ((1 - κ) * K * R) := div_nonneg hlow hden.le
    have h2 : 0 ≤ p + p₁ * -x := by positivity
    positivity
  · rw [← hKdef, ← hRdef, hmain, show e₁ * -x - e₀ + (e₀ - e₁ * -x) = 0 by ring]
    have h1 : 0 ≤ (e₁ * -x - e₀) / ((1 - κ) * K * R) := div_nonneg hlow hden.le
    have h2 : 0 ≤ p + p₁ * -x := by positivity
    have hA' : 0 ≤ -x * K * (a₁ - κ * p₁ * d - (1 - (e₁ * -x - e₀) / ((1 - κ) * K * R)) *
        (1 - κ) * p₁ * d) + c₁ * -x - c₀ := by
      have hval : (-x * K * (a₁ - κ * p₁ * d - (1 - (e₁ * -x - e₀) / ((1 - κ) * K * R)) *
          (1 - κ) * p₁ * d) + c₁ * -x - c₀) * R =
          (-x * K * (a₁ - p₁ * d) + c₁ * -x - c₀) * R +
            -x * p₁ * d * (K * ((e₁ * -x - e₀) / ((1 - κ) * K * R) * (1 - κ)) * R) := by ring
      rw [hmain] at hval
      exact nonneg_of_mul_nonneg_left (by rw [hval]; exact hA) hR
    rw [zero_pow two_ne_zero, mul_zero]
    positivity

/-- Values at zero stay positive if consecutive values grow at least by a factor `ρ`. -/
theorem eval_zero_pos_of_derivativePair_rec {P : ℕ → ℝ[X]} {a₀ a₁ p p₁ c₀ c₁ e₀ e₁ : ℕ → ℝ}
    (ρ : ℝ) (hρ : 0 < ρ)
    (h0 : 0 < (P 0).eval 0) (h1 : ρ * (P 0).eval 0 ≤ (P 1).eval 0)
    (hP : ∀ n, P (n + 2) = (C (a₁ n) * X + C (a₀ n)) * P (n + 1) +
      X * (C (p n) - C (p₁ n) * X) * derivative (P (n + 1)) +
      ((C (c₁ n) * X + C (c₀ n)) * P n + X * (C (e₁ n) * X + C (e₀ n)) * derivative (P n)))
    (hgrow : ∀ n, ρ ≤ a₀ n ∧ ρ ^ 2 ≤ a₀ n * ρ + c₀ n) (n : ℕ) : 0 < (P n).eval 0 := by
  have key : ∀ n, 0 < (P n).eval 0 ∧ ρ * (P n).eval 0 ≤ (P (n + 1)).eval 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      have hpos : 0 < (P (n + 1)).eval 0 := lt_of_lt_of_le (mul_pos hρ ih.1) ih.2
      refine ⟨hpos, ?_⟩
      have hval : (P (n + 2)).eval 0 = a₀ n * (P (n + 1)).eval 0 + c₀ n * (P n).eval 0 := by
        rw [hP]
        simp
      rw [show n + 1 + 1 = n + 2 from rfl, hval]
      obtain ⟨hg1, hg2⟩ := hgrow n
      nlinarith [mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hg1),
        mul_le_mul_of_nonneg_right hg2 ih.1.le]
  exact (key n).1

end RealRooted
