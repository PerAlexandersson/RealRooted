/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.FieldTheory.Separable
public import RealRooted.Basic.ProperPosition
import RealRooted.Bezoutian.RootEvaluation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simple negative roots and strict root interlacing

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted

open Finset _root_.Polynomial

/-- Stronger simple strictly negative real-rootedness: positive leading coefficient and
    `P.natDegree` strictly increasing negative real roots. -/
def HasSimpleNegativeRoots (P : Polynomial ℝ) : Prop :=
  0 < P.leadingCoeff ∧
  ∃ r : Fin P.natDegree → ℝ,
    StrictMono r ∧ ∀ i : Fin P.natDegree, r i < 0 ∧ P.eval (r i) = 0

/-- Strict consecutive interlacing `f ≺_strict g` (Wagner `[Wag92]` / Alexandersson convention):
    both polynomials have positive leading coefficients and simple real roots, and either:
    - `deg g = deg f + 1` with `rg(0) < rf(0) < rg(1) < … < rf(d-1) < rg(d)`, or
    - `deg g = deg f` with `rf(0) < rg(0) < rf(1) < … < rf(d-1) < rg(d-1)`. -/
def StrictInterlaces (f g : Polynomial ℝ) : Prop :=
  0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
  ∃ (rf : Fin f.natDegree → ℝ) (rg : Fin g.natDegree → ℝ),
    StrictMono rf ∧ StrictMono rg ∧
    (∀ i : Fin f.natDegree, f.eval (rf i) = 0) ∧
    (∀ j : Fin g.natDegree, g.eval (rg j) = 0) ∧
    ((∃ h : g.natDegree = f.natDegree + 1,
        (∀ i : Fin f.natDegree, rg (i.castSucc.cast h.symm) < rf i) ∧
        (∀ i : Fin f.natDegree, rf i < rg (i.succ.cast h.symm))) ∨
     (∃ h : g.natDegree = f.natDegree,
        (∀ i : Fin f.natDegree, rf i < rg (i.cast h.symm)) ∧
        (∀ (i j : Fin f.natDegree), i.val + 1 = j.val → rg (i.cast h.symm) < rf j)))


theorem finset_prod_X_sub_C_dvd_of_roots {P : Polynomial ℝ} {s : Finset ℝ}
    (hs : ∀ r ∈ s, P.eval r = 0) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) with ⟨Q, hQ⟩
    have hPa : P.eval a = 0 := hs a (Finset.mem_insert_self a t)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hPa
    have hprod_ne : (∏ r ∈ t, (Polynomial.X - Polynomial.C r).eval a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq => ha (heq ▸ hr)
    rcases Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hPa).resolve_left hprod_ne) with ⟨R, hR⟩
    exact ⟨R, by rw [hQ, hR]; ring⟩

/-- Simple negative roots imply nonzero real splitting. -/
theorem HasSimpleNegativeRoots.isRealRooted {P : Polynomial ℝ}
    (h : HasSimpleNegativeRoots P) : P ≠ 0 ∧ P.Splits := by
  have hP : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp h.1.ne'
  obtain ⟨r, hr, hroots⟩ := h.2
  have hfactor := Polynomial.splits_eq_C_mul_prod hP rfl r (fun i ↦ (hroots i).2)
    hr.injective
  refine ⟨hP, ?_⟩
  rw [hfactor]
  exact Polynomial.Splits.mul (Polynomial.Splits.C _)
    (Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (r i))

/-- Simple negative roots give a separable polynomial. -/
theorem HasSimpleNegativeRoots.separable {P : Polynomial ℝ}
    (h : HasSimpleNegativeRoots P) : P.Separable := by
  obtain ⟨hlc, r, hr, hroots⟩ := h
  have hP : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  rw [Polynomial.splits_eq_C_mul_prod hP rfl r (fun i ↦ (hroots i).2) hr.injective]
  exact Polynomial.Separable.unit_mul
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc.ne'))
    (Polynomial.separable_prod_X_sub_C_iff.2 hr.injective)

/-- Every root is among the degree-sized list of strictly negative roots. -/
theorem HasSimpleNegativeRoots.root_neg {P : Polynomial ℝ}
    (h : HasSimpleNegativeRoots P) {x : ℝ} (hx : P.eval x = 0) : x < 0 := by
  have hP : P ≠ 0 := h.isRealRooted.1
  obtain ⟨r, hr, hroots⟩ := h.2
  rw [Polynomial.splits_eq_C_mul_prod hP rfl r (fun i ↦ (hroots i).2) hr.injective,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hx
  have hz : ∏ i : Fin P.natDegree, (X - C (r i)).eval x = 0 :=
    (mul_eq_zero.mp hx).resolve_left h.1.ne'
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  have heq : x = r i := by simpa only [Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] using hi
  rw [heq]
  exact (hroots i).1

/-- A constant with positive leading coefficient has an empty root list. -/
theorem HasSimpleNegativeRoots.of_natDegree_eq_zero {P : Polynomial ℝ}
    (hlc : 0 < P.leadingCoeff) (hd : P.natDegree = 0) : HasSimpleNegativeRoots P := by
  refine ⟨hlc, ?_⟩
  rw [hd]
  exact ⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Opposite nonzero endpoint signs bracket a real root in the open interval. -/
theorem exists_root_Ioo_of_sign_change {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, P.eval c = 0 := by
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  by_cases ha : P.eval a < 0
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, by nlinarith⟩
  · have ha' : 0 < P.eval a := by
      rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
      · exact h
      · exfalso; rw [← h, zero_mul] at hsign; exact lt_irrefl 0 hsign
    exact intermediate_value_Ioo' hab.le hcont ⟨by nlinarith, ha'⟩

theorem exists_neg_eval_sign_of_leadingCoeff {P : Polynomial ℝ} (hlc : 0 < P.leadingCoeff)
    (B : ℝ) : ∃ M < B, 0 < (-1 : ℝ) ^ P.natDegree * P.eval M := by
  set d := P.natDegree
  set S : ℝ := ∑ k ∈ Finset.range d, |P.coeff k|
  set R : ℝ := max (max 1 (-B + 1)) (2 * S / P.leadingCoeff + 1)
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRB : -B + 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRS : 2 * S / P.leadingCoeff + 1 ≤ R := le_max_right _ _
  refine ⟨-R, by linarith, ?_⟩
  have heval : P.eval (-R) = P.leadingCoeff * (-R) ^ d +
      ∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.coeff_natDegree]
  rw [heval, mul_add]
  have hlead : (-1 : ℝ) ^ d * (P.leadingCoeff * (-R) ^ d) = P.leadingCoeff * R ^ d := by
    have : (-1 : ℝ) ^ d * (-R) ^ d = R ^ d := by rw [← mul_pow]; simp
    calc (-1 : ℝ) ^ d * (P.leadingCoeff * (-R) ^ d)
        = P.leadingCoeff * ((-1 : ℝ) ^ d * (-R) ^ d) := by ring
      _ = P.leadingCoeff * R ^ d := by rw [this]
  rw [hlead]
  by_cases hd : d = 0
  · simp [hd, hlc]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hrem : |(-1 : ℝ) ^ d * ∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k| ≤ S * R ^ (d - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k|
          ≤ ∑ k ∈ Finset.range d, |P.coeff k * (-R) ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, |P.coeff k| * R ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (show 0 ≤ R by linarith)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hR1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
              (abs_nonneg _)
        _ = S * R ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hrem_ge : -(S * R ^ (d - 1)) ≤ (-1 : ℝ) ^ d * ∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k :=
      neg_le_of_abs_le hrem
    have hRpow : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
    have hRpos : 0 < R ^ (d - 1) := pow_pos (by linarith) _
    have hdom : S < P.leadingCoeff * R := by
      have h1 : 2 * S / P.leadingCoeff < R := by linarith
      have h2 : 2 * S < R * P.leadingCoeff := (div_lt_iff₀ hlc).mp h1
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
      linarith
    rw [hRpow]; nlinarith

/-- Unified strict interlacing & simple-negative-root criterion:
    if `f` has simple negative roots `rf`, `0 < g.leadingCoeff`, `0 < g.eval 0`,
    `g.natDegree ∈ {f.natDegree, f.natDegree + 1}`, and `(-1)^{d_f - i} g(rf_i) > 0` for every
    `i : Fin d_f`, then both `HasSimpleNegativeRoots g` and `StrictInterlaces f g` hold. -/
theorem strictInterlaces_and_simpleNeg_of_root_signs {f g : Polynomial ℝ}
    (hf : HasSimpleNegativeRoots f) (hglc : 0 < g.leadingCoeff) (hg0 : 0 < g.eval 0)
    (hdeg : g.natDegree = f.natDegree + 1 ∨ g.natDegree = f.natDegree)
    (hsigns : ∀ rf : Fin f.natDegree → ℝ, StrictMono rf → (∀ i, f.eval (rf i) = 0) →
      ∀ i : Fin f.natDegree, 0 < (-1 : ℝ) ^ (f.natDegree - i.val) * g.eval (rf i)) :
    HasSimpleNegativeRoots g ∧ StrictInterlaces f g := by
  rcases hf with ⟨hflc, rf, hrf_mono, hrf_prop⟩
  have hrf_root : ∀ i, f.eval (rf i) = 0 := fun i => (hrf_prop i).2
  have hs := hsigns rf hrf_mono hrf_root
  have hmid : ∀ (i : Fin f.natDegree), (hi : i.val + 1 < f.natDegree) →
      ∃ c ∈ Set.Ioo (rf i) (rf ⟨i.val + 1, hi⟩), g.eval c = 0 := by
    intro i hi
    refine exists_root_Ioo_of_sign_change (hrf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))) ?_
    have h1 := hs i
    have h2 := hs ⟨i.val + 1, hi⟩
    have hexp : f.natDegree - i.val = (f.natDegree - (i.val + 1)) + 1 := by lia
    rw [hexp, pow_succ] at h1
    have hprod := mul_pos h1 h2
    have hsq : ((-1 : ℝ) ^ (f.natDegree - (i.val + 1))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith
  have hright : (hd : 0 < f.natDegree) →
      ∃ c ∈ Set.Ioo (rf ⟨f.natDegree - 1, by lia⟩) 0, g.eval c = 0 := by
    intro hd
    refine exists_root_Ioo_of_sign_change (hrf_prop ⟨f.natDegree - 1, by lia⟩).1 ?_
    have h1 := hs ⟨f.natDegree - 1, by lia⟩
    have hexp : f.natDegree - (f.natDegree - 1) = 1 := by lia
    rw [hexp, pow_one] at h1
    nlinarith
  rcases hdeg with hd_succ | hd_eq
  · have hleft_pt : ∃ c : ℝ, c < 0 ∧ (∀ i : Fin f.natDegree, c < rf i) ∧ g.eval c = 0 := by
      by_cases hdf0 : f.natDegree = 0
      · rcases exists_neg_eval_sign_of_leadingCoeff hglc 0 with ⟨M, hM0, hMsign⟩
        rw [hd_succ, hdf0, zero_add, pow_one] at hMsign
        rcases exists_root_Ioo_of_sign_change hM0 (by nlinarith) with ⟨c, hc, hgc⟩
        exact ⟨c, hc.2, fun i => by have := i.isLt; lia, hgc⟩
      · have hd0 : 0 < f.natDegree := Nat.pos_of_ne_zero hdf0
        rcases exists_neg_eval_sign_of_leadingCoeff hglc (rf ⟨0, hd0⟩) with ⟨M, hM, hMsign⟩
        rw [hd_succ, pow_succ] at hMsign
        have h0 := hs ⟨0, hd0⟩
        simp only [Nat.sub_zero] at h0
        have hsq : ((-1 : ℝ) ^ f.natDegree) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hprod : g.eval M * g.eval (rf ⟨0, hd0⟩) < 0 := by
          have := mul_pos hMsign h0; nlinarith
        rcases exists_root_Ioo_of_sign_change hM hprod with ⟨c, hc, hgc⟩
        refine ⟨c, lt_trans hc.2 (hrf_prop ⟨0, hd0⟩).1, fun i => ?_, hgc⟩
        rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi0
        · have : i = ⟨0, hd0⟩ := Fin.ext hi0.symm
          rw [this]; exact hc.2
        · exact lt_trans hc.2 (hrf_mono (Fin.mk_lt_mk.mpr hi0))
    choose c0 hc0_neg hc0_lt hgc0 using hleft_pt
    let pick : Fin (f.natDegree + 1) → ℝ := fun j =>
      if hj0 : j.val = 0 then c0
      else if hjend : j.val < f.natDegree then
        Classical.choose (hmid ⟨j.val - 1, by lia⟩ (by dsimp; lia))
      else
        Classical.choose (hright (by lia))
    have hpick_root : ∀ j : Fin (f.natDegree + 1), g.eval (pick j) = 0 := by
      intro j; dsimp only [pick]; split_ifs with hj0 hjend
      · exact hgc0
      · exact (Classical.choose_spec (hmid ⟨j.val - 1, by lia⟩ (by dsimp; lia))).2
      · exact (Classical.choose_spec (hright (by lia))).2
    have hpick_lt_rf : ∀ i : Fin f.natDegree, pick i.castSucc < rf i := by
      intro i; dsimp only [pick]; split_ifs with hj0 hjend
      · exact hc0_lt i
      · have hsp := (Classical.choose_spec (hmid ⟨i.castSucc.val - 1, by lia⟩ (by dsimp; lia))).1.2
        have heq : (⟨(⟨i.castSucc.val - 1, by lia⟩ : Fin f.natDegree).val + 1, by dsimp; lia⟩ : Fin
          f.natDegree) = i := by
          ext; simp [Fin.val_castSucc] at hj0 ⊢; lia
        exact lt_of_lt_of_eq hsp (congrArg rf heq)
      · exfalso; simp at hjend
    have hrf_lt_pick : ∀ i : Fin f.natDegree, rf i < pick i.succ := by
      intro i; dsimp only [pick]; split_ifs with hj0 hjend
      · exfalso; simp at hj0
      · have h1 : i.succ.val - 1 < f.natDegree := by simp [Fin.val_succ]
        have h2 : (⟨i.succ.val - 1, h1⟩ : Fin f.natDegree).val + 1 < f.natDegree := by
          dsimp; simp only [Fin.val_succ] at hjend ⊢; exact hjend
        have hsp := (Classical.choose_spec (hmid ⟨i.succ.val - 1, h1⟩ h2)).1.1
        have heq : i = ⟨i.succ.val - 1, h1⟩ := by ext; simp [Fin.val_succ]
        exact lt_of_eq_of_lt (congrArg rf heq) hsp
      · have hsp := (Classical.choose_spec (hright (by lia))).1.1
        have heq : i = ⟨f.natDegree - 1, by lia⟩ := by
          ext; dsimp; simp [Fin.val_succ] at hjend; lia
        exact lt_of_eq_of_lt (congrArg rf heq) hsp
    have hpick_neg : ∀ j : Fin (f.natDegree + 1), pick j < 0 := by
      intro j; dsimp only [pick]; split_ifs with hj0 hjend
      · exact hc0_neg
      · exact lt_trans (Classical.choose_spec (hmid ⟨j.val - 1, by lia⟩ (by dsimp; lia))).1.2
          (hrf_prop _).1
      · exact (Classical.choose_spec (hright (by lia))).1.2
    have hpick_mono : StrictMono pick := by
      intro a b hab
      have hstep : ∀ k : ℕ, (hk : k + 1 < f.natDegree + 1) →
          pick ⟨k, by lia⟩ < pick ⟨k + 1, hk⟩ :=
        fun k hk => lt_trans (hpick_lt_rf ⟨k, by lia⟩) (hrf_lt_pick ⟨k, by lia⟩)
      have hnat : ∀ (n m : ℕ) (hmn : m < n) (hn : n < f.natDegree + 1),
          pick ⟨m, Nat.lt_trans hmn hn⟩ < pick ⟨n, hn⟩ := by
        intro n; induction n with
        | zero => intro m hmn; lia
        | succ k ih =>
          intro m hmn hk
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with hmk | hlt
          · subst hmk; exact hstep m hk
          · exact lt_trans (ih m hlt (by lia)) (hstep k hk)
      exact hnat b.val a.val hab b.isLt
    let rg : Fin g.natDegree → ℝ := fun j => pick (j.cast hd_succ)
    have hrg_mono : StrictMono rg := fun a b hab =>
      hpick_mono (Fin.mk_lt_mk.mpr hab)
    refine ⟨⟨hglc, rg, hrg_mono, fun j => ⟨hpick_neg _, hpick_root _⟩⟩,
            ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono, hrf_root, fun j => hpick_root _,
             Or.inl ⟨hd_succ, fun i => by simpa [rg] using hpick_lt_rf i,
                              fun i => by simpa [rg] using hrf_lt_pick i⟩⟩⟩
  · let pick : Fin f.natDegree → ℝ := fun i =>
      if hi : i.val + 1 < f.natDegree then Classical.choose (hmid i hi)
      else Classical.choose (hright (by lia))
    have hpick_root : ∀ i : Fin f.natDegree, g.eval (pick i) = 0 := by
      intro i; dsimp only [pick]; split_ifs with hi
      · exact (Classical.choose_spec (hmid i hi)).2
      · exact (Classical.choose_spec (hright (by lia))).2
    have hrf_lt_pick : ∀ i : Fin f.natDegree, rf i < pick i := by
      intro i; dsimp only [pick]; split_ifs with hi
      · exact (Classical.choose_spec (hmid i hi)).1.1
      · have hsp := (Classical.choose_spec (hright (by lia))).1.1
        have heq : i = ⟨f.natDegree - 1, by lia⟩ := by ext; dsimp; lia
        exact lt_of_eq_of_lt (congrArg rf heq) hsp
    have hpick_lt_rf : ∀ (i j : Fin f.natDegree), i.val + 1 = j.val → pick i < rf j := by
      intro i j hij
      have hi : i.val + 1 < f.natDegree := by lia
      dsimp only [pick]; split_ifs
      have hsp := (Classical.choose_spec (hmid i hi)).1.2
      have heq : (⟨i.val + 1, hi⟩ : Fin f.natDegree) = j := Fin.ext hij
      exact lt_of_lt_of_eq hsp (congrArg rf heq)
    have hpick_neg : ∀ i : Fin f.natDegree, pick i < 0 := by
      intro i; dsimp only [pick]; split_ifs with hi
      · exact lt_trans (Classical.choose_spec (hmid i hi)).1.2 (hrf_prop _).1
      · exact (Classical.choose_spec (hright (by lia))).1.2
    have hpick_mono : StrictMono pick := by
      intro a b hab
      have hstep : ∀ k : ℕ, (hk : k + 1 < f.natDegree) →
          pick ⟨k, by lia⟩ < pick ⟨k + 1, hk⟩ :=
        fun k hk => lt_trans (hpick_lt_rf ⟨k, by lia⟩ ⟨k + 1, hk⟩ rfl) (hrf_lt_pick ⟨k + 1, hk⟩)
      have hnat : ∀ (n m : ℕ) (hmn : m < n) (hn : n < f.natDegree),
          pick ⟨m, Nat.lt_trans hmn hn⟩ < pick ⟨n, hn⟩ := by
        intro n; induction n with
        | zero => intro m hmn; lia
        | succ k ih =>
          intro m hmn hk
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with hmk | hlt
          · subst hmk; exact hstep m hk
          · exact lt_trans (ih m hlt (by lia)) (hstep k hk)
      exact hnat b.val a.val hab b.isLt
    let rg : Fin g.natDegree → ℝ := fun j => pick (j.cast hd_eq)
    have hrg_mono : StrictMono rg := fun a b hab =>
      hpick_mono (Fin.mk_lt_mk.mpr hab)
    refine ⟨⟨hglc, rg, hrg_mono, fun j => ⟨hpick_neg _, hpick_root _⟩⟩,
            ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono, hrf_root, fun j => hpick_root _,
             Or.inr ⟨hd_eq, fun i => by simpa [rg] using hrf_lt_pick i,
                            fun i j hij => by simpa [rg] using hpick_lt_rf i j hij⟩⟩⟩

end RealRooted
