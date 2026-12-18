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
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.GetD
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.SuccPred.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Tuple
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.Bezoutian.RootEvaluation
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simple negative roots and strict root interlacing

`HasSimpleNegativeRoots P` says that a polynomial with positive leading
coefficient has `P.natDegree` distinct negative roots, and `StrictInterlaces f g`
records strict interlacing of such root lists. The main criterion,
`strictInterlaces_and_simpleNeg_of_root_signs`, proves `HasSimpleNegativeRoots g`
and `StrictInterlaces f g` from alternating signs of `g` at the roots of `f`.
The module began in the big-descent examples and is used by several families,
including the weighted triangles in `RealRooted.Interlacing.WeightedTriangle`.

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
  exact Finset.prod_dvd_of_coprime
    (fun a _ b _ hab => pairwise_coprime_X_sub_C Function.injective_id hab)
    (fun a ha => Polynomial.dvd_iff_isRoot.mpr (hs a ha))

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

/-- Simple negative roots are exactly splitting, separability, and negativity of all roots,
together with a positive leading coefficient. -/
theorem hasSimpleNegativeRoots_iff {P : Polynomial ℝ} :
    HasSimpleNegativeRoots P ↔
      HasPosLeadingCoeff P ∧ P.Splits ∧ P.Separable ∧ ∀ x ∈ P.roots, x < 0 := by
  constructor
  · intro h
    exact ⟨h.1, h.isRealRooted.2, h.separable,
      fun x hx => h.root_neg (Polynomial.isRoot_of_mem_roots hx)⟩
  · rintro ⟨hlc, hs, hsep, hneg⟩
    have hP := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
    obtain ⟨r, hr, hroot⟩ := Polynomial.exists_strictMono_roots hs rfl (Polynomial.nodup_roots hsep)
    exact ⟨hlc, r, hr, fun i => ⟨hneg _ ((Polynomial.mem_roots hP).mpr (hroot i)), hroot i⟩⟩

/-- Strict root inequalities imply the library's weak proper-position relation.
The converse requires additional hypotheses because `StrictInterl` allows shared roots. -/
theorem StrictInterlaces.toStrictInterl {f g : Polynomial ℝ}
    (h : StrictInterlaces f g) : StrictInterl f g := by
  obtain ⟨hflc, hglc, rf, rg, hrf, hrg, hfroot, hgroot, hshape⟩ := h
  have hf0 := Polynomial.leadingCoeff_ne_zero.mp hflc.ne'
  have hg0 := Polynomial.leadingCoeff_ne_zero.mp hglc.ne'
  have hfs : f.Splits := by
    rw [Polynomial.splits_eq_C_mul_prod hf0 rfl rf hfroot hrf.injective]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _)
      (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (rf i))
  have hgs : g.Splits := by
    rw [Polynomial.splits_eq_C_mul_prod hg0 rfl rg hgroot hrg.injective]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _)
      (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (rg i))
  have hfr : (↑(List.ofFn rf) : Multiset ℝ) = f.roots := by
    rw [List.ofFn_eq_map, ← Polynomial.roots_sort_eq_of_isRoot hf0 rfl rf hfroot hrf,
      Multiset.sort_eq]
  have hgr : (↑(List.ofFn rg) : Multiset ℝ) = g.roots := by
    rw [List.ofFn_eq_map, ← Polynomial.roots_sort_eq_of_isRoot hg0 rfl rg hgroot hrg,
      Multiset.sort_eq]
  refine ⟨⟨hf0, hfs⟩, ⟨hg0, hgs⟩, List.ofFn rf, List.ofFn rg,
    List.pairwise_ofFn.mpr (fun _ _ hij => (hrf hij).le),
    List.pairwise_ofFn.mpr (fun _ _ hij => (hrg hij).le), hfr, hgr, ?_⟩
  rcases hshape with ⟨hd, hlo, hhi⟩ | ⟨hd, hlo, hhi⟩
  · left
    have hlen : (List.ofFn rf).length + 1 = (List.ofFn rg).length := by
      simpa only [List.length_ofFn] using hd.symm
    refine ⟨hlen, listInterlaces_of_getD_bounds _ _ hlen ?_ ?_⟩
    · intro i hi
      have hif : i < f.natDegree := by simpa only [List.length_ofFn] using hi
      have hig : i < (List.ofFn rg).length := by simp only [List.length_ofFn]; lia
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hig,
        List.getElem_ofFn, Fin.cast_mk, Fin.castSucc_mk, Fin.succ_mk] using (hlo ⟨i, hif⟩).le
    · intro i hi
      have hif : i < f.natDegree := by simpa only [List.length_ofFn] using hi
      have hig : i + 1 < (List.ofFn rg).length := by simp only [List.length_ofFn]; lia
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hig,
        List.getElem_ofFn, Fin.cast_mk, Fin.castSucc_mk, Fin.succ_mk] using (hhi ⟨i, hif⟩).le
  · right
    have hlen : (List.ofFn rf).length = (List.ofFn rg).length := by
      simpa only [List.length_ofFn] using hd.symm
    refine ⟨hlen, listAlternates_of_getD_bounds _ _ hlen ?_ ?_⟩
    · intro i hi
      have hif : i < f.natDegree := by simpa only [List.length_ofFn] using hi
      have hig : i < (List.ofFn rg).length := by lia
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hig,
        List.getElem_ofFn, Fin.cast_mk, Fin.castSucc_mk, Fin.succ_mk] using (hlo ⟨i, hif⟩).le
    · intro i hi
      have hif : i + 1 < f.natDegree := by simpa only [List.length_ofFn] using hi
      have hig : i < (List.ofFn rg).length := by lia
      have hif' : i + 1 < (List.ofFn rf).length := hi
      rw [List.getD_eq_getElem _ _ hif', List.getD_eq_getElem _ _ hig,
        List.getElem_ofFn, List.getElem_ofFn]
      convert (hhi ⟨i, by lia⟩ ⟨i + 1, hif⟩ rfl).le using 1
      congr 1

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
  classical
  obtain ⟨L, hL⟩ := P.roots.toFinset.bddBelow
  refine ⟨min B L - 1, by linarith [min_le_left B L], ?_⟩
  have hroots : ∀ y, P.IsRoot y → min B L - 1 < y := by
    intro y hy
    have := hL (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
      (Polynomial.leadingCoeff_ne_zero.mp hlc.ne')).mpr hy))
    linarith [min_le_right B L]
  simpa only [Int.cast_negOnePow_natCast] using
    Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hroots hlc.le

/-- Alternating nonzero signs on an ordered grid select one ordered root in each gap. -/
private theorem roots_between_signed_points {P : Polynomial ℝ} {d : ℕ}
    (x : Fin (d + 1) → ℝ) (hx : StrictMono x)
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * P.eval (x i)) :
    ∃ r : Fin d → ℝ, StrictMono r ∧
      ∀ i, x i.castSucc < r i ∧ r i < x i.succ ∧ P.eval (r i) = 0 := by
  refine Polynomial.exists_ordered_roots_of_strict_sign_changes x hx fun i => ?_
  have ha := hs i.castSucc
  have hb := hs i.succ
  have hexp : d - i.val = (d - (i.val + 1)) + 1 := by lia
  simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
  rw [hexp, pow_succ] at ha
  have hprod := mul_pos ha hb
  have hsq : ((-1 : ℝ) ^ (d - (i.val + 1))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  nlinarith only [hprod, hsq]

/-- Appending zero to the negative root grid supplies its final positive sign. -/
private theorem root_sign_grid {P : Polynomial ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hr : StrictMono r) (hneg : ∀ i, r i < 0) (h0 : 0 < P.eval 0)
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * P.eval (r i)) :
    StrictMono (Fin.snoc (α := fun _ => ℝ) r 0) ∧
      ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * P.eval (Fin.snoc (α := fun _ => ℝ) r 0 i) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hneg i
      | cast j =>
        simpa only [Fin.snoc_castSucc] using hr (by simpa only [Fin.castSucc_lt_castSucc_iff]
          using hij)
  · intro i
    cases i using Fin.lastCases with
    | last => simpa using h0
    | cast i => simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hs i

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
  obtain ⟨hflc, rf, hrf, hfroot⟩ := hf
  have hs := hsigns rf hrf (fun i => (hfroot i).2)
  let x : Fin (f.natDegree + 1) → ℝ := Fin.snoc rf 0
  obtain ⟨hx, hxsign⟩ := root_sign_grid rf hrf (fun i => (hfroot i).1) hg0 hs
  rcases hdeg with hd | hd
  · obtain ⟨L, hL⟩ := Finite.bddBelow_range rf
    obtain ⟨M, hM, hMsign⟩ := exists_neg_eval_sign_of_leadingCoeff hglc (min L 0)
    let y : Fin (f.natDegree + 1 + 1) → ℝ := Fin.cons M x
    have hy : StrictMono y := by
      refine Fin.strictMono_cons.mpr ⟨?_, hx⟩
      intro i
      cases i using Fin.lastCases with
      | last => simpa only [x, Fin.snoc_last] using hM.trans_le (min_le_right L 0)
      | cast i =>
        have hri : L ≤ rf i := hL (Set.mem_range_self i)
        simpa only [x, Fin.snoc_castSucc] using
          (hM.trans_le (min_le_left L 0)).trans_le hri
    have hysign : ∀ i, 0 < (-1 : ℝ) ^ (f.natDegree + 1 - i.val) * g.eval (y i) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa only [y, Fin.cons_zero, Fin.val_zero, Nat.sub_zero, ← hd] using hMsign
      | succ i =>
        simpa only [y, Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right] using hxsign i
    obtain ⟨pick, hpick, hroot⟩ := roots_between_signed_points y hy hysign
    let rg : Fin g.natDegree → ℝ := fun i => pick (i.cast hd)
    have hrg : StrictMono rg := hpick.comp (Fin.cast_strictMono hd)
    have hneg : ∀ i, pick i < 0 := by
      intro i
      have h := (hroot i).2.1.trans_le (hy.monotone (Fin.le_last _))
      simpa only [y, Fin.cons_last, x, Fin.snoc_last] using h
    refine ⟨⟨hglc, rg, hrg, fun i => ⟨hneg _, (hroot _).2.2⟩⟩,
      hflc, hglc, rf, rg, hrf, hrg, fun i => (hfroot i).2, fun i => (hroot _).2.2,
      Or.inl ⟨hd, ?_, ?_⟩⟩
    · intro i
      simpa [rg, y, x] using (hroot i.castSucc).2.1
    · intro i
      simpa [rg, y, x, ← Fin.succ_castSucc] using (hroot i.succ).1
  · obtain ⟨pick, hpick, hroot⟩ := roots_between_signed_points x hx hxsign
    let rg : Fin g.natDegree → ℝ := fun i => pick (i.cast hd)
    have hrg : StrictMono rg := hpick.comp (Fin.cast_strictMono hd)
    have hneg : ∀ i, pick i < 0 := by
      intro i
      have h := (hroot i).2.1.trans_le (hx.monotone (Fin.le_last _))
      simpa only [x, Fin.snoc_last] using h
    refine ⟨⟨hglc, rg, hrg, fun i => ⟨hneg _, (hroot _).2.2⟩⟩,
      hflc, hglc, rf, rg, hrf, hrg, fun i => (hfroot i).2, fun i => (hroot _).2.2,
      Or.inr ⟨hd, ?_, ?_⟩⟩
    · intro i
      simpa [rg, x] using (hroot i).1
    · intro i j hij
      have heq : i.succ = j.castSucc := Fin.ext hij
      simpa [rg, x, heq] using (hroot i).2.1

end RealRooted
