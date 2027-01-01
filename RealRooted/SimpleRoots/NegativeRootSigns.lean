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
public import RealRooted.RootLocation.Basic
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
`hasSimpleNegativeRoots_iff_isRealRootedIn` restates `HasSimpleNegativeRoots` through
`IsRealRootedIn (Set.Iio 0)`, simple roots and a positive leading coefficient.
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
  obtain ⟨r, hr, hroots⟩ := h.2
  rw [Polynomial.splits_eq_C_mul_prod h.isRealRooted.1 rfl r (fun i ↦ (hroots i).2) hr.injective,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hx
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left h.1.ne')
  have heq : x = r i := by simpa [sub_eq_zero] using hi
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

/-- Simple negative roots in terms of root location: rooted in `(-∞, 0)`, with simple roots and a
positive leading coefficient. -/
theorem hasSimpleNegativeRoots_iff_isRealRootedIn {P : Polynomial ℝ} :
    HasSimpleNegativeRoots P ↔
      IsRealRootedIn (Set.Iio 0) P ∧ HasSimpleRoots P ∧ HasPosLeadingCoeff P := by
  rw [hasSimpleNegativeRoots_iff]
  refine ⟨fun ⟨hlc, hs, hsep, hneg⟩ => ⟨⟨hlc.ne_zero, hs, hneg⟩,
    HasSimpleRoots.of_roots_nodup hlc.ne_zero (Polynomial.nodup_roots hsep), hlc⟩,
    fun ⟨hr, hsimple, hlc⟩ => ⟨hlc, hr.splits, ?_, fun _ hx => hr.mem_of_mem_roots hx⟩⟩
  exact (Polynomial.nodup_roots_iff_of_splits hr.ne_zero hr.splits).1 hsimple.roots_nodup

/-- Strict root inequalities imply the library's weak proper-position relation.
The converse requires additional hypotheses because `StrictInterl` allows shared roots. -/
theorem StrictInterlaces.toStrictInterl {f g : Polynomial ℝ}
    (h : StrictInterlaces f g) : StrictInterl f g := by
  obtain ⟨hflc, hglc, rf, rg, hrf, hrg, hfroot, hgroot, hshape⟩ := h
  have key : ∀ {P : Polynomial ℝ} {r : Fin P.natDegree → ℝ}, 0 < P.leadingCoeff → StrictMono r →
      (∀ i, P.eval (r i) = 0) → P ≠ 0 ∧ P.Splits ∧ (↑(List.ofFn r) : Multiset ℝ) = P.roots := by
    intro P r hlc hr hroot
    have hP := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
    refine ⟨hP, ?_, ?_⟩
    · rw [Polynomial.splits_eq_C_mul_prod hP rfl r hroot hr.injective]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _)
        (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (r i))
    · rw [List.ofFn_eq_map, ← Polynomial.roots_sort_eq_of_isRoot hP rfl r hroot hr,
        Multiset.sort_eq]
  have hget : ∀ {n : ℕ} (r : Fin n → ℝ) {i : ℕ} (hi : i < n), (List.ofFn r).getD i 0 = r ⟨i, hi⟩ :=
    fun r i hi => by simp [List.getD_eq_getElem?_getD, hi]
  obtain ⟨hf0, hfs, hfr⟩ := key hflc hrf hfroot
  obtain ⟨hg0, hgs, hgr⟩ := key hglc hrg hgroot
  refine ⟨⟨hf0, hfs⟩, ⟨hg0, hgs⟩, List.ofFn rf, List.ofFn rg,
    List.pairwise_ofFn.mpr (fun _ _ hij => (hrf hij).le),
    List.pairwise_ofFn.mpr (fun _ _ hij => (hrg hij).le), hfr, hgr, ?_⟩
  rcases hshape with ⟨hd, hlo, hhi⟩ | ⟨hd, hlo, hhi⟩
  · have hlen : (List.ofFn rf).length + 1 = (List.ofFn rg).length := by simpa using hd.symm
    refine Or.inl ⟨hlen, listInterlaces_of_getD_bounds _ _ hlen (fun i hi => ?_) fun i hi => ?_⟩
    · have hif : i < f.natDegree := by simpa using hi
      rw [hget rf hif, hget rg (by lia)]
      exact (hlo ⟨i, hif⟩).le
    · have hif : i < f.natDegree := by simpa using hi
      rw [hget rf hif, hget rg (by lia)]
      exact (hhi ⟨i, hif⟩).le
  · have hlen : (List.ofFn rf).length = (List.ofFn rg).length := by simpa using hd.symm
    refine Or.inr ⟨hlen, listAlternates_of_getD_bounds _ _ hlen (fun i hi => ?_) fun i hi => ?_⟩
    · have hif : i < f.natDegree := by simpa using hi
      rw [hget rf hif, hget rg (by lia)]
      exact (hlo ⟨i, hif⟩).le
    · have hif : i + 1 < f.natDegree := by simpa using hi
      rw [hget rf hif, hget rg (by lia)]
      exact (hhi ⟨i, by lia⟩ ⟨i + 1, hif⟩ rfl).le

/-- A constant with positive leading coefficient has an empty root list. -/
theorem HasSimpleNegativeRoots.of_natDegree_eq_zero {P : Polynomial ℝ}
    (hlc : 0 < P.leadingCoeff) (hd : P.natDegree = 0) : HasSimpleNegativeRoots P := by
  refine ⟨hlc, ?_⟩
  rw [hd]
  exact ⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Opposite nonzero endpoint signs bracket a real root in the open interval. -/
theorem exists_root_Ioo_of_sign_change {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, P.eval c = 0 :=
  exists_isRoot_Ioo_of_eval_mul_neg hab hsign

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
  have h := mul_pos (hs i.castSucc) (hs i.succ)
  rw [Fin.val_castSucc, Fin.val_succ, show d - i.val = d - (i.val + 1) + 1 by lia, pow_succ] at h
  have hsq : ((-1 : ℝ) ^ (d - (i.val + 1))) ^ 2 = 1 := by simp [← pow_mul]
  nlinarith only [h, hsq]

/-- Appending zero to the negative root grid supplies its final positive sign. -/
private theorem root_sign_grid {P : Polynomial ℝ} {d : ℕ} (r : Fin d → ℝ)
    (hr : StrictMono r) (hneg : ∀ i, r i < 0) (h0 : 0 < P.eval 0)
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * P.eval (r i)) :
    StrictMono (Fin.snoc (α := fun _ => ℝ) r 0) ∧
      ∀ i, 0 < (-1 : ℝ) ^ (d - i.val) * P.eval (Fin.snoc (α := fun _ => ℝ) r 0 i) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp_all [hr.lt_iff_lt, not_lt_of_ge (Fin.le_last _)]
  · cases i using Fin.lastCases <;> simp [h0, hs]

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
  have key : ∀ (n : ℕ) (w : Fin (n + 1) → ℝ), StrictMono w → w (Fin.last n) = 0 →
      (∀ i, 0 < (-1 : ℝ) ^ (n - i.val) * g.eval (w i)) → ∀ hn : g.natDegree = n,
      ∃ rg : Fin g.natDegree → ℝ, StrictMono rg ∧ (∀ i, rg i < 0 ∧ g.eval (rg i) = 0) ∧
        ∀ i : Fin n, w i.castSucc < rg (i.cast hn.symm) ∧ rg (i.cast hn.symm) < w i.succ := by
    intro n w hw hlast hsg hn
    obtain ⟨pick, hpick, hroot⟩ := roots_between_signed_points w hw hsg
    subst hn
    exact ⟨pick, hpick, fun i => ⟨(hroot i).2.1.trans_le
      ((hw.monotone (Fin.le_last _)).trans_eq hlast), (hroot i).2.2⟩,
      fun i => ⟨(hroot i).1, (hroot i).2.1⟩⟩
  rcases hdeg with hd | hd
  · obtain ⟨L, hL⟩ := Finite.bddBelow_range x
    obtain ⟨M, hM, hMsign⟩ := exists_neg_eval_sign_of_leadingCoeff hglc L
    let y : Fin (f.natDegree + 1 + 1) → ℝ := Fin.cons M x
    have hy : StrictMono y := Fin.strictMono_cons.mpr ⟨fun i => hM.trans_le (hL ⟨i, rfl⟩), hx⟩
    have hysign : ∀ i, 0 < (-1 : ℝ) ^ (f.natDegree + 1 - i.val) * g.eval (y i) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa only [y, Fin.cons_zero, Fin.val_zero, Nat.sub_zero, ← hd] using hMsign
      | succ i =>
        simpa only [y, Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right] using hxsign i
    obtain ⟨rg, hrg, hneg, hbt⟩ := key _ y hy (by simp [y, x]) hysign hd
    refine ⟨⟨hglc, rg, hrg, hneg⟩, hflc, hglc, rf, rg, hrf, hrg, fun i => (hfroot i).2,
      fun i => (hneg i).2, Or.inl ⟨hd, fun i => ?_, fun i => ?_⟩⟩
    · simpa [y, x] using (hbt i.castSucc).2
    · simpa [y, x, ← Fin.succ_castSucc] using (hbt i.succ).1
  · obtain ⟨rg, hrg, hneg, hbt⟩ := key _ x hx (by simp [x]) hxsign hd
    refine ⟨⟨hglc, rg, hrg, hneg⟩, hflc, hglc, rf, rg, hrf, hrg, fun i => (hfroot i).2,
      fun i => (hneg i).2, Or.inr ⟨hd, fun i => ?_, fun i j hij => ?_⟩⟩
    · simpa [x] using (hbt i).1
    · have heq : i.succ = j.castSucc := Fin.ext hij
      simpa [x, heq] using (hbt i).2

end RealRooted
