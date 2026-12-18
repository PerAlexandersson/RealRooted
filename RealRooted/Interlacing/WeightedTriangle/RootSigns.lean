/-
MIT License

Copyright (c) 2026 Khaled Abdelli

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

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.OfFn
public import RealRooted.SimpleRoots
public import RealRooted.Interlacing.WeightedTriangle.Basic
import RealRooted.SimpleRoots.NegativeRootSigns
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Signs of a polynomial at points between ordered roots

Let `f` have degree `d` and positive leading coefficient, and let `r 0 < ⋯ < r (d - 1)` be roots
of `f` (an `ℕ`-indexed sequence, increasing below `d`).  These are all roots of `f`, and at a
point `x` with exactly `κ` of them below `x`, `(-1) ^ (d - κ) f(x) > 0`
(`zero_lt_neg_one_pow_mul_eval_of_ordered_roots`).  Conversely, alternating signs on an
increasing grid produce one root in each gap (`exists_isRoot_between_of_alternating`), and two
increasing enumerations of the roots agree (`eq_of_ordered_roots`).  Weakly separated ordered
root sequences give `StrictInterl` (`strictInterl_of_ordered_roots_succ`,
`strictInterl_of_ordered_roots`).

This sign calculus replaces the explicit factorizations, sign lemmas and root-uniqueness lemmas
of Khaled Abdelli's formalization (MIT license), 1khvled/symcat-open-problems @ 4c14afa, in the
port of his weighted-triangle interlacing theorem.

The last section states, for an arbitrary row index `m`, the parts of steps (1), (3) and (4)
of Abdelli's four-step induction on the rows of `weightedTriangle a b u c w` that only use
`a m, u m, w m k > 0` and `c m ≥ 0`; they are shared by the positive-box and Eulerian-edge
regimes.
-/

public section

open Polynomial Finset Filter Topology

noncomputable section

namespace RealRooted.WeightedTriangle

variable {f : ℝ[X]} {d : ℕ} {r : ℕ → ℝ}

/-- A sequence increasing below `d` is injective on `range d`. -/
theorem injOn_range_of_ordered (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) :
    Set.InjOn r (range d) := by
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (hmono h hj).ne hij
  · exact (hmono h hi).ne' hij

/-- `d` increasing roots of a nonzero polynomial of degree at most `d` are all its roots, and the
degree is exactly `d`. -/
theorem roots_eq_image_of_ordered_roots (hf : f ≠ 0) (hdeg : f.natDegree ≤ d)
    (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hroot : ∀ i < d, f.IsRoot (r i)) :
    f.roots = ((range d).image r).val ∧ f.natDegree = d := by
  have hcard : ((range d).image r).card = d := by
    rw [card_image_of_injOn (injOn_range_of_ordered hmono), card_range]
  have hle : ((range d).image r).val ≤ f.roots := by
    rw [Multiset.le_iff_subset (nodup _)]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_val.mp hx)
    exact (mem_roots hf).mpr (hroot i (mem_range.mp hi))
  have heq := Multiset.eq_of_le_of_card_le hle (by
    rw [card_val, hcard]
    exact (card_roots' f).trans hdeg)
  refine ⟨heq.symm, le_antisymm hdeg ?_⟩
  rw [← hcard, ← card_val, heq]
  exact card_roots' f

/-- The list of `d` increasing roots of a nonzero polynomial of degree at most `d` is its root
multiset. -/
theorem coe_ofFn_eq_roots_of_ordered_roots (hf : f ≠ 0) (hdeg : f.natDegree ≤ d)
    (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hroot : ∀ i < d, f.IsRoot (r i)) :
    (↑(List.ofFn fun i : Fin d => r i) : Multiset ℝ) = f.roots := by
  rw [(roots_eq_image_of_ordered_roots hf hdeg hmono hroot).1]
  have hnd : (List.ofFn fun i : Fin d => r i).Nodup :=
    List.nodup_ofFn.mpr fun i j hij => Fin.ext
      (injOn_range_of_ordered hmono (by simp) (by simp) hij)
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnd) (nodup _)).mpr fun x => ?_
  simp only [Multiset.mem_coe, List.mem_ofFn, mem_val, mem_image, mem_range]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

/-- The sign of `f` at a point with exactly `κ` of the `d` ordered roots below it. -/
theorem zero_lt_neg_one_pow_mul_eval_of_ordered_roots {κ : ℕ} {x : ℝ}
    (hdeg : f.natDegree = d) (hlc : 0 < f.leadingCoeff)
    (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hroot : ∀ i < d, f.IsRoot (r i))
    (hκ : κ ≤ d) (hbelow : ∀ i < κ, r i < x) (habove : ∀ i, κ ≤ i → i < d → x < r i) :
    0 < (-1 : ℝ) ^ (d - κ) * f.eval x := by
  have hf : f ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  have hinj := injOn_range_of_ordered hmono
  obtain ⟨hroots, -⟩ := roots_eq_image_of_ordered_roots hf hdeg.le hmono hroot
  have hcard : f.roots.card = f.natDegree := by
    rw [hroots, card_val, card_image_of_injOn hinj, card_range, hdeg]
  have heval : f.eval x = f.leadingCoeff * ∏ i ∈ range d, (x - r i) := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hroots,
      ← Finset.prod_eq_multiset_prod, prod_image hinj]
    simp
  rw [heval, ← prod_range_mul_prod_Ico _ hκ]
  have h1 : 0 < ∏ i ∈ range κ, (x - r i) :=
    prod_pos fun i hi => sub_pos.mpr (hbelow i (mem_range.mp hi))
  have h2 : (-1 : ℝ) ^ (d - κ) * ∏ i ∈ Ico κ d, (x - r i) = ∏ i ∈ Ico κ d, (r i - x) := by
    rw [← Nat.card_Ico κ d, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have h3 : 0 < ∏ i ∈ Ico κ d, (r i - x) :=
    prod_pos fun i hi => sub_pos.mpr (habove i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  calc 0 < f.leadingCoeff * (∏ i ∈ range κ, (x - r i)) * ∏ i ∈ Ico κ d, (r i - x) :=
        mul_pos (mul_pos hlc h1) h3
    _ = _ := by rw [← h2]; ring

/-- Two strict signs `(-1) ^ (e - i) A > 0` and `(-1) ^ (e - (i + 1)) B > 0` are opposite. -/
theorem mul_neg_of_neg_one_pow {A B : ℝ} {e i : ℕ} (hi : i < e)
    (hA : 0 < (-1 : ℝ) ^ (e - i) * A) (hB : 0 < (-1 : ℝ) ^ (e - (i + 1)) * B) : A * B < 0 := by
  rw [show e - i = e - (i + 1) + 1 by lia, pow_succ] at hA
  have hsq : ((-1 : ℝ) ^ (e - (i + 1))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hprod := mul_pos hA hB
  have hrw : (-1 : ℝ) ^ (e - (i + 1)) * -1 * A * ((-1 : ℝ) ^ (e - (i + 1)) * B) =
      -(A * B) * ((-1 : ℝ) ^ (e - (i + 1))) ^ 2 := by ring
  rw [hrw, hsq, mul_one] at hprod
  linarith

/-- Alternating strict signs on an increasing grid `x 0 < ⋯ < x N` give a root of `f` in each
gap. -/
theorem exists_isRoot_between_of_alternating {N e : ℕ} {x : ℕ → ℝ} (hNe : N ≤ e)
    (hx : ∀ i < N, x i < x (i + 1))
    (hsign : ∀ i ≤ N, 0 < (-1 : ℝ) ^ (e - i) * f.eval (x i)) :
    ∃ r : ℕ → ℝ, ∀ i < N, x i < r i ∧ r i < x (i + 1) ∧ f.IsRoot (r i) := by
  have key : ∀ i, ∃ z, i < N → x i < z ∧ z < x (i + 1) ∧ f.IsRoot z := by
    intro i
    by_cases hi : i < N
    · have hneg := mul_neg_of_neg_one_pow (by lia) (hsign i hi.le) (hsign (i + 1) hi)
      obtain ⟨z, hz, hz0⟩ := exists_root_Ioo_of_sign_change (hx i hi) hneg
      exact ⟨z, fun _ => ⟨hz.1, hz.2, IsRoot.def.mpr hz0⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using key
  exact ⟨r, hr⟩

/-- Two increasing enumerations of `d` roots of a nonzero polynomial of degree at most `d`
agree. -/
theorem eq_of_ordered_roots {s : ℕ → ℝ} (hf : f ≠ 0) (hdeg : f.natDegree ≤ d)
    (hr : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hrroot : ∀ i < d, f.IsRoot (r i))
    (hs : ∀ ⦃i j⦄, i < j → j < d → s i < s j) (hsroot : ∀ i < d, f.IsRoot (s i))
    {i : ℕ} (hi : i < d) : r i = s i := by
  obtain ⟨hr', -⟩ := roots_eq_image_of_ordered_roots hf hdeg hr hrroot
  obtain ⟨hs', -⟩ := roots_eq_image_of_ordered_roots hf hdeg hs hsroot
  have himage : (range d).image r = (range d).image s := val_injective (hr'.symm.trans hs')
  have hcard : ((range d).image r).card = d := by
    rw [card_image_of_injOn (injOn_range_of_ordered hr), card_range]
  have hR := orderEmbOfFin_unique hcard (f := fun k : Fin d => r k)
    (fun k => mem_image_of_mem r (mem_range.mpr k.2)) (fun k l hkl => hr hkl l.2)
  have hS := orderEmbOfFin_unique hcard (f := fun k : Fin d => s k)
    (fun k => himage ▸ mem_image_of_mem s (mem_range.mpr k.2)) (fun k l hkl => hs hkl l.2)
  exact congrFun (hR.trans hS.symm) ⟨i, hi⟩

/-- A polynomial vanishing at `0` with positive linear coefficient is negative just left of
`0`. -/
theorem exists_eval_neg_of_coeff_zero_of_coeff_one_pos {g : ℝ[X]} (h0 : g.coeff 0 = 0)
    (h1 : 0 < g.coeff 1) {B : ℝ} (hB : B < 0) : ∃ ε, B < ε ∧ ε < 0 ∧ g.eval ε < 0 := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr h0
  have hq : (X * q).coeff (0 + 1) = q.coeff 0 := coeff_X_mul q 0
  rw [zero_add] at hq
  have hq0 : 0 < q.eval 0 := by rwa [← coeff_zero_eq_eval_zero, ← hq]
  have hev : ∀ᶠ y in 𝓝[<] (0 : ℝ), 0 < q.eval y :=
    ((q.continuous.tendsto 0).eventually (lt_mem_nhds hq0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεI⟩ := (hev.and (Ioo_mem_nhdsLT hB)).exists
  refine ⟨ε, hεI.1, hεI.2, ?_⟩
  rw [eval_mul, eval_X]
  exact mul_neg_of_neg_of_pos hεI.2 hε

/-- A nonzero polynomial of degree at most `d` with `d` increasing roots splits. -/
theorem splits_of_ordered_roots (hf : f ≠ 0) (hdeg : f.natDegree ≤ d)
    (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hroot : ∀ i < d, f.IsRoot (r i)) :
    f.Splits := by
  obtain ⟨hroots, hd⟩ := roots_eq_image_of_ordered_roots hf hdeg hmono hroot
  rw [splits_iff_card_roots, hroots, card_val, card_image_of_injOn
    (injOn_range_of_ordered hmono), card_range, hd]

/-- A nonzero polynomial of degree at most `d` with `d` increasing roots has simple roots. -/
theorem hasSimpleRoots_of_ordered_roots (hf : f ≠ 0) (hdeg : f.natDegree ≤ d)
    (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hroot : ∀ i < d, f.IsRoot (r i)) :
    HasSimpleRoots f := by
  refine HasSimpleRoots.of_roots_nodup hf ?_
  rw [(roots_eq_image_of_ordered_roots hf hdeg hmono hroot).1]
  exact nodup _

/-- A nonzero polynomial of degree at most `d` with `d` increasing roots is simple
real-rooted. -/
theorem isSimpleRealRooted_of_ordered_roots (hf : f ≠ 0) (hdeg : f.natDegree ≤ d)
    (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hroot : ∀ i < d, f.IsRoot (r i)) :
    IsSimpleRealRooted f :=
  ⟨hf, splits_of_ordered_roots hf hdeg hmono hroot,
    hasSimpleRoots_of_ordered_roots hf hdeg hmono hroot⟩

private theorem strictMono_fin_of_ordered (hmono : ∀ ⦃i j⦄, i < j → j < d → r i < r j) :
    StrictMono fun i : Fin d => r i :=
  fun _ j hij => hmono hij j.2

/-- Ordered roots `s 0 ≤ r 0 ≤ s 1 ≤ ⋯ ≤ r (d - 1) ≤ s d` of `f` (degree `d`) and `g` (degree
`d + 1`) give `StrictInterl f g`. -/
theorem strictInterl_of_ordered_roots_succ {g : ℝ[X]} {s : ℕ → ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfdeg : f.natDegree ≤ d) (hgdeg : g.natDegree ≤ d + 1)
    (hr : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hrroot : ∀ i < d, f.IsRoot (r i))
    (hs : ∀ ⦃i j⦄, i < j → j < d + 1 → s i < s j) (hsroot : ∀ i < d + 1, g.IsRoot (s i))
    (hsr : ∀ i < d, s i ≤ r i) (hrs : ∀ i < d, r i ≤ s (i + 1)) : StrictInterl f g := by
  refine ⟨⟨hf, splits_of_ordered_roots hf hfdeg hr hrroot⟩,
    ⟨hg, splits_of_ordered_roots hg hgdeg hs hsroot⟩, List.ofFn fun i : Fin d => r i,
    List.ofFn fun i : Fin (d + 1) => s i,
    List.pairwise_ofFn.mpr fun _ _ h => ((strictMono_fin_of_ordered hr) h).le,
    List.pairwise_ofFn.mpr fun _ _ h => ((strictMono_fin_of_ordered hs) h).le,
    coe_ofFn_eq_roots_of_ordered_roots hf hfdeg hr hrroot,
    coe_ofFn_eq_roots_of_ordered_roots hg hgdeg hs hsroot, Or.inl ⟨by simp, ?_⟩⟩
  refine listInterlaces_of_interleaves_of_length (by simp)
    (List.interleaves_ofFn_odd.mpr ⟨fun i => ?_, fun i => ?_⟩)
  · simpa using hrs i i.2
  · simpa using hsr i i.2

/-- Ordered roots `r 0 ≤ s 0 ≤ r 1 ≤ ⋯ ≤ r (d - 1) ≤ s (d - 1)` of `f` and `g`, both of degree
`d`, give `StrictInterl f g`. -/
theorem strictInterl_of_ordered_roots {g : ℝ[X]} {s : ℕ → ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfdeg : f.natDegree ≤ d) (hgdeg : g.natDegree ≤ d)
    (hr : ∀ ⦃i j⦄, i < j → j < d → r i < r j) (hrroot : ∀ i < d, f.IsRoot (r i))
    (hs : ∀ ⦃i j⦄, i < j → j < d → s i < s j) (hsroot : ∀ i < d, g.IsRoot (s i))
    (hrs : ∀ i < d, r i ≤ s i) (hsr : ∀ i, i + 1 < d → s i ≤ r (i + 1)) :
    StrictInterl f g := by
  refine ⟨⟨hf, splits_of_ordered_roots hf hfdeg hr hrroot⟩,
    ⟨hg, splits_of_ordered_roots hg hgdeg hs hsroot⟩, List.ofFn fun i : Fin d => r i,
    List.ofFn fun i : Fin d => s i,
    List.pairwise_ofFn.mpr fun _ _ h => ((strictMono_fin_of_ordered hr) h).le,
    List.pairwise_ofFn.mpr fun _ _ h => ((strictMono_fin_of_ordered hs) h).le,
    coe_ofFn_eq_roots_of_ordered_roots hf hfdeg hr hrroot,
    coe_ofFn_eq_roots_of_ordered_roots hg hgdeg hs hsroot, Or.inr ⟨by simp, ?_⟩⟩
  refine listAlternates_of_interleaves_of_length (by simp)
    (List.interleaves_ofFn_even.mpr ⟨fun i => ?_, fun i hi => ?_⟩)
  · exact hrs i i.2
  · exact hsr i hi

/-- Two polynomials whose roots are listed by sequences with no common value have no common
root. -/
theorem not_isRoot_of_ordered_roots {g : ℝ[X]} {d' : ℕ} {s : ℕ → ℝ} (hf : f ≠ 0)
    (hfdeg : f.natDegree ≤ d) (hr : ∀ ⦃i j⦄, i < j → j < d → r i < r j)
    (hrroot : ∀ i < d, f.IsRoot (r i)) (hg : g ≠ 0) (hgdeg : g.natDegree ≤ d')
    (hs : ∀ ⦃i j⦄, i < j → j < d' → s i < s j) (hsroot : ∀ i < d', g.IsRoot (s i))
    (hne : ∀ i < d, ∀ j < d', r i ≠ s j) {x : ℝ} (hx : f.IsRoot x) : ¬ g.IsRoot x := by
  intro hgx
  have hfx := (mem_roots hf).mpr hx
  have hgx' := (mem_roots hg).mpr hgx
  rw [(roots_eq_image_of_ordered_roots hf hfdeg hr hrroot).1, mem_val, mem_image] at hfx
  rw [(roots_eq_image_of_ordered_roots hg hgdeg hs hsroot).1, mem_val, mem_image] at hgx'
  obtain ⟨i, hi, rfl⟩ := hfx
  obtain ⟨j, hj, hji⟩ := hgx'
  exact hne i (mem_range.mp hi) j (mem_range.mp hj) hji.symm

/-! ### Ordered sequences -/

/-- Consecutive increase gives increase. -/
theorem ordered_of_succ {r : ℕ → ℝ} {d : ℕ} (h : ∀ i, i + 1 < d → r i < r (i + 1)) :
    ∀ ⦃i j⦄, i < j → j < d → r i < r j := by
  intro i j hij hj
  induction j with
  | zero => lia
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with h' | rfl
    · exact (ih h' (by lia)).trans (h j hj)
    · exact h i hj

/-- The sequence `s` on `[0, n]`, followed by the value `0`. -/
def extendZero (n : ℕ) (s : ℕ → ℝ) : ℕ → ℝ := fun t => if t ≤ n then s t else 0

/-- `extendZero n s` agrees with `s` up to `n`. -/
theorem extendZero_of_le {n t : ℕ} (s : ℕ → ℝ) (ht : t ≤ n) :
    extendZero n s t = s t := by
  simp [extendZero, ht]

/-- `extendZero n s` is `0` at `n + 1`. -/
theorem extendZero_succ (n : ℕ) (s : ℕ → ℝ) : extendZero n s (n + 1) = 0 := by
  simp [extendZero]

/-- Appending `0` to an increasing negative sequence keeps it increasing. -/
theorem extendZero_ordered {n : ℕ} {s : ℕ → ℝ}
    (hs : ∀ ⦃i j⦄, i < j → j < n + 1 → s i < s j) (hneg : s n < 0) :
    ∀ ⦃i j⦄, i < j → j < n + 2 → extendZero n s i < extendZero n s j := by
  refine ordered_of_succ fun i hi => ?_
  rw [extendZero_of_le s (by lia)]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_of_succ_lt_succ hi)) with h | rfl
  · rw [extendZero_of_le s (by lia)]
    exact hs (Nat.lt_succ_self i) (by lia)
  · rwa [extendZero_succ]

/-- Appending the root `0` of a polynomial vanishing at `0` to a list of roots. -/
theorem extendZero_isRoot {n : ℕ} {s : ℕ → ℝ} {Q : ℝ[X]}
    (hs : ∀ t < n + 1, Q.IsRoot (s t)) (h0 : Q.coeff 0 = 0) :
    ∀ t < n + 2, Q.IsRoot (extendZero n s t) := by
  intro t ht
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | rfl
  · rw [extendZero_of_le s (by lia)]
    exact hs t h
  · rwa [extendZero_succ, IsRoot.def, ← coeff_zero_eq_eval_zero]

/-- Two increasing sequences of `n + 1` negative roots of a polynomial of degree at most
`n + 2` vanishing at `0` agree. -/
theorem eq_of_negative_roots {Q : ℝ[X]} {n : ℕ} {s s' : ℕ → ℝ} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree ≤ n + 2) (h0 : Q.coeff 0 = 0)
    (hs : ∀ ⦃i j⦄, i < j → j < n + 1 → s i < s j) (hsn : s n < 0)
    (hsroot : ∀ t < n + 1, Q.IsRoot (s t))
    (hs' : ∀ ⦃i j⦄, i < j → j < n + 1 → s' i < s' j) (hs'n : s' n < 0)
    (hs'root : ∀ t < n + 1, Q.IsRoot (s' t)) {t : ℕ} (ht : t < n + 1) : s t = s' t := by
  have h := eq_of_ordered_roots hQ hdeg (extendZero_ordered hs hsn)
    (extendZero_isRoot hsroot h0) (extendZero_ordered hs' hs'n) (extendZero_isRoot hs'root h0)
    (i := t) (by lia)
  rwa [extendZero_of_le s (by lia), extendZero_of_le s' (by lia)] at h

/-- `s 0 < ⋯ < s n < 0` are roots of `Q`. -/
structure IsNegRoots (Q : ℝ[X]) (n : ℕ) (s : ℕ → ℝ) : Prop where
  /-- The sequence increases. -/
  mono : ∀ ⦃i j⦄, i < j → j < n + 1 → s i < s j
  /-- The last listed root is negative. -/
  last_neg : s n < 0
  /-- The listed numbers are roots. -/
  root : ∀ t < n + 1, Q.IsRoot (s t)

/-- Roots in the gaps of a sequence `x 0 < x 1 < ⋯ < x (n + 1) ≤ 0` are ordered negative
roots. -/
theorem isNegRoots_of_between {Q : ℝ[X]} {n : ℕ} {s x : ℕ → ℝ}
    (hs : ∀ t < n + 1, x t < s t ∧ s t < x (t + 1) ∧ Q.IsRoot (s t)) (hx : x (n + 1) ≤ 0) :
    IsNegRoots Q n s :=
  ⟨ordered_of_succ fun i hi => (hs i (by lia)).2.1.trans (hs (i + 1) hi).1,
    (hs n (by lia)).2.1.trans_le hx, fun t ht => (hs t ht).2.2⟩

/-- Two ordered lists of `n + 1` negative roots of a polynomial of degree at most `n + 2`
vanishing at `0` agree. -/
theorem IsNegRoots.eq {Q : ℝ[X]} {n : ℕ} {s s' : ℕ → ℝ} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree ≤ n + 2) (h0 : Q.coeff 0 = 0) (hs : IsNegRoots Q n s)
    (hs' : IsNegRoots Q n s') {t : ℕ} (ht : t < n + 1) : s t = s' t :=
  eq_of_negative_roots hQ hdeg h0 hs.mono hs.last_neg hs.root hs'.mono hs'.last_neg hs'.root ht

/-! ### Chains of root lists -/

/-- Below and above counts at a point of a sequence `U` interlacing `r`: `U t` has exactly `t`
of the points `r 0, …, r n` below it. -/
theorem below_above_of_between {n : ℕ} {r U : ℕ → ℝ}
    (hUR : ∀ i ≤ n, U i < r i ∧ r i < U (i + 1)) {t : ℕ} (ht : t ≤ n + 1) :
    (∀ i < t, r i < U t) ∧ ∀ i, t ≤ i → i ≤ n → U t < r i := by
  have hmono : ∀ ⦃i j⦄, i < j → j < n + 2 → U i < U j :=
    ordered_of_succ fun i hi => (hUR i (by lia)).1.trans (hUR i (by lia)).2
  refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
  · rcases eq_or_lt_of_le (show i + 1 ≤ t by lia) with h | h
    · rw [← h]
      exact (hUR i (by lia)).2
    · exact (hUR i (by lia)).2.trans (hmono h (by lia))
  · rcases eq_or_lt_of_le hi1 with rfl | h
    · exact (hUR t hi2).1
    · exact (hmono h (by lia)).trans (hUR i hi2).1

/-- Root lists `R k 0 < ⋯ < R k n` of the columns `k ≤ n + 1` of a weighted-triangle row:
column `0` has negative roots, the other columns have last root `0`, and the columns increase
entrywise below the last index. Both interlacing regimes extend this with their own closing
links. -/
structure RootChain (n : ℕ) (R : ℕ → ℕ → ℝ) : Prop where
  /-- Each column lists its roots increasingly. -/
  mono : ∀ k ≤ n + 1, ∀ ⦃i j⦄, i < j → j < n + 1 → R k i < R k j
  /-- Column `0` has negative roots. -/
  last_neg : R 0 n < 0
  /-- The other columns have the last root `0`. -/
  last_zero : ∀ k, k ≠ 0 → k ≤ n + 1 → R k n = 0
  /-- Chain, first link. -/
  chain_zero : ∀ i < n, R 0 i < R 1 i
  /-- Chain, middle links. -/
  chain_succ : ∀ k, k ≠ 0 → k ≤ n → ∀ i < n, R k i < R (k + 1) i

namespace RootChain

variable {n : ℕ} {R : ℕ → ℕ → ℝ}

theorem mono_le (L : RootChain n R) {k i j : ℕ} (hk : k ≤ n + 1) (hij : i ≤ j) (hj : j ≤ n) :
    R k i ≤ R k j := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (L.mono k hk h (by lia)).le

theorem zero_lt (L : RootChain n R) {k : ℕ} (hk0 : k ≠ 0) (hk : k ≤ n + 1) {i : ℕ}
    (hi : i ≤ n) : R 0 i < R k i := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · induction k with
    | zero => exact absurd rfl hk0
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · exact L.chain_zero i hi
      · exact (ih hk'.ne' (by lia)).trans (L.chain_succ k hk'.ne' (by lia) i hi)
  · rw [L.last_zero k hk0 hk]
    exact L.last_neg

theorem lt_of_lt (L : RootChain n R) {k l : ℕ} (hk0 : k ≠ 0) (hkl : k < l) (hl : l ≤ n + 1)
    {i : ℕ} (hi : i < n) : R k i < R l i := by
  induction l with
  | zero => lia
  | succ l ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkl) with h | rfl
    · exact (ih h (by lia)).trans (L.chain_succ l (by lia) (by lia) i hi)
    · exact L.chain_succ k hk0 (by lia) i hi

theorem lt_of_lt_of_lt (L : RootChain n R) {k l : ℕ} (hkl : k < l) (hl : l ≤ n + 1) {i : ℕ}
    (hi : i < n) : R k i < R l i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact L.zero_lt (by lia) hl hi.le
  · exact L.lt_of_lt hk.ne' hkl hl hi

theorem le_of_le (L : RootChain n R) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n + 1) {i : ℕ}
    (hi : i ≤ n) : R k i ≤ R l i := by
  rcases eq_or_lt_of_le hkl with rfl | hkl
  · exact le_rfl
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact (L.lt_of_lt_of_lt hkl hl hi).le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (L.zero_lt (by lia) hl le_rfl).le
  · rw [L.last_zero k hk.ne' (by lia), L.last_zero l (by lia) hl]

/-- A sequence interlacing column `0` with negative last entry is negative. -/
theorem neg_of_between (L : RootChain n R) {U : ℕ → ℝ}
    (hUR : ∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) (hUn : U (n + 1) < 0) {t : ℕ}
    (ht : t ≤ n + 1) : U t < 0 := by
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact (hUR t (by lia)).1.trans_le ((L.mono_le (by lia) (by lia : t ≤ n) le_rfl).trans
      L.last_neg.le)
  · exact hUn

end RootChain

/-! ### Shared steps of the weighted-triangle induction -/

variable {a b u c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

/-- Step 1: the roots of column `0` of row `m + 1` strictly interlace the listed roots of
column `0` of a root chain, given the signs of `p (m+1) 0` at those roots. -/
theorem exists_roots_column_zero_interlacing_of_rootChain (ha : ∀ m, 0 < a m) {n m : ℕ}
    {R : ℕ → ℕ → ℝ} (L : RootChain n R)
    (hdeg : (weightedTriangle a b u c w (m + 1) 0).natDegree = n + 2)
    (hlc : 0 < (weightedTriangle a b u c w (m + 1) 0).leadingCoeff)
    (hroot_sign : ∀ i ≤ n,
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (m + 1) 0).eval (R 0 i)) :
    ∃ U : ℕ → ℝ, (∀ t < n + 2, (weightedTriangle a b u c w (m + 1) 0).IsRoot (U t)) ∧
      (∀ i ≤ n, U i < R 0 i ∧ R 0 i < U (i + 1)) ∧ U (n + 1) < 0 := by
  set P := weightedTriangle a b u c w (m + 1) 0 with hP
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (R 0 0)
  rw [hdeg] at hL0sign
  let x : ℕ → ℝ := fun t => if t = 0 then L0 else if t ≤ n + 1 then R 0 (t - 1) else 0
  have hx0 : x 0 = L0 := by simp [x]
  have hxmid : ∀ t, t ≠ 0 → t ≤ n + 1 → x t = R 0 (t - 1) := fun t h0 h1 => by
    simp only [x, h0, h1, ↓reduceIte]
  have hxlast : x (n + 2) = 0 := by simp [x]
  obtain ⟨U, hU⟩ := exists_isRoot_between_of_alternating (f := P) (N := n + 2) (e := n + 2)
    (x := x) le_rfl
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rwa [hx0, hxmid 1 one_ne_zero (by lia)]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), hxmid (t + 1) (by lia) (by lia)]
        exact L.mono 0 (by lia) (by lia) (by lia)
      · rw [hxmid (n + 1) (by lia) le_rfl, hxlast]
        simpa using L.last_neg)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rwa [hx0]
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), show n + 2 - t = n + 1 - (t - 1) by lia]
        exact hroot_sign (t - 1) (by lia)
      · rw [hxlast, Nat.sub_self, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
        exact coeff_zero_weightedTriangle_zero_pos ha (by lia))
  refine ⟨U, fun t ht => (hU t ht).2.2, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · have h := (hU i (by lia)).2.1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h
  · have h := (hU (i + 1) (by lia)).1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h
  · have h := (hU (n + 1) (by lia)).2.1
    rwa [hxlast] at h

/-- Step 3, signs: the sign of column `k ≠ 0` of row `m + 1` at a negative root `x` of
column `k` of row `m`, given the signs of the other columns of row `m` at `x`. -/
theorem zero_lt_neg_one_pow_mul_eval_succ_of_isRoot (hu : ∀ m, 0 < u m)
    (hc : ∀ m, 0 ≤ c m) (hw : ∀ m k, 0 < w m k) {m n i k : ℕ} (hk0 : k ≠ 0) (hkm : k < m)
    (hi : i < n) {x : ℝ} (hx : x < 0) (hroot : (weightedTriangle a b u c w m k).IsRoot x)
    (hleft : ∀ k', k' < k →
      0 < (-1 : ℝ) ^ (n - i) * (weightedTriangle a b u c w m k').eval x)
    (hright : ∀ k', k < k' → k' < m →
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w m k').eval x) :
    0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (m + 1) k).eval x := by
  have h1 : 0 < u m * ((-1 : ℝ) ^ (n - i) * (weightedTriangle a b u c w m 0).eval x) :=
    mul_pos (hu _) (hleft 0 (by lia))
  have h2 : 0 ≤ c m * ((-1 : ℝ) ^ (n - i) * ∑ k' ∈ Ico 1 k,
      w m k' * (weightedTriangle a b u c w m k').eval x) := by
    refine mul_nonneg (hc _) ?_
    rw [mul_sum]
    refine sum_nonneg fun k' hk' => ?_
    rw [mul_left_comm]
    exact mul_nonneg (hw _ _).le (hleft k' (mem_Ico.mp hk').2).le
  have h3 : 0 ≤ (-1 : ℝ) ^ (n - i) * -1 * ∑ k' ∈ Ico k m,
      w m k' * (weightedTriangle a b u c w m k').eval x := by
    rw [← pow_succ, show n - i + 1 = n + 1 - i by lia, mul_sum]
    refine sum_nonneg fun k' hk' => ?_
    rcases eq_or_lt_of_le (mem_Ico.mp hk').1 with rfl | hlt
    · rw [hroot.eq_zero, mul_zero, mul_zero]
    · rw [mul_left_comm]
      exact mul_nonneg (hw _ _).le (hright k' hlt (mem_Ico.mp hk').2).le
  have h4 := mul_pos (neg_pos.mpr hx) (add_pos_of_pos_of_nonneg h1 h2)
  rw [weightedTriangle_succ_of_le hk0 hkm.le]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_finsetSum]
  rw [show n + 1 - i = n - i + 1 by lia, pow_succ]
  linarith

/-- Step 3: the negative roots of column `k ≠ 0` of row `m + 1` strictly interlace the listed
roots of column `k` of a root chain, given the signs of `p (m+1) k` at those roots. -/
theorem exists_isNegRoots_interlacing_of_rootChain (ha : ∀ m, 0 < a m) (hu : ∀ m, 0 < u m)
    (hw : ∀ m k, 0 < w m k) {n m k : ℕ} {R : ℕ → ℕ → ℝ} (L : RootChain n R) (hk0 : k ≠ 0)
    (hk : k ≤ n + 1) (hkm : k < m + 1)
    (hdeg : (weightedTriangle a b u c w (m + 1) k).natDegree = n + 2)
    (hlc : 0 < (weightedTriangle a b u c w (m + 1) k).leadingCoeff)
    (hlast : 0 < n → R k (n - 1) < R 0 n)
    (hsign : ∀ i < n,
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w (m + 1) k).eval (R k i)) :
    ∃ W : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (m + 1) k) n W ∧
      ∀ i < n, W i < R k i ∧ R k i < W (i + 1) := by
  set P := weightedTriangle a b u c w (m + 1) k with hP
  obtain ⟨ε, hεB, hε0, hεP⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero hk0)
    (coeff_one_weightedTriangle_pos ha hu (fun m k => (hw m k).le) hk0 hkm) L.last_neg
  obtain ⟨L0, hL0, hL0sign⟩ := exists_neg_eval_sign_of_leadingCoeff hlc (R 0 0)
  rw [hdeg] at hL0sign
  let x : ℕ → ℝ := fun t => if t = 0 then L0 else if t ≤ n then R k (t - 1) else ε
  have hx0 : x 0 = L0 := by simp [x]
  have hxmid : ∀ t, t ≠ 0 → t ≤ n → x t = R k (t - 1) := fun t h0 h1 => by
    simp only [x, h0, h1, ↓reduceIte]
  have hxlast : x (n + 1) = ε := by simp [x]
  have hL0ε : L0 < ε :=
    hL0.trans_le ((L.mono_le (k := 0) (by lia) (Nat.zero_le n) le_rfl).trans hεB.le)
  obtain ⟨W, hW⟩ := exists_isRoot_between_of_alternating (f := P) (N := n + 1) (e := n + 2)
    (x := x) (by lia)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rcases Nat.eq_zero_or_pos n with hn | hn
        · rwa [hx0, show (0 : ℕ) + 1 = n + 1 by lia, hxlast]
        · rw [hx0, hxmid 1 one_ne_zero (by lia)]
          exact hL0.trans_le (L.le_of_le (Nat.zero_le k) hk (Nat.zero_le n))
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t ht0.ne' (by lia), hxmid (t + 1) (by lia) (by lia)]
        exact L.mono k hk (by lia) (by lia)
      · rw [hteq, hxmid n (by lia) le_rfl, hxlast]
        exact (hlast (by lia)).trans hεB)
    (by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rwa [hx0]
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t ht0.ne' (by lia), show n + 2 - t = n + 1 - (t - 1) by lia]
        exact hsign (t - 1) (by lia)
      · rw [hxlast, show n + 2 - (n + 1) = 1 by lia, pow_one]
        linarith)
  refine ⟨W, isNegRoots_of_between hW (by rw [hxlast]; exact hε0.le), fun i hi => ⟨?_, ?_⟩⟩
  · have h := (hW i (by lia)).2.1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h
  · have h := (hW (i + 1) (by lia)).1
    rwa [hxmid (i + 1) (by lia) (by lia), Nat.add_sub_cancel] at h

/-- Step 4: the negative roots of column `k + 1` of row `m + 1` lie right of those of
column `k`, given the signs of column `k` of row `m` at the latter. -/
theorem exists_isNegRoots_succ_column (ha : ∀ m, 0 < a m) (hu : ∀ m, 0 < u m)
    (hc : ∀ m, 0 ≤ c m) (hw : ∀ m k, 0 < w m k) {n m k : ℕ} (hk0 : k ≠ 0) (hkm : k < m)
    {W : ℕ → ℝ} (hW : IsNegRoots (weightedTriangle a b u c w (m + 1) k) n W)
    (hsk : ∀ i ≤ n,
      0 < (-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w m k).eval (W i)) :
    ∃ Y : ℕ → ℝ, IsNegRoots (weightedTriangle a b u c w (m + 1) (k + 1)) n Y ∧
      ∀ i < n + 1, W i < Y i := by
  set Q := weightedTriangle a b u c w (m + 1) (k + 1) with hQ
  have hWle : ∀ ⦃i j⦄, i ≤ j → j ≤ n → W i ≤ W j := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (hW.mono h (by lia)).le
  have hQsign : ∀ i ≤ n, 0 < (-1 : ℝ) ^ (n + 2 - i) * Q.eval (W i) := by
    intro i hi
    have hsub := congrArg (eval (W i)) (weightedTriangle_sub_succ (a := a) (b := b) (u := u)
      (c := c) (w := w) (m := m) (j := k) hk0 hkm)
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one] at hsub
    rw [(hW.root i (by lia)).eq_zero] at hsub
    have hWneg : W i < 0 := (hWle hi le_rfl).trans_lt hW.last_neg
    have hcw : c m * W i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hc _) hWneg.le
    have hfac : 0 < (1 - c m * W i) * w m k :=
      mul_pos (by linarith) (hw _ _)
    rw [show n + 2 - i = n + 1 - i + 1 by lia, pow_succ]
    have hev : Q.eval (W i) = -((1 - c m * W i) * w m k *
        (weightedTriangle a b u c w m k).eval (W i)) := by linarith
    rw [hev]
    calc 0 < (1 - c m * W i) * w m k *
          ((-1 : ℝ) ^ (n + 1 - i) * (weightedTriangle a b u c w m k).eval (W i)) :=
          mul_pos hfac (hsk i hi)
      _ = _ := by ring
  obtain ⟨ε, hεB, hε0, hεQ⟩ := exists_eval_neg_of_coeff_zero_of_coeff_one_pos
    (coeff_zero_weightedTriangle_of_ne_zero (j := k + 1) (by lia))
    (coeff_one_weightedTriangle_pos ha hu (fun m k => (hw m k).le)
      (j := k + 1) (m := m + 1) (by lia) (by lia)) hW.last_neg
  let x : ℕ → ℝ := fun t => if t ≤ n then W t else ε
  have hxmid : ∀ t ≤ n, x t = W t := fun t ht => by simp only [x, ht, ↓reduceIte]
  have hxlast : x (n + 1) = ε := by simp [x]
  obtain ⟨Y, hY⟩ := exists_isRoot_between_of_alternating (f := Q) (N := n + 1) (e := n + 2)
    (x := x) (by lia)
    (by
      intro t ht
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | hteq
      · rw [hxmid t (by lia), hxmid (t + 1) (by lia)]
        exact hW.mono (Nat.lt_succ_self t) (by lia)
      · rw [hteq, hxmid n le_rfl, hxlast]
        exact hεB)
    (by
      intro t ht
      rcases lt_or_eq_of_le ht with ht' | rfl
      · rw [hxmid t (by lia)]
        exact hQsign t (by lia)
      · rw [hxlast, show n + 2 - (n + 1) = 1 by lia, pow_one]
        linarith)
  refine ⟨Y, isNegRoots_of_between hY (by rw [hxlast]; exact hε0.le), fun i hi => ?_⟩
  have h := (hY i hi).1
  rwa [hxmid i (by lia)] at h

end RealRooted.WeightedTriangle
