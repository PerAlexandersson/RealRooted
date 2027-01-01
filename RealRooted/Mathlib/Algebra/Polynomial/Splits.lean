/-
Copyright (c) 2026 Per Alexandersson, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson, Yaël Dillies
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
import RealRooted.Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Roots of splitting polynomials

Lemmas about the roots of a polynomial that splits, in particular the relation between the sign of
a splitting real polynomial at a non-root `x` and the parity of the number of its roots on either
side of `x`. Such parity statements are used to compare the values of two polynomials at a common
point from their root counts, for instance when proving interlacing.

## Main statements

* `Polynomial.Splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff`: Vieta's formula for the sum of
  the roots.
* `Polynomial.splits_of_finset_roots_of_natDegree_le_card`: a polynomial with at least
  `p.natDegree` distinct roots splits.
* `Polynomial.splits_of_card_roots_mul_comp_lt`: a strict root-count threshold for
  a product with a composition forces the outer polynomial to split.
* `Polynomial.Splits.eval_pos_iff_even_card_roots_gt`: for a splitting real polynomial with
  positive leading coefficient and a non-root `x`, `0 < p.eval x` holds iff the number of roots
  strictly above `x` is even.
* `Polynomial.Splits.eval_mul_eval_neg_of_odd_card_roots_gt_add`: an odd total count of roots above
  two non-root points forces `p.eval x * q.eval y < 0`.
* `Polynomial.Splits.even_intCard_roots_gt_sub_iff_eval_pos_iff`: two such polynomials have the
  same sign at a common non-root `x` iff the difference of their root counts above `x` is even.
* `Polynomial.exists_isRoot_Ioo_of_eval_mul_neg`: a strict sign change of a real polynomial
  forces a root in between (the intermediate value theorem).
-/

public section

noncomputable section

/-- Two consecutive values of an alternating sign pattern have opposite signs. -/
theorem mul_neg_of_neg_one_pow_mul_pos {a b : ℝ} {n : ℕ}
    (ha : 0 < (-1 : ℝ) ^ n * a) (hb : 0 < (-1 : ℝ) ^ (n + 1) * b) : a * b < 0 := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> simp only [h, pow_succ] at ha hb <;> nlinarith

namespace Polynomial

/-- A real polynomial with strictly opposite signs at `a < b` has a root in `Set.Ioo a b`. -/
theorem exists_isRoot_Ioo_of_eval_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.IsRoot c := by
  rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab.le p.continuous.continuousOn ⟨hb, ha⟩
  · exact intermediate_value_Ioo hab.le p.continuous.continuousOn ⟨ha, hb⟩

/-- The length of a list representing all roots of a splitting polynomial is
its natural degree. -/
theorem Splits.length_eq_natDegree_of_coe_eq_roots
    {K : Type*} [Field K] {p : K[X]} (hp : p.Splits)
    {rs : List K} (hrs : (↑rs : Multiset K) = p.roots) :
    rs.length = p.natDegree := by
  rw [← Multiset.coe_card, hrs, ← hp.natDegree_eq_card_roots]

/-- A splitting polynomial has as many sorted roots as its natural degree. -/
theorem Splits.length_sort_roots {K : Type*} [Field K] [LinearOrder K] {p : K[X]}
    (hp : p.Splits) : (p.roots.sort (· ≤ ·)).length = p.natDegree :=
  hp.length_eq_natDegree_of_coe_eq_roots (Multiset.sort_eq _ _)

/-- A splitting polynomial is its leading coefficient times the product of the linear factors
over its roots, listed in increasing order. -/
theorem Splits.eq_C_mul_prod_sort_roots {K : Type*} [Field K] [LinearOrder K] {p : K[X]}
    (hp : p.Splits) :
    p = C p.leadingCoeff * ((p.roots.sort (· ≤ ·)).map fun a => X - C a).prod := by
  conv_lhs => rw [hp.eq_prod_roots, ← Multiset.sort_eq p.roots (· ≤ ·)]
  rw [Multiset.map_coe, Multiset.prod_coe]

/-- Vieta's root-sum formula in division form. -/
theorem Splits.sum_roots_eq_neg_nextCoeff_div_leadingCoeff
    {K : Type*} [Field K] {p : K[X]} (hp : p.Splits)
    (hlc : p.leadingCoeff ≠ 0) :
    p.roots.sum = -p.nextCoeff / p.leadingCoeff := by
  rw [hp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
  field_simp

/-- A polynomial splits if a submultiset of its roots already has cardinality
at least its natural degree. -/
theorem splits_of_le_roots_of_natDegree_le_card
    {K : Type*} [Field K] {p : K[X]} {s : Multiset K}
    (hsub : s ≤ p.roots) (hdeg : p.natDegree ≤ s.card) : p.Splits := by
  rw [splits_iff_card_roots]
  exact le_antisymm (card_roots' p) (hdeg.trans (Multiset.card_le_card hsub))

/-- A polynomial splits if a finset of roots already has cardinality at least
its natural degree. -/
theorem splits_of_finset_roots_of_natDegree_le_card
    {K : Type*} [Field K] {p : K[X]} {s : Finset K}
    (hroot : ∀ x ∈ s, p.IsRoot x) (hdeg : p.natDegree ≤ s.card) : p.Splits := by
  by_cases hp : p = 0
  · simp [hp]
  refine splits_of_le_roots_of_natDegree_le_card (s := s.val) ?_ ?_
  · rw [Multiset.le_iff_subset s.nodup]
    exact fun x hx => (mem_roots hp).mpr (hroot x (by simpa using hx))
  · simpa using hdeg

/-- A polynomial splits as soon as its root count is within one of its degree.
After removing every linear factor, a remaining polynomial of degree at most one
would itself split, so it cannot retain any positive degree. -/
theorem splits_of_natDegree_le_card_roots_add_one
    {K : Type*} [Field K] {f : K[X]} (h : f.natDegree ≤ f.roots.card + 1) :
    f.Splits := by
  obtain ⟨q, _, hdeg, hroots⟩ := exists_prod_multiset_X_sub_C_mul f
  have hq : q.Splits := Splits.of_natDegree_le_one (by lia)
  have hz : q.natDegree = 0 := by rw [hq.natDegree_eq_card_roots, hroots, Multiset.card_zero]
  exact splits_iff_card_roots.mpr (by lia)

/-- A nonsplitting polynomial misses at least two roots, counted with multiplicity. -/
theorem card_roots_add_two_le_natDegree_of_not_splits
    {K : Type*} [Field K] {f : K[X]} (hf : ¬ f.Splits) :
    f.roots.card + 2 ≤ f.natDegree := by
  have h := mt (splits_of_natDegree_le_card_roots_add_one (f := f)) hf
  lia

/-- A strict root-count threshold for a product with a composition forces the
outer polynomial to split. Multiplicities and shared roots are allowed.
This is the root-count criterion proposed in RealRooted issue #1675. -/
theorem splits_of_card_roots_mul_comp_lt
    {K : Type*} [Field K] {f g h : K[X]} {N : ℕ}
    (hf : f ≠ 0) (hg : g.natDegree ≠ 0) (hh : h ≠ 0)
    (hdeg : f.natDegree ≤ N)
    (hcount : h.natDegree + g.natDegree * N <
      (h * f.comp g).roots.card + 2 * g.natDegree) :
    f.Splits := by
  by_contra hn
  have hgap := card_roots_add_two_le_natDegree_of_not_splits hn
  have hcomp : f.comp g ≠ 0 := fun h0 =>
    (comp_eq_zero_iff.mp h0).elim hf fun ⟨_, hc⟩ => hg (by rw [hc, natDegree_C])
  rw [roots_mul (mul_ne_zero hh hcomp), Multiset.card_add] at hcount
  nlinarith [card_roots_comp_le hf hg, card_roots' h,
    Nat.mul_le_mul_left g.natDegree (hgap.trans hdeg)]

/-- Sign of `prod (x - r)` over a multiset of reals, normalized by
`(-1) ^ #{r | x < r}`, provided none of the factors vanish. -/
private lemma prod_sub_mul_neg_one_pow_pos
    (s : Multiset ℝ) (x : ℝ) (hx : ∀ r ∈ s, r ≠ x) :
    0 < (s.map (fun r => x - r)).prod * (-1) ^ (s.filter (x < ·)).card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
      have iht := ih fun r hr => hx r (Multiset.mem_cons_of_mem hr)
      rcases lt_or_gt_of_ne (hx a (Multiset.mem_cons_self a t)) with hlt | hgt
      · simp [Multiset.filter_cons_of_neg _ hlt.le.not_gt]
        nlinarith
      · simp [Multiset.filter_cons_of_pos _ hgt, pow_succ]
        nlinarith

/-- Sign-count bridge for a nonzero splitting real polynomial.  At a non-root
`x`, `p.eval x`, the leading coefficient, and the parity of the roots strictly
above `x` have positive normalized product. -/
theorem Splits.eval_mul_leadingCoeff_neg_one_pow_pos
    {p : ℝ[X]} (hp_ne : p ≠ 0) (hp : p.Splits) {x : ℝ} (hx : ¬ p.IsRoot x) :
    0 < p.eval x * p.leadingCoeff * (-1) ^ (p.roots.filter (x < ·)).card := by
  have hroots : ∀ r ∈ p.roots, r ≠ x := by
    rintro r hr rfl
    simp_all
  convert mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hp_ne))
    (prod_sub_mul_neg_one_pow_pos p.roots x hroots) using 1
  rw [hp.eval_eq_prod_roots x]
  ring

/-- Sign of a splitting polynomial at a non-root, counted by roots strictly
above the point. -/
theorem Splits.eval_pos_iff_even_card_roots_gt
    {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : ¬ p.IsRoot x) :
    (0 < p.eval x ↔ Even (p.roots.filter (x < ·)).card) := by
  have h := hp.eval_mul_leadingCoeff_neg_one_pow_pos
    (leadingCoeff_ne_zero.mp (ne_of_gt hlc)) hx
  rcases Nat.even_or_odd (p.roots.filter (x < ·)).card with hn | hn
  · rw [hn.neg_one_pow] at h
    exact iff_of_true (by nlinarith) hn
  · rw [hn.neg_one_pow] at h
    exact iff_of_false (by nlinarith) (Nat.not_even_iff_odd.mpr hn)

/-- Negative sign of a splitting polynomial at a non-root, counted by roots
strictly above the point. -/
theorem Splits.eval_neg_iff_odd_card_roots_gt
    {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : ¬ p.IsRoot x) :
    (p.eval x < 0 ↔ Odd (p.roots.filter (x < ·)).card) := by
  let n := (p.roots.filter (x < ·)).card
  have hpos : 0 < p.eval x ↔ Even n :=
    hp.eval_pos_iff_even_card_roots_gt hlc hx
  have hne : p.eval x ≠ 0 := by simpa [Polynomial.IsRoot.def] using hx
  grind

/-- For two splitting polynomials with positive leading coefficients, the
parity of the combined count of roots strictly above `x` records whether their
values at `x` have the same sign. -/
theorem Splits.even_card_roots_gt_add_iff_eval_pos_iff
    {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hp_pos : 0 < p.leadingCoeff) (hq_pos : 0 < q.leadingCoeff)
    {x : ℝ} (hxp : ¬ p.IsRoot x) (hxq : ¬ q.IsRoot x) :
    (Even ((p.roots.filter (x < ·)).card + (q.roots.filter (x < ·)).card) ↔
      (0 < p.eval x ↔ 0 < q.eval x)) := by
  rw [hp.eval_pos_iff_even_card_roots_gt hp_pos hxp,
    hq.eval_pos_iff_even_card_roots_gt hq_pos hxq, ← Nat.even_add]

/-- If the strict-upper root counts at possibly different non-root thresholds
have odd combined parity, then the two endpoint values have opposite signs. -/
theorem Splits.eval_mul_eval_neg_of_odd_card_roots_gt_add
    {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hp_pos : 0 < p.leadingCoeff) (hq_pos : 0 < q.leadingCoeff)
    {x y : ℝ} (hxp : ¬ p.IsRoot x) (hyq : ¬ q.IsRoot y)
    (hodd :
      Odd ((p.roots.filter (x < ·)).card +
        (q.roots.filter (y < ·)).card)) :
    p.eval x * q.eval y < 0 := by
  have hp_even := hp.eval_pos_iff_even_card_roots_gt hp_pos hxp
  have hq_even := hq.eval_pos_iff_even_card_roots_gt hq_pos hyq
  rw [mul_neg_iff]
  grind [Nat.odd_add, Polynomial.IsRoot.def, Nat.not_even_iff_odd]

/-- Upper-threshold difference form of the sign/parity bridge.

The signed integer difference of the counts of roots strictly above `x` of two
splitting polynomials with positive leading coefficients is even exactly when
their values at a common non-root `x` share a sign. -/
theorem Splits.even_intCard_roots_gt_sub_iff_eval_pos_iff
    {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hp_pos : 0 < p.leadingCoeff) (hq_pos : 0 < q.leadingCoeff)
    {x : ℝ} (hxp : ¬ p.IsRoot x) (hxq : ¬ q.IsRoot x) :
    (Even (((p.roots.filter (x < ·)).card : ℤ) -
        (q.roots.filter (x < ·)).card) ↔
      (0 < p.eval x ↔ 0 < q.eval x)) := by
  have hep := hp.eval_pos_iff_even_card_roots_gt hp_pos hxp
  have heq := hq.eval_pos_iff_even_card_roots_gt hq_pos hxq
  grind

end Polynomial
