module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.OrderedRoots
import RealRooted.Basic.ProperPosition
import RealRooted.FiniteFreeAdditive.LeakeRyderDegrees
import RealRooted.FiniteFreeAdditive.LeakeRyderInterlacing
import RealRooted.FiniteFreeAdditive.LeakeRyderRootWindow
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.RootLocation.Basic
import RealRooted.RootPolynomial
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Polynomial.Roots

/-!
# Weyl inequalities for finite-free additive convolution

We prove the full interior-root inequalities displayed after Corollary 1.7
in Leake--Ryder, *On the Further Structure of the Finite Free Convolutions*,
arXiv:1811.06382v1. The proof deletes the largest input roots, transports
successor-degree interlacing through convolution, and applies the upper
root bound to the remaining factors. It includes repeated roots and
arbitrary nonzero leading coefficients, and does not use Horn inequalities.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Adding input root factors can only lower the existing increasing output
order statistics. The kernel and the smaller input may both be deficient. -/
private theorem convolution_getD_le_of_add
    (n : ℕ) (s t u : Multiset ℝ)
    (hst : s.card + t.card ≤ n) (hu : u.card ≤ n)
    (hsu : n ≤ s.card + u.card) (i : ℕ) (hi : i < s.card + u.card - n) :
    ((finiteFreeAdditiveConvolution n (rootPolynomial (s + t))
        (rootPolynomial u)).roots.sort (· ≤ ·)).getD i 0 ≤
      ((finiteFreeAdditiveConvolution n (rootPolynomial s)
        (rootPolynomial u)).roots.sort (· ≤ ·)).getD i 0 := by
  induction t using Multiset.induction_on with
  | empty => simp only [Multiset.card_zero, add_zero] at hst ⊢; rfl
  | @cons a t ih =>
    have ht : s.card + t.card < n := by simp only [Multiset.card_cons] at hst; lia
    have hsmall := finiteFreeAdditiveConvolution_ne_zero_and_natDegree (n := n)
      (rootPolynomial_ne_zero (s + t)) (rootPolynomial_ne_zero u)
      (by simp only [natDegree_rootPolynomial, Multiset.card_add]; lia)
      (by simpa only [natDegree_rootPolynomial] using hu)
      (by simp only [natDegree_rootPolynomial, Multiset.card_add]; lia)
    have hstep := interlaces_finiteFreeAdditiveConvolution_mul_X_sub_C
      (rootPolynomial_ne_zero (s + t)) (rootPolynomial_splits (s + t))
      (rootPolynomial_ne_zero u) (rootPolynomial_splits u)
      (by simpa only [natDegree_rootPolynomial, Multiset.card_add] using ht)
      (by simpa only [natDegree_rootPolynomial] using hu)
      (by simp only [natDegree_rootPolynomial, Multiset.card_add]; lia) a
    have hi' : i < (finiteFreeAdditiveConvolution n (rootPolynomial (s + t))
        (rootPolynomial u)).natDegree := by
      rw [hsmall.2]
      simp only [natDegree_rootPolynomial, Multiset.card_add]
      lia
    have hbound := (hstep.orderedRoot_bounds_of_natDegree rfl
      hstep.2.2.1.symm ⟨i, hi'⟩).1
    have heq : rootPolynomial (s + a ::ₘ t) =
        (X - C a) * rootPolynomial (s + t) := by
      simp only [rootPolynomial, Multiset.map_add, Multiset.map_cons,
        Multiset.prod_add, Multiset.prod_cons]
      ring
    rw [heq]
    exact hbound.trans (ih (by lia))

/-- The first `k + 1` roots of a sorted list have upper bound its `k`th entry. -/
private theorem rootPolynomial_take_isRealRootedIn
    {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·)) {k : ℕ} (hk : k < xs.length) :
    IsRealRootedIn (Iic (xs.getD k 0))
      (rootPolynomial (xs.take (k + 1) : Multiset ℝ)) := by
  refine ⟨rootPolynomial_ne_zero _, rootPolynomial_splits _, ?_⟩
  intro r hr
  rw [roots_rootPolynomial, Multiset.mem_coe, List.mem_take_iff_getElem] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  have hjlen : j < xs.length := lt_of_lt_of_le hj (min_le_right _ _)
  have hjk : j ≤ k := by have := lt_of_lt_of_le hj (min_le_left _ _); lia
  change xs[j] ≤ xs.getD k 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rcases hjk.eq_or_lt with heq | hlt
  · subst j
    rfl
  · exact hs.rel_getElem_of_lt hjlen hk hlt

/-- Scalar normalizations of the input polynomials do not affect convolution roots. -/
private theorem roots_convolution_rootPolynomial
    {n : ℕ} {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hps : p.Splits) (hqs : q.Splits) :
    (finiteFreeAdditiveConvolution n (rootPolynomial p.roots)
      (rootPolynomial q.roots)).roots = (finiteFreeAdditiveConvolution n p q).roots := by
  have hp_eq : C p.leadingCoeff * rootPolynomial p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp hps)
  have hq_eq : C q.leadingCoeff * rootPolynomial q.roots = q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp hqs)
  conv_rhs => rw [← hp_eq, ← hq_eq]
  rw [finiteFreeAdditiveConvolution_C_mul_left, finiteFreeAdditiveConvolution_C_mul_right,
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hp),
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hq)]

/-- Splitting the sorted roots of `p` after the first `k + 1` entries. -/
private theorem exists_split_roots_take {n : ℕ} {p : ℝ[X]} (hps : p.Splits)
    (hpn : p.natDegree = n) {k : ℕ} (hk : k < n) :
    ∃ s t : Multiset ℝ, s.card = k + 1 ∧ t.card = n - (k + 1) ∧ s + t = p.roots ∧
      IsRealRootedIn (Iic (orderedRoot p n ⟨k, hk⟩)) (rootPolynomial s) := by
  have hlen : (p.roots.sort (· ≤ ·)).length = n := by
    rw [Multiset.length_sort, splits_iff_card_roots.mp hps, hpn]
  refine ⟨((p.roots.sort (· ≤ ·)).take (k + 1) : List ℝ),
    ((p.roots.sort (· ≤ ·)).drop (k + 1) : List ℝ), ?_, ?_, ?_,
    rootPolynomial_take_isRealRootedIn (Multiset.pairwise_sort p.roots (· ≤ ·)) (k := k)
      (by lia)⟩
  · simp only [Multiset.coe_card, List.length_take, hlen]; lia
  · simp only [Multiset.coe_card, List.length_drop, hlen]
  · rw [Multiset.coe_add, List.take_append_drop]; exact Multiset.sort_eq _ _

/-- **Weyl inequalities for finite-free additive convolution.** In decreasing
one-based root notation this is `λ_{i+j-1}(p ⊞ₙ q) ≤ λᵢ(p) + λⱼ(q)`.
The library uses increasing root order, so the indices are complemented in `n`.
No monicity, simple-root or leading-sign hypotheses are imposed. -/
theorem orderedRoot_finiteFreeAdditiveConvolution_weyl
    {n : ℕ} {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hps : p.Splits) (hqs : q.Splits)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n)
    (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j - 1 ≤ n) :
    orderedRoot (finiteFreeAdditiveConvolution n p q) n ⟨n - (i + j - 1), by lia⟩ ≤
      orderedRoot p n ⟨n - i, by lia⟩ + orderedRoot q n ⟨n - j, by lia⟩ := by
  obtain ⟨s, t, hs, ht, hst, hp_bound⟩ :=
    exists_split_roots_take hps hpn (k := n - i) (by lia)
  obtain ⟨u, v, hu, hv, huv, hq_bound⟩ :=
    exists_split_roots_take hqs hqn (k := n - j) (by lia)
  have hpc := splits_iff_card_roots.mp hps
  have hqc := splits_iff_card_roots.mp hqs
  have hsd : (rootPolynomial s).natDegree ≤ n := by rw [natDegree_rootPolynomial]; lia
  have hud : (rootPolynomial u).natDegree ≤ n := by rw [natDegree_rootPolynomial]; lia
  have hsu : n ≤ (rootPolynomial s).natDegree + (rootPolynomial u).natDegree := by
    simp only [natDegree_rootPolynomial]; lia
  have hk : n - (i + j - 1) < s.card + u.card - n := by lia
  have hfirst := convolution_getD_le_of_add n s t (u + v) (by lia)
    (by rw [Multiset.card_add]; lia) (by rw [Multiset.card_add]; lia)
    (n - (i + j - 1)) (by rw [Multiset.card_add]; lia)
  have hsecond := convolution_getD_le_of_add n u v s (by lia) (by lia) (by lia)
    (n - (i + j - 1)) (by lia)
  rw [finiteFreeAdditiveConvolution_comm n (rootPolynomial (u + v)) (rootPolynomial s),
    finiteFreeAdditiveConvolution_comm n (rootPolynomial u) (rootPolynomial s)] at hsecond
  have hout := hp_bound.finiteFreeAdditiveConvolution_Iic_of_degree_sum (n := n) hq_bound
    hsd hud hsu
  have houtdeg := finiteFreeAdditiveConvolution_ne_zero_and_natDegree (n := n)
    hp_bound.ne_zero hq_bound.ne_zero hsd hud hsu
  have hlast := hout.mem_of_mem_roots (orderedRoot_mem_roots (n := s.card + u.card - n)
    (by rw [splits_iff_card_roots.mp hout.splits, houtdeg.2]
        simp only [natDegree_rootPolynomial]) ⟨n - (i + j - 1), hk⟩)
  rw [hst, huv, roots_convolution_rootPolynomial hp hq hps hqs] at hfirst
  rw [huv] at hsecond
  exact (hfirst.trans hsecond).trans hlast

end RealRooted
