module

public import RealRooted.Transforms.BrandenE.Eigenpolynomials
import RealRooted.Transforms.BrandenE.Interlacing
import RealRooted.Transforms.BrandenE.IntervalPreserver
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.Interlacing.Multiplicity
import RealRooted.Interlacing.ReversalCommonFactor
import RealRooted.Wronskian.Converse
import RealRooted.Wronskian.WeakForward
import Mathlib.Tactic

/-!
# Brändén's `E` transform preserves interlacing of consecutive degrees

P. Brändén (arXiv:math/0403364, Theorem 4.6; here `brandenE_strictInterl_of_rootwiseLE`) showed
that `E` turns a rootwise comparison `f ≤ g` of monic same-degree polynomials rooted in
`[-1, 0]` into interlacing `E f ≪ E g`.  This file deduces the consecutive-degree version
needed in [RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357):

* `interlaces_brandenE`: if `p` and `q` are rooted in `[-1, 0]` and `p` interlaces `q`
  (so `deg q = deg p + 1`), then `E p` interlaces `E q`.

For monic `p` and `q` the roots satisfy `(X + 1) p ≤ q ≤ X p` rootwise, so Theorem 4.6 gives the
ordered same-degree triple `E ((X + 1) p) ≪ E q ≪ E (X p)`.  The difference of the outer terms
is `E p`.  Its Wronskian against `E q` is the sum of the two nonnegative Wronskians of the
triple (`wronskian_eval_nonneg_of_strictInterl`), and a root of `E q` of multiplicity `k` is a
root of both outer terms of multiplicity at least `k - 1`, hence of `E p`.  The weak Wronskian
converse `strictInterl_of_wronskian_eval_nonneg` then gives the interlacing.

* `interlaces_brandenEEigenpoly`: consequently, for `n ≥ 2`, the monic eigenpolynomials of `E`
  (`brandenEEigenpoly`, the barycentric-subdivision eigenpolynomials of Delucchi–Pixton–Sabalka,
  arXiv:1002.3201) interlace consecutively: `E_n` interlaces `E_{n+1}` (weakly).  This is
  `IsTriangularOperator.interlaces_triangularEigenpoly` with the root domain `[-1, 0]`.  The
  case `n = 1` is excluded since `E_1` is not unique (`E` fixes every monic linear polynomial).
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

/-- Prepending a lower bound of the larger roots to the interlaced roots gives a rootwise
smaller list. -/
private theorem forall₂_cons_of_listInterlaces :
    ∀ {ss rs : List ℝ} {a r : ℝ}, ListInterlaces ss (r :: rs) → a ≤ r →
      List.Forall₂ (· ≤ ·) (a :: ss) (r :: rs)
  | [], [], _, _, _, har => List.Forall₂.cons har List.Forall₂.nil
  | [], _ :: _, _, _, h, _ => by simp [ListInterlaces] at h
  | _ :: _, [], _, _, h, _ => by simp [ListInterlaces] at h
  | _ :: _, _ :: _, _, _, h, har =>
    List.Forall₂.cons har (forall₂_cons_of_listInterlaces h.2.2 h.2.1)

/-- Appending an upper bound of the larger roots to the interlaced roots gives a rootwise
larger list. -/
private theorem forall₂_append_of_listInterlaces {b : ℝ} :
    ∀ {ss rs : List ℝ} {r : ℝ}, ListInterlaces ss (r :: rs) → (∀ x ∈ r :: rs, x ≤ b) →
      List.Forall₂ (· ≤ ·) (r :: rs) (ss ++ [b])
  | [], [], _, _, hb => List.Forall₂.cons (hb _ (by simp)) List.Forall₂.nil
  | [], _ :: _, _, h, _ => by simp [ListInterlaces] at h
  | _ :: _, [], _, h, _ => by simp [ListInterlaces] at h
  | _ :: _, _ :: _, r, h, hb => List.Forall₂.cons h.1
      (forall₂_append_of_listInterlaces h.2.2 fun x hx => hb x (List.mem_cons_of_mem r hx))

/-- A sorted list representing the roots is their sorted root list. -/
private theorem sort_roots_eq {f : ℝ[X]} {xs : List ℝ} (hxs : xs.Pairwise (· ≤ ·))
    (h : (xs : Multiset ℝ) = f.roots) : f.roots.sort (· ≤ ·) = xs := by
  rw [← h]
  exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hxs
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))

/-- If `p` interlaces `q` and both are rooted in `[-1, 0]`, then `(X + 1) p ≤ q ≤ X p`
rootwise. -/
private theorem rootwiseLE_of_interlaces {p q : ℝ[X]} (hpI : IsRealRootedIn (Icc (-1) 0) p)
    (hqI : IsRealRootedIn (Icc (-1) 0) q) (hpq : Interlaces p q) :
    RootwiseLE ((X - C (-1)) * p) q ∧ RootwiseLE q (X * p) := by
  obtain ⟨⟨-, hqs⟩, ⟨hp0, -⟩, hdeg, rs, ss, hrs, hss, hrs_eq, hss_eq, hint⟩ := hpq
  rcases rs with _ | ⟨r, rs⟩
  · have hcard := splits_iff_card_roots.mp hqs
    rw [← hrs_eq] at hcard
    simp only [Multiset.coe_nil, Multiset.card_zero] at hcard
    lia
  have hq_sort := sort_roots_eq hrs hrs_eq
  have hss_ge : ∀ x ∈ ss, (-1 : ℝ) ≤ x := fun x hx =>
    (hpI.mem_of_mem_roots (by rw [← hss_eq]; exact Multiset.mem_coe.2 hx)).1
  have hss_le : ∀ x ∈ ss, x ≤ 0 := fun x hx =>
    (hpI.mem_of_mem_roots (by rw [← hss_eq]; exact Multiset.mem_coe.2 hx)).2
  have hrs_le : ∀ x ∈ r :: rs, x ≤ 0 := fun x hx =>
    (hqI.mem_of_mem_roots (by rw [← hrs_eq]; exact Multiset.mem_coe.2 hx)).2
  have hlo : (((-1 : ℝ) :: ss : List ℝ) : Multiset ℝ) = ((X - C (-1)) * p).roots := by
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hp0), roots_X_sub_C, ← hss_eq,
      Multiset.singleton_add, Multiset.cons_coe]
  have hhi : ((ss ++ [0] : List ℝ) : Multiset ℝ) = (X * p).roots := by
    rw [roots_mul (mul_ne_zero X_ne_zero hp0), roots_X, ← hss_eq, ← Multiset.coe_add,
      add_comm]
    rfl
  constructor
  · rw [RootwiseLE, hq_sort, sort_roots_eq (List.pairwise_cons.2 ⟨hss_ge, hss⟩) hlo]
    exact forall₂_cons_of_listInterlaces hint
      (hqI.mem_of_mem_roots (by rw [← hrs_eq]; simp)).1
  · rw [RootwiseLE, hq_sort, sort_roots_eq (List.pairwise_append.2 ⟨hss, by simp,
      fun x hx y hy => by rw [List.mem_singleton.1 hy]; exact hss_le x hx⟩) hhi]
    exact forall₂_append_of_listInterlaces hint hrs_le

/-- The `E` transform of a monic polynomial has positive leading coefficient. -/
private theorem hasPosLeadingCoeff_brandenE_of_monic {f : ℝ[X]} (hf : f.Monic) :
    HasPosLeadingCoeff (brandenE f) := by
  rw [HasPosLeadingCoeff, leadingCoeff_brandenE hf.ne_zero, hf.leadingCoeff, one_mul]
  exact_mod_cast Nat.factorial_pos _

/-- The `E` transform of a monic polynomial rooted in `[-1, 0]` splits. -/
private theorem splits_brandenE_of_monic {f : ℝ[X]} (hf : f.Monic)
    (hfI : IsRealRootedIn (Icc (-1) 0) f) : (brandenE f).Splits :=
  ((brandenE_isPFPolynomial_of_roots_mem_Icc hfI.splits (hasPosLeadingCoeff_of_monic hf)
    fun _ hr => hfI.mem_of_mem_roots hr).ne_zero_and_splits
    (hasPosLeadingCoeff_brandenE_of_monic hf).ne_zero).2

/-- The `[-1, 0]` root box of a polynomial rooted in `[-1, 0]`, in the form used by
`brandenE_strictInterl_of_rootwiseLE`. -/
private theorem roots_box {f : ℝ[X]} (hf : IsRealRootedIn (Icc (-1) 0) f) :
    ∀ r ∈ f.roots, (-1 : ℝ) ≤ r ∧ r ≤ 0 := fun _ hr => hf.mem_of_mem_roots hr

/-- The monic case of `interlaces_brandenE`. -/
private theorem interlaces_brandenE_of_monic {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic)
    (hpI : IsRealRootedIn (Icc (-1) 0) p) (hqI : IsRealRootedIn (Icc (-1) 0) q)
    (hpq : Interlaces p q) : Interlaces (brandenE p) (brandenE q) := by
  have hdeg : p.natDegree + 1 = q.natDegree := hpq.2.2.1
  obtain ⟨hle₁, hle₂⟩ := rootwiseLE_of_interlaces hpI hqI hpq
  have hm₁ : ((X - C (-1)) * p).Monic := (monic_X_sub_C _).mul hp
  have hm₂ : (X * p).Monic := monic_X.mul hp
  have hI₁ : IsRealRootedIn (Icc (-1) 0) ((X - C (-1)) * p) :=
    (IsRealRootedIn.X_sub_C (by norm_num)).mul hpI
  have hI₂ : IsRealRootedIn (Icc (-1) 0) (X * p) := (IsRealRootedIn.X (by norm_num)).mul hpI
  have hd₁ : ((X - C (-1)) * p).natDegree = q.natDegree := by
    rw [natDegree_mul (X_sub_C_ne_zero _) hp.ne_zero, natDegree_X_sub_C]
    lia
  have hd₂ : (X * p).natDegree = q.natDegree := by
    rw [natDegree_mul X_ne_zero hp.ne_zero, natDegree_X]
    lia
  have hAG := brandenE_strictInterl_of_rootwiseLE hm₁ hq hI₁.splits hqI.splits hd₁ rfl
    (by lia) (roots_box hI₁) (roots_box hqI) hle₁
  have hGB := brandenE_strictInterl_of_rootwiseLE hq hm₂ hqI.splits hI₂.splits rfl hd₂
    (by lia) (roots_box hqI) (roots_box hI₂) hle₂
  have hA := hasPosLeadingCoeff_brandenE_of_monic hm₁
  have hB := hasPosLeadingCoeff_brandenE_of_monic hm₂
  have hG := hasPosLeadingCoeff_brandenE_of_monic hq
  have hu := hasPosLeadingCoeff_brandenE_of_monic hp
  have hsub : brandenE p = brandenE ((X - C (-1)) * p) - brandenE (X * p) := by
    rw [show (X - C (-1)) * p = X * p + p by rw [map_neg, C_1]; ring, brandenE_add,
      add_sub_cancel_left]
  have hW : ∀ t, 0 ≤ (wronskian (brandenE p) (brandenE q)).eval t := by
    intro t
    rw [hsub, sub_eq_add_neg, wronskian_add_left, wronskian_neg_left, wronskian_neg_eq,
      eval_add]
    exact add_nonneg (wronskian_eval_nonneg_of_strictInterl hG hA hAG t)
      (wronskian_eval_nonneg_of_strictInterl hB hG hGB t)
  have hmult : ∀ r, (brandenE q).rootMultiplicity r ≤ (brandenE p).rootMultiplicity r + 1 := by
    intro r
    have h₁ := (hAG.rootMultiplicity_le_add_one r).1
    have h₂ := (hGB.rootMultiplicity_le_add_one r).2
    have hdvd : (X - C r) ^ ((brandenE q).rootMultiplicity r - 1) ∣ brandenE p := by
      rw [hsub]
      exact dvd_sub ((pow_dvd_pow _ (by lia)).trans (pow_rootMultiplicity_dvd _ r))
        ((pow_dvd_pow _ (by lia)).trans (pow_rootMultiplicity_dvd _ r))
    have := (le_rootMultiplicity_iff hu.ne_zero).2 hdvd
    lia
  have hdp := natDegree_brandenE hp.ne_zero
  have hdq := natDegree_brandenE hq.ne_zero
  exact (strictInterl_of_wronskian_eval_nonneg hG hu (splits_brandenE_of_monic hq hqI)
    (splits_brandenE_of_monic hp hpI) (by lia) (by lia) hmult hW).toInterlaces (by lia)

/-- **`E` preserves interlacing of consecutive degrees on `[-1, 0]`.** If `p` and `q` are
rooted in `[-1, 0]` and `p` interlaces `q`, then `E p` interlaces `E q`. -/
theorem interlaces_brandenE {p q : ℝ[X]} (hpI : IsRealRootedIn (Icc (-1) 0) p)
    (hqI : IsRealRootedIn (Icc (-1) 0) q) (hpq : Interlaces p q) :
    Interlaces (brandenE p) (brandenE q) := by
  have hp0 := leadingCoeff_ne_zero.2 hpI.ne_zero
  have hq0 := leadingCoeff_ne_zero.2 hqI.ne_zero
  have key := (interlaces_brandenE_of_monic
    (monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hp0))
    (monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hq0))
    (hpI.C_mul (inv_ne_zero hp0)) (hqI.C_mul (inv_ne_zero hq0))
    (hpq.C_mul_both (inv_ne_zero hp0) (inv_ne_zero hq0))).C_mul_both hp0 hq0
  rwa [← brandenE_C_mul, ← brandenE_C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp0, C_1,
    one_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hq0, C_1, one_mul] at key

/-- For `n ≠ 1`, `λ_n = n!` strictly dominates `λ_j = j!` for `j < n`. -/
private theorem abs_diagEntry_brandenELinearMap_lt {n j : ℕ} (hn : n ≠ 1) (hj : j < n) :
    |diagEntry brandenELinearMap j| < |diagEntry brandenELinearMap n| := by
  rw [diagEntry_brandenELinearMap, diagEntry_brandenELinearMap, Nat.abs_cast, Nat.abs_cast,
    Nat.cast_lt]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Nat.one_lt_factorial.2 (by lia)
  · exact (Nat.factorial_lt hj0).2 hj

/-- For `n ≠ 1`, the triangular eigenpolynomial of `E` is `brandenEEigenpoly n`. -/
private theorem triangularEigenpoly_brandenELinearMap {n : ℕ} (hn : n ≠ 1) :
    triangularEigenpoly brandenELinearMap n = brandenEEigenpoly n := by
  have hT := isTriangularOperator_brandenELinearMap
  have hne : ∀ j < n, diagEntry brandenELinearMap j ≠ diagEntry brandenELinearMap n :=
    fun j hj h => (abs_diagEntry_brandenELinearMap_lt hn hj).ne (by rw [h])
  refine eq_brandenEEigenpoly hn (hT.monic_triangularEigenpoly hne)
    (hT.natDegree_triangularEigenpoly hne) ?_
  have h := hT.apply_triangularEigenpoly hne
  rwa [brandenELinearMap_apply, diagEntry_brandenELinearMap, smul_eq_C_mul] at h

/-- **Consecutive interlacing of the eigenpolynomials of `E`.** For `n ≥ 2`, the monic
eigenpolynomial `E_n` of Brändén's `E` transform interlaces `E_{n+1}`. -/
theorem interlaces_brandenEEigenpoly {n : ℕ} (hn : 2 ≤ n) :
    Interlaces (brandenEEigenpoly n) (brandenEEigenpoly (n + 1)) := by
  rw [← triangularEigenpoly_brandenELinearMap (by lia),
    ← triangularEigenpoly_brandenELinearMap (by lia)]
  exact isTriangularOperator_brandenELinearMap.interlaces_triangularEigenpoly
    (by rw [diagEntry_brandenELinearMap]; exact_mod_cast n.factorial_ne_zero)
    (fun _ hj => abs_diagEntry_brandenELinearMap_lt (by lia) hj)
    (fun _ hj => abs_diagEntry_brandenELinearMap_lt (by lia) hj)
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num) (mapsRealRootedIn_brandenELinearMap (n + 1))
    fun _ _ hp hq _ hpq => by
      simpa only [brandenELinearMap_apply] using interlaces_brandenE hp hq hpq

end RealRooted
