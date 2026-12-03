module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Real.Sqrt
public import RealRooted.DerivativeProduct.AssociativeSourceQuadratics
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.RootLocation.Pairing
import RealRooted.RootPolynomial
import RealRooted.DerivativeProduct.ProductPower
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.QuadraticRoot
import Mathlib.Tactic

/-!
# Sharp source domains and interval preservation for generalized geometric transforms

We pair the two exceptional source classes, retaining repeated roots. Every removed
factor maps to an admissible fixed kernel, while the residual has degree at most two.
Source: unpublished manuscript, RealRooted #2369, Theorem 4 and Corollary 5.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The normalized generalized geometric transform fixes one. -/
theorem normalizedBetaTransform_one (β : ℝ) : normalizedBetaTransform β 1 = 1 :=
  derivProductPowMap_one

/-- An admissible generalized diamond kernel preserves every enclosing compact interval. -/
theorem betaProduct_isRealRootedIn_enclosing_Icc {β A B : ℝ} (hβ : 0 < β)
    (hA : A ≤ -1) (hB : 0 ≤ B) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1) 0) f) (hg : IsRealRootedIn (Icc A B) g) :
    IsRealRootedIn (Icc A B) (betaProduct β f g) := by
  have hs := betaProduct_isRealRootedIn_univ hβ hf (hg.mono (subset_univ _))
  refine isRealRootedIn_derivProduct_Icc_of_splits (betaCoeff_zero β) (betaCoeff_nonneg hβ)
    (fun x hx ↦ ?_) (hf.mono (Icc_subset_Icc hA hB)) hg hs.ne_zero hs.splits
  have hw : ¬ (X * (X + 1) : ℝ[X]).eval x ≤ 0 := by
    intro hn
    have hm : x ∈ Icc (-1 : ℝ) 0 := by
      rwa [← setOf_eval_X_mul_X_add_one_nonpos]
    exact hx ⟨hA.trans hm.1, hm.2.trans hB⟩
  exact (lt_of_not_ge hw).le

/-- Products of factors with admissible normalized images again have admissible images. -/
theorem isRealRootedIn_normalizedBetaTransform_mul {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1) 0) (normalizedBetaTransform β f))
    (hg : IsRealRootedIn (Icc (-1) 0) (normalizedBetaTransform β g)) :
    IsRealRootedIn (Icc (-1) 0) (normalizedBetaTransform β (f * g)) := by
  rw [normalizedBetaTransform_mul hβ]
  exact betaProduct_isRealRootedIn_Icc hβ hf hg

private theorem exists_pairing {β : ℝ} (hβ : 0 < β) {p : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2)) p) :
    ∃ (a : ℝ) (F Rp Rn : ℝ[X]), a ≠ 0 ∧ p = C a * (F * (Rp * Rn)) ∧ F ≠ 0 ∧
      IsRealRootedIn (Icc (-1) 0) (normalizedBetaTransform β F) ∧
      (Rp = 1 ∨ ∃ r ∈ p.roots, 0 < r ∧ Rp = X - C r) ∧
      (Rn = 1 ∨ ∃ r ∈ p.roots, r < -1 ∧ Rn = X - C r) := by
  classical
  have hE1 := normalizedBetaTransform_one β
  set K : Set ℝ[X] := {q | IsRealRootedIn (Icc (-1) 0) (normalizedBetaTransform β q)} with hK
  have h1 : (1 : ℝ[X]) ∈ K := by simpa [hK, hE1] using IsRealRootedIn.one
  have hmul : ∀ f ∈ K, ∀ g ∈ K, f * g ∈ K :=
    fun f hf g hg ↦ isRealRootedIn_normalizedBetaTransform_mul hβ hf hg
  have hroot : ∀ r ∈ p.roots, 4 * r ^ 2 + 4 * r ≤ β⁻¹ := fun r hr ↦
    (mem_Icc_normalizedBeta_iff hβ).1 (hp.mem_of_mem_roots hr)
  -- the roots in `[-1, 0]`
  have hmid : ∀ s : Multiset ℝ, (∀ r ∈ s, r ∈ Icc (-1 : ℝ) 0) → rootPolynomial s ∈ K :=
    fun s hs ↦ rootPolynomial_mem_of_forall_X_sub_C_mem h1 hmul fun r hr ↦ by
      simp only [hK, mem_ofPred_eq, normalizedBetaTransform_X_sub_C]
      exact IsRealRootedIn.X_sub_C (hs r hr)
  -- split the roots into `< -1`, `> 0` and the rest
  set mn := p.roots.filter (fun r ↦ r < -1) with hmn
  set mr := p.roots.filter (fun r ↦ ¬ r < -1) with hmr
  set mp := mr.filter (fun r ↦ 0 < r) with hmp
  set mm := mr.filter (fun r ↦ ¬ 0 < r) with hmm
  have hmp_mem : ∀ r ∈ mp, 0 < r ∧ 4 * r ^ 2 + 4 * r ≤ β⁻¹ := fun r hr ↦ by
    rw [hmp, hmr, Multiset.mem_filter, Multiset.mem_filter] at hr
    exact ⟨hr.2, hroot r hr.1.1⟩
  have hmm_mem : ∀ r ∈ mm, r ∈ Icc (-1 : ℝ) 0 := fun r hr ↦ by
    rw [hmm, hmr, Multiset.mem_filter, Multiset.mem_filter] at hr
    exact ⟨not_lt.mp hr.1.2, not_lt.mp hr.2⟩
  obtain ⟨Fp, Rp, hFRp, hFp, hRp⟩ := exists_rootPolynomial_eq_mul_of_pairs (K := K)
    (S := {r | 0 < r ∧ 4 * r ^ 2 + 4 * r ≤ β⁻¹}) h1 hmul
    (fun r hr s hs ↦ isRealRootedIn_normalizedBetaTransform_pair hβ hr.2 hs.2 (Or.inl ⟨hr.1, hs.1⟩))
    mp hmp_mem
  obtain ⟨Fn, Rn, hFRn, hFn, hRn⟩ := exists_rootPolynomial_eq_mul_of_pairs (K := K)
    (S := {r | r < -1 ∧ 4 * r ^ 2 + 4 * r ≤ β⁻¹}) h1 hmul
    (fun r hr s hs ↦
      isRealRootedIn_normalizedBetaTransform_pair hβ hr.2 hs.2 (Or.inr ⟨hr.1, hs.1⟩))
    mn (fun r hr ↦ by
      rw [hmn, Multiset.mem_filter] at hr
      exact ⟨hr.2, hroot r hr.1⟩)
  have hFp0 : Fp ≠ 0 := left_ne_zero_of_mul (hFRp ▸ rootPolynomial_ne_zero _)
  have hFn0 : Fn ≠ 0 := left_ne_zero_of_mul (hFRn ▸ rootPolynomial_ne_zero _)
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  have hsplit : rootPolynomial p.roots =
      rootPolynomial mm * (rootPolynomial mp * rootPolynomial mn) := by
    have e1 : p.roots = mn + mr := (Multiset.filter_add_not _ _).symm
    have e2 : mr = mp + mm := (Multiset.filter_add_not _ _).symm
    rw [e1, rootPolynomial_add, e2, rootPolynomial_add]
    ring
  refine ⟨p.leadingCoeff, rootPolynomial mm * (Fp * Fn), Rp, Rn, hlc, ?_,
    mul_ne_zero (rootPolynomial_ne_zero _) (mul_ne_zero hFp0 hFn0),
    hmul _ (hmid mm hmm_mem) _ (hmul _ hFp _ hFn), ?_, ?_⟩
  · conv_lhs => rw [hp.eq_C_mul_rootPolynomial, hsplit, hFRp, hFRn]
    ring
  · rcases hRp with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨r, ?_, (hmp_mem r hr).1, h⟩
      rw [hmp, hmr, Multiset.mem_filter, Multiset.mem_filter] at hr
      exact hr.1.1
  · rcases hRn with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨r, ?_, ?_, h⟩
      · rw [hmn, Multiset.mem_filter] at hr
        exact hr.1
      · rw [hmn, Multiset.mem_filter] at hr
        exact hr.2


/-- The residual cross-pair has its image roots between the two source roots. -/
theorem isRealRootedIn_normalizedBetaTransform_cross {β r s : ℝ} (hβ : 0 < β)
    (hr : 4 * r ^ 2 + 4 * r ≤ β⁻¹) (hs : 4 * s ^ 2 + 4 * s ≤ β⁻¹)
    (hr0 : r < -1) (hs0 : 0 < s) :
    IsRealRootedIn (Icc r s)
      (normalizedBetaTransform β ((X - C r) * (X - C s))) := by
  have ha : 0 < 1 + β⁻¹ := by positivity
  have hi := inv_pos.mpr hβ
  have hn : (C (1 + β⁻¹) * X ^ 2 + C (β⁻¹ - r - s) * X + C (r * s) : ℝ[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 1) (by rw [natDegree_quadratic ha.ne']; norm_num)
  refine ⟨by rwa [normalizedBetaTransform_pair],
    splits_normalizedBetaTransform_pair hβ hr hs, ?_⟩
  intro x hx
  rw [normalizedBetaTransform_pair] at hx
  have hroot := (mem_roots hn).mp hx
  have hx0 : (1 + β⁻¹) * x ^ 2 + (β⁻¹ - r - s) * x + r * s = 0 := by
    simpa only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] using hroot
  constructor
  · by_contra h
    have hx1 : x < r := lt_of_not_ge h
    have hxr : 0 < (x - r) * ((1 + β⁻¹) * (x + r) + (β⁻¹ - r - s)) := by
      apply mul_pos_of_neg_of_neg (sub_neg.mpr hx1)
      nlinarith [mul_neg_of_pos_of_neg hi (show x + r + 1 < 0 by linarith)]
    have hrp : 0 < β⁻¹ * (r * (r + 1)) :=
      mul_pos hi (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    nlinarith
  · by_contra h
    have hx1 : s < x := lt_of_not_ge h
    have hxs : 0 < (x - s) * ((1 + β⁻¹) * (x + s) + (β⁻¹ - r - s)) := by
      apply mul_pos (sub_pos.mpr hx1)
      nlinarith [mul_pos hi (show 0 < x + s + 1 by linarith)]
    have hsp : 0 < β⁻¹ * (s * (s + 1)) := mul_pos hi (mul_pos hs0 (by linarith))
    nlinarith

private theorem isRealRootedIn_residual {β A B : ℝ} (hβ : 0 < β)
    {Rp Rn : ℝ[X]} {m : Multiset ℝ}
    (hm : ∀ r ∈ m, r ∈ Icc A B) (hm' : ∀ r ∈ m, 4 * r ^ 2 + 4 * r ≤ β⁻¹)
    (hRp : Rp = 1 ∨ ∃ r ∈ m, 0 < r ∧ Rp = X - C r)
    (hRn : Rn = 1 ∨ ∃ r ∈ m, r < -1 ∧ Rn = X - C r) :
    IsRealRootedIn (Icc A B) (normalizedBetaTransform β (Rp * Rn)) := by
  rcases hRp with rfl | ⟨r, hr, hr0, rfl⟩ <;> rcases hRn with rfl | ⟨s, hs, hs0, rfl⟩
  · simpa only [mul_one, normalizedBetaTransform_one] using IsRealRootedIn.one
  · rw [one_mul, normalizedBetaTransform_X_sub_C]
    exact IsRealRootedIn.X_sub_C (hm s hs)
  · rw [mul_one, normalizedBetaTransform_X_sub_C]
    exact IsRealRootedIn.X_sub_C (hm r hr)
  · rw [mul_comm]
    exact (isRealRootedIn_normalizedBetaTransform_cross hβ (hm' s hs) (hm' r hr) hs0 hr0).mono
      (Icc_subset_Icc (hm s hs).1 (hm r hr).2)

/-- The normalized generalized geometric transform preserves every interval between the
admissible kernel interval and its sharp source domain. -/
theorem IsRealRootedIn.normalizedBetaTransform_Icc {β A B : ℝ} (hβ : 0 < β)
    (hL : -(1 + √(1 + β⁻¹)) / 2 ≤ A) (hA : A ≤ -1) (hB : 0 ≤ B)
    (hU : B ≤ (-1 + √(1 + β⁻¹)) / 2) {p : ℝ[X]} (hp : IsRealRootedIn (Icc A B) p) :
    IsRealRootedIn (Icc A B) (normalizedBetaTransform β p) := by
  have hp' := hp.mono (Icc_subset_Icc hL hU)
  obtain ⟨a, F, Rp, Rn, ha, hpeq, _, hF, hRp, hRn⟩ := exists_pairing hβ hp'
  have hres := isRealRootedIn_residual hβ (m := p.roots)
    (fun r hr ↦ hp.mem_of_mem_roots hr)
    (fun r hr ↦ (mem_Icc_normalizedBeta_iff hβ).mp (hp'.mem_of_mem_roots hr)) hRp hRn
  rw [hpeq, linearMap_C_mul, normalizedBetaTransform_mul hβ]
  exact (betaProduct_isRealRootedIn_enclosing_Icc hβ hA hB hF hres).C_mul ha

/-- The normalized source domain contains the admissible kernel interval. -/
theorem Icc_subset_normalizedBeta_domain {β : ℝ} (hβ : 0 < β) :
    Icc (-1 : ℝ) 0 ⊆ Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2) := by
  intro r hr
  rw [mem_Icc_normalizedBeta_iff hβ]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hr.2 (show 0 ≤ r + 1 by linarith [hr.1]),
    inv_pos.mpr hβ]

/-- Sharp source-set classification for the normalized generalized geometric transform.
It holds for arbitrary sets, including empty sets and singletons. -/
theorem forall_splits_normalizedBetaTransform_iff {β : ℝ} (hβ : 0 < β) (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p → (normalizedBetaTransform β p).Splits) ↔
      J ⊆ Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2) := by
  refine ⟨fun h r hr ↦ ?_, fun h p hp ↦ ?_⟩
  · exact (splits_normalizedBetaTransform_sq_iff hβ r).mp
      (h _ ((IsRealRootedIn.X_sub_C hr).pow 2))
  · have hmid := Icc_subset_normalizedBeta_domain hβ
    exact ((hp.mono h).normalizedBetaTransform_Icc hβ le_rfl
      (hmid ⟨le_rfl, by norm_num⟩).1 (hmid ⟨by norm_num, le_rfl⟩).2 le_rfl).splits

/-- The sharp normalized source-set criterion with nonzero real-rooted outputs. -/
theorem forall_isRealRootedIn_normalizedBetaTransform_iff {β : ℝ} (hβ : 0 < β)
    (J : Set ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn J p → IsRealRootedIn univ (normalizedBetaTransform β p)) ↔
      J ⊆ Icc (-(1 + √(1 + β⁻¹)) / 2) ((-1 + √(1 + β⁻¹)) / 2) := by
  refine ⟨fun h ↦ (forall_splits_normalizedBetaTransform_iff hβ J).mp
    (fun p hp ↦ (h p hp).splits), fun h p hp ↦ ?_⟩
  exact ⟨normalizedBetaTransform_ne_zero hβ hp,
    (forall_splits_normalizedBetaTransform_iff hβ J).mpr h p hp, fun _ _ ↦ trivial⟩

end RealRooted
