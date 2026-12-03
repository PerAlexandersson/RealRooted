module

public import RealRooted.RootDistance
public import RealRooted.RootLocation.Basic
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.Transform
import RealRooted.DerivativeProduct.ProductPowerContraction
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.IntervalClosure
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

/-!
# Root concentration from a real-rooted residual

Replacing an arbitrary real-rooted residual by the generalized geometric reference gives
an admissible polynomial of the same degree. Every root of the original product lies
within the contracted residual root distance of the interval `[-1,0]`.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 4, ordered-root concentration.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem sum_abs_sub_nonneg (xs ys : List ℝ) :
    0 ≤ (xs.zipWith (fun x y => |x - y|) ys).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      exact add_nonneg (abs_nonneg _) (ih ys)

private theorem mem_Icc_of_sum_abs_sub {xs ys : List ℝ} (hlen : xs.length = ys.length)
    {a b : ℝ} (hy : ∀ y ∈ ys, y ∈ Icc a b) :
    ∀ x ∈ xs, x ∈ Icc (a - (xs.zipWith (fun x y => |x - y|) ys).sum)
      (b + (xs.zipWith (fun x y => |x - y|) ys).sum) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; lia
    | cons y ys =>
      have ht := ih (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      have hyab := hy y (by simp)
      have habs := abs_le.mp (le_refl |x - y|)
      have hnonneg := sum_abs_sub_nonneg xs ys
      intro z hz
      simp only [List.mem_cons] at hz
      simp only [List.zipWith_cons_cons, List.sum_cons, mem_Icc]
      rcases hz with rfl | hz
      · constructor <;> linarith [hyab.1, hyab.2, habs.1, habs.2]
      · have hzab := ht z hz
        have hxy := abs_nonneg (x - y)
        constructor <;> linarith [hzab.1, hzab.2]

/-- A root-distance bound to an equal-degree interval-rooted polynomial controls every
root, including repeated roots and interval endpoints. -/
theorem IsRealRootedIn.of_rootDistance_le {f h : ℝ[X]} {a b δ : ℝ}
    (hf : f ≠ 0) (hfs : f.Splits) (hh : IsRealRootedIn (Icc a b) h)
    (hd : f.natDegree = h.natDegree) (hδ : rootDistance f h ≤ δ) :
    IsRealRootedIn (Icc (a - δ) (b + δ)) f := by
  refine ⟨hf, hfs, fun r hr => ?_⟩
  have hlen : (f.roots.sort (· ≤ ·)).length = (h.roots.sort (· ≤ ·)).length := by
    rw [Multiset.length_sort, Multiset.length_sort, ← hfs.natDegree_eq_card_roots,
      ← hh.splits.natDegree_eq_card_roots, hd]
  have hb := mem_Icc_of_sum_abs_sub hlen
    (fun y hy => hh.mem_of_mem_roots (by simpa only [Multiset.mem_sort] using hy))
    r (by simpa only [Multiset.mem_sort] using hr)
  change a - rootDistance f h ≤ r ∧ r ≤ b + rootDistance f h at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Every residual admits a same-degree admissible reference, with the exact residual
contraction constant. No root-location condition is imposed on the residual. -/
theorem exists_admissible_reference_betaProduct {β : ℝ} (hβ : 0 < β) {p r : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hr : r ≠ 0) (hrs : r.Splits)
    (hN : p.natDegree + r.natDegree ≠ 0) :
    ∃ q : ℝ[X], IsRealRootedIn (Icc (-1 : ℝ) 0) q ∧
      q.natDegree = p.natDegree + r.natDegree ∧
      rootDistance (betaProduct β p r) q ≤
        ((β + r.natDegree - 1) *
          rootDistance r (generalizedGeometricPolynomial β r.natDegree)) /
          (β + p.natDegree + r.natDegree - 1) := by
  have hg := isRealRootedIn_generalizedGeometricPolynomial hβ r.natDegree
  have hgd : (generalizedGeometricPolynomial β r.natDegree).natDegree = r.natDegree := by
    rw [← betaTransform_X_pow, natDegree_betaTransform hβ (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow]
  refine ⟨betaProduct β p (generalizedGeometricPolynomial β r.natDegree),
    betaProduct_isRealRootedIn_Icc hβ hp hg, ?_, ?_⟩
  · rw [natDegree_betaProduct hβ hp.ne_zero hg.ne_zero, hgd]
  · simpa only [div_mul_eq_mul_div] using
      rootDistance_betaProduct_le_of_splits hβ hp hr hg.ne_zero hrs hg.splits hgd.symm hN

/-- The ordered roots of a fixed-kernel product concentrate around `[-1,0]` with exactly
the contracted distance of its residual to the generalized geometric polynomial. -/
theorem isRealRootedIn_betaProduct_residual {β : ℝ} (hβ : 0 < β) {p r : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hr : r ≠ 0) (hrs : r.Splits)
    (hN : p.natDegree + r.natDegree ≠ 0) :
    IsRealRootedIn
      (Icc (-1 - ((β + r.natDegree - 1) *
          rootDistance r (generalizedGeometricPolynomial β r.natDegree)) /
          (β + p.natDegree + r.natDegree - 1))
        (((β + r.natDegree - 1) *
          rootDistance r (generalizedGeometricPolynomial β r.natDegree)) /
          (β + p.natDegree + r.natDegree - 1)))
      (betaProduct β p r) := by
  obtain ⟨q, hq, hqd, hdist⟩ := exists_admissible_reference_betaProduct hβ hp hr hrs hN
  have hout := betaProduct_isRealRootedIn_univ hβ hp (IsRealRootedIn.univ_iff.mpr ⟨hr, hrs⟩)
  simpa only [zero_add] using IsRealRootedIn.of_rootDistance_le hout.ne_zero hout.splits hq
    (by rw [natDegree_betaProduct hβ hp.ne_zero hr, hqd]) hdist

end RealRooted
