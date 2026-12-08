module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.DiamondIntervals
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.RootLocation.DerivativeSigns
import Mathlib.Tactic

/-!
# Closure of compact admissible intervals under derivative products

The associative products with positive weights preserve their compact admissible root
interval. Outside that interval, the derivatives of both inputs have coherent signs, so
the product cannot vanish. Real-rootedness follows from fixed-kernel sufficiency.
This includes every positive parameter of the generalized diamond family.

Source: the unpublished manuscript tracked in
[RealRooted #2369](https://github.com/PerAlexandersson/RealRooted/issues/2369), product closure,
used for the odd-source reference in #2374.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Coherent derivative signs exclude zeros to the right of the roots of both inputs. -/
private theorem eval_derivProduct_ne_zero_of_roots_lt {w : ℝ[X]} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k) {f g : ℝ[X]} {x : ℝ}
    (hf : IsRealRootedIn (Iio x) f) (hg : IsRealRootedIn (Iio x) g)
    (hw : 0 ≤ w.eval x) : (derivProduct w c f g).eval x ≠ 0 := by
  have hf' := hf.mono (Iio_subset_Iic_self)
  have hg' := hg.mono (Iio_subset_Iic_self)
  have hfx : f.eval x ≠ 0 := fun h ↦ (lt_irrefl x) (hf.mem_of_isRoot h)
  have hgx : g.eval x ≠ 0 := fun h ↦ (lt_irrefl x) (hg.mem_of_isRoot h)
  refine eval_derivProduct_ne_zero hc0 hc hw (s := f.leadingCoeff * g.leadingCoeff) (fun k ↦ ?_) ?_
  · have h1 := hf'.leadingCoeff_mul_eval_iterate_derivative_nonneg k
    have h2 := hg'.leadingCoeff_mul_eval_iterate_derivative_nonneg k
    nlinarith [mul_nonneg h1 h2]
  · have h1 := hf'.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
    have h2 := hg'.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
    simp only [Function.iterate_zero, id] at h1 h2
    have h1' := lt_of_le_of_ne h1 (mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) hfx).symm
    have h2' := lt_of_le_of_ne h2 (mul_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero) hgx).symm
    nlinarith [mul_pos h1' h2']

/-- Coherent derivative signs exclude zeros to the left of the roots of both inputs. -/
private theorem eval_derivProduct_ne_zero_of_roots_gt {w : ℝ[X]} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k) {f g : ℝ[X]} {x : ℝ}
    (hf : IsRealRootedIn (Ioi x) f) (hg : IsRealRootedIn (Ioi x) g)
    (hw : 0 ≤ w.eval x) : (derivProduct w c f g).eval x ≠ 0 := by
  have hf' := hf.mono (Ioi_subset_Ici_self)
  have hg' := hg.mono (Ioi_subset_Ici_self)
  have hfx : f.eval x ≠ 0 := fun h ↦ (lt_irrefl x) (hf.mem_of_isRoot h)
  have hgx : g.eval x ≠ 0 := fun h ↦ (lt_irrefl x) (hg.mem_of_isRoot h)
  have hsign (k : ℕ) (u v : ℝ) :
      (-1 : ℝ) ^ (f.natDegree + g.natDegree) * (f.leadingCoeff * g.leadingCoeff) * (u * v) =
        ((-1) ^ (f.natDegree + k) * f.leadingCoeff * u) *
          ((-1) ^ (g.natDegree + k) * g.leadingCoeff * v) := by
    have h : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add, pow_add, pow_add]
    linear_combination (-((-1 : ℝ) ^ f.natDegree * (-1) ^ g.natDegree * f.leadingCoeff *
      g.leadingCoeff * u * v)) * h
  refine eval_derivProduct_ne_zero hc0 hc hw
    (s := (-1 : ℝ) ^ (f.natDegree + g.natDegree) * (f.leadingCoeff * g.leadingCoeff))
    (fun k ↦ ?_) ?_
  · rw [hsign]
    exact mul_nonneg (hf'.negOnePow_mul_eval_iterate_derivative_nonneg k)
      (hg'.negOnePow_mul_eval_iterate_derivative_nonneg k)
  · rw [hsign 0]
    have h1 := hf'.negOnePow_mul_eval_iterate_derivative_nonneg 0
    have h2 := hg'.negOnePow_mul_eval_iterate_derivative_nonneg 0
    simp only [Function.iterate_zero, id, add_zero] at h1 h2 ⊢
    have hne1 := mul_ne_zero (mul_ne_zero (pow_ne_zero f.natDegree (by norm_num : (-1 : ℝ) ≠ 0))
      (leadingCoeff_ne_zero.mpr hf.ne_zero)) hfx
    have hne2 := mul_ne_zero (mul_ne_zero (pow_ne_zero g.natDegree (by norm_num : (-1 : ℝ) ≠ 0))
      (leadingCoeff_ne_zero.mpr hg.ne_zero)) hgx
    exact mul_pos (lt_of_le_of_ne h1 hne1.symm) (lt_of_le_of_ne h2 hne2.symm)

/-- A nonzero real-rooted derivative product stays in the common input interval when the
weight is nonnegative outside it. -/
theorem isRealRootedIn_derivProduct_Icc_of_splits {w : ℝ[X]} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k) {u v : ℝ}
    (hw : ∀ x, x ∉ Icc u v → 0 ≤ w.eval x) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc u v) f) (hg : IsRealRootedIn (Icc u v) g)
    (hne : derivProduct w c f g ≠ 0) (hs : (derivProduct w c f g).Splits) :
    IsRealRootedIn (Icc u v) (derivProduct w c f g) := by
  refine ⟨hne, hs, fun x hx ↦ ?_⟩
  by_contra hxn
  have hroot : (derivProduct w c f g).eval x = 0 := (mem_roots hne).mp hx
  rcases le_or_gt u x with hux | hxu
  · have hvx : v < x := by exact lt_of_not_ge (fun hxv ↦ hxn ⟨hux, hxv⟩)
    exact eval_derivProduct_ne_zero_of_roots_lt hc0 hc
      (hf.mono fun _ hr ↦ hr.2.trans_lt hvx) (hg.mono fun _ hr ↦ hr.2.trans_lt hvx)
      (hw x hxn) hroot
  · exact eval_derivProduct_ne_zero_of_roots_gt hc0 hc
      (hf.mono fun _ hr ↦ hxu.trans_le hr.1) (hg.mono fun _ hr ↦ hxu.trans_le hr.1)
      (hw x hxn) hroot

/-- A nonzero real-rooted derivative product stays in an interval root set when the weight
is nonnegative outside that set. Unbounded intervals are allowed. -/
theorem isRealRootedIn_derivProduct_of_splits {w : ℝ[X]} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k) {S : Set ℝ} (hS : S.OrdConnected)
    (hw : ∀ x, x ∉ S → 0 ≤ w.eval x) {f g : ℝ[X]}
    (hf : IsRealRootedIn S f) (hg : IsRealRootedIn S g)
    (hne : derivProduct w c f g ≠ 0) (hs : (derivProduct w c f g).Splits) :
    IsRealRootedIn S (derivProduct w c f g) := by
  refine ⟨hne, hs, fun x hx ↦ ?_⟩
  by_contra hxn
  have hroot : (derivProduct w c f g).eval x = 0 := (mem_roots hne).mp hx
  by_cases hleft : ∀ r ∈ S, r < x
  · exact eval_derivProduct_ne_zero_of_roots_lt hc0 hc
      (hf.mono hleft) (hg.mono hleft) (hw x hxn) hroot
  · push Not at hleft
    obtain ⟨r, hrS, hxr⟩ := hleft
    have hright : ∀ s ∈ S, x < s := by
      intro s hsS
      by_contra hxs
      exact hxn (hS.out hsS hrS ⟨le_of_not_gt hxs, hxr⟩)
    exact eval_derivProduct_ne_zero_of_roots_gt hc0 hc
      (hf.mono hright) (hg.mono hright) (hw x hxn) hroot

/-- Associative derivative products preserve every admissible interval root set, including
closed rays and the whole real line. -/
theorem assocProduct_isRealRootedIn {a : ℝ} (ha : 0 < a) {w : ℝ[X]}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hW : ({x | w.eval x ≤ 0} : Set ℝ).OrdConnected) {f g : ℝ[X]}
    (hf : IsRealRootedIn {x | w.eval x ≤ 0} f)
    (hg : IsRealRootedIn {x | w.eval x ≤ 0} g) :
    IsRealRootedIn {x | w.eval x ≤ 0} (assocProduct a w f g) := by
  have hs := assocProduct_isRealRootedIn_univ ha hw hA hf (hg.mono (subset_univ _))
  exact isRealRootedIn_derivProduct_of_splits (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA)
    hW (fun _ hx ↦ (lt_of_not_ge hx).le) hf hg hs.ne_zero hs.splits

/-- Associative derivative products preserve compact admissible root intervals. -/
theorem assocProduct_isRealRootedIn_Icc {a : ℝ} (ha : 0 < a) {w : ℝ[X]}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) {u v : ℝ}
    (hW : {x | w.eval x ≤ 0} = Icc u v) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc u v) f) (hg : IsRealRootedIn (Icc u v) g) :
    IsRealRootedIn (Icc u v) (assocProduct a w f g) := by
  have hfw : IsRealRootedIn {x | w.eval x ≤ 0} f := hW ▸ hf
  have hs := assocProduct_isRealRootedIn_univ ha hw hA hfw (hg.mono (subset_univ _))
  exact isRealRootedIn_derivProduct_Icc_of_splits (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA)
    (fun x hx ↦ le_of_lt (lt_of_not_ge (fun hn ↦ hx (hW ▸ hn)))) hf hg hs.ne_zero hs.splits

/-- Every positive generalized diamond parameter preserves the normalized admissible interval.
-/
theorem betaProduct_isRealRootedIn_Icc {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1) 0) f) (hg : IsRealRootedIn (Icc (-1) 0) g) :
    IsRealRootedIn (Icc (-1) 0) (betaProduct β f g) := by
  have hs := betaProduct_isRealRootedIn_univ hβ hf (hg.mono (subset_univ _))
  exact isRealRootedIn_derivProduct_Icc_of_splits (betaCoeff_zero _) (betaCoeff_nonneg hβ)
    (fun x hx ↦ by
      have hw : ¬ (X * (X + 1) : ℝ[X]).eval x ≤ 0 := fun h ↦
        hx (by rwa [← setOf_eval_X_mul_X_add_one_nonpos])
      exact le_of_lt (lt_of_not_ge hw)) hf hg hs.ne_zero hs.splits

end RealRooted
