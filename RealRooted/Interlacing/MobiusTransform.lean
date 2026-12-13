module

public import RealRooted.Basic.ProperPosition
public import RealRooted.SimpleRoots
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Möbius transforms preserve interlacing

For real `a b c d` with `a d - b c > 0` the map `r ↦ (r d - b) / (a - r c)` is increasing on the
half-line `a - r c > 0`.  If a split polynomial `p` has all its roots in this half-line, its
degree-`deg p` Möbius transform `mobiusTransform p.natDegree a b c d p`, which is
`(c X + d) ^ deg p * p ((a X + b) / (c X + d))`, has exactly the images of the roots of `p` as
roots.  Hence the transform preserves simple roots and `StrictInterl`.

A typical instance is `(a, b, c, d) = (1, 1, -1, 1)`: it sends polynomials with roots in
`(-1, 1)` to polynomials with roots in `(-∞, 0)`, through `r ↦ (r - 1) / (r + 1)`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Differ-by-one interlacing of root lists is preserved by a map that is monotone on a set
containing both lists. -/
theorem listInterlaces_map_of_monotoneOn {F : ℝ → ℝ} {s : Set ℝ} (hF : MonotoneOn F s) :
    ∀ {ss rs : List ℝ}, ListInterlaces ss rs → (∀ x ∈ ss, x ∈ s) → (∀ x ∈ rs, x ∈ s) →
      ListInterlaces (ss.map F) (rs.map F)
  | [], [], _, _, _ => by simp [ListInterlaces]
  | [], [_], _, _, _ => by simp [ListInterlaces]
  | x :: ss, r₁ :: r₂ :: rs, h, hss, hrs => by
      obtain ⟨h₁, h₂, h₃⟩ := h
      exact ⟨hF (hrs r₁ (by simp)) (hss x (by simp)) h₁,
        hF (hss x (by simp)) (hrs r₂ (by simp)) h₂,
        listInterlaces_map_of_monotoneOn hF h₃ (fun y hy => hss y (by simp [hy]))
          (fun y hy => hrs y (by simp_all))⟩
  | [], _ :: _ :: _, h, _, _ => by simp [ListInterlaces] at h
  | _ :: _, [], h, _, _ => by simp [ListInterlaces] at h
  | _ :: _, [_], h, _, _ => by simp [ListInterlaces] at h

/-- Same-degree interlacing of root lists is preserved by a map that is monotone on a set
containing both lists. -/
theorem listAlternates_map_of_monotoneOn {F : ℝ → ℝ} {s : Set ℝ} (hF : MonotoneOn F s) :
    ∀ {ss rs : List ℝ}, ListAlternates ss rs → (∀ x ∈ ss, x ∈ s) → (∀ x ∈ rs, x ∈ s) →
      ListAlternates (ss.map F) (rs.map F)
  | [], [], _, _, _ => by simp [ListAlternates]
  | x :: ss, r :: rs, h, hss, hrs =>
      ⟨hF (hss x (by simp)) (hrs r (by simp)) h.1,
        listInterlaces_map_of_monotoneOn hF h.2 (fun y hy => hss y (by simp [hy])) hrs⟩
  | [], _ :: _, h, _, _ => by simp [ListAlternates] at h
  | _ :: _, [], h, _, _ => by simp [ListAlternates] at h

/-- The roots of the degree-`deg p` Möbius transform of a split polynomial whose roots avoid the
pole `a = r c` are the images `(r d - b) / (a - r c)` of the roots of `p`. -/
private theorem roots_mobiusTransform {a b c d : ℝ} {p : ℝ[X]} (hp0 : p ≠ 0) (hp : p.Splits)
    (hroots : ∀ r ∈ p.roots, a - r * c ≠ 0) :
    mobiusTransform p.natDegree a b c d p ≠ 0 ∧
      (mobiusTransform p.natDegree a b c d p).roots =
        p.roots.map fun r => (r * d - b) / (a - r * c) := by
  have hfac : ∀ r ∈ p.roots, C (a - r * c) * X + C (b - r * d) =
      C (a - r * c) * (X - C ((r * d - b) / (a - r * c))) := by
    intro r hr
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ (hroots r hr), map_sub, map_sub, map_sub]
    ring
  have hκ : p.leadingCoeff * (p.roots.map fun r => a - r * c).prod ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.2 hp0)
      (Multiset.prod_ne_zero fun h => by
        obtain ⟨r, hr, h0⟩ := Multiset.mem_map.1 h
        exact hroots r hr h0)
  have heq : mobiusTransform p.natDegree a b c d p =
      C (p.leadingCoeff * (p.roots.map fun r => a - r * c).prod) *
        ((p.roots.map fun r => (r * d - b) / (a - r * c)).map fun t => X - C t).prod := by
    rw [mobiusTransform_eq_rootFactorProduct _ a b c d hp rfl, Multiset.map_congr rfl hfac,
      Multiset.prod_map_mul, Multiset.map_map, map_mul, mul_assoc, map_multiset_prod,
      Multiset.map_map]
    rfl
  rw [heq, roots_C_mul _ hκ, roots_multiset_prod_X_sub_C]
  exact ⟨mul_ne_zero (C_ne_zero.2 hκ) (monic_multiset_prod_of_monic _ _
    fun t _ => monic_X_sub_C t).ne_zero, rfl⟩

/-- The Möbius transform in degree `deg p` preserves simple roots when `a d - b c ≠ 0` and no
root of `p` is sent to infinity. -/
theorem HasSimpleRoots.mobiusTransform {a b c d : ℝ} {p : ℝ[X]} (h : HasSimpleRoots p)
    (hp : p.Splits) (hdet : a * d - b * c ≠ 0) (hroots : ∀ r ∈ p.roots, a - r * c ≠ 0) :
    HasSimpleRoots (mobiusTransform p.natDegree a b c d p) := by
  obtain ⟨hne, hrts⟩ := roots_mobiusTransform (b := b) (d := d) h.ne_zero hp hroots
  refine HasSimpleRoots.of_roots_nodup hne ?_
  rw [hrts]
  refine h.roots_nodup.map_on fun x hx y hy hxy => ?_
  have hx0 := hroots x hx
  have hy0 := hroots y hy
  rw [div_eq_div_iff hx0 hy0] at hxy
  have hprod : (x - y) * (a * d - b * c) = 0 := by linear_combination hxy
  exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right hdet)

/-- **Möbius transforms preserve interlacing.**  If `a d - b c > 0` and all roots of `f` and `g`
lie in the half-line `a - r c > 0`, on which `r ↦ (r d - b) / (a - r c)` is increasing, then the
Möbius transforms of `f` and `g` in their own degrees interlace in the same orientation. -/
theorem StrictInterl.mobiusTransform {a b c d : ℝ} {f g : ℝ[X]} (h : StrictInterl f g)
    (hdet : 0 < a * d - b * c) (hf : ∀ r ∈ f.roots, 0 < a - r * c)
    (hg : ∀ r ∈ g.roots, 0 < a - r * c) :
    StrictInterl (mobiusTransform f.natDegree a b c d f)
      (mobiusTransform g.natDegree a b c d g) := by
  obtain ⟨⟨hf0, hfs⟩, ⟨hg0, hgs⟩, ss, rs, hss, hrs, hss_eq, hrs_eq, hint⟩ := h
  set ψ : ℝ → ℝ := fun r => (r * d - b) / (a - r * c)
  set S : Set ℝ := {r | 0 < a - r * c}
  have hmono : MonotoneOn ψ S := by
    intro x (hx : 0 < a - x * c) y (hy : 0 < a - y * c) hxy
    simp only [ψ]
    rw [div_le_div_iff₀ hx hy]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) hdet.le]
  have hssS : ∀ x ∈ ss, x ∈ S := fun x hx => hf x (by rw [← hss_eq]; exact hx)
  have hrsS : ∀ x ∈ rs, x ∈ S := fun x hx => hg x (by rw [← hrs_eq]; exact hx)
  obtain ⟨hF0, hFr⟩ := roots_mobiusTransform (b := b) (d := d) hf0 hfs fun r hr => (hf r hr).ne'
  obtain ⟨hG0, hGr⟩ := roots_mobiusTransform (b := b) (d := d) hg0 hgs fun r hr => (hg r hr).ne'
  refine ⟨⟨hF0, hfs.mobiusTransform a b c d le_rfl⟩, ⟨hG0, hgs.mobiusTransform a b c d le_rfl⟩,
    ss.map ψ, rs.map ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_map.2 (hss.imp_of_mem fun hx hy hxy => hmono (hssS _ hx) (hssS _ hy) hxy)
  · exact List.pairwise_map.2 (hrs.imp_of_mem fun hx hy hxy => hmono (hrsS _ hx) (hrsS _ hy) hxy)
  · rw [hFr, ← hss_eq, Multiset.map_coe]
  · rw [hGr, ← hrs_eq, Multiset.map_coe]
  · simp only [List.length_map]
    exact hint.imp (fun h => ⟨h.1, listInterlaces_map_of_monotoneOn hmono h.2 hssS hrsS⟩)
      (fun h => ⟨h.1, listAlternates_map_of_monotoneOn hmono h.2 hssS hrsS⟩)

end RealRooted
