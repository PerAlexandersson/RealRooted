module

public import RealRooted.DerivativeProduct.ProductPowerRoots
public import RealRooted.CommonInterleaver.RootDesc
public import RealRooted.Compatibility.Basic
import RealRooted.RootLocation.CommonInterlacer
import RealRooted.DerivativeProduct.ProductPowerDegree
import Mathlib.Tactic

/-!
# Common-interleaver transport with either leading sign

The leading coefficient of a product-power image is a fixed nonzero multiple of the source
leading coefficient in each degree. Dividing by that multiple allows the positive-sign
transport theorem to be applied even to negative-leading kernels in odd source degree.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, common-interlacer transport and odd-source reference.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Compatible equal-degree positive-leading interval sources have images with a common
interleaver, allowing either common output leading sign. -/
theorem Compatible.hasCommonInterleaver_derivProductPowMap {w g : ℝ[X]} {c : ℕ → ℝ}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k)
    (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected) {n : ℕ}
    (hT : ∀ p : ℝ[X], p.natDegree = n → IsRealRootedIn J p →
      (derivProductPowMap w c g p).Splits)
    {p q : ℝ[X]} (hp : IsRealRootedIn J p) (hpd : p.natDegree = n)
    (hpp : HasPosLeadingCoeff p) (hq : IsRealRootedIn J q) (hqd : q.natDegree = n)
    (hqp : HasPosLeadingCoeff q) (hpq : Compatible p q) :
    HasCommonInterleaver [derivProductPowMap w c g p, derivProductPowMap w c g q] := by
  let L := (derivProductPow w c g n).leadingCoeff
  have hL : L ≠ 0 := leadingCoeff_ne_zero.mpr
    (derivProductPow_ne_zero (g := g) hw hA hc0 hc (fun h ↦ hg (h ▸ natDegree_zero)) n)
  let T := L⁻¹ • derivProductPowMap w c g
  have hTapply (f : ℝ[X]) : T f = C L⁻¹ * derivProductPowMap w c g f := by
    simp only [T, LinearMap.smul_apply, smul_eq_C_mul]
  have hTpos : MapsPosRealRootedIn T n J := by
    intro f hfd hfpos hf
    have hLC : (T f).leadingCoeff = f.leadingCoeff := by
      rw [hTapply]
      rw [leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_derivProductPowMap_eq_mul hw hA hc0 hc hg hf, hfd]
      change L⁻¹ * (f.leadingCoeff * L) = f.leadingCoeff
      field_simp
    refine ⟨?_, ?_⟩
    · change 0 < (T f).leadingCoeff
      rw [hLC]
      exact hfpos
    · rw [hTapply]
      exact (hT f hfd hf).C_mul _
  obtain ⟨H, hH⟩ := hpq.hasCommonInterleaver_map hJ hTpos hp hpd hpp hq hqd hqp
  have hscale {f : ℝ[X]} (hf : StrictInterl (T f) H) :
      StrictInterl (derivProductPowMap w c g f) H := by
    have h := hf.C_mul_left hL
    have hid : C L * T f = derivProductPowMap w c g f := by
      rw [hTapply]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hL, map_one, one_mul]
    rwa [hid] at h
  refine ⟨H, ?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hscale (hH _ (by simp))
  · have hfq : f = derivProductPowMap w c g q := List.mem_singleton.mp hf
    subst f
    exact hscale (hH _ (by simp))

end RealRooted
