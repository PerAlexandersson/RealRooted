module

import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya

/-!
# Real zeros of Laguerre--Pólya limits

This leaf proves the real-zero closure special to locally uniform limits of
real splitting polynomials. It is not a general Hurwitz or Rouché theorem.
-/

public section

open Complex Filter Polynomial Topology

noncomputable section

namespace Polynomial

private theorem nnnorm_aeval_of_splits (p : ℝ[X]) (z : ℂ) (hp : p.Splits) :
    ‖aeval z p‖₊ = ‖(p.leadingCoeff : ℂ)‖₊ *
      (Multiset.map (fun r : ℝ => ‖z - (r : ℂ)‖₊) p.roots).prod := by
  have h1 : (aeval z) ((Multiset.map (fun x : ℝ => X - C x) p.roots).prod)
      = (Multiset.map (fun r : ℝ => z - (r : ℂ)) p.roots).prod := by
    rw [map_multiset_prod]
    simp [Multiset.map_map]
  have h2 : ‖(Multiset.map (fun r : ℝ => z - (r : ℂ)) p.roots).prod‖₊
      = (Multiset.map (fun r : ℝ => ‖z - (r : ℂ)‖₊) p.roots).prod := by
    simp
  conv_lhs => rw [hp.eq_prod_roots]
  rw [map_mul, h1, nnNorm_mul, h2]
  simp

/-- Along a vertical line, the norm of a real splitting polynomial is
nondecreasing with the absolute value of the imaginary part. -/
theorem norm_aeval_mono_im_of_splits {p : ℝ[X]} (hp : p.Splits) (x y y' : ℝ)
    (h : |y'| ≤ |y|) :
    ‖aeval ((x : ℂ) + y' * I) p‖ ≤ ‖aeval ((x : ℂ) + y * I) p‖ := by
  have hsq : y' ^ 2 ≤ y ^ 2 := by nlinarith [sq_abs y, sq_abs y', abs_nonneg y', abs_nonneg y]
  rw [← coe_nnNorm, ← coe_nnNorm, NNReal.coe_le_coe,
    nnnorm_aeval_of_splits p _ hp, nnnorm_aeval_of_splits p _ hp]
  gcongr
  refine Multiset.prod_map_le_prod_map _ _ (fun r _ => ?_)
  rw [← NNReal.coe_le_coe]
  simp only [coe_nnNorm, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply]
  linarith

private theorem eval_map_ofRealHom (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval z = aeval z p := by
  have hmap : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
  rw [hmap, eval_map, aeval_def]

end Polynomial

namespace RealRooted

/-- A nonzero Laguerre--Pólya limit has only real complex zeros. This is the
special vertical-modulus argument for real splitting polynomial approximants,
not a general Hurwitz theorem. -/
theorem IsLaguerrePolya.im_eq_zero_of_eq_zero {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    (hne : f ≠ 0) {z : ℂ} (hz : f z = 0) :
    z.im = 0 := by
  have hana : AnalyticOnNhd ℂ f Set.univ := IsLaguerrePolya.analyticOnNhd hf
  obtain ⟨p, hp, hconv⟩ := hf
  have hconv' := tendstoLocallyUniformlyOn_univ.mpr hconv
  have hsplit : ∀ n, (p n).Splits := fun n => (hp n).elim (fun h => h ▸ Splits.zero) id
  have hmono : ∀ x y y' : ℝ, |y'| ≤ |y| →
      ‖f ((x : ℂ) + y' * I)‖ ≤ ‖f ((x : ℂ) + y * I)‖ := fun x y y' h =>
    le_of_tendsto_of_tendsto'
      ((hconv'.tendsto_at (Set.mem_univ _)).norm)
      ((hconv'.tendsto_at (Set.mem_univ _)).norm)
      (fun n => by
        simpa only [Polynomial.eval_map_ofRealHom] using
          Polynomial.norm_aeval_mono_im_of_splits (hsplit n) x y y' h)
  by_contra him
  have hfreq : ∃ᶠ w in 𝓝[≠] (z.re : ℂ), f w = 0 := by
    have hφ : Tendsto (fun t : ℝ => (z.re : ℂ) + t * I) (𝓝[≠] 0) (𝓝[≠] (z.re : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => (z.re : ℂ) + t * I := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht h
        exact ht (by simpa using h)
    have hpos : 0 < |z.im| := abs_pos.2 him
    refine hφ.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Ioo_mem_nhds (neg_lt_zero.2 hpos) hpos)] with t ht
    have hle := hmono z.re z.im t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
    rw [Complex.re_add_im, hz] at hle
    simpa using hle
  exact hne (funext fun w => hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ _) hfreq (Set.mem_univ w))

end RealRooted
