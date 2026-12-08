module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya
public import TauCeti.Analysis.Complex.CanonicalProduct.Divisor
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.ZeroRemoval
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.RootSums
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.CanonicalProduct
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Closure
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Zeros
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import RealRooted.Mathlib.Analysis.Complex.UniformCofactors
import TauCeti.Analysis.Analytic.ExtractZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the infinite canonical product from a Laguerre–Pólya function

Finite canonical products have entire Laguerre–Pólya cofactors: polynomial
zero removal and a real exponential supply the correction. Uniform convergence
of these cofactors follows by division on zero-free circles and maximum modulus
on their interiors, including at the shared zeros.
-/

public section

noncomputable section

open Complex Polynomial Filter Topology

namespace RealRooted

/-- Real linear exponentials belong to the Laguerre–Pólya class. -/
private theorem isLaguerrePolya_const_mul_exp (c b : ℝ) :
    IsLaguerrePolya (fun z : ℂ => (c : ℂ) * exp ((b : ℂ) * z)) := by
  simpa only [ofReal_zero, neg_zero, zero_mul, zero_add, pow_zero, mul_one,
    sub_zero, exp_zero, one_mul, tprod_one] using
    isLaguerrePolya_canonicalProduct c 0 (a := 0) le_rfl b (fun _ => 0) (by simp)

/-- The finite correction cancels a genus-one factor to its monic zero factor. -/
private theorem weierstrassFactor_one_mul_correction (r : ℝ) (hr : r ≠ 0)
    (m : ℕ) (z : ℂ) :
    weierstrassFactor 1 ((r : ℂ)⁻¹ * z) ^ m *
      (((-r) ^ m : ℝ) * exp (((-(m : ℝ) * r⁻¹ : ℝ) : ℂ) * z)) =
        (z - r) ^ m := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  rw [weierstrassFactor_one_left, mul_pow, ← exp_nat_mul]
  push_cast
  rw [mul_mul_mul_comm, ← exp_add]
  have he : (m : ℂ) * ((r : ℂ)⁻¹ * z) + (-(m : ℂ) * (r : ℂ)⁻¹) * z = 0 := by ring
  rw [he, exp_zero, mul_one, ← mul_pow]
  congr 1
  field_simp [hr']
  ring

/-- The divisor support of a nonzero Laguerre–Pólya function lies on the real axis. -/
theorem IsLaguerrePolya.ofReal_re_eq_of_mem_divisor_support {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hne : f ≠ 0)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) : ((ρ : ℂ).re : ℂ) = ρ := by
  apply Complex.ext (by rfl)
  exact (hf.im_eq_zero_of_eq_zero hne
    ((hf.differentiable.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.property)).symm

/-- Each finite native canonical product has a Laguerre–Pólya entire cofactor. -/
private theorem exists_isLaguerrePolya_finite_cofactor {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hf0 : f 0 ≠ 0)
    (s : Finset (MeromorphicOn.divisor f Set.univ).support) :
    ∃ g : ℂ → ℂ, IsLaguerrePolya g ∧ ∀ z, f z =
      (∏ ρ ∈ s, weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^
        (MeromorphicOn.divisor f Set.univ ρ).toNat) * g z := by
  classical
  let m (ρ : (MeromorphicOn.divisor f Set.univ).support) := analyticOrderNatAt f (ρ : ℂ)
  have hreal := hf.ofReal_re_eq_of_mem_divisor_support (fun h => hf0 (congrFun h 0))
  have hm (ρ : (MeromorphicOn.divisor f Set.univ).support) :
      (MeromorphicOn.divisor f Set.univ ρ).toNat = m ρ := by
    rw [hf.analyticOnNhd.meromorphicOn.divisor_eq_analyticOrderNatAt
      (hf.differentiable.analyticAt _) (Set.mem_univ _), Int.toNat_natCast]
  have hr (ρ : (MeromorphicOn.divisor f Set.univ).support) : (ρ : ℂ).re ≠ 0 := by
    intro h
    have hz : (ρ : ℂ) = 0 := by rw [← hreal ρ, h, ofReal_zero]
    exact ((hf.differentiable.analyticAt 0).notMem_divisor_support_of_ne_zero hf0)
      (hz ▸ ρ.property)
  let p : ℝ[X] := ∏ ρ ∈ s, (X - C (ρ : ℂ).re) ^ m ρ
  obtain ⟨g, hg, hfg⟩ := hf.analyticOnNhd.exists_eq_prod_pow_smul
    (s.image Subtype.val) (analyticOrderNatAt f)
    (fun z _ => ENat.natCast_toNat_le_self _)
  have hfact (z : ℂ) : f z = aeval z p * g z := by
    rw [hfg, Finset.prod_image (fun _ _ _ _ h => Subtype.val_injective h)]
    simp only [p, map_prod, map_pow, map_sub, aeval_X, aeval_C, coe_algebraMap,
      smul_eq_mul, hreal, m]
  have hglp : IsLaguerrePolya g := (funext hfact ▸ hf).of_aeval_mul
    (Splits.prod fun ρ _ => (Splits.X_sub_C _).pow (m ρ))
    (Finset.prod_ne_zero_iff.mpr fun ρ _ => pow_ne_zero _ (X_sub_C_ne_zero _))
    (differentiableOn_univ.mp hg.differentiableOn)
  let H (ρ : (MeromorphicOn.divisor f Set.univ).support) (z : ℂ) :=
    (((-(ρ : ℂ).re) ^ m ρ : ℝ) : ℂ) *
      exp (((-(m ρ : ℝ) * (ρ : ℂ).re⁻¹ : ℝ) : ℂ) * z)
  have hH (t : Finset (MeromorphicOn.divisor f Set.univ).support) :
      IsLaguerrePolya (fun z => ∏ ρ ∈ t, H ρ z) := by
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty, ofReal_one, ofReal_zero, zero_mul, exp_zero, mul_one]
        using isLaguerrePolya_const_mul_exp 1 0
    | insert ρ t hρ ih =>
      have hi : IsLaguerrePolya (H ρ) :=
        (isLaguerrePolya_const_mul_exp ((-(ρ : ℂ).re) ^ m ρ)
          (-(m ρ : ℝ) * (ρ : ℂ).re⁻¹))
      convert hi.mul ih using 1
      funext z
      exact Finset.prod_insert hρ
  refine ⟨fun z => (∏ ρ ∈ s, H ρ z) * g z, (hH s).mul hglp, fun z => ?_⟩
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have hcancel (ρ : (MeromorphicOn.divisor f Set.univ).support) :
      weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^
          (MeromorphicOn.divisor f Set.univ ρ).toNat * H ρ z =
        (z - (ρ : ℂ)) ^ m ρ := by
    rw [hm, ← hreal ρ]
    exact weierstrassFactor_one_mul_correction _ (hr ρ) (m ρ) z
  simp_rw [hcancel]
  simpa only [p, map_prod, map_pow, map_sub, aeval_X, aeval_C, coe_algebraMap,
    hreal] using hfact z

/-- Dividing a Laguerre–Pólya function nonzero at the origin by its genus-one
canonical product preserves the class, whenever the cofactor is entire. -/
theorem IsLaguerrePolya.of_divisorProductOne_mul {f q : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hf0 : f 0 ≠ 0) (hq : Differentiable ℂ q)
    (heq : ∀ z, f z = TauCeti.divisorProductOne f z * q z) : IsLaguerrePolya q := by
  classical
  choose F hF hfact using exists_isLaguerrePolya_finite_cofactor hf hf0
  have hs := hf.summable_divisor_toNat_mul_norm_inv_sq
  have hprod : TendstoLocallyUniformly
      (fun (s : Finset (MeromorphicOn.divisor f Set.univ).support) z =>
        ∏ ρ ∈ s, weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^
          (MeromorphicOn.divisor f Set.univ ρ).toNat)
      (TauCeti.divisorProductOne f) atTop := by
    apply tendstoLocallyUniformlyOn_univ.mp
    simpa only [TauCeti.divisorProductOne_eq, HasProdLocallyUniformlyOn,
      Finset.prod_apply] using
      (Complex.hasProdLocallyUniformlyOn_weierstrassFactor_one_pow
        (fun ρ : (MeromorphicOn.divisor f Set.univ).support => (ρ : ℂ)⁻¹)
        (fun ρ => (MeromorphicOn.divisor f Set.univ ρ).toNat) hs)
  have hlim := hprod.of_mul_eq hf.differentiable hf0 (fun s => (hF s).differentiable)
    (TauCeti.differentiable_divisorProductOne hs).continuous hq hfact heq
  apply IsLaguerrePolya.of_forall_approx
  intro R ε hε
  have hU := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim _
    (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨s, hs⟩ := ((Metric.tendstoUniformlyOn_iff.mp hU) (ε / 2) (half_pos hε)).exists
  obtain ⟨p, hp, hpd⟩ := (hF s).exists_approx R (half_pos hε)
  refine ⟨p, hp, fun z hz => ?_⟩
  calc dist (q z) ((p.map ofRealHom).eval z)
      ≤ dist (q z) (F s z) + dist (F s z) ((p.map ofRealHom).eval z) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hs z (mem_closedBall_zero_iff.mpr hz)) (hpd z hz)
    _ = ε := add_halves ε

end RealRooted
