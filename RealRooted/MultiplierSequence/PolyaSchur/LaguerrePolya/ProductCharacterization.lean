module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Quotient
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.ZeroFree
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.ZeroRemoval
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.RootSums
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.CanonicalProduct
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Zeros
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.CanonicalProduct.Divisor
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Basic.Countable.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Tactic.Ring

/-!
# The canonical-product characterization of the Laguerre–Pólya class

We remove the origin's multiplicity, divide by the genus-one native divisor
product, and classify the zero-free Laguerre–Pólya cofactor. Repeating the
divisor's multiplicities and extending the resulting countable family by zero
gives the natural-number indexing used by the existing product-to-limit theorem.
-/

public section

noncomputable section

open Complex Filter Topology Function

namespace RealRooted

/-- A square-summable real family can be indexed by natural numbers with zero padding. -/
private theorem exists_sq_summable_sequence {ι : Type*} (u : ι → ℝ)
    (hu : Summable fun i => u i ^ 2) (hne : ∀ i, u i ≠ 0) :
    ∃ y : ℕ → ℝ, (Summable fun k => y k ^ 2) ∧
      ∀ z : ℂ, (∏' i, weierstrassFactor 1 ((u i : ℂ) * z)) =
        ∏' k, weierstrassFactor 1 ((y k : ℂ) * z) := by
  classical
  have hc : (Set.univ : Set ι).Countable := hu.countable_support.mono
    (fun i _ => pow_ne_zero 2 (hne i))
  let : Countable ι := Set.countable_univ_iff.mp hc
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let y : ℕ → ℝ := extend e u 0
  have hzero : (fun t : ℝ => t ^ 2) ∘ (0 : ℕ → ℝ) = 0 := by
    funext k
    simp
  have hsq (k : ℕ) : y k ^ 2 = extend e (fun i => u i ^ 2) 0 k := by
    have h := apply_extend (g := u) (fun t : ℝ => t ^ 2) e (0 : ℕ → ℝ) k
    rw [hzero] at h
    simpa only [y, comp_def] using h
  refine ⟨y, ((summable_extend_zero he).mpr hu).congr (fun k => (hsq k).symm), ?_⟩
  intro z
  have hone : (fun t : ℝ => weierstrassFactor 1 ((t : ℂ) * z)) ∘ (0 : ℕ → ℝ) = 1 := by
    funext k
    simp
  have hext (k : ℕ) : weierstrassFactor 1 ((y k : ℂ) * z) =
      extend e (fun i => weierstrassFactor 1 ((u i : ℂ) * z)) 1 k := by
    have h := apply_extend (g := u) (fun t : ℝ => weierstrassFactor 1 ((t : ℂ) * z))
      e (0 : ℕ → ℝ) k
    rw [hone] at h
    simpa only [y, comp_def] using h
  simp_rw [hext]
  exact (tprod_extend_one he _).symm

/-- Repeated native zeros give the square-summable reciprocal sequence in the product form. -/
private theorem exists_sequence_divisorProductOne {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hf0 : f 0 ≠ 0) :
    ∃ y : ℕ → ℝ, (Summable fun k => y k ^ 2) ∧ ∀ z : ℂ,
      TauCeti.divisorProductOne f z =
        ∏' k, (1 - (y k : ℂ) * z) * exp ((y k : ℂ) * z) := by
  let S := (MeromorphicOn.divisor f Set.univ).support
  let m (ρ : S) := (MeromorphicOn.divisor f Set.univ ρ).toNat
  let u (p : Σ ρ : S, Fin (m ρ)) : ℝ := (p.1 : ℂ).re⁻¹
  have hreal := hf.ofReal_re_eq_of_mem_divisor_support (fun h => hf0 (congrFun h 0))
  have hr (ρ : S) : (ρ : ℂ).re ≠ 0 := by
    intro h
    have hz : (ρ : ℂ) = 0 := by rw [← hreal ρ, h, ofReal_zero]
    exact ((hf.differentiable.analyticAt 0).notMem_divisor_support_of_ne_zero hf0)
      (hz ▸ ρ.property)
  have hs : Summable (fun p : Σ ρ : S, Fin (m ρ) => ‖(p.1 : ℂ)⁻¹‖ ^ 2) :=
    (TauCeti.summable_sigma_fin_iff (fun ρ : S => sq_nonneg ‖(ρ : ℂ)⁻¹‖) m).mpr
      hf.summable_divisor_toNat_mul_norm_inv_sq
  have hu (p : Σ ρ : S, Fin (m ρ)) : (u p : ℂ) = (p.1 : ℂ)⁻¹ := by
    dsimp only [u]
    rw [ofReal_inv, hreal]
  have husq (p : Σ ρ : S, Fin (m ρ)) : ‖(p.1 : ℂ)⁻¹‖ ^ 2 = u p ^ 2 := by
    rw [← hu, norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨y, hy, heq⟩ := exists_sq_summable_sequence u (hs.congr husq)
    (fun p => inv_ne_zero (hr p.1))
  refine ⟨y, hy, fun z => ?_⟩
  have hp := ((hasProdLocallyUniformlyOn_weierstrassFactor_one
    (fun p : Σ ρ : S, Fin (m ρ) => (p.1 : ℂ)⁻¹) hs).hasProd (Set.mem_univ z)).multipliable
  have hsigma := Multipliable.tprod_sigma' (fun _ => Multipliable.of_finite) hp
  have hnative : TauCeti.divisorProductOne f z =
      ∏' p : Σ ρ : S, Fin (m ρ), weierstrassFactor 1 ((u p : ℂ) * z) := by
    rw [TauCeti.divisorProductOne_def]
    simp_rw [hu]
    rw [hsigma]
    simp only [tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin, m, S]
  rw [hnative, heq]
  exact tprod_congr fun _ => weierstrassFactor_one_left _

/-- Away from an origin zero, the converse has a real Gaussian cofactor and a
square-summable natural-number sequence of reciprocal zeros. -/
theorem IsLaguerrePolya.exists_eq_canonicalProduct_of_ne_zero {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hf0 : f 0 ≠ 0) :
    ∃ c a b : ℝ, ∃ y : ℕ → ℝ, c ≠ 0 ∧ 0 ≤ a ∧
      (Summable fun k => y k ^ 2) ∧ ∀ z : ℂ,
        f z = (c : ℂ) * exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z) *
          ∏' k, (1 - (y k : ℂ) * z) * exp ((y k : ℂ) * z) := by
  have hs := hf.summable_divisor_toNat_mul_norm_inv_sq
  have hP := TauCeti.differentiable_divisorProductOne hs
  obtain ⟨L, hL, heq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.analyticOnNhd
    (fun z _ => hP.analyticAt z) ⟨0, Set.mem_univ _, hf0⟩
    ⟨0, Set.mem_univ _, by simp⟩ (TauCeti.divisor_divisorProductOne hf.differentiable hf0 hs).symm
  have hQ : Differentiable ℂ (fun z => exp (L z)) :=
    (differentiableOn_univ.mp hL).cexp
  have hQlp := hf.of_divisorProductOne_mul hf0 hQ (fun z => heq (Set.mem_univ z))
  obtain ⟨c, a, b, hc, ha, hQeq⟩ :=
    hQlp.exists_eq_exp_quadratic_of_forall_ne_zero (fun z => exp_ne_zero (L z))
  obtain ⟨y, hy, hyP⟩ := exists_sequence_divisorProductOne hf hf0
  refine ⟨c, a, b, y, hc, ha, hy, fun z => ?_⟩
  calc
    f z = TauCeti.divisorProductOne f z * exp (L z) := heq (Set.mem_univ z)
    _ = _ := by rw [hQeq z, hyP z, mul_comm]

/-- Every Laguerre–Pólya function has the classical genus-one canonical-product form,
including an origin multiplicity and zero padding for finitely many remaining zeros. -/
theorem IsLaguerrePolya.exists_eq_canonicalProduct {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    ∃ (c : ℝ) (m : ℕ) (a b : ℝ) (y : ℕ → ℝ), 0 ≤ a ∧
      (Summable fun k => y k ^ 2) ∧ ∀ z : ℂ,
        f z = (c : ℂ) * z ^ m * exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z) *
          ∏' k, (1 - (y k : ℂ) * z) * exp ((y k : ℂ) * z) := by
  by_cases hzero : f = 0
  · refine ⟨0, 0, 0, 0, fun _ => 0, le_rfl, by simp, fun z => ?_⟩
    simp only [hzero, Pi.zero_apply, ofReal_zero, zero_mul]
  obtain ⟨g, hg, hg0, hfg⟩ := hf.exists_eq_sub_pow_mul hzero 0
  obtain ⟨c, a, b, y, _, ha, hy, heq⟩ := hg.exists_eq_canonicalProduct_of_ne_zero hg0
  refine ⟨c, analyticOrderNatAt f 0, a, b, y, ha, hy, fun z => ?_⟩
  rw [hfg z, heq z]
  simp only [ofReal_zero, sub_zero]
  ring

/-- **Laguerre–Pólya characterization.** Locally uniform limits of real-rooted real
polynomials are exactly the real canonical products with nonnegative Gaussian parameter
and square-summable reciprocal zeros. Zero reciprocals encode unused indices. -/
theorem isLaguerrePolya_iff_canonicalProduct {f : ℂ → ℂ} :
    IsLaguerrePolya f ↔ ∃ (c : ℝ) (m : ℕ) (a b : ℝ) (y : ℕ → ℝ), 0 ≤ a ∧
      (Summable fun k => y k ^ 2) ∧ ∀ z : ℂ,
        f z = (c : ℂ) * z ^ m * exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z) *
          ∏' k, (1 - (y k : ℂ) * z) * exp ((y k : ℂ) * z) := by
  refine ⟨fun hf => hf.exists_eq_canonicalProduct, ?_⟩
  rintro ⟨c, m, a, b, y, ha, hy, heq⟩
  rw [funext heq]
  exact isLaguerrePolya_canonicalProduct c m ha b y hy

end RealRooted
