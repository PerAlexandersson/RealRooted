module

public import RealRooted.MultivariateStability.MorrisConstantTerm
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Homogeneity and the two-variable Morris constant term

We prove the homogeneous scaling law for the actual fixed-order Laurent constant
term `F_{m,q}`, its polynomial homogeneity (Liu--Zhang, arXiv:2609.15201v3,
Lemma 5.1), and the algebraic identity in Proposition 5.7:
`H_m(y,w) = (yw)^m F_{m,2m}(y,...,y,w,...,w)`.

The polynomial identity is over `ℚ` and includes zero parameters. Both sides
use the fixed iterated Laurent tower, rather than a hypothesized identification.
Theorem 5.6 (identification with the stable eigenfunction), the stability
conclusion of Proposition 5.7, and Theorem 5.8 remain separate obligations.

Laurent scaling is obtained by extending Mathlib's `PowerSeries.rescale` to
the fraction field. The localization of power series at powers of `X` proves
invariance of the constant coefficient, without reimplementing Hahn-series twists.
-/

@[expose] public section

noncomputable section

namespace RealRooted.LiuZhang

open Finset MvPolynomial IteratedLaurentSeries

private def rescaleOuter {K : Type*} [Field K] (a : Kˣ) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift
    (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.rescale (a : K)))
    ((HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp
      (PowerSeries.rescale_injective a.ne_zero))

private theorem rescaleOuter_powerSeries {K : Type*} [Field K] (a : Kˣ) (p : PowerSeries K) :
    rescaleOuter a (HahnSeries.ofPowerSeries ℤ K p) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale (a : K) p) := by
  exact IsFractionRing.lift_algebraMap
    (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.rescale (a : K)))
    ((HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp
      (PowerSeries.rescale_injective a.ne_zero)) p

private theorem rescaleOuter_C {K : Type*} [Field K] (a : Kˣ) (r : K) :
    rescaleOuter a (HahnSeries.C r) = HahnSeries.C r := by
  rw [← HahnSeries.ofPowerSeries_C, rescaleOuter_powerSeries]
  congr 1
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

private theorem rescaleOuter_single_one {K : Type*} [Field K] (a : Kˣ) :
    rescaleOuter a (HahnSeries.single 1 1) = HahnSeries.single 1 (a : K) := by
  rw [← HahnSeries.ofPowerSeries_X, rescaleOuter_powerSeries, PowerSeries.rescale_X,
    map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

private theorem coeff_zero_rescaleOuter {K : Type*} [Field K] (a : Kˣ)
    (f : LaurentSeries K) : (rescaleOuter a f).coeff 0 = f.coeff 0 := by
  obtain ⟨⟨p, s⟩, h⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries K)) f
  obtain ⟨n, hn⟩ := s.property
  have heq : f * HahnSeries.single (n : ℤ) 1 = HahnSeries.ofPowerSeries ℤ K p := by
    simpa only [← hn, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow] using h
  have hres := congrArg (rescaleOuter a) heq
  have hsingle : rescaleOuter a (HahnSeries.single (n : ℤ) 1) =
      HahnSeries.single (n : ℤ) ((a : K) ^ n) := by
    have hs : (HahnSeries.single (n : ℤ) (1 : K)) = (HahnSeries.single 1 1) ^ n := by
      simp only [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
    rw [hs, map_pow, rescaleOuter_single_one]
    simp only [HahnSeries.single_pow, nsmul_eq_mul, mul_one]
  rw [map_mul, hsingle, rescaleOuter_powerSeries] at hres
  have hc := congrArg (fun g : LaurentSeries K => g.coeff (n : ℤ)) hres
  rw [HahnSeries.coeff_mul_single, sub_self,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale] at hc
  have hp := congrArg (fun g : LaurentSeries K => g.coeff (n : ℤ)) heq
  rw [HahnSeries.coeff_mul_single, sub_self, mul_one,
    HahnSeries.ofPowerSeries_apply_coeff] at hp
  rw [← hp, mul_comm] at hc
  exact mul_left_cancel₀ (pow_ne_zero _ a.ne_zero) hc

private def rescaleTower {K : Type*} [Field K] (a : Kˣ) :
    (n : ℕ) → IteratedLaurentSeries K n →+* IteratedLaurentSeries K n
  | 0 => RingHom.id K
  | n + 1 =>
    (rescaleOuter (a.map (IteratedLaurentSeries.C n).toMonoidHom)).comp
      (HahnSeries.mapRingHom (rescaleTower a n))

private theorem rescaleTower_C {K : Type*} [Field K] (a : Kˣ) (n : ℕ) (r : K) :
    rescaleTower a n (IteratedLaurentSeries.C n r) = IteratedLaurentSeries.C n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rescaleOuter (a.map (IteratedLaurentSeries.C n).toMonoidHom)
      (HahnSeries.mapRingHom (rescaleTower a n) (HahnSeries.C _)) = HahnSeries.C _
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C, ih, rescaleOuter_C]

private theorem rescaleTower_X {K : Type*} [Field K] (a : Kˣ) (n : ℕ) (i : Fin n) :
    rescaleTower a n (IteratedLaurentSeries.X n i) =
      IteratedLaurentSeries.C n (a : K) * IteratedLaurentSeries.X n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [IteratedLaurentSeries.X_last]
      change rescaleOuter (a.map (IteratedLaurentSeries.C n).toMonoidHom)
        (HahnSeries.mapRingHom (rescaleTower a n) (HahnSeries.single 1 1)) = _
      have hm : HahnSeries.mapRingHom (Γ := ℤ) (rescaleTower a n)
          (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
        ext k
        simp only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single]
        split_ifs <;> simp only [map_one, map_zero]
      rw [hm, rescaleOuter_single_one]
      simp only [Units.coe_map]
      change HahnSeries.single 1 _ = HahnSeries.C _ * HahnSeries.single 1 1
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      rfl
    · rw [IteratedLaurentSeries.X_castSucc]
      change rescaleOuter (a.map (IteratedLaurentSeries.C n).toMonoidHom)
        (HahnSeries.mapRingHom (rescaleTower a n) (HahnSeries.C _)) = _
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C, ih, rescaleOuter_C]
      change HahnSeries.C (_ * _) = HahnSeries.C _ * HahnSeries.C _
      exact map_mul HahnSeries.C _ _

private theorem constantTerm_rescaleTower {K : Type*} [Field K] (a : Kˣ) (n : ℕ)
    (f : IteratedLaurentSeries K n) :
    constantTerm n (rescaleTower a n f) = constantTerm n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change constantTerm n ((rescaleOuter
      (a.map (IteratedLaurentSeries.C n).toMonoidHom)
      (HahnSeries.mapRingHom (rescaleTower a n) f)).coeff 0) = _
    rw [coeff_zero_rescaleOuter, HahnSeries.coeff_mapRingHom]
    exact ih (f.coeff 0)

private theorem twice_pairCount (m : ℕ) :
    (∑ i : Fin m, (univ.filter fun j : Fin m => i < j).card) * 2 = m * (m - 1) := by
  have hcard (i : Fin m) : (univ.filter fun j : Fin m => i < j).card =
      m - 1 - i.val := by
    have hset : (univ.filter fun j : Fin m => i < j) = Ioi i := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_Ioi]
    rw [hset, Fin.card_Ioi]
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range, sum_range_reflect (fun i => i) m]
  exact sum_range_id_mul_two m

private theorem rescaleTower_morrisVandermonde {K : Type*} [Field K] (a : Kˣ) (m : ℕ) :
    rescaleTower a m ((morrisVandermonde K m) ^ 2) =
      IteratedLaurentSeries.C m ((a : K) ^ (m * (m - 1))) *
        (morrisVandermonde K m) ^ 2 := by
  simp only [morrisVandermonde, map_pow, map_prod, map_sub, rescaleTower_X,
    ← mul_sub, prod_mul_distrib]
  simp only [prod_const, ← map_pow, ← map_prod, prod_pow_eq_pow_sum, mul_pow,
    ← pow_mul, twice_pairCount]

/-- The actual ordered Morris constant term obeys its predicted homogeneous scaling law. -/
theorem morrisConstantTermAt_mul {K : Type*} [Field K] (m q : ℕ)
    (a : Kˣ) (b : Fin q → K) :
    morrisConstantTermAt m q (fun r => (a : K) * b r) =
      (a : K) ^ (m * (m - 1)) * morrisConstantTermAt m q b := by
  let N := m * (m - 1)
  let D := (morrisVandermonde K m) ^ 2
  let f := D⁻¹ * ∏ r : Fin q, ∏ i : Fin m,
    (1 + IteratedLaurentSeries.C m (b r) * IteratedLaurentSeries.X m i)
  have hs : rescaleTower a m f =
      IteratedLaurentSeries.C m (((a : K) ^ N)⁻¹) *
        (D⁻¹ * ∏ r : Fin q, ∏ i : Fin m,
          (1 + IteratedLaurentSeries.C m ((a : K) * b r) *
            IteratedLaurentSeries.X m i)) := by
    dsimp only [f]
    rw [map_mul, map_inv₀]
    dsimp only [D]
    rw [rescaleTower_morrisVandermonde, mul_inv, ← map_inv₀, mul_assoc]
    congr 1
    congr 1
    simp only [map_prod, map_add, map_one, map_mul, rescaleTower_C, rescaleTower_X]
    apply prod_congr rfl
    intro r _
    apply prod_congr rfl
    intro i _
    ring
  have h := constantTerm_rescaleTower a m f
  rw [hs, constantTerm_C_mul] at h
  change ((a : K) ^ N)⁻¹ * morrisConstantTermAt m q (fun r => (a : K) * b r) =
    morrisConstantTermAt m q b at h
  exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ a.ne_zero)).mp h

private theorem coeff_eval₂_C_mul_X {σ : Type*} (P : MvPolynomial σ ℚ)
    (a : ℚ) (d : σ →₀ ℕ) :
    (P.eval₂ MvPolynomial.C (fun i => MvPolynomial.C a * MvPolynomial.X i)).coeff d =
      a ^ d.degree * P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [eval₂_monomial]
    simp only [Finsupp.prod, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
      prod_pow_eq_pow_sum, prod_X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
    split_ifs with h
    · subst d
      rw [Finsupp.degree_apply]
      ring
    · rw [mul_zero]
  | add P Q hP hQ =>
    simp only [eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ, mul_add]

/-- The actual ordered constant-term polynomial is homogeneous of degree `m(m-1)`,
the homogeneity assertion of Liu--Zhang Lemma 5.1. -/
theorem isHomogeneous_morrisConstantTermPolynomial (m q : ℕ) :
    (morrisConstantTermPolynomial m q).IsHomogeneous (m * (m - 1)) := by
  let P := morrisConstantTermPolynomial m q
  have heq : P.eval₂ MvPolynomial.C (fun i => MvPolynomial.C 2 * MvPolynomial.X i) =
      MvPolynomial.C ((2 : ℚ) ^ (m * (m - 1))) * P := by
    apply MvPolynomial.funext
    intro b
    rw [eval_eval₂]
    simp only [eval_mul, eval_C, eval_X]
    have hc : (eval b).comp MvPolynomial.C = RingHom.id ℚ := by
      ext r
      exact eval_C r
    rw [hc]
    change P.eval₂ (RingHom.id ℚ) (fun i => 2 * b i) =
      (2 : ℚ) ^ (m * (m - 1)) * P.eval₂ (RingHom.id ℚ) b
    dsimp only [P]
    rw [eval₂_morrisConstantTermPolynomial, eval₂_morrisConstantTermPolynomial]
    exact morrisConstantTermAt_mul m q (Units.mk0 (2 : ℚ) (by norm_num)) b
  intro d hd
  have h := congrArg (fun Q : MvPolynomial (Fin q) ℚ => Q.coeff d) heq
  rw [coeff_eval₂_C_mul_X, coeff_C_mul] at h
  have hp : (2 : ℚ) ^ d.degree = (2 : ℚ) ^ (m * (m - 1)) :=
    mul_right_cancel₀ hd h
  have hdegree : d.degree = m * (m - 1) :=
    (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)) hp
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hdegree

/-- The two equal alphabet blocks in Liu--Zhang Proposition 5.7. -/
def morrisTwoBlockAlphabet {K : Type*} (m : ℕ) (y w : K) : Fin (m + m) → K :=
  Fin.addCases (fun _ => y) (fun _ => w)

/-- The Laurent integrand defining `H_m` in Liu--Zhang (5.24), with polynomial parameters. -/
def morrisBivariateLaurentPolynomial (m : ℕ) :
    MvPolynomial (Fin 2) (IteratedLaurentSeries ℚ m) :=
  MvPolynomial.C ((morrisVandermonde ℚ m) ^ 2)⁻¹ *
    ∏ i : Fin m,
      (MvPolynomial.C (IteratedLaurentSeries.X m i) + MvPolynomial.X 0) ^ m *
        (MvPolynomial.C (IteratedLaurentSeries.X m i) + MvPolynomial.X 1) ^ m

/-- The actual ordered two-variable Morris constant term `H_m` of Liu--Zhang (5.24). -/
def morrisBivariateConstantTermPolynomial (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  constantTermPolynomial m (morrisBivariateLaurentPolynomial m)

/-- The same fixed constant term with two parameters in a coefficient field. -/
def morrisBivariateConstantTermAt {K : Type*} [Field K] (m : ℕ) (y w : K) : K :=
  constantTerm m (((morrisVandermonde K m) ^ 2)⁻¹ *
    ∏ i : Fin m,
      (IteratedLaurentSeries.X m i + IteratedLaurentSeries.C m y) ^ m *
        (IteratedLaurentSeries.X m i + IteratedLaurentSeries.C m w) ^ m)

/-- Polynomial evaluation realizes the fixed constant term in (5.24). -/
theorem eval₂_morrisBivariateConstantTermPolynomial {K : Type*} [Field K]
    (f : ℚ →+* K) (m : ℕ) (b : Fin 2 → K) :
    (morrisBivariateConstantTermPolynomial m).eval₂ f b =
      morrisBivariateConstantTermAt m (b 0) (b 1) := by
  rw [morrisBivariateConstantTermPolynomial, ← constantTerm_eval₂]
  simp only [morrisBivariateLaurentPolynomial, eval₂_mul, eval₂_C, map_inv₀, map_pow,
    map_morrisVandermonde, eval₂_prod, eval₂_pow, eval₂_add, IteratedLaurentSeries.map_X,
    eval₂_X, morrisBivariateConstantTermAt]

private theorem morrisConstantTermAt_twoBlock (m : ℕ) {K : Type*} [Field K] (y w : K) :
    morrisConstantTermAt m (m + m) (morrisTwoBlockAlphabet m y w) =
      constantTerm m (((morrisVandermonde K m) ^ 2)⁻¹ *
        ∏ i : Fin m,
          (1 + IteratedLaurentSeries.C m y * IteratedLaurentSeries.X m i) ^ m *
            (1 + IteratedLaurentSeries.C m w * IteratedLaurentSeries.X m i) ^ m) := by
  simp only [morrisConstantTermAt, morrisTwoBlockAlphabet, Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right, prod_const, card_univ, Fintype.card_fin,
    prod_mul_distrib, prod_pow]

private theorem morrisConstantTermAt_twoBlock_swap {K : Type*} [Field K] (m : ℕ)
    (y w : K) :
    morrisConstantTermAt m (m + m) (morrisTwoBlockAlphabet m y w) =
      morrisConstantTermAt m (m + m) (morrisTwoBlockAlphabet m w y) := by
  rw [morrisConstantTermAt_twoBlock, morrisConstantTermAt_twoBlock]
  congr 2
  apply prod_congr rfl
  intro i _
  exact mul_comm _ _

private theorem morrisBivariateConstantTermAt_inv {K : Type*} [Field K] (m : ℕ)
    {y w : K} (hy : y ≠ 0) (hw : w ≠ 0) :
    morrisBivariateConstantTermAt m y w =
      (y * w) ^ (m * m) *
        morrisConstantTermAt m (m + m) (morrisTwoBlockAlphabet m y⁻¹ w⁻¹) := by
  have hfactor (i : Fin m) (t : K) (ht : t ≠ 0) :
      IteratedLaurentSeries.X m i + IteratedLaurentSeries.C m t =
        IteratedLaurentSeries.C m t *
          (1 + IteratedLaurentSeries.C m t⁻¹ * IteratedLaurentSeries.X m i) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
    exact add_comm _ _
  rw [morrisBivariateConstantTermAt, morrisConstantTermAt_twoBlock]
  simp_rw [hfactor _ y hy, hfactor _ w hw, mul_pow]
  have heq :
      (∏ i : Fin m,
        (IteratedLaurentSeries.C m y ^ m *
          (1 + IteratedLaurentSeries.C m y⁻¹ * IteratedLaurentSeries.X m i) ^ m) *
        (IteratedLaurentSeries.C m w ^ m *
          (1 + IteratedLaurentSeries.C m w⁻¹ * IteratedLaurentSeries.X m i) ^ m)) =
      IteratedLaurentSeries.C m ((y * w) ^ (m * m)) *
        ∏ i : Fin m,
          (1 + IteratedLaurentSeries.C m y⁻¹ * IteratedLaurentSeries.X m i) ^ m *
            (1 + IteratedLaurentSeries.C m w⁻¹ * IteratedLaurentSeries.X m i) ^ m := by
    simp only [mul_mul_mul_comm, prod_mul_distrib, prod_const, ← mul_pow, ← map_mul,
      ← pow_mul, card_univ, Fintype.card_fin, ← map_pow]
  rw [heq, mul_left_comm, constantTerm_C_mul, mul_pow]

/-- The algebraic identity of Liu--Zhang Proposition 5.7 at nonzero field parameters,
proved for the actual ordered constant terms without assuming their stability. -/
theorem morrisBivariateConstantTermAt_eq {K : Type*} [Field K] (m : ℕ)
    {y w : K} (hy : y ≠ 0) (hw : w ≠ 0) :
    morrisBivariateConstantTermAt m y w =
      (y * w) ^ m *
        morrisConstantTermAt m (m + m) (morrisTwoBlockAlphabet m y w) := by
  let a : Kˣ := Units.mk0 ((y * w)⁻¹) (inv_ne_zero (mul_ne_zero hy hw))
  have hb : morrisTwoBlockAlphabet m y⁻¹ w⁻¹ =
      fun r => (a : K) * morrisTwoBlockAlphabet m w y r := by
    funext r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;>
      simp only [morrisTwoBlockAlphabet, Fin.addCases_left, Fin.addCases_right,
        a, Units.val_mk0, mul_inv] <;> field_simp
  rw [morrisBivariateConstantTermAt_inv m hy hw, hb, morrisConstantTermAt_mul,
    morrisConstantTermAt_twoBlock_swap m w y]
  have hp : (y * w) ^ (m * m) * ((y * w)⁻¹) ^ (m * (m - 1)) = (y * w) ^ m := by
    have he : m * m = m * (m - 1) + m := by
      cases m with
      | zero => simp only [zero_mul, Nat.sub_eq_zero_of_le, zero_le, add_zero]
      | succ n => simp only [Nat.add_sub_cancel]; ring
    rw [he, pow_add, inv_pow]
    field_simp
  change (y * w) ^ (m * m) * ((y * w)⁻¹ ^ (m * (m - 1)) * _) = _
  rw [← mul_assoc, hp]

/-- The algebraic identity of Liu--Zhang Proposition 5.7 in `ℚ[y,w]`, including zero
parameters. Both polynomials are defined by their fixed ordered Laurent constant terms. -/
theorem morrisBivariateConstantTermPolynomial_eq (m : ℕ) :
    morrisBivariateConstantTermPolynomial m =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ m *
        MvPolynomial.rename (morrisTwoBlockAlphabet m (0 : Fin 2) 1)
          (morrisConstantTermPolynomial m (m + m)) := by
  apply MvPolynomial.funext_set (fun _ : Fin 2 => {x : ℚ | x ≠ 0})
    (fun _ => by
      have hs : (Set.univ \ {(0 : ℚ)}).Infinite :=
        Set.infinite_univ.sdiff (Set.finite_singleton 0)
      convert hs using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and])
  intro b hb
  have hy : b 0 ≠ 0 := hb 0 (Set.mem_univ _)
  have hw : b 1 ≠ 0 := hb 1 (Set.mem_univ _)
  have hblock : b ∘ morrisTwoBlockAlphabet m (0 : Fin 2) 1 =
      morrisTwoBlockAlphabet m (b 0) (b 1) := by
    funext r
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) r <;>
      simp only [Function.comp_apply, morrisTwoBlockAlphabet, Fin.addCases_left,
        Fin.addCases_right]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_rename, hblock]
  change (morrisBivariateConstantTermPolynomial m).eval₂ (RingHom.id ℚ) b =
    (b 0 * b 1) ^ m * (morrisConstantTermPolynomial m (m + m)).eval₂ (RingHom.id ℚ)
      (morrisTwoBlockAlphabet m (b 0) (b 1))
  rw [eval₂_morrisBivariateConstantTermPolynomial, eval₂_morrisConstantTermPolynomial]
  exact morrisBivariateConstantTermAt_eq m hy hw

/-- The actual two-variable constant term is homogeneous of degree `m(m+1)`,
as stated immediately before Liu--Zhang Proposition 5.7. -/
theorem isHomogeneous_morrisBivariateConstantTermPolynomial (m : ℕ) :
    (morrisBivariateConstantTermPolynomial m).IsHomogeneous (m * (m + 1)) := by
  rw [morrisBivariateConstantTermPolynomial_eq]
  have h := (((isHomogeneous_X ℚ (0 : Fin 2)).mul
    (isHomogeneous_X ℚ (1 : Fin 2))).pow m).mul
      ((isHomogeneous_morrisConstantTermPolynomial m (m + m)).rename_isHomogeneous
        (f := morrisTwoBlockAlphabet m (0 : Fin 2) 1))
  convert h using 1
  cases m with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; ring

end RealRooted.LiuZhang
