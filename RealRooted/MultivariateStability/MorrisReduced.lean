module

public import RealRooted.MultivariateStability.MorrisDominance
public import RealRooted.MultivariateStability.MorrisSpecialization
public import RealRooted.MultivariateStability
public import RealRooted.CoefficientShape
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.MultivariateStability.MorrisEigenEquation
import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries.Coeff
import RealRooted.Mathlib.RingTheory.LaurentSeries.Geometric
import RealRooted.RootContinuity
import Mathlib.Analysis.RCLike.Lemmas

/-!
# The reduced Morris polynomial and its real zeros

We prove Liu--Zhang, arXiv:2609.15201, Theorem 5.8 (`ct:negative-roots`) for the fixed-order
constant terms of `MorrisConstantTerm` and `MorrisSpecialization`, together with the gamma
structure of Proposition `prop:gamma-structure` and the integrality of Lemma 5.1
(RealRooted issue #2017).

* `morrisHStar m` is `h*_{m+2}(y) = H_m(y, 1)`; `aeval_morrisHStar` is the constant-term form
  `CT_z ∏ᵢ (zᵢ + y)^m (zᵢ + 1)^m / Δₘ(z)²` of Proposition `prop:positive-ct`.
* `G_m(s, t) = T_m(∏ᵢ (zᵢ² + t zᵢ + s)^m)` satisfies `H_m(y, w) = G_m(yw, y + w)`. Expanding
  the product over choices of terms gives `G_m` as a finite sum of the weights
  `CT_z(z^β / Δₘ(z)²)`. These weights are natural numbers, they vanish unless `∑ β = m(m-1)`,
  and they satisfy the prefix inequalities of `MorrisDominance`. Hence every term `s^c t^b` of
  `G_m` has `2c + b = m(m+1)` and `c ≥ N` (Lemma `lem:range`).
* This gives `h*_{m+2}(y) = y^N A_m(y)` with `A_m(y) = ∑_{j ≤ e} γ_{m,j} y^j (1 + y)^{2e-2j}`.
  The `γ_{m,j}` are positive integers: the zero flow on the staircase contributes one
  (Proposition `prop:strict-gamma`). The coefficients of `A_m` are positive, palindromic and
  strictly increasing up to the middle, and `A_m` has degree `2e`.
* Real stability of `H_m` (Proposition 5.7, `MorrisEigenEquation`) and homogeneity give real
  zeros of `H_m(y, 1)`. Hence `A_m` is real-rooted with negative zeros, and its coefficients
  satisfy the Newton inequalities.

The generating-function definition (`eq:hstar-definition`) of `h*_{m+2}` through the Birkhoff
polytope counts `h_n(t)` is not formalized. Its identification with the constant-term form needs
Xin's residue theorem for the Mobius substitution, which is not available here.
-/

@[expose] public section

noncomputable section

namespace RealRooted.LiuZhang

open Finset

/-! ### The normalized inverse Vandermonde (copied from `MorrisDominance`) -/

private def morrisFactor (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    LaurentSeries (IteratedLaurentSeries K m) :=
  HahnSeries.C (IteratedLaurentSeries.X m i ^ 2) *
    ((HahnSeries.C (IteratedLaurentSeries.X m i) - HahnSeries.single 1 1) ^ 2)⁻¹

private def morrisUnit {K : Type*} [Field K] (m : ℕ) (i : Fin m) :
    (IteratedLaurentSeries K m)ˣ :=
  Units.mk0 (IteratedLaurentSeries.X m i) (IteratedLaurentSeries.X_ne_zero m i)

private def morrisNormalizedWeight (K : Type*) [Field K] :
    (m : ℕ) → IteratedLaurentSeries K m
  | 0 => 1
  | m + 1 => (HahnSeries.C (morrisNormalizedWeight K m) * ∏ i : Fin m, morrisFactor K m i :
      LaurentSeries (IteratedLaurentSeries K m))

private theorem morrisFactor_coeff {K : Type*} [Field K] (m : ℕ) (i : Fin m) (s : ℕ) :
    (morrisFactor K m i).coeff s = IteratedLaurentSeries.C m ((s : K) + 1) *
      IteratedLaurentSeries.monomial m (Pi.single i (-(s : ℤ))) := by
  have hX := IteratedLaurentSeries.X_ne_zero (K := K) m i
  have hmono : IteratedLaurentSeries.monomial m (Pi.single i (-(s : ℤ)) : Fin m → ℤ) =
      (IteratedLaurentSeries.X (R := K) m i ^ s)⁻¹ := by
    rw [IteratedLaurentSeries.monomial, prod_eq_single i (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, zpow_zero]) (fun h => (h (mem_univ i)).elim),
      Pi.single_eq_same, zpow_neg, zpow_natCast]
  rw [morrisFactor, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [show IteratedLaurentSeries.X (R := K) m i =
      ((morrisUnit (K := K) m i : (IteratedLaurentSeries K m)ˣ) : IteratedLaurentSeries K m)
    from rfl, LaurentSeries.coeff_inv_pow_two_C_sub_single_one, hmono, divp_eq_div,
    Units.val_pow_eq_pow_val]
  simp only [map_add, map_natCast, map_one]
  have hu : ((morrisUnit (K := K) m i : (IteratedLaurentSeries K m)ˣ) :
      IteratedLaurentSeries K m) = IteratedLaurentSeries.X m i := rfl
  rw [hu]
  field_simp
  ring

private theorem morrisFactor_coeff_of_neg {K : Type*} [Field K] (m : ℕ) (i : Fin m) {n : ℤ}
    (hn : n < 0) : (morrisFactor K m i).coeff n = 0 := by
  rw [morrisFactor, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    show IteratedLaurentSeries.X (R := K) m i =
      ((morrisUnit (K := K) m i : (IteratedLaurentSeries K m)ˣ) : IteratedLaurentSeries K m)
    from rfl, LaurentSeries.coeff_inv_pow_two_C_sub_single_one_of_neg _ hn, mul_zero]

private theorem morrisVandermonde_succ (K : Type*) [Field K] (m : ℕ) :
    morrisVandermonde K (m + 1) = (HahnSeries.C (morrisVandermonde K m) *
      ∏ i : Fin m, (HahnSeries.C (IteratedLaurentSeries.X m i) - HahnSeries.single 1 1) :
        LaurentSeries (IteratedLaurentSeries K m)) := by
  have hlast : ∏ j : Fin (m + 1) with Fin.last m < j,
      (IteratedLaurentSeries.X (R := K) (m + 1) (Fin.last m) -
        IteratedLaurentSeries.X (m + 1) j) = 1 :=
    prod_eq_one fun j hj => absurd (mem_filter.mp hj).2 (not_lt.mpr (Fin.le_last j))
  have hrow (i : Fin m) : ∏ j : Fin (m + 1) with i.castSucc < j,
      (IteratedLaurentSeries.X (R := K) (m + 1) i.castSucc -
        IteratedLaurentSeries.X (m + 1) j) =
      (HahnSeries.C (∏ j : Fin m with i < j,
          (IteratedLaurentSeries.X m i - IteratedLaurentSeries.X m j)) *
        (HahnSeries.C (IteratedLaurentSeries.X m i) - HahnSeries.single 1 1) :
          LaurentSeries (IteratedLaurentSeries K m)) := by
    rw [prod_filter, Fin.prod_univ_castSucc, prod_filter, map_prod]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte,
      IteratedLaurentSeries.X_castSucc, IteratedLaurentSeries.X_last]
    congr 1
    exact prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [morrisVandermonde, Fin.prod_univ_castSucc, hlast, mul_one,
    prod_congr rfl fun i _ => hrow i, prod_mul_distrib, ← map_prod]
  rfl

private theorem morrisNormalizedWeight_eq (K : Type*) [Field K] (m : ℕ) :
    morrisNormalizedWeight K m =
      IteratedLaurentSeries.monomial m (fun i => (morrisStaircaseExp m i : ℤ)) *
        ((morrisVandermonde K m) ^ 2)⁻¹ := by
  induction m with
  | zero =>
    simp only [morrisNormalizedWeight, IteratedLaurentSeries.monomial, morrisVandermonde,
      Fin.prod_univ_zero, one_pow, inv_one, mul_one]
  | succ m ih =>
    have ha : (fun i : Fin m => (morrisStaircaseExp (m + 1) i.castSucc : ℤ)) =
        (fun i => (morrisStaircaseExp m i : ℤ)) + fun _ => 2 := by
      funext i
      have := i.isLt
      simp only [morrisStaircaseExp, Fin.val_castSucc, Pi.add_apply]
      lia
    have hl : (morrisStaircaseExp (m + 1) (Fin.last m) : ℤ) = 0 := by
      simp [morrisStaircaseExp]
    have h2 : IteratedLaurentSeries.monomial (K := K) m (fun _ => (2 : ℤ)) =
        ∏ i, IteratedLaurentSeries.X m i ^ 2 := by
      simp only [IteratedLaurentSeries.monomial]
      exact prod_congr rfl fun i _ => zpow_ofNat _ 2
    rw [morrisNormalizedWeight, ih, IteratedLaurentSeries.monomial_succ, ha, hl,
      IteratedLaurentSeries.monomial_add, h2, morrisVandermonde_succ]
    simp only [morrisFactor, map_mul, map_prod, map_pow, map_inv₀, mul_pow, mul_inv,
      prod_mul_distrib, prod_inv_distrib, HahnSeries.single_zero_one, prod_pow]
    ring

private theorem morrisWeight_eq_coeffAt (m : ℕ) (β : Fin m → ℕ) :
    morrisWeight m β = IteratedLaurentSeries.coeffAt m
      (fun i => (morrisStaircaseExp m i : ℤ) - β i) (morrisNormalizedWeight ℚ m) := by
  have hW : ((morrisVandermonde ℚ m) ^ 2)⁻¹ = IteratedLaurentSeries.monomial m
      (-fun i => (morrisStaircaseExp m i : ℤ)) * morrisNormalizedWeight ℚ m := by
    rw [morrisNormalizedWeight_eq, ← mul_assoc, ← IteratedLaurentSeries.monomial_add,
      neg_add_cancel, IteratedLaurentSeries.monomial_zero, one_mul]
  have hβ : ∏ i, IteratedLaurentSeries.X (R := ℚ) m i ^ β i =
      IteratedLaurentSeries.monomial m (fun i => (β i : ℤ)) := by
    simp only [IteratedLaurentSeries.monomial, zpow_natCast]
  rw [morrisWeight, hW, hβ, mul_comm, ← mul_assoc, ← IteratedLaurentSeries.monomial_add,
    IteratedLaurentSeries.constantTerm_eq_coeffAt_zero,
    IteratedLaurentSeries.coeffAt_monomial_mul]
  refine congrArg (fun γ => IteratedLaurentSeries.coeffAt m γ (morrisNormalizedWeight ℚ m)) ?_
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  ring

/-! ### Natural-number coefficients of the normalized weight -/

/-- Iterated Laurent series all of whose iterated coefficients are natural numbers. -/
private def natTower (K : Type*) [Field K] : (n : ℕ) → Subsemiring (IteratedLaurentSeries K n)
  | 0 => (Nat.castRingHom K).rangeS
  | n + 1 =>
    { carrier := {f | ∀ k : ℤ,
        HahnSeries.coeff (f : LaurentSeries (IteratedLaurentSeries K n)) k ∈ natTower K n}
      mul_mem' := by
        intro f g hf hg k
        change ((f * g : LaurentSeries (IteratedLaurentSeries K n))).coeff k ∈ _
        rw [HahnSeries.coeff_mul]
        exact sum_mem fun ij _ => mul_mem (hf _) (hg _)
      one_mem' := by
        intro k
        change ((1 : LaurentSeries (IteratedLaurentSeries K n))).coeff k ∈ _
        rw [HahnSeries.coeff_one]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      add_mem' := by
        intro f g hf hg k
        change ((f + g : LaurentSeries (IteratedLaurentSeries K n))).coeff k ∈ _
        rw [HahnSeries.coeff_add]
        exact add_mem (hf k) (hg k)
      zero_mem' := fun k => by
        change ((0 : LaurentSeries (IteratedLaurentSeries K n))).coeff k ∈ _
        rw [HahnSeries.coeff_zero]
        exact zero_mem _ }

private theorem single_mem_natTower {K : Type*} [Field K] {n : ℕ} (d : ℤ)
    {x : IteratedLaurentSeries K n} (hx : x ∈ natTower K n) :
    (HahnSeries.single d x : LaurentSeries (IteratedLaurentSeries K n)) ∈
      natTower K (n + 1) := by
  intro k
  change (HahnSeries.single d x).coeff k ∈ _
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact hx
  · exact zero_mem _

private theorem C_mem_natTower {K : Type*} [Field K] {n : ℕ}
    {x : IteratedLaurentSeries K n} (hx : x ∈ natTower K n) :
    (HahnSeries.C x : LaurentSeries (IteratedLaurentSeries K n)) ∈ natTower K (n + 1) := by
  rw [HahnSeries.C_apply]
  exact single_mem_natTower 0 hx

private theorem X_mem_natTower {K : Type*} [Field K] (n : ℕ) (i : Fin n) :
    IteratedLaurentSeries.X (R := K) n i ∈ natTower K n ∧
      (IteratedLaurentSeries.X (R := K) n i)⁻¹ ∈ natTower K n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hinv : (HahnSeries.single (1 : ℤ) (1 : IteratedLaurentSeries K n))⁻¹ =
          HahnSeries.single (-1) 1 := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
      rw [IteratedLaurentSeries.X_last]
      exact ⟨single_mem_natTower 1 (one_mem _),
        hinv ▸ single_mem_natTower (-1) (one_mem _)⟩
    · rw [IteratedLaurentSeries.X_castSucc]
      refine ⟨C_mem_natTower (ih j).1, ?_⟩
      rw [← map_inv₀]
      exact C_mem_natTower (ih j).2

private theorem zpow_mem_natTower {K : Type*} [Field K] {n : ℕ}
    {x : IteratedLaurentSeries K n} (hx : x ∈ natTower K n) (hx' : x⁻¹ ∈ natTower K n)
    (z : ℤ) : x ^ z ∈ natTower K n := by
  cases z with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pow_mem hx k
  | negSucc k => simpa only [zpow_negSucc, inv_pow] using pow_mem hx' (k + 1)

private theorem monomial_mem_natTower {K : Type*} [Field K] (n : ℕ) (γ : Fin n → ℤ) :
    IteratedLaurentSeries.monomial (K := K) n γ ∈ natTower K n :=
  prod_mem fun i _ =>
    zpow_mem_natTower (X_mem_natTower n i).1 (X_mem_natTower n i).2 (γ i)

private theorem constantTerm_mem_natTower {K : Type*} [Field K] (n : ℕ)
    {f : IteratedLaurentSeries K n} (hf : f ∈ natTower K n) :
    IteratedLaurentSeries.constantTerm n f ∈ (Nat.castRingHom K).rangeS := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih (hf 0)

private theorem morrisFactor_mem_natTower {K : Type*} [Field K] (m : ℕ) (i : Fin m) :
    morrisFactor K m i ∈ natTower K (m + 1) := by
  intro k
  rcases lt_or_ge k 0 with hneg | hnn
  · rw [morrisFactor_coeff_of_neg m i hneg]
    exact zero_mem _
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = s := ⟨_, (Int.toNat_of_nonneg hnn).symm⟩
  rw [morrisFactor_coeff]
  refine mul_mem ?_ (monomial_mem_natTower m _)
  rw [show ((s : K) + 1) = ((s + 1 : ℕ) : K) by push_cast; rfl, map_natCast]
  exact natCast_mem _ _

private theorem morrisNormalizedWeight_mem_natTower {K : Type*} [Field K] (m : ℕ) :
    morrisNormalizedWeight K m ∈ natTower K m := by
  induction m with
  | zero => exact one_mem _
  | succ m ih =>
    exact mul_mem (C_mem_natTower ih) (prod_mem fun i _ => morrisFactor_mem_natTower m i)

/-- Liu--Zhang Lemma 5.1, integrality and nonnegativity of the weights: every weight
`CT_z(z^β / Δₘ(z)²)` is a natural number. -/
theorem exists_natCast_eq_morrisWeight (m : ℕ) (β : Fin m → ℕ) :
    ∃ k : ℕ, (k : ℚ) = morrisWeight m β := by
  rw [morrisWeight_eq_coeffAt, IteratedLaurentSeries.coeffAt_apply]
  obtain ⟨k, hk⟩ := constantTerm_mem_natTower m
    (mul_mem (monomial_mem_natTower m _) (morrisNormalizedWeight_mem_natTower (K := ℚ) m))
  exact ⟨k, hk⟩

/-- The weights `CT_z(z^β / Δₘ(z)²)` are nonnegative. -/
theorem morrisWeight_nonneg (m : ℕ) (β : Fin m → ℕ) : 0 ≤ morrisWeight m β := by
  obtain ⟨k, hk⟩ := exists_natCast_eq_morrisWeight m β
  rw [← hk]
  exact Nat.cast_nonneg k


/-! ### Homogeneity of the weights -/

private def sumZero (n : ℕ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {γ | ∑ i, γ i = 0}
  add_mem' := by
    intro γ δ hγ hδ
    simp only [Set.mem_ofPred_eq, Pi.add_apply, sum_add_distrib] at hγ hδ ⊢
    rw [hγ, hδ, add_zero]
  zero_mem' := by simp

private theorem morrisFactor_mem_sumZero {K : Type*} [Field K] (m : ℕ) (i : Fin m)
    (δ : Fin (m + 1) → ℤ)
    (h : IteratedLaurentSeries.coeffAt (m + 1) δ (morrisFactor K m i) ≠ 0) :
    δ ∈ sumZero (m + 1) := by
  rw [IteratedLaurentSeries.coeffAt_succ] at h
  rcases lt_or_ge (δ (Fin.last m)) 0 with hneg | hnn
  · rw [morrisFactor_coeff_of_neg m i hneg, map_zero] at h
    exact (h rfl).elim
  obtain ⟨s, hs⟩ : ∃ s : ℕ, δ (Fin.last m) = s := ⟨_, (Int.toNat_of_nonneg hnn).symm⟩
  rw [hs, morrisFactor_coeff, IteratedLaurentSeries.coeffAt_C_mul,
    ← mul_one (IteratedLaurentSeries.monomial m _),
    IteratedLaurentSeries.coeffAt_monomial_mul, IteratedLaurentSeries.coeffAt_one] at h
  have hδ (j : Fin m) : δ j.castSucc = (Pi.single i (-(s : ℤ)) : Fin m → ℤ) j := by
    by_contra hne
    have hne' : (fun j => δ j.castSucc) - (Pi.single i (-(s : ℤ)) : Fin m → ℤ) ≠ 0 :=
      fun h0 => hne (sub_eq_zero.mp (congrFun h0 j))
    simp only [hne', ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at h
  change ∑ j, δ j = 0
  rw [Fin.sum_univ_castSucc, hs]
  simp only [hδ]
  rw [sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _)
    (fun h => (h (mem_univ i)).elim), Pi.single_eq_same, neg_add_cancel]

private theorem morrisNormalizedWeight_mem_sumZero {K : Type*} [Field K] (m : ℕ) :
    ∀ γ, IteratedLaurentSeries.coeffAt m γ (morrisNormalizedWeight K m) ≠ 0 →
      γ ∈ sumZero m := by
  induction m with
  | zero => exact fun γ _ => by change ∑ i, γ i = 0; simp
  | succ m ih =>
    intro γ hγ
    obtain ⟨α, h1, h2⟩ := IteratedLaurentSeries.exists_coeffAt_ne_zero_of_mul (m + 1) γ
      (HahnSeries.C (morrisNormalizedWeight K m)) (∏ i : Fin m, morrisFactor K m i) hγ
    have hα : α ∈ sumZero (m + 1) := by
      rw [IteratedLaurentSeries.coeffAt_succ, HahnSeries.C_apply, HahnSeries.coeff_single] at h1
      by_cases h0 : α (Fin.last m) = 0
      · simp only [h0, ↓reduceIte] at h1
        change ∑ j, α j = 0
        rw [Fin.sum_univ_castSucc, h0, add_zero]
        exact ih _ h1
      · simp only [h0, ↓reduceIte, map_zero, ne_eq, not_true_eq_false] at h1
    have hrest := IteratedLaurentSeries.coeffAt_prod_mem (m + 1) (sumZero (m + 1)) univ
      (morrisFactor K m) (fun i _ δ hδ => morrisFactor_mem_sumZero m i δ hδ) _ h2
    simpa only [add_sub_cancel] using (sumZero (m + 1)).add_mem hα hrest

/-- The weight `CT_z(z^β / Δₘ(z)²)` vanishes unless `β` has total degree `m(m-1)`. -/
theorem sum_eq_of_morrisWeight_ne_zero {m : ℕ} {β : Fin m → ℕ} (h : morrisWeight m β ≠ 0) :
    ∑ i, β i = m * (m - 1) := by
  rw [morrisWeight_eq_coeffAt] at h
  have hs : ∑ i, ((morrisStaircaseExp m i : ℤ) - β i) = 0 :=
    morrisNormalizedWeight_mem_sumZero m _ h
  rw [sum_sub_distrib, sub_eq_zero] at hs
  rw [← sum_morrisStaircaseExp m]
  exact_mod_cast hs.symm


/-! ### The constant term in the elementary symmetric functions of `y, w` -/

/-- The Laurent integrand `∏ᵢ (zᵢ² + t zᵢ + s)^m / Δₘ(z)²` with polynomial parameters
`s = X 0` and `t = X 1`. With `s = yw` and `t = y + w` it is the integrand of `H_m(y, w)`
in Liu--Zhang (5.24); with `s = y`, `t = 1 + y` it is the integrand of (`eq:positive-ct`). -/
def morrisESymmLaurentPolynomial (m : ℕ) :
    MvPolynomial (Fin 2) (IteratedLaurentSeries ℚ m) :=
  MvPolynomial.C ((morrisVandermonde ℚ m) ^ 2)⁻¹ *
    ∏ i : Fin m,
      (MvPolynomial.C (IteratedLaurentSeries.X m i ^ 2) +
        MvPolynomial.C (IteratedLaurentSeries.X m i) * MvPolynomial.X 1 + MvPolynomial.X 0) ^ m

/-- The fixed ordered constant term `G_m(s, t) = T_m(∏ᵢ (zᵢ² + t zᵢ + s)^m)` in `ℚ[s, t]`,
so that `H_m(y, w) = G_m(yw, y + w)` and `h*_{m+2}(y) = G_m(y, 1 + y)`. -/
def morrisESymmConstantTermPolynomial (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  IteratedLaurentSeries.constantTermPolynomial m (morrisESymmLaurentPolynomial m)

/-- The same fixed constant term with the two parameters in a coefficient field. -/
def morrisESymmConstantTermAt {K : Type*} [Field K] (m : ℕ) (s t : K) : K :=
  IteratedLaurentSeries.constantTerm m (((morrisVandermonde K m) ^ 2)⁻¹ *
    ∏ i : Fin m,
      (IteratedLaurentSeries.X m i ^ 2 +
        IteratedLaurentSeries.X m i * IteratedLaurentSeries.C m t +
          IteratedLaurentSeries.C m s) ^ m)

/-- Polynomial evaluation realizes the fixed constant term `G_m(s, t)`. -/
theorem eval₂_morrisESymmConstantTermPolynomial {K : Type*} [Field K]
    (f : ℚ →+* K) (m : ℕ) (b : Fin 2 → K) :
    (morrisESymmConstantTermPolynomial m).eval₂ f b = morrisESymmConstantTermAt m (b 0) (b 1) := by
  rw [morrisESymmConstantTermPolynomial, ← IteratedLaurentSeries.constantTerm_eval₂]
  simp only [morrisESymmLaurentPolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    map_inv₀, map_pow, map_morrisVandermonde, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_add, IteratedLaurentSeries.map_X, MvPolynomial.eval₂_X,
    morrisESymmConstantTermAt]

/-- The integrands of `H_m(y, w)` and `G_m(yw, y + w)` agree. -/
theorem morrisBivariateConstantTermAt_eq_eSymm {K : Type*} [Field K] (m : ℕ) (y w : K) :
    morrisBivariateConstantTermAt m y w = morrisESymmConstantTermAt m (y * w) (y + w) := by
  rw [morrisBivariateConstantTermAt, morrisESymmConstantTermAt]
  congr 2
  refine prod_congr rfl fun i _ => ?_
  rw [← mul_pow, map_mul, map_add]
  ring

/-- Liu--Zhang (5.24) in elementary symmetric functions: `H_m(y, w) = G_m(yw, y + w)`. -/
theorem morrisBivariateConstantTermPolynomial_eq_bind₁ (m : ℕ) :
    morrisBivariateConstantTermPolynomial m =
      MvPolynomial.bind₁ ![MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 0 + MvPolynomial.X 1] (morrisESymmConstantTermPolynomial m) := by
  refine MvPolynomial.funext fun b => ?_
  change (morrisBivariateConstantTermPolynomial m).eval₂ (RingHom.id ℚ) b =
    MvPolynomial.eval₂Hom (RingHom.id ℚ) b (MvPolynomial.bind₁ _ _)
  rw [MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom,
    eval₂_morrisBivariateConstantTermPolynomial, eval₂_morrisESymmConstantTermPolynomial,
    morrisBivariateConstantTermAt_eq_eSymm]
  simp

/-! ### The finite expansion of `G_m` -/

/-- The `z`-degree of each of the three terms of `z² + t z + s`. -/
def morrisCellDeg : Fin 3 → ℕ := ![2, 1, 0]

/-- The `(s, t)`-exponent of each of the three terms of `z² + t z + s`. -/
def morrisCellExp : Fin 3 → (Fin 2 →₀ ℕ) := ![0, Finsupp.single 1 1, Finsupp.single 0 1]

/-- The `z`-exponent of a choice of one term of `zᵢ² + t zᵢ + s` for each of the `m`
factors `r` at each vertex `i`. -/
def morrisChoiceZExp {m : ℕ} (φ : Fin m × Fin m → Fin 3) (i : Fin m) : ℕ :=
  ∑ r, morrisCellDeg (φ (i, r))

/-- The `(s, t)`-exponent of a choice of terms. -/
def morrisChoiceExp {m : ℕ} (φ : Fin m × Fin m → Fin 3) : Fin 2 →₀ ℕ :=
  ∑ p, morrisCellExp (φ p)

private theorem sum_cell (m : ℕ) (i : Fin m) :
    MvPolynomial.C (IteratedLaurentSeries.X (R := ℚ) m i ^ 2) +
        MvPolynomial.C (IteratedLaurentSeries.X m i) * MvPolynomial.X 1 + MvPolynomial.X 0 =
      ∑ k : Fin 3, MvPolynomial.C (IteratedLaurentSeries.X m i ^ morrisCellDeg k) *
        MvPolynomial.monomial (morrisCellExp k) 1 := by
  rw [Fin.sum_univ_three]
  simp only [morrisCellDeg, morrisCellExp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_one, pow_zero, map_one,
    one_mul, ← MvPolynomial.C_apply, mul_one]
  rfl

/-- The finite expansion of `G_m(s, t)` over choices of terms, the form of Liu--Zhang
(`eq:trinomial`)--(`eq:one-gamma-term`) obtained by expanding `∏ᵢ (zᵢ² + t zᵢ + s)^m` first. -/
theorem morrisESymmConstantTermPolynomial_eq_sum (m : ℕ) :
    morrisESymmConstantTermPolynomial m = ∑ φ : Fin m × Fin m → Fin 3,
      MvPolynomial.monomial (morrisChoiceExp φ) (morrisWeight m (morrisChoiceZExp φ)) := by
  have hprod : (∏ i : Fin m,
      (MvPolynomial.C (IteratedLaurentSeries.X (R := ℚ) m i ^ 2) +
        MvPolynomial.C (IteratedLaurentSeries.X m i) * MvPolynomial.X 1 +
          MvPolynomial.X 0) ^ m) =
      ∑ φ : Fin m × Fin m → Fin 3, MvPolynomial.monomial (morrisChoiceExp φ)
        (∏ i, IteratedLaurentSeries.X m i ^ morrisChoiceZExp φ i) := by
    have hcell (i : Fin m) :
        (MvPolynomial.C (IteratedLaurentSeries.X (R := ℚ) m i ^ 2) +
          MvPolynomial.C (IteratedLaurentSeries.X m i) * MvPolynomial.X 1 +
            MvPolynomial.X 0) ^ m =
        ∏ _r : Fin m, ∑ k : Fin 3, MvPolynomial.C (IteratedLaurentSeries.X m i ^ morrisCellDeg k) *
          MvPolynomial.monomial (morrisCellExp k) 1 := by
      rw [sum_cell, Fin.prod_const]
    rw [prod_congr rfl fun i _ => hcell i, ← Fintype.prod_prod_type', Fintype.prod_sum]
    refine sum_congr rfl fun φ _ => ?_
    rw [prod_mul_distrib, ← map_prod, ← MvPolynomial.monomial_sum_one, MvPolynomial.C_mul_monomial,
      mul_one, morrisChoiceExp, Fintype.prod_prod_type]
    simp only [morrisChoiceZExp, prod_pow_eq_pow_sum]
  let ψ : MvPolynomial (Fin 2) (IteratedLaurentSeries ℚ m) →+ MvPolynomial (Fin 2) ℚ :=
    AddMonoidHom.mk' (IteratedLaurentSeries.constantTermPolynomial m)
      (IteratedLaurentSeries.constantTermPolynomial_add m)
  rw [morrisESymmConstantTermPolynomial, morrisESymmLaurentPolynomial, hprod, mul_sum]
  change ψ _ = _
  rw [map_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [MvPolynomial.C_mul_monomial]
  exact IteratedLaurentSeries.constantTermPolynomial_monomial m _ _

/-- The coefficients of `G_m(s, t)` as sums of weights over choices of terms. -/
theorem coeff_morrisESymmConstantTermPolynomial (m : ℕ) (u : Fin 2 →₀ ℕ) :
    (morrisESymmConstantTermPolynomial m).coeff u =
      ∑ φ : Fin m × Fin m → Fin 3 with morrisChoiceExp φ = u,
        morrisWeight m (morrisChoiceZExp φ) := by
  rw [morrisESymmConstantTermPolynomial_eq_sum, MvPolynomial.coeff_sum, sum_filter]
  simp only [MvPolynomial.coeff_monomial]


/-! ### The support of `G_m` -/

/-- The order `N = ⌊(m+1)²/4⌋` at zero of `h*_{m+2}`, from Liu--Zhang (`eq:parameters`). -/
def morrisHStarOrder (m : ℕ) : ℕ := (m + 1) ^ 2 / 4

/-- The half degree `e = ⌊m²/4⌋` of `A_m`, from Liu--Zhang (`eq:parameters`). -/
def morrisReducedHalfDeg (m : ℕ) : ℕ := m ^ 2 / 4

/-- The parameter relation `L = m(m+1) = 2N + 2e` of Liu--Zhang (`eq:parameters`). -/
theorem mul_succ_eq_two_mul_morrisHStarOrder_add (m : ℕ) :
    m * (m + 1) = 2 * morrisHStarOrder m + 2 * morrisReducedHalfDeg m := by
  rw [morrisHStarOrder, morrisReducedHalfDeg]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h1 : (2 * r + 1) ^ 2 = 4 * (r * r + r) + 1 := by ring
    have h2 : (2 * r) ^ 2 = 4 * (r * r) := by ring
    have h3 : 2 * r * (2 * r + 1) = 4 * (r * r) + 2 * r := by ring
    rw [h1, h2, h3]
    lia
  · have h1 : (2 * r + 1 + 1) ^ 2 = 4 * (r * r + 2 * r + 1) := by ring
    have h2 : (2 * r + 1) ^ 2 = 4 * (r * r + r) + 1 := by ring
    have h3 : (2 * r + 1) * (2 * r + 1 + 1) = 4 * (r * r) + 6 * r + 2 := by ring
    rw [h1, h2, h3]
    lia

private theorem sum_range_sub_two_mul (m : ℕ) :
    ∑ i ∈ range m, (m - 2 * i) = (m + 1) ^ 2 / 4 := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih _ =>
    rw [sum_range_succ', sum_range_succ]
    have h1 : ∑ i ∈ range m, (m + 2 - 2 * (i + 1)) = ∑ i ∈ range m, (m - 2 * i) :=
      sum_congr rfl fun i _ => by lia
    have h2 : (m + 2 + 1) ^ 2 = (m + 1) ^ 2 + 4 * (m + 2) := by ring
    rw [h1, ih, h2, Nat.add_mul_div_left _ _ (by norm_num)]
    lia

/-- The staircase deficits add up to `N`: `∑ᵢ max(0, m - aᵢ) = ⌊(m+1)²/4⌋`. -/
theorem sum_sub_morrisStaircaseExp (m : ℕ) :
    ∑ i, (m - morrisStaircaseExp m i) = morrisHStarOrder m := by
  rw [morrisHStarOrder, ← sum_range_sub_two_mul, ← sum_range_reflect,
    ← Fin.sum_univ_eq_sum_range (fun i => m - 2 * (m - 1 - i)) m]
  exact sum_congr rfl fun i _ => rfl

private theorem morrisCellExp_apply_zero (k : Fin 3) :
    morrisCellExp k 0 = if k = 2 then 1 else 0 := by
  fin_cases k <;> simp [morrisCellExp]

private theorem cell_balance (k : Fin 3) :
    2 * morrisCellExp k 0 + morrisCellExp k 1 + morrisCellDeg k = 2 := by
  fin_cases k <;> simp [morrisCellExp, morrisCellDeg]

private theorem cell_lower (k : Fin 3) : 1 ≤ morrisCellExp k 0 + morrisCellDeg k := by
  fin_cases k <;> simp [morrisCellExp, morrisCellDeg]

private theorem morrisChoiceExp_apply {m : ℕ} (φ : Fin m × Fin m → Fin 3) (j : Fin 2) :
    morrisChoiceExp φ j = ∑ i, ∑ r, morrisCellExp (φ (i, r)) j := by
  rw [morrisChoiceExp, Finsupp.finsetSum_apply, Fintype.sum_prod_type]

private theorem sum_morrisChoiceZExp {m : ℕ} (φ : Fin m × Fin m → Fin 3) :
    ∑ i, morrisChoiceZExp φ i = ∑ i, ∑ r, morrisCellDeg (φ (i, r)) := rfl

/-- Every nonzero term of `G_m(s, t)` is `s^c t^b` with `2c + b = m(m+1)`: the weighted
homogeneity behind (`eq:global-sums`). -/
theorem two_mul_add_of_morrisWeight_ne_zero {m : ℕ} {φ : Fin m × Fin m → Fin 3}
    (h : morrisWeight m (morrisChoiceZExp φ) ≠ 0) :
    2 * morrisChoiceExp φ 0 + morrisChoiceExp φ 1 = m * (m + 1) := by
  have hsum := sum_eq_of_morrisWeight_ne_zero h
  rw [sum_morrisChoiceZExp] at hsum
  have hbal : 2 * morrisChoiceExp φ 0 + morrisChoiceExp φ 1 +
      ∑ i, ∑ r, morrisCellDeg (φ (i, r)) = 2 * (m * m) := by
    simp only [morrisChoiceExp_apply, mul_sum, ← sum_add_distrib, cell_balance, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hm : m * (m + 1) + m * (m - 1) = 2 * (m * m) := by
    cases m with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]; ring
  lia

/-- Every nonzero term `s^c t^b` of `G_m(s, t)` has `c ≥ N`, Liu--Zhang Lemma `lem:range`. -/
theorem le_morrisChoiceExp_of_morrisWeight_ne_zero {m : ℕ} {φ : Fin m × Fin m → Fin 3}
    (h : morrisWeight m (morrisChoiceZExp φ) ≠ 0) :
    morrisHStarOrder m ≤ morrisChoiceExp φ 0 := by
  set d := morrisChoiceZExp φ
  set a := morrisStaircaseExp m
  set k := (m - 1) / 2
  set c : Fin m → ℕ := fun i => ∑ r, morrisCellExp (φ (i, r)) 0
  have hC : morrisChoiceExp φ 0 = ∑ i, c i := morrisChoiceExp_apply φ 0
  have hc (i : Fin m) : (m : ℤ) ≤ c i + d i := by
    have := sum_le_sum fun r (_ : r ∈ (univ : Finset (Fin m))) => cell_lower (φ (i, r))
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_add_distrib] at this
    exact_mod_cast this
  have hd : ∑ i, (d i : ℤ) = ∑ i, (a i : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_eq_of_morrisWeight_ne_zero h,
      sum_morrisStaircaseExp]
  have hpre : ∑ i, (if i.val < k then (a i : ℤ) - d i else 0) ≤ 0 := by
    have := prefix_le_of_morrisWeight_ne_zero h k
    rw [sum_filter, sum_filter] at this
    have hz : ((∑ i : Fin m, if i.val < k then a i else 0 : ℕ) : ℤ) ≤
        ((∑ i : Fin m, if i.val < k then d i else 0 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast [Nat.cast_ite, Nat.cast_zero] at hz
    rw [← sub_nonpos, ← sum_sub_distrib] at hz
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) hz
    split_ifs <;> ring
  have hpt (i : Fin m) : ((m - a i : ℕ) : ℤ) +
      ((a i : ℤ) - d i - if i.val < k then (a i : ℤ) - d i else 0) ≤ c i := by
    have hi := i.isLt
    have := hc i
    simp only [a, morrisStaircaseExp, k] at *
    split_ifs with hik <;> lia
  have htot := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hpt i
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hd, sub_self, zero_sub] at htot
  have hN : ((morrisHStarOrder m : ℕ) : ℤ) = ∑ i, ((m - a i : ℕ) : ℤ) := by
    rw [← sum_sub_morrisStaircaseExp, Nat.cast_sum]
  have : (morrisHStarOrder m : ℤ) ≤ ∑ i, (c i : ℤ) := by linarith
  rw [hC]
  exact_mod_cast this


/-- A nonzero coefficient `s^c t^b` of `G_m(s, t)` has `2c + b = m(m+1)` and `c ≥ N`. -/
theorem two_mul_add_and_le_of_coeff_ne_zero {m : ℕ} {u : Fin 2 →₀ ℕ}
    (h : (morrisESymmConstantTermPolynomial m).coeff u ≠ 0) :
    2 * u 0 + u 1 = m * (m + 1) ∧ morrisHStarOrder m ≤ u 0 := by
  rw [coeff_morrisESymmConstantTermPolynomial] at h
  obtain ⟨φ, hφ, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain rfl := (mem_filter.mp hφ).2
  exact ⟨two_mul_add_of_morrisWeight_ne_zero hne, le_morrisChoiceExp_of_morrisWeight_ne_zero hne⟩

/-! ### Choices on the staircase -/

/-- At vertex `i`, take `αᵢ` factors `zᵢ²`, then `aᵢ - 2αᵢ` factors `t zᵢ`, then `s`. -/
private def staircaseChoice (m : ℕ) (α : Fin m → ℕ) (p : Fin m × Fin m) : Fin 3 :=
  if p.2.val < α p.1 then 0
  else if p.2.val < morrisStaircaseExp m p.1 - α p.1 then 1 else 2

private theorem morrisChoiceZExp_staircaseChoice {m : ℕ} {α : Fin m → ℕ}
    (hα : ∀ i, morrisStaircaseExp m i - m ≤ α i ∧ 2 * α i ≤ morrisStaircaseExp m i) :
    morrisChoiceZExp (staircaseChoice m α) = morrisStaircaseExp m := by
  funext i
  have hi := hα i
  have hdeg (r : Fin m) : morrisCellDeg (staircaseChoice m α (i, r)) =
      (if r.val < α i then 1 else 0) +
        (if r.val < morrisStaircaseExp m i - α i then 1 else 0) := by
    by_cases h1 : r.val < α i
    · have h2 : r.val < morrisStaircaseExp m i - α i := by lia
      simp only [staircaseChoice, h1, h2, ↓reduceIte]
      rfl
    · by_cases h2 : r.val < morrisStaircaseExp m i - α i
      · simp only [staircaseChoice, h1, h2, ↓reduceIte]
        rfl
      · simp only [staircaseChoice, h1, h2, ↓reduceIte]
        rfl
  rw [morrisChoiceZExp, sum_congr rfl fun r _ => hdeg r, sum_add_distrib, sum_boole, sum_boole,
    Nat.cast_id, Nat.cast_id, Fin.card_filter_val_lt, Fin.card_filter_val_lt]
  have := i.isLt
  simp only [morrisStaircaseExp] at hi ⊢
  lia

private theorem morrisChoiceExp_staircaseChoice_zero {m : ℕ} {α : Fin m → ℕ}
    (hα : ∀ i, morrisStaircaseExp m i - m ≤ α i ∧ 2 * α i ≤ morrisStaircaseExp m i) :
    morrisChoiceExp (staircaseChoice m α) 0 = ∑ i, (m - (morrisStaircaseExp m i - α i)) := by
  rw [morrisChoiceExp_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi := hα i
  have hrow : ∑ r : Fin m, morrisCellExp (staircaseChoice m α (i, r)) 0 =
      ∑ r : Fin m, (1 - if r.val < morrisStaircaseExp m i - α i then 1 else 0) := by
    refine sum_congr rfl fun r _ => ?_
    rw [morrisCellExp_apply_zero]
    by_cases h1 : r.val < α i
    · have h2 : r.val < morrisStaircaseExp m i - α i := by lia
      simp [staircaseChoice, h1, h2]
    · by_cases h2 : r.val < morrisStaircaseExp m i - α i
      · simp [staircaseChoice, h1, h2]
      · simp [staircaseChoice, h1, h2]
  rw [hrow]
  have hsplit : ∑ r : Fin m, (1 - if r.val < morrisStaircaseExp m i - α i then 1 else 0) +
      ∑ r : Fin m, (if r.val < morrisStaircaseExp m i - α i then 1 else 0) = m := by
    rw [← sum_add_distrib]
    simp only [show ∀ r : Fin m, (1 - if r.val < morrisStaircaseExp m i - α i then 1 else 0) +
      (if r.val < morrisStaircaseExp m i - α i then 1 else 0) = 1 from fun r => by
        split_ifs <;> rfl, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [sum_boole, Nat.cast_id, Fin.card_filter_val_lt] at hsplit
  lia

private theorem sum_fin_succ_eq (m : ℕ) :
    ∑ i : Fin m, (i.val + 1) = morrisHStarOrder m + morrisReducedHalfDeg m := by
  have h := sum_range_id_mul_two (m + 1)
  rw [sum_range_succ', add_zero, ← Fin.sum_univ_eq_sum_range (fun i => i + 1) m,
    Nat.add_sub_cancel, mul_comm (m + 1), mul_succ_eq_two_mul_morrisHStarOrder_add] at h
  lia

private theorem exists_staircase_weights (m : ℕ) {j : ℕ} (hj : j ≤ morrisReducedHalfDeg m) :
    ∃ α : Fin m → ℕ,
      (∀ i, morrisStaircaseExp m i - m ≤ α i ∧ 2 * α i ≤ morrisStaircaseExp m i) ∧
        ∑ i, (m - (morrisStaircaseExp m i - α i)) = morrisHStarOrder m + j := by
  induction j with
  | zero =>
    refine ⟨fun i => morrisStaircaseExp m i - m, fun i => ⟨le_rfl, ?_⟩, ?_⟩
    · simp only [morrisStaircaseExp]
      lia
    · rw [add_zero, ← sum_sub_morrisStaircaseExp]
      exact sum_congr rfl fun i _ => by lia
  | succ j ih =>
    obtain ⟨α, hα, hsum⟩ := ih (by lia)
    have hex : ∃ i, 2 * (α i + 1) ≤ morrisStaircaseExp m i := by
      by_contra hno
      push Not at hno
      have hval (i : Fin m) : m - (morrisStaircaseExp m i - α i) = i.val + 1 := by
        have h1 := hα i
        have h2 := hno i
        have := i.isLt
        simp only [morrisStaircaseExp] at h1 h2 ⊢
        lia
      rw [sum_congr rfl fun i _ => hval i, sum_fin_succ_eq] at hsum
      lia
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨Function.update α i₀ (α i₀ + 1), fun i => ?_, ?_⟩
    · by_cases h : i = i₀
      · subst h
        have := hα i
        rw [Function.update_self]
        lia
      · rw [Function.update_of_ne h]
        exact hα i
    · have hpt (i : Fin m) : m - (morrisStaircaseExp m i - Function.update α i₀ (α i₀ + 1) i) =
          (m - (morrisStaircaseExp m i - α i)) + if i = i₀ then 1 else 0 := by
        by_cases h : i = i₀
        · subst h
          have := hα i
          rw [Function.update_self, ite_eq_left rfl]
          lia
        · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
      rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib, hsum, sum_ite_eq' univ i₀,
        ite_eq_left (mem_univ _), add_assoc]

/-! ### The gamma coefficients -/

/-- The exponent `s^{N+j} t^{2e-2j}` of the `j`-th gamma coefficient. -/
def morrisGammaExp (m j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (morrisHStarOrder m + j) + Finsupp.single 1 (2 * morrisReducedHalfDeg m - 2 * j)

/-- The gamma coefficient `γ_{m,j}` of Liu--Zhang (`eq:gamma-main`), defined as the
coefficient of `s^{N+j} t^{2e-2j}` in `G_m(s, t)`; by `coeff_morrisESymmConstantTermPolynomial`
it is the finite weighted count (`eq:gamma-flow-formula`). -/
def morrisGamma (m j : ℕ) : ℚ :=
  (morrisESymmConstantTermPolynomial m).coeff (morrisGammaExp m j)

/-- The gamma coefficients are natural numbers. -/
theorem exists_natCast_eq_morrisGamma (m j : ℕ) : ∃ n : ℕ, (n : ℚ) = morrisGamma m j := by
  have hmem : morrisGamma m j ∈ (Nat.castRingHom ℚ).rangeS := by
    rw [morrisGamma, coeff_morrisESymmConstantTermPolynomial]
    exact sum_mem fun φ _ => exists_natCast_eq_morrisWeight m _
  exact hmem

/-- The gamma coefficients are nonnegative. -/
theorem morrisGamma_nonneg (m j : ℕ) : 0 ≤ morrisGamma m j := by
  obtain ⟨n, hn⟩ := exists_natCast_eq_morrisGamma m j
  rw [← hn]
  exact Nat.cast_nonneg n

/-- Liu--Zhang Proposition `prop:strict-gamma`: `γ_{m,j} > 0` for `0 ≤ j ≤ e`. A flow that
is zero on every edge, on the staircase degrees, contributes the weight one. -/
theorem morrisGamma_pos (m : ℕ) {j : ℕ} (hj : j ≤ morrisReducedHalfDeg m) :
    0 < morrisGamma m j := by
  obtain ⟨α, hα, hsum⟩ := exists_staircase_weights m hj
  have hW : morrisWeight m (morrisChoiceZExp (staircaseChoice m α)) = 1 := by
    rw [morrisChoiceZExp_staircaseChoice hα, morrisWeight_staircase]
  have h0 : morrisChoiceExp (staircaseChoice m α) 0 = morrisHStarOrder m + j := by
    rw [morrisChoiceExp_staircaseChoice_zero hα, hsum]
  have h2 := two_mul_add_of_morrisWeight_ne_zero (hW ▸ one_ne_zero)
  rw [h0, mul_succ_eq_two_mul_morrisHStarOrder_add] at h2
  have hexp : morrisChoiceExp (staircaseChoice m α) = morrisGammaExp m j := by
    ext k
    fin_cases k
    · simpa [morrisGammaExp] using h0
    · simp only [morrisGammaExp, Fin.mk_one, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply, zero_ne_one, ↓reduceIte, zero_add]
      lia
  rw [morrisGamma, coeff_morrisESymmConstantTermPolynomial]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun φ _ => morrisWeight_nonneg m _)
    (mem_filter.mpr ⟨mem_univ (staircaseChoice m α), hexp⟩))
  rw [hW]
  exact one_pos

/-- The first gamma coefficient is positive. -/
theorem morrisGamma_zero_pos (m : ℕ) : 0 < morrisGamma m 0 :=
  morrisGamma_pos m (Nat.zero_le _)

/-- The gamma structure of `G_m`: `G_m(s, t) = ∑_{j ≤ e} γ_{m,j} s^{N+j} t^{2e-2j}`. -/
theorem morrisESymmConstantTermPolynomial_eq_sum_gamma (m : ℕ) :
    morrisESymmConstantTermPolynomial m = ∑ j ∈ range (morrisReducedHalfDeg m + 1),
      MvPolynomial.monomial (morrisGammaExp m j) (morrisGamma m j) := by
  have hexp0 (j : ℕ) : morrisGammaExp m j 0 = morrisHStarOrder m + j := by
    simp [morrisGammaExp]
  have hinj {j j' : ℕ} (h : morrisGammaExp m j = morrisGammaExp m j') : j = j' := by
    have := congrArg (fun u => u 0) h
    simp only [hexp0] at this
    lia
  ext u
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hu : ∃ j ∈ range (morrisReducedHalfDeg m + 1), morrisGammaExp m j = u
  · obtain ⟨j, hj, rfl⟩ := hu
    rw [sum_eq_single j (fun j' _ hj' => ite_eq_right_iff.mpr fun h => (hj' (hinj h)).elim)
      (fun h => (h hj).elim)]
    simp [morrisGamma]
  · rw [sum_eq_zero fun j hj => ite_eq_right_iff.mpr fun h => (hu ⟨j, hj, h⟩).elim]
    by_contra hne
    obtain ⟨h1, h2⟩ := two_mul_add_and_le_of_coeff_ne_zero hne
    have hL := mul_succ_eq_two_mul_morrisHStarOrder_add m
    refine hu ⟨u 0 - morrisHStarOrder m, mem_range.mpr (by lia), ?_⟩
    ext i
    fin_cases i
    · simp [morrisGammaExp]
      lia
    · simp [morrisGammaExp]
      lia

/-! ### The reduced polynomial and `h*_{m+2}` -/

open Polynomial in
/-- The polynomial `h*_{m+2}(y) = H_m(y, 1)`, in the constant-term form of Liu--Zhang
Proposition `prop:positive-ct`: `h*_{m+2}(y) = CT_z ∏ᵢ (zᵢ + y)^m (1 + zᵢ)^m / Δₘ(z)²`
(see `aeval_morrisHStar`). The generating-function definition (`eq:hstar-definition`) is not
used. -/
def morrisHStar (m : ℕ) : ℚ[X] :=
  MvPolynomial.aeval ![X, 1] (morrisBivariateConstantTermPolynomial m)

open Polynomial in
/-- The reduced polynomial `A_m(y) = ∑_{j ≤ e} γ_{m,j} y^j (1 + y)^{2e-2j}` of Liu--Zhang
(`eq:gamma-main`) and (`eq:reduced-definition`). -/
def morrisReducedPolynomial (m : ℕ) : ℚ[X] :=
  ∑ j ∈ range (morrisReducedHalfDeg m + 1),
    C (morrisGamma m j) * X ^ j * (1 + X) ^ (2 * morrisReducedHalfDeg m - 2 * j)

open Polynomial in
/-- Liu--Zhang Proposition `prop:positive-ct`: at any point `y` of a field of characteristic zero,
`h*_{m+2}(y) = CT_z ∏ᵢ (zᵢ + y)^m (zᵢ + 1)^m / Δₘ(z)²` in the fixed Laurent tower. -/
theorem aeval_morrisHStar {K : Type*} [Field K] [CharZero K] (m : ℕ) (y : K) :
    aeval y (morrisHStar m) = morrisBivariateConstantTermAt m y 1 := by
  rw [morrisHStar, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def,
    eval₂_morrisBivariateConstantTermPolynomial]
  simp

open Polynomial in
/-- `h*_{m+2}(y) = G_m(y, 1 + y)`. -/
theorem morrisHStar_eq_aeval (m : ℕ) :
    morrisHStar m = MvPolynomial.aeval ![X, 1 + X] (morrisESymmConstantTermPolynomial m) := by
  rw [morrisHStar, morrisBivariateConstantTermPolynomial_eq_bind₁, MvPolynomial.aeval_bind₁]
  refine congrArg (fun f : Fin 2 → ℚ[X] =>
    MvPolynomial.aeval f (morrisESymmConstantTermPolynomial m)) (funext fun i => ?_)
  fin_cases i <;> simp [add_comm]

open Polynomial in
private theorem aeval_monomial_morrisGammaExp (m j : ℕ) (c : ℚ) :
    MvPolynomial.aeval ![X, 1 + X] (MvPolynomial.monomial (morrisGammaExp m j) c) =
      X ^ morrisHStarOrder m * (C c * X ^ j * (1 + X) ^ (2 * morrisReducedHalfDeg m - 2 * j)) := by
  rw [MvPolynomial.aeval_monomial, morrisGammaExp,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_eq]
  ring

open Polynomial in
/-- Liu--Zhang Theorem `thm:resolution` (i), Proposition `prop:gamma-structure`: gamma structure
`h*_{m+2}(y) = y^N A_m(y) = y^N ∑_{j ≤ e} γ_{m,j} y^j (1 + y)^{2e-2j}`. -/
theorem morrisHStar_eq_X_pow_mul (m : ℕ) :
    morrisHStar m = X ^ morrisHStarOrder m * morrisReducedPolynomial m := by
  rw [morrisHStar_eq_aeval, morrisESymmConstantTermPolynomial_eq_sum_gamma, map_sum,
    morrisReducedPolynomial, mul_sum]
  exact sum_congr rfl fun j _ => aeval_monomial_morrisGammaExp m j _


/-! ### Real zeros -/

open Polynomial in
/-- Dehomogenization of a homogeneous real-stable polynomial in two variables is real-rooted:
if `p(w) = P(w, 1)` for all complex `w`, then `p` is nonzero and splits over `ℝ`. This is the
homogeneity argument in the proof of Liu--Zhang Theorem 5.8. -/
theorem _root_.RealRooted.MvRealStable.splits_of_aeval_eq_eval {P : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hP : MvRealStable P) (hhom : P.IsHomogeneous d) {p : ℝ[X]}
    (hp : ∀ w : ℂ, aeval w p = MvPolynomial.eval ![w, 1] (complexifyMv P)) :
    p.Splits ∧ p ≠ 0 := by
  have key (w : ℂ) (hw : 0 < w.im) : aeval w p ≠ 0 := by
    rw [hp]
    intro h0
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : ℂ := (‖w‖ : ℂ) - starRingEnd ℂ w
    have hu : 0 < u.im := by simp [u, hw]
    have huw : 0 < (u * w).im := by
      simp only [u, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.conj_re,
        Complex.sub_im, Complex.ofReal_im, Complex.conj_im, zero_sub, neg_neg]
      nlinarith
    refine hP (u • ![w, 1]) (fun i => ?_) ?_
    · fin_cases i
      · simpa [mul_comm] using huw
      · simpa using hu
    · rw [complexifyMv, (hhom.map Complex.ofRealHom).eval_smul, ← complexifyMv, h0, mul_zero]
  refine ⟨splits_of_forall_aeval_im_eq_zero fun w hw => ?_, fun h0 => key Complex.I (by simp) ?_⟩
  · by_contra him
    rcases lt_or_gt_of_ne him with h | h
    · refine key (starRingEnd ℂ w) (by simpa using h) ?_
      rw [Polynomial.aeval_conj, hw, map_zero]
    · exact key w h hw
  · simp [h0]

open Polynomial in
/-- Liu--Zhang Theorem 5.8, real zeros of `H_m(y, 1)`: `h*_{m+2}` is nonzero and real-rooted. -/
theorem splits_morrisHStar (m : ℕ) :
    ((morrisHStar m).map (algebraMap ℚ ℝ)).Splits ∧ (morrisHStar m).map (algebraMap ℚ ℝ) ≠ 0 := by
  refine MvRealStable.splits_of_aeval_eq_eval
    (MvRealStable.morrisBivariateConstantTermPolynomial m)
    ((isHomogeneous_morrisBivariateConstantTermPolynomial m).map (algebraMap ℚ ℝ)) fun w => ?_
  rw [aeval_map_algebraMap, aeval_morrisHStar, complexifyMv, MvPolynomial.map_map,
    MvPolynomial.eval_map, eval₂_morrisBivariateConstantTermPolynomial]
  simp

open Polynomial in
/-- `A_m(0) = γ_{m,0}`. -/
theorem eval_zero_morrisReducedPolynomial (m : ℕ) :
    (morrisReducedPolynomial m).eval 0 = morrisGamma m 0 := by
  rw [morrisReducedPolynomial, eval_finsetSum, sum_eq_single 0 (fun j _ hj => by
    simp [zero_pow hj]) (fun h => (h (mem_range.mpr (Nat.succ_pos _))).elim)]
  simp

open Polynomial in
/-- Liu--Zhang Theorem `thm:resolution` (i): the coefficients of `h*_{m+2}` below
`N = ⌊(m+1)²/4⌋` vanish. With `coeff_morrisHStar_order`, the order at zero is exactly `N`. -/
theorem coeff_morrisHStar_of_lt (m : ℕ) {k : ℕ} (hk : k < morrisHStarOrder m) :
    (morrisHStar m).coeff k = 0 := by
  rw [morrisHStar_eq_X_pow_mul, coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hk)

open Polynomial in
/-- The coefficient of `y^N` in `h*_{m+2}` is `γ_{m,0}`, which is positive by
`morrisGamma_zero_pos`. -/
theorem coeff_morrisHStar_order (m : ℕ) :
    (morrisHStar m).coeff (morrisHStarOrder m) = morrisGamma m 0 := by
  rw [morrisHStar_eq_X_pow_mul, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_eval_zero,
    eval_zero_morrisReducedPolynomial]

open Polynomial in
/-- `A_m` is nonnegative on `[0, ∞)`, and at least `γ_{m,0} (1 + y)^{2e}` there. -/
theorem morrisGamma_mul_le_eval_morrisReducedPolynomial (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (morrisGamma m 0 : ℝ) * (1 + x) ^ (2 * morrisReducedHalfDeg m) ≤
      ((morrisReducedPolynomial m).map (algebraMap ℚ ℝ)).eval x := by
  rw [morrisReducedPolynomial, Polynomial.map_sum, eval_finsetSum]
  have hterm (j : ℕ) : 0 ≤ ((C (morrisGamma m j) * X ^ j *
      (1 + X) ^ (2 * morrisReducedHalfDeg m - 2 * j)).map (algebraMap ℚ ℝ)).eval x := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_C, map_X, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_X, eq_ratCast]
    have := morrisGamma_nonneg m j
    positivity
  refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => hterm j)
    (mem_range.mpr (Nat.succ_pos _)))
  simp [eq_ratCast]

open Polynomial in
/-- Liu--Zhang Theorem 5.8: the reduced polynomial `A_m` is real-rooted. -/
theorem splits_morrisReducedPolynomial (m : ℕ) :
    ((morrisReducedPolynomial m).map (algebraMap ℚ ℝ)).Splits := by
  obtain ⟨hs, hne⟩ := splits_morrisHStar m
  refine hs.of_dvd hne ⟨(X : ℝ[X]) ^ morrisHStarOrder m, ?_⟩
  rw [morrisHStar_eq_X_pow_mul, Polynomial.map_mul, Polynomial.map_pow, map_X, mul_comm]

open Polynomial in
/-- Liu--Zhang Theorem 5.8: every real zero of `A_m` is negative. -/
theorem neg_of_isRoot_morrisReducedPolynomial (m : ℕ) {x : ℝ}
    (hx : ((morrisReducedPolynomial m).map (algebraMap ℚ ℝ)).IsRoot x) : x < 0 := by
  by_contra hnn
  have h := morrisGamma_mul_le_eval_morrisReducedPolynomial m (not_lt.mp hnn)
  rw [hx.eq_zero] at h
  have hpos : (0 : ℝ) < morrisGamma m 0 := by exact_mod_cast morrisGamma_zero_pos m
  have : (0 : ℝ) < (morrisGamma m 0 : ℝ) * (1 + x) ^ (2 * morrisReducedHalfDeg m) := by
    have : (0 : ℝ) < 1 + x := by linarith [not_lt.mp hnn]
    positivity
  linarith


/-! ### The coefficients of `A_m` -/

open Polynomial in
/-- Liu--Zhang (`eq:ordinary-from-gamma`): `a_{m,k} = ∑_j γ_{m,j} binom(2e-2j, k-j)`. -/
theorem coeff_morrisReducedPolynomial (m k : ℕ) :
    (morrisReducedPolynomial m).coeff k = ∑ j ∈ range (morrisReducedHalfDeg m + 1),
      morrisGamma m j *
        if j ≤ k then ((2 * morrisReducedHalfDeg m - 2 * j).choose (k - j) : ℚ) else 0 := by
  rw [morrisReducedPolynomial, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs
  · rw [coeff_one_add_X_pow]
  · rfl

private theorem choose_term_nonneg (n j k : ℕ) :
    0 ≤ if j ≤ k then ((n - 2 * j).choose (k - j) : ℚ) else 0 := by
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

open Polynomial in
/-- The top coefficient of `A_m` is `a_{m,2e} = γ_{m,0}`. -/
theorem coeff_two_mul_morrisReducedPolynomial (m : ℕ) :
    (morrisReducedPolynomial m).coeff (2 * morrisReducedHalfDeg m) = morrisGamma m 0 := by
  rw [coeff_morrisReducedPolynomial, sum_eq_single 0 (fun j hj hj0 => ?_)
    (fun h => (h (mem_range.mpr (Nat.succ_pos _))).elim)]
  · simp
  · have := mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by lia)]
    simp

open Polynomial in
/-- Liu--Zhang Proposition `prop:gamma-structure`: `A_m` has degree exactly `2e`. -/
theorem natDegree_morrisReducedPolynomial (m : ℕ) :
    (morrisReducedPolynomial m).natDegree = 2 * morrisReducedHalfDeg m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
    (by rw [coeff_two_mul_morrisReducedPolynomial]; exact (morrisGamma_zero_pos m).ne')
  rw [coeff_morrisReducedPolynomial]
  refine sum_eq_zero fun j hj => ?_
  split_ifs
  · rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj; lia), Nat.cast_zero, mul_zero]
  · rw [mul_zero]

open Polynomial in
/-- Liu--Zhang Proposition `prop:gamma-structure`: the coefficients `a_{m,k}`, `k ≤ 2e`, of
`A_m` are positive. -/
theorem coeff_morrisReducedPolynomial_pos (m : ℕ) {k : ℕ} (hk : k ≤ 2 * morrisReducedHalfDeg m) :
    0 < (morrisReducedPolynomial m).coeff k := by
  rw [coeff_morrisReducedPolynomial]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => mul_nonneg (morrisGamma_nonneg m j)
    (choose_term_nonneg _ j k)) (mem_range.mpr (Nat.succ_pos _)))
  simp only [zero_le, ↓reduceIte, mul_zero, Nat.sub_zero]
  exact mul_pos (morrisGamma_zero_pos m) (Nat.cast_pos.mpr (Nat.choose_pos hk))

open Polynomial in
/-- Liu--Zhang Proposition `prop:gamma-structure`: the coefficients of `A_m` are palindromic,
`a_{m,k} = a_{m,2e-k}`. -/
theorem coeff_morrisReducedPolynomial_symm (m : ℕ) {k : ℕ} (hk : k ≤ 2 * morrisReducedHalfDeg m) :
    (morrisReducedPolynomial m).coeff k =
      (morrisReducedPolynomial m).coeff (2 * morrisReducedHalfDeg m - k) := by
  rw [coeff_morrisReducedPolynomial, coeff_morrisReducedPolynomial]
  refine sum_congr rfl fun j hj => ?_
  have hje := mem_range.mp hj
  congr 1
  by_cases h1 : j ≤ k <;> by_cases h2 : j ≤ 2 * morrisReducedHalfDeg m - k
  · rw [ite_eq_left h1, ite_eq_left h2,
      Nat.choose_symm_of_eq_add (b := 2 * morrisReducedHalfDeg m - k - j) (by lia)]
  · rw [ite_eq_left h1, ite_eq_right h2, Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]
  · rw [ite_eq_right h1, ite_eq_left h2, Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]
  · rw [ite_eq_right h1, ite_eq_right h2]

private theorem choose_lt_choose_succ {n k : ℕ} (hk : 2 * k + 2 ≤ n) :
    n.choose k < n.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq n k
  have hpos := Nat.choose_pos (n := n) (k := k) (by lia)
  refine Nat.lt_of_mul_lt_mul_right (a := k + 1) ?_
  rw [h]
  exact Nat.mul_lt_mul_of_pos_left (by lia) hpos

open Polynomial in
/-- Liu--Zhang Proposition `prop:gamma-structure`: the coefficients of `A_m` increase strictly
up to the middle, `a_{m,k} < a_{m,k+1}` for `k < e`. -/
theorem coeff_morrisReducedPolynomial_lt_succ (m : ℕ) {k : ℕ} (hk : k < morrisReducedHalfDeg m) :
    (morrisReducedPolynomial m).coeff k < (morrisReducedPolynomial m).coeff (k + 1) := by
  rw [coeff_morrisReducedPolynomial, coeff_morrisReducedPolynomial]
  refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (morrisGamma_nonneg m j))
    ⟨0, mem_range.mpr (Nat.succ_pos _), mul_lt_mul_of_pos_left ?_ (morrisGamma_zero_pos m)⟩
  · have hje := mem_range.mp hj
    by_cases h1 : j ≤ k
    · rw [ite_eq_left h1, ite_eq_left (by lia), show k + 1 - j = k - j + 1 by lia]
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by lia)
    · rw [ite_eq_right h1]
      exact choose_term_nonneg _ j (k + 1)
  · simp only [zero_le, ↓reduceIte, Nat.sub_zero, mul_zero]
    exact_mod_cast choose_lt_choose_succ (by lia)

/-- Liu--Zhang Theorem `thm:resolution` (iii): the Newton inequalities, i.e. ultra
log-concavity of the coefficients of `A_m` in its degree `2e`. -/
theorem hasUltraLogConcaveCoeffs_morrisReducedPolynomial (m : ℕ) :
    HasUltraLogConcaveCoeffs ((morrisReducedPolynomial m).map (algebraMap ℚ ℝ)) :=
  hasUltraLogConcaveCoeffs_of_eq_zero_or_splits (Or.inr (splits_morrisReducedPolynomial m))

/-- Liu--Zhang Lemma 5.1, integrality and nonnegativity: the coefficients of `F_{m,q}` are
natural numbers. -/
theorem exists_natCast_eq_coeff_morrisConstantTermPolynomial (m q : ℕ) (d : Fin q →₀ ℕ) :
    ∃ n : ℕ, (n : ℚ) = (morrisConstantTermPolynomial m q).coeff d := by
  have hmem : (morrisConstantTermPolynomial m q).coeff d ∈ (Nat.castRingHom ℚ).rangeS := by
    rw [coeff_morrisConstantTermPolynomial]
    exact sum_mem fun M _ => exists_natCast_eq_morrisWeight m _
  exact hmem

end RealRooted.LiuZhang
