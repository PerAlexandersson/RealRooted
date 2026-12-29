module

public import RealRooted.MultivariateStability.MorrisConstantTerm
public import RealRooted.MultivariateStability.MorrisEigenfunction
import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries.Coeff
import RealRooted.MultivariateStability.MorrisSpecialization
import RealRooted.Mathlib.RingTheory.LaurentSeries.Geometric
import RealRooted.Mathlib.RingTheory.MvPolynomial.Symmetric.Monomial

/-!
# Dominance support of the Morris constant term

We prove Liu--Zhang, arXiv:2609.15201v3, Lemma 5.2 for the actual fixed-order
constant term `F_{m,q}` of `MorrisConstantTerm`: when `q ≥ 2m - 2`,
`F_{m,q} = m_λ + ∑_{ν ≺ λ} c_ν m_ν` for `λ = (m-1, m-1, …, 1, 1)`. Over `ℝ` this
says that `F_{m,q}` lies in the dominance downset of `λ` used by Theorem 4.12, with
top coefficient one. This is the support and normalization half of the
identification in Theorem 5.6 (RealRooted issue #2017). The eigenvalue equation of
Proposition 5.5 and Theorem 5.6 itself are in `MorrisEigenEquation`.

The proof expands `∏ (1 + b_r zᵢ)` over sets of cells and reads the iterated
coefficients of `Δₘ(z)⁻²` through a recursion in the outermost variable: after
dividing by `z^a`, with `aᵢ = 2(m-1-i)`, every exponent has nonpositive prefix sums,
and the zero exponent has coefficient one.
-/

@[expose] public section

noncomputable section

namespace RealRooted.LiuZhang

open Finset

/-! ### The normalized inverse Vandermonde -/

/-- The zero-based staircase exponents `aᵢ = 2(m - 1 - i)` of Liu--Zhang (5.4). -/
def morrisStaircaseExp (m : ℕ) (i : Fin m) : ℕ :=
  2 * (m - 1 - i)

/-- The staircase exponents decrease. -/
theorem morrisStaircaseExp_antitone (m : ℕ) : Antitone (morrisStaircaseExp m) := by
  intro i j hij
  have h : (i : ℕ) ≤ j := hij
  simp only [morrisStaircaseExp]
  lia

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

private theorem morrisFactor_eq {K : Type*} [Field K] (m : ℕ) (i : Fin m) :
    morrisFactor K m i = HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (IteratedLaurentSeries.X m i ^ 2) *
        PowerSeries.invUnitsSub (morrisUnit m i) ^ 2) := by
  rw [map_mul, map_pow (HahnSeries.ofPowerSeries ℤ _) (PowerSeries.invUnitsSub _),
    HahnSeries.ofPowerSeries_C, ← LaurentSeries.inv_C_sub_single_one, inv_pow]
  rfl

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

private theorem prod_morrisFactor_coeff_zero {K : Type*} [Field K] (m : ℕ) :
    (∏ i : Fin m, morrisFactor K m i).coeff 0 = 1 := by
  rw [prod_congr rfl fun i _ => morrisFactor_eq m i, ← map_prod]
  change (HahnSeries.ofPowerSeries ℤ _ _).coeff ((0 : ℕ) : ℤ) = 1
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_prod]
  refine prod_eq_one fun i _ => ?_
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_invUnitsSub]
  rw [one_divp, ← mul_pow]
  change (((morrisUnit (K := K) m i : (IteratedLaurentSeries K m)ˣ) :
    IteratedLaurentSeries K m) * _) ^ 2 = 1
  rw [Units.mul_inv, one_pow]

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

/-! ### The coefficient weights -/

/-- The weight `CT_z(z^β / Δₘ(z)²)` in the fixed iterated Laurent field over `ℚ`. -/
def morrisWeight (m : ℕ) (β : Fin m → ℕ) : ℚ :=
  IteratedLaurentSeries.constantTerm m
    (((morrisVandermonde ℚ m) ^ 2)⁻¹ * ∏ i, IteratedLaurentSeries.X m i ^ β i)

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

private def prefixCone (n : ℕ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {γ | ∀ k : ℕ, ∑ i : Fin n, (if i.val < k then γ i else 0) ≤ 0}
  add_mem' := by
    intro γ δ hγ hδ k
    simp only [Set.mem_ofPred_eq, Pi.add_apply, ite_add_zero, sum_add_distrib] at hγ hδ ⊢
    exact add_nonpos (hγ k) (hδ k)
  zero_mem' := by simp

private theorem mem_prefixCone {n : ℕ} {γ : Fin n → ℤ} :
    γ ∈ prefixCone n ↔ ∀ k : ℕ, ∑ i : Fin n, (if i.val < k then γ i else 0) ≤ 0 :=
  Iff.rfl

private theorem prefix_succ {n : ℕ} (γ : Fin (n + 1) → ℤ) (k : ℕ) :
    ∑ i : Fin (n + 1), (if i.val < k then γ i else 0) =
      ∑ i : Fin n, (if i.val < k then γ i.castSucc else 0) +
        if n < k then γ (Fin.last n) else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

private theorem morrisFactor_mem_prefixCone {K : Type*} [Field K] (m : ℕ) (i : Fin m)
    (δ : Fin (m + 1) → ℤ)
    (h : IteratedLaurentSeries.coeffAt (m + 1) δ (morrisFactor K m i) ≠ 0) :
    δ ∈ prefixCone (m + 1) := by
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
  refine mem_prefixCone.mpr fun k => ?_
  rw [prefix_succ, hs]
  simp only [hδ]
  rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, ite_self])
    (fun h => (h (mem_univ i)).elim), Pi.single_eq_same]
  have := i.isLt
  split_ifs <;> lia

private theorem morrisNormalizedWeight_mem_prefixCone {K : Type*} [Field K] (m : ℕ) :
    ∀ γ, IteratedLaurentSeries.coeffAt m γ (morrisNormalizedWeight K m) ≠ 0 →
      γ ∈ prefixCone m := by
  induction m with
  | zero => exact fun γ _ => mem_prefixCone.mpr fun k => by simp
  | succ m ih =>
    intro γ hγ
    obtain ⟨α, h1, h2⟩ := IteratedLaurentSeries.exists_coeffAt_ne_zero_of_mul (m + 1) γ
      (HahnSeries.C (morrisNormalizedWeight K m)) (∏ i : Fin m, morrisFactor K m i) hγ
    have hα : α ∈ prefixCone (m + 1) := by
      rw [IteratedLaurentSeries.coeffAt_succ, HahnSeries.C_apply, HahnSeries.coeff_single] at h1
      by_cases h0 : α (Fin.last m) = 0
      · simp only [h0, ↓reduceIte] at h1
        refine mem_prefixCone.mpr fun k => ?_
        rw [prefix_succ, h0, ite_self, add_zero]
        exact mem_prefixCone.mp (ih _ h1) k
      · simp only [h0, ↓reduceIte, map_zero, ne_eq, not_true_eq_false] at h1
    have hrest := IteratedLaurentSeries.coeffAt_prod_mem (m + 1) (prefixCone (m + 1)) univ
      (morrisFactor K m) (fun i _ δ hδ => morrisFactor_mem_prefixCone m i δ hδ) _ h2
    simpa only [add_sub_cancel] using (prefixCone (m + 1)).add_mem hα hrest

private theorem coeffAt_zero_morrisNormalizedWeight {K : Type*} [Field K] (m : ℕ) :
    IteratedLaurentSeries.coeffAt m 0 (morrisNormalizedWeight K m) = 1 := by
  induction m with
  | zero =>
    rw [morrisNormalizedWeight, IteratedLaurentSeries.coeffAt_one]
    simp
  | succ m ih =>
    rw [morrisNormalizedWeight, IteratedLaurentSeries.coeffAt_succ]
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, Pi.zero_apply,
      prod_morrisFactor_coeff_zero, mul_one]
    exact ih

/-- A nonzero weight forces the prefix inequalities of Liu--Zhang (5.6):
`∑_{i<k} aᵢ ≤ ∑_{i<k} βᵢ` for every `k`. -/
theorem prefix_le_of_morrisWeight_ne_zero {m : ℕ} {β : Fin m → ℕ}
    (h : morrisWeight m β ≠ 0) (k : ℕ) :
    ∑ i : Fin m with i.val < k, morrisStaircaseExp m i ≤
      ∑ i : Fin m with i.val < k, β i := by
  rw [morrisWeight_eq_coeffAt] at h
  have hk := mem_prefixCone.mp (morrisNormalizedWeight_mem_prefixCone m _ h) k
  rw [sum_filter, sum_filter]
  zify
  rw [← sub_nonpos, ← sum_sub_distrib]
  convert hk using 2 with i
  by_cases hi : i.val < k <;> simp [hi]

/-- The weight of the staircase exponent itself is one. -/
theorem morrisWeight_staircase (m : ℕ) : morrisWeight m (morrisStaircaseExp m) = 1 := by
  rw [morrisWeight_eq_coeffAt]
  have h0 : (fun i => (morrisStaircaseExp m i : ℤ) - (morrisStaircaseExp m i : ℤ)) = 0 :=
    funext fun i => sub_self _
  rw [h0]
  exact coeffAt_zero_morrisNormalizedWeight m

/-! ### The finite expansion -/

/-- The exponent vector in the alphabet `b` of a set of cells `(r, i)`. -/
def morrisRowExp {q m : ℕ} (M : Finset (Fin q × Fin m)) : Fin q →₀ ℕ :=
  ∑ p ∈ M, Finsupp.single p.1 1

/-- The exponent vector in the variables `z` of a set of cells `(r, i)`. -/
def morrisColExp {q m : ℕ} (M : Finset (Fin q × Fin m)) (i : Fin m) : ℕ :=
  #{p ∈ M | p.2 = i}

/-- The `r`-th row exponent counts the cells in row `r`. -/
theorem morrisRowExp_apply {q m : ℕ} (M : Finset (Fin q × Fin m)) (r : Fin q) :
    morrisRowExp M r = #{p ∈ M | p.1 = r} := by
  simp [morrisRowExp, Finsupp.single_apply, sum_boole]

/-- The finite expansion of `F_{m,q}` over sets of cells, the form of
Liu--Zhang Lemma 5.1 obtained by expanding `K(b,z)` first. -/
theorem morrisConstantTermPolynomial_eq_sum (m q : ℕ) :
    morrisConstantTermPolynomial m q = ∑ M ∈ (univ : Finset (Fin q × Fin m)).powerset,
      MvPolynomial.monomial (morrisRowExp M) (morrisWeight m (morrisColExp M)) := by
  have hcell (M : Finset (Fin q × Fin m)) :
      ∏ p ∈ M, (MvPolynomial.X p.1 *
          MvPolynomial.C (IteratedLaurentSeries.X (R := ℚ) m p.2)) =
        MvPolynomial.monomial (morrisRowExp M)
          (∏ i, IteratedLaurentSeries.X m i ^ morrisColExp M i) := by
    have hX : ∏ p ∈ M, MvPolynomial.X (R := IteratedLaurentSeries ℚ m) p.1 =
        MvPolynomial.monomial (morrisRowExp M) 1 := by
      rw [morrisRowExp, MvPolynomial.monomial_sum_one]
      rfl
    rw [prod_mul_distrib, ← map_prod, hX, ← prod_fiberwise' M Prod.snd, mul_comm,
      MvPolynomial.C_mul_monomial, mul_one]
    simp only [prod_const, morrisColExp]
  have hK : (∏ r : Fin q, ∏ i : Fin m,
      (1 + MvPolynomial.X r * MvPolynomial.C (IteratedLaurentSeries.X (R := ℚ) m i))) =
      ∑ M ∈ (univ : Finset (Fin q × Fin m)).powerset, MvPolynomial.monomial (morrisRowExp M)
        (∏ i, IteratedLaurentSeries.X m i ^ morrisColExp M i) := by
    rw [← prod_product' univ univ
      (fun r i => 1 + MvPolynomial.X r * MvPolynomial.C (IteratedLaurentSeries.X (R := ℚ) m i)),
      univ_product_univ, prod_one_add]
    exact sum_congr rfl fun M _ => hcell M
  let φ : MvPolynomial (Fin q) (IteratedLaurentSeries ℚ m) →+ MvPolynomial (Fin q) ℚ :=
    AddMonoidHom.mk' (IteratedLaurentSeries.constantTermPolynomial m)
      (IteratedLaurentSeries.constantTermPolynomial_add m)
  rw [morrisConstantTermPolynomial, morrisLaurentPolynomial, hK, mul_sum]
  change φ _ = _
  rw [map_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [MvPolynomial.C_mul_monomial]
  exact IteratedLaurentSeries.constantTermPolynomial_monomial m _ _

/-- The coefficients of `F_{m,q}` as sums of weights over sets of cells. -/
theorem coeff_morrisConstantTermPolynomial (m q : ℕ) (d : Fin q →₀ ℕ) :
    (morrisConstantTermPolynomial m q).coeff d =
      ∑ M ∈ (univ : Finset (Fin q × Fin m)).powerset with morrisRowExp M = d,
        morrisWeight m (morrisColExp M) := by
  rw [morrisConstantTermPolynomial_eq_sum, MvPolynomial.coeff_sum, sum_filter]
  simp only [MvPolynomial.coeff_monomial]

/-! ### The partitions `λ` and `a` -/

/-- The staircase exponents sum to `m(m-1)`. -/
theorem sum_morrisStaircaseExp (m : ℕ) : ∑ i, morrisStaircaseExp m i = m * (m - 1) := by
  simp only [morrisStaircaseExp]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m,
    Finset.sum_range_reflect (fun i => i) m, mul_comm, Finset.sum_range_id_mul_two]

/-- The staircase partition `(2m-2, 2m-4, …, 2)`, the conjugate of `λ` in
Liu--Zhang (5.4). -/
def morrisStaircase (m : ℕ) : (m * (m - 1)).Partition where
  parts := (univ.val.map (morrisStaircaseExp m)).filter (· ≠ 0)
  parts_pos hi := Nat.pos_of_ne_zero (Multiset.mem_filter.mp hi).2
  parts_sum := by
    have h0 : ((univ.val.map (morrisStaircaseExp m)).filter fun x => ¬x ≠ 0).sum = 0 :=
      Multiset.sum_eq_zero fun x hx => not_not.mp (Multiset.mem_filter.mp hx).2
    have h := Multiset.sum_filter_add_sum_filter_not (s := univ.val.map (morrisStaircaseExp m))
      (fun x => x ≠ 0)
    rw [h0, add_zero] at h
    rw [h, ← Finset.sum_eq_multiset_sum]
    exact sum_morrisStaircaseExp m

/-- The partition `λ = (m-1, m-1, …, 1, 1)` of Liu--Zhang (5.4), defined as the
conjugate of the staircase `(2m-2, 2m-4, …, 2)`. -/
def morrisLambda (m : ℕ) : (m * (m - 1)).Partition :=
  (morrisStaircase m).conjugate

/-- The `j`-th part of `λ` counts the staircase exponents exceeding `j`. -/
theorem morrisLambda_part (m j : ℕ) :
    (morrisLambda m).part j = #{i : Fin m | j < morrisStaircaseExp m i} := by
  rw [morrisLambda, Nat.Partition.conjugate_part_eq_card_filter_gt, morrisStaircase]
  simp only [Multiset.filter_filter, Multiset.filter_map, Multiset.card_map]
  change _ = (Multiset.filter _ univ.val).card
  congr 1
  refine Multiset.filter_congr fun i _ => ?_
  simp only [Function.comp_apply]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by lia⟩

private theorem card_parts_le_of_part_eq_zero {N : ℕ} (mu : N.Partition) {k : ℕ}
    (h : mu.part k = 0) : mu.parts.card ≤ k := by
  let Y := YoungDiagram.ofPartition mu
  have hc : mu.parts.card = Y.colLen 0 := by
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Multiset.length_sort]
  rw [hc]
  by_contra hlt
  have hmem : (k, 0) ∈ Y := YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt)
  have hrow := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  change Y.rowLen k = 0 at h
  lia

/-- When `q ≥ 2m - 2`, the partition `λ` has at most `q` parts. -/
theorem card_parts_morrisLambda_le {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    (morrisLambda m).parts.card ≤ q := by
  refine card_parts_le_of_part_eq_zero _ ?_
  rw [morrisLambda_part, card_eq_zero, filter_eq_empty_iff]
  intro i _
  simp only [morrisStaircaseExp]
  lia

/-- Adjacent parts of `λ` drop by at most one, the hypothesis of Liu--Zhang
Theorem 4.12. -/
theorem morrisLambda_part_sub_part_succ_le (m i : ℕ) :
    (morrisLambda m).part i - (morrisLambda m).part (i + 1) ≤ 1 := by
  rw [morrisLambda_part, morrisLambda_part]
  have hsub : (univ.filter fun x : Fin m => i + 1 < morrisStaircaseExp m x) ⊆
      univ.filter fun x : Fin m => i < morrisStaircaseExp m x := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    lia
  rw [← card_sdiff_of_subset hsub, card_le_one]
  intro x hx y hy
  simp only [mem_sdiff, mem_filter, mem_univ, true_and, not_lt] at hx hy
  have hxm := x.isLt
  have hym := y.isLt
  simp only [morrisStaircaseExp] at hx hy
  exact Fin.ext (by lia)

/-! ### Dominance support -/

private theorem staircase_prefixSum_le {m q : ℕ} (hq : 2 * (m - 1) ≤ q)
    (M : Finset (Fin q × Fin m)) (hM : morrisWeight m (morrisColExp M) ≠ 0) (k : ℕ) :
    (morrisStaircase m).prefixSum k ≤ ∑ r : Fin q, min k (morrisRowExp M r) := by
  have hlam := card_parts_morrisLambda_le hq
  have h1 : (morrisStaircase m).prefixSum k =
      ∑ j : Fin q, min k ((morrisLambda m).part j) := by
    rw [Nat.Partition.sum_min_part_fin_eq_sum_min_parts _ hlam,
      ← Nat.Partition.conjugate_prefixSum_eq_sum_min_parts, morrisLambda,
      Nat.Partition.conjugate_conjugate]
  have h2 (j : Fin q) : min k ((morrisLambda m).part j) ≤
      #{i : Fin m | i.val < k ∧ (j : ℕ) < morrisStaircaseExp m i} := by
    rw [morrisLambda_part]
    by_cases hall : ∀ i : Fin m, (j : ℕ) < morrisStaircaseExp m i → i.val < k
    · refine (min_le_right _ _).trans (card_le_card fun i hi => ?_)
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hall i hi, hi⟩
    · push Not at hall
      obtain ⟨i₀, hi₀, hk⟩ := hall
      have hsub : (univ.filter fun i : Fin m => i.val < k) ⊆
          univ.filter fun i : Fin m => i.val < k ∧ (j : ℕ) < morrisStaircaseExp m i := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        refine ⟨hi, lt_of_lt_of_le hi₀ (morrisStaircaseExp_antitone m ?_)⟩
        change i.val ≤ i₀.val
        lia
      refine le_trans ?_ (card_le_card hsub)
      rw [Fin.card_filter_val_lt]
      have := card_le_univ ({i : Fin m | (j : ℕ) < morrisStaircaseExp m i} : Finset (Fin m))
      rw [Fintype.card_fin] at this
      lia
  have h3 : ∑ j : Fin q, #{i : Fin m | i.val < k ∧ (j : ℕ) < morrisStaircaseExp m i} ≤
      ∑ i : Fin m with i.val < k, morrisStaircaseExp m i := by
    simp only [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, true_and, ↓reduceIte]
      rw [← card_filter, Fin.card_filter_val_lt]
      exact min_le_right _ _
    · simp [hi]
  have h4 := prefix_le_of_morrisWeight_ne_zero hM k
  have h5 : ∑ i : Fin m with i.val < k, morrisColExp M i = #{p ∈ M | p.2.val < k} := by
    simp only [morrisColExp]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext p
    simp
  have h6 : #{p ∈ M | p.2.val < k} =
      ∑ r : Fin q, #{p ∈ {p ∈ M | p.2.val < k} | p.1 = r} := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have h7 (r : Fin q) :
      #{p ∈ {p ∈ M | p.2.val < k} | p.1 = r} ≤ min k (morrisRowExp M r) := by
    rw [morrisRowExp_apply]
    refine le_min ?_ (card_le_card fun p hp => ?_)
    · have hinj : Set.InjOn Prod.snd
          (↑({p ∈ {p ∈ M | p.2.val < k} | p.1 = r} : Finset (Fin q × Fin m)) :
            Set (Fin q × Fin m)) := by
        intro p hp p' hp' h
        simp only [coe_filter, Set.mem_ofPred_eq] at hp hp'
        exact Prod.ext (hp.2.trans hp'.2.symm) h
      refine (card_le_card_of_injOn Prod.snd (t := {i : Fin m | i.val < k}) (fun p hp => ?_)
        hinj).trans ?_
      · simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.1.2
      · rw [Fin.card_filter_val_lt]
        exact min_le_right _ _
    · simp only [mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
  calc (morrisStaircase m).prefixSum k
      = ∑ j : Fin q, min k ((morrisLambda m).part j) := h1
    _ ≤ ∑ j : Fin q, #{i : Fin m | i.val < k ∧ (j : ℕ) < morrisStaircaseExp m i} :=
      sum_le_sum fun j _ => h2 j
    _ ≤ ∑ i : Fin m with i.val < k, morrisStaircaseExp m i := h3
    _ ≤ ∑ i : Fin m with i.val < k, morrisColExp M i := h4
    _ = ∑ r : Fin q, #{p ∈ {p ∈ M | p.2.val < k} | p.1 = r} := h5.trans h6
    _ ≤ ∑ r : Fin q, min k (morrisRowExp M r) := sum_le_sum fun r _ => h7 r

/-- Liu--Zhang Lemma 5.2, support part: every monomial occurring in `F_{m,q}` has
exponent shape dominated by `λ`. -/
theorem ofSym_le_morrisLambda {m q : ℕ} (hq : 2 * (m - 1) ≤ q) (s : Sym (Fin q) (m * (m - 1)))
    (h : (morrisConstantTermPolynomial m q).coeff (Multiset.toFinsupp s.1) ≠ 0) :
    Nat.Partition.ofSym s ≤ morrisLambda m := by
  rw [coeff_morrisConstantTermPolynomial] at h
  obtain ⟨M, hM, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hrow := (mem_filter.mp hM).2
  rw [← Nat.Partition.conjugate_le_conjugate_iff, morrisLambda,
    Nat.Partition.conjugate_conjugate, Nat.Partition.le_iff_prefixSum_le]
  intro k
  rw [MvPolynomial.conjugate_prefixSum_ofSym_eq_sum_min]
  have hcount (r : Fin q) : s.1.count r = morrisRowExp M r := by
    rw [hrow, Multiset.toFinsupp_apply]
  simp only [hcount]
  exact staircase_prefixSum_le hq M hne k

/-! ### The top coefficient -/

/-- The exponent vector of `b^λ = b₁^{λ₁} ⋯ b_q^{λ_q}` in Liu--Zhang Lemma 5.2. -/
def morrisLambdaExp (q m : ℕ) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (morrisLambda m).part j

private def morrisStaircaseCells (q m : ℕ) : Finset (Fin q × Fin m) :=
  univ.filter fun p => p.1.val < morrisStaircaseExp m p.2

private theorem card_staircaseColumn {q m : ℕ} (hq : 2 * (m - 1) ≤ q) (i : Fin m) :
    #(univ.filter fun j : Fin q => j.val < morrisStaircaseExp m i) = morrisStaircaseExp m i := by
  rw [Fin.card_filter_val_lt]
  apply min_eq_right
  simp only [morrisStaircaseExp]
  lia

private theorem colExp_eq_of_column {q m : ℕ} (hq : 2 * (m - 1) ≤ q)
    (M : Finset (Fin q × Fin m)) (i : Fin m)
    (h : ∀ j : Fin q, (j, i) ∈ M ↔ j.val < morrisStaircaseExp m i) :
    morrisColExp M i = morrisStaircaseExp m i := by
  rw [morrisColExp, ← card_staircaseColumn hq i]
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp p' hp' hpp => ?_) (fun j hj => ?_)
  · obtain ⟨hpM, hp2⟩ := mem_filter.mp hp
    rw [show p = (p.1, i) from Prod.ext rfl hp2] at hpM
    exact mem_filter.mpr ⟨mem_univ _, (h p.1).mp hpM⟩
  · exact Prod.ext hpp ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  · exact ⟨(j, i), mem_filter.mpr ⟨(h j).mpr (mem_filter.mp hj).2, rfl⟩, rfl⟩

private theorem eq_morrisStaircaseCells {q m : ℕ} (hq : 2 * (m - 1) ≤ q)
    (M : Finset (Fin q × Fin m))
    (hrow : ∀ j : Fin q, #{p ∈ M | p.1 = j} = #{i : Fin m | j.val < morrisStaircaseExp m i})
    (hM : morrisWeight m (morrisColExp M) ≠ 0) : M = morrisStaircaseCells q m := by
  have key : ∀ n, ∀ i : Fin m, i.val < n → ∀ j : Fin q,
      ((j, i) ∈ M ↔ j.val < morrisStaircaseExp m i) := by
    intro n
    induction n with
    | zero => exact fun i hi => absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih i hi
      have hsub (j : Fin q) (hj : (j, i) ∈ M) : j.val < morrisStaircaseExp m i := by
        by_contra hle
        push Not at hle
        have hT (i' : Fin m) (h' : j.val < morrisStaircaseExp m i') : i'.val < n := by
          by_contra hge
          push Not at hge
          have := morrisStaircaseExp_antitone m (show i ≤ i' from by
            change i.val ≤ i'.val
            lia)
          lia
        let T := (univ.filter fun i' : Fin m => j.val < morrisStaircaseExp m i').map
          ⟨fun i' => (j, i'), fun a b hab => (Prod.ext_iff.mp hab).2⟩
        have hnot : (j, i) ∉ T := by
          intro hmem
          obtain ⟨i', h', hi'⟩ := mem_map.mp hmem
          have hii : i' = i := (Prod.ext_iff.mp hi').2
          subst hii
          simp only [mem_filter, mem_univ, true_and] at h'
          lia
        have hTsub : insert (j, i) T ⊆ M.filter fun p => p.1 = j := by
          intro p hp
          rcases mem_insert.mp hp with rfl | hp
          · exact mem_filter.mpr ⟨hj, rfl⟩
          · simp only [T, mem_map, mem_filter, mem_univ, true_and] at hp
            obtain ⟨i', h', rfl⟩ := hp
            exact mem_filter.mpr ⟨(ih i' (hT i' h') j).mpr h', rfl⟩
        have hcard := card_le_card hTsub
        rw [card_insert_of_notMem hnot, card_map, hrow j] at hcard
        lia
      intro j
      refine ⟨hsub j, fun hj => ?_⟩
      by_contra hjM
      have hcol (i' : Fin m) (h' : i'.val < n) : morrisColExp M i' = morrisStaircaseExp m i' :=
        colExp_eq_of_column hq M i' (ih i' h')
      have hpre := prefix_le_of_morrisWeight_ne_zero hM (n + 1)
      have hsplit (f : Fin m → ℕ) : ∑ i' : Fin m with i'.val < n + 1, f i' =
          ∑ i' : Fin m with i'.val < n, f i' + f i := by
        have hset : (univ.filter fun i' : Fin m => i'.val < n + 1) =
            insert i (univ.filter fun i' : Fin m => i'.val < n) := by
          ext i'
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          lia
        rw [hset, sum_insert (by simp [hi]), add_comm]
      rw [hsplit, hsplit, sum_congr rfl fun i' hi' => hcol i' (mem_filter.mp hi').2] at hpre
      have hcolsub : M.filter (fun p => p.2 = i) ⊆
          ((univ.filter fun j' : Fin q => j'.val < morrisStaircaseExp m i).erase j).map
            ⟨fun j' => (j', i), fun a b hab => (Prod.ext_iff.mp hab).1⟩ := by
        intro p hp
        obtain ⟨hpM, hp2⟩ := mem_filter.mp hp
        have hpe : p = (p.1, i) := Prod.ext rfl hp2
        rw [hpe] at hpM
        simp only [mem_map, mem_erase, mem_filter, mem_univ, true_and]
        exact ⟨p.1, ⟨fun h => hjM (h ▸ hpM), hsub p.1 hpM⟩, hpe.symm⟩
      have hc := card_le_card hcolsub
      rw [card_map, card_erase_of_mem (s := univ.filter fun j' : Fin q =>
          j'.val < morrisStaircaseExp m i) (a := j) (mem_filter.mpr ⟨mem_univ _, hj⟩),
        card_staircaseColumn hq] at hc
      change #{p ∈ M | p.2 = i} ≤ _ at hc
      rw [← morrisColExp] at hc
      lia
  ext ⟨j, i⟩
  simp only [morrisStaircaseCells, mem_filter, mem_univ, true_and]
  exact key (i.val + 1) i (Nat.lt_succ_self _) j

/-- Liu--Zhang Lemma 5.2, normalization part: the coefficient of `b^λ` in `F_{m,q}` is one. -/
theorem coeff_morrisConstantTermPolynomial_morrisLambdaExp {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    (morrisConstantTermPolynomial m q).coeff (morrisLambdaExp q m) = 1 := by
  have hrow0 : morrisRowExp (morrisStaircaseCells q m) = morrisLambdaExp q m := by
    ext j
    rw [morrisRowExp_apply, morrisLambdaExp, Finsupp.coe_equivFunOnFinite_symm, morrisLambda_part]
    refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp p' hp' hpp => ?_) (fun i hi => ?_)
    · simp only [morrisStaircaseCells, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.2 ▸ hp.1
    · simp only [morrisStaircaseCells, mem_filter, mem_univ, true_and] at hp hp'
      exact Prod.ext (hp.2.trans hp'.2.symm) hpp
    · simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨(j, i), by simp [morrisStaircaseCells, hi], rfl⟩
  have hcol0 : morrisColExp (morrisStaircaseCells q m) = morrisStaircaseExp m := by
    funext i
    exact colExp_eq_of_column hq _ i fun j => by simp [morrisStaircaseCells]
  rw [coeff_morrisConstantTermPolynomial, sum_eq_single_of_mem (morrisStaircaseCells q m)
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hrow0⟩), hcol0, morrisWeight_staircase]
  intro M hM hne
  by_contra hw
  have hrow := (mem_filter.mp hM).2
  refine hne (eq_morrisStaircaseCells hq M (fun j => ?_) hw)
  rw [← morrisRowExp_apply, hrow, morrisLambdaExp, Finsupp.coe_equivFunOnFinite_symm,
    morrisLambda_part]

/-! ### The dominance downset over `ℝ` -/

/-- Liu--Zhang Lemma 5.2 over `ℝ`: the image of `F_{m,q}` lies in the span of the monomial
symmetric polynomials `m_ν` with `ν` dominated by `λ`, the space of Liu--Zhang Theorem 4.12. -/
theorem map_morrisConstantTermPolynomial_mem_downset {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q) ∈
      morrisDownsetSubmodule q (morrisLambda m) := by
  set P := MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q)
  have hsym : P.IsSymmetric := (isSymmetric_morrisConstantTermPolynomial m q).map _
  have hhom : P.IsHomogeneous (m * (m - 1)) :=
    (isHomogeneous_morrisConstantTermPolynomial m q).map _
  rw [MvPolynomial.eq_sum_msymm hsym hhom]
  refine Submodule.sum_mem _ fun mu _ => ?_
  by_cases hc : MvPolynomial.msymmCoeff P mu = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨s, hs, hcoeff⟩ : ∃ s : Sym (Fin q) (m * (m - 1)), Nat.Partition.ofSym s = mu ∧
      P.coeff (Multiset.toFinsupp s.1) ≠ 0 := by
    by_cases hne : Nonempty {s : Sym (Fin q) (m * (m - 1)) // Nat.Partition.ofSym s = mu}
    · obtain ⟨⟨s, hs⟩⟩ := hne
      refine ⟨s, hs, ?_⟩
      rwa [← MvPolynomial.msymmCoeff_eq_coeff hsym s, hs]
    · exact (hc (by simp [MvPolynomial.msymmCoeff, hne])).elim
  have hF : (morrisConstantTermPolynomial m q).coeff (Multiset.toFinsupp s.1) ≠ 0 :=
    fun h => hcoeff (by rw [MvPolynomial.coeff_map, h, map_zero])
  have hle : mu ≤ morrisLambda m := hs ▸ ofSym_le_morrisLambda hq s hF
  have hcard : mu.parts.card ≤ q := by
    rw [← hs]
    simpa using MvPolynomial.card_parts_ofSym_le s
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨mu, hle, hcard⟩, rfl⟩)

private theorem sum_part_fin_eq {N q : ℕ} (mu : N.Partition) (hmu : mu.parts.card ≤ q) :
    ∑ i : Fin q, mu.part i = N := by
  have hp := Nat.Partition.prefixSum_eq_sum_take_sort_parts mu q
  have hlength : (mu.parts.sort (· ≥ ·)).length ≤ q := by simpa using hmu
  rw [List.take_of_length_le hlength] at hp
  rw [Fin.sum_univ_eq_sum_range, show ∑ i ∈ Finset.range q, mu.part i =
    mu.prefixSum q from rfl, hp, ← Multiset.sum_coe, Multiset.sort_eq, mu.parts_sum]

private theorem coe_downsetBasis {N q : ℕ} (lambda : N.Partition)
    (i : MorrisDownsetIndex q lambda) :
    ((morrisDownsetBasis lambda i : MorrisDownsetSpace q lambda) : MvPolynomial (Fin q) ℝ) =
      MvPolynomial.msymm (Fin q) ℝ i.1 := by
  change ((Module.Basis.span (morrisDownsetMsymm_linearIndependent lambda) i :
    MorrisDownsetSpace q lambda) : MvPolynomial (Fin q) ℝ) = _
  rw [Module.Basis.coe_span_apply]
  rfl

private theorem downsetBasis_repr_eq_coeff {N q : ℕ} (lambda : N.Partition)
    (P : MorrisDownsetSpace q lambda) (i : MorrisDownsetIndex q lambda) :
    (morrisDownsetBasis lambda).repr P i = (P : MvPolynomial (Fin q) ℝ).coeff
      (Finsupp.equivFunOnFinite.symm fun j => i.1.part j) := by
  let d : Fin q →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => i.1.part j
  have hdSum : d.sum (fun _ e => e) = N := by
    simpa [d, Finsupp.sum_fintype] using sum_part_fin_eq i.1 i.2.2
  let s : Sym (Fin q) N := ⟨Finsupp.toMultiset d, (Finsupp.card_toMultiset d).trans hdSum⟩
  have hsShape : Nat.Partition.ofSym s = i.1 :=
    MvPolynomial.ofSym_eq_of_count_eq_part i.1 i.2.2 s fun j => by simp [s, d]
  have hcoeff (k : MorrisDownsetIndex q lambda) :
      (MvPolynomial.msymm (Fin q) ℝ k.1).coeff d = if i = k then 1 else 0 := by
    rw [MvPolynomial.coeff_msymm k.1 d hdSum, hsShape]
    simp [Subtype.ext_iff]
  change _ = (P : MvPolynomial (Fin q) ℝ).coeff d
  conv_rhs => rw [← (morrisDownsetBasis lambda).sum_repr P]
  rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
  simp only [Submodule.coe_smul, MvPolynomial.coeff_smul, coe_downsetBasis, hcoeff, smul_eq_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem downsetFinEquiv_last {N q : ℕ}
    (lambda : N.Partition) (hlambda : lambda.parts.card ≤ q) :
    morrisDownsetFinEquiv lambda hlambda
        (Fin.last (Fintype.card (MorrisDownsetIndex q lambda) - 1)) =
      (⟨lambda, le_rfl, hlambda⟩ : MorrisDownsetIndex q lambda) := by
  let oldOrder : PartialOrder (MorrisDownsetIndex q lambda) := inferInstance
  let e := morrisDownsetFinOrderIso lambda hlambda
  let t := @toLinearExtension (MorrisDownsetIndex q lambda) oldOrder
  change e (Fin.last _) = t ⟨lambda, le_rfl, hlambda⟩
  exact le_antisymm (t.monotone (e (Fin.last _)).2.1) (e.symm_apply_le.1 (Fin.le_last _))

/-- Liu--Zhang Lemma 5.2 over `ℝ`, normalization: in the dominance-downset basis of
Theorem 4.12, the coefficient of `m_λ` in `F_{m,q}` is one. -/
theorem morrisDownsetTopCoeff_morrisConstantTerm {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    morrisDownsetTopCoeff (morrisLambda m) (card_parts_morrisLambda_le hq)
      ⟨_, map_morrisConstantTermPolynomial_mem_downset hq⟩ = 1 := by
  rw [morrisDownsetTopCoeff, morrisDownsetFinBasis, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm, downsetFinEquiv_last, downsetBasis_repr_eq_coeff]
  change (MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q)).coeff
    (morrisLambdaExp q m) = 1
  rw [MvPolynomial.coeff_map, coeff_morrisConstantTermPolynomial_morrisLambdaExp hq, map_one]

end RealRooted.LiuZhang
