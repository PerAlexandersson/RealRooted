module

import RealRooted.GammaTransform.RootMap
public import RealRooted.GammaTransform.Basic
public import RealRooted.PFPolynomial
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Linear
import RealRooted.Basic.PolynomialFacts

/-!
# Gamma-transform preservation

Real-rootedness, nonpositive-root, and minimal-degree transport for gamma
transforms.
-/

public section

open Polynomial Finset
open scoped BigOperators

noncomputable section

namespace RealRooted

lemma hasNonnegCoeffs_gammaQuadraticFactor {r : ℝ} (hr : r ≤ 0) :
    HasNonnegCoeffs (X - C r * (X + 1) ^ 2) := by
  have hneg : 0 ≤ -r := by simp_all
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_assoc] using
    hasNonnegCoeffs_X.add
      (hasNonnegCoeffs_C_mul hneg (hasNonnegCoeffs_X_add_one.pow 2))

lemma isRealRooted_gammaQuadraticFactor {r : ℝ} (hr : r ≤ 0) :
    ((X - C r * (X + 1) ^ 2) ≠ 0 ∧ (X - C r * (X + 1) ^ 2).Splits) := by
  by_cases hr0 : r = 0
  · simp_all
  · set t : ℝ := -r with ht_def
    have hrlt : r < 0 := lt_of_le_of_ne hr hr0
    have ht_pos : 0 < t := by simp_all
    have hpoly :
        X - C r * (X + 1) ^ 2 = C t * X ^ 2 + C (2 * t + 1) * X + C t := by
      subst t
      simp only [map_neg, map_add, map_mul, map_ofNat, map_one]
      ring
    have hroots :
        (C t * X ^ 2 + C (2 * t + 1) * X + C t).roots =
          {(-(2 * t + 1) - Real.sqrt (t * 4 + 1)) / (2 * t),
            (-(2 * t + 1) + Real.sqrt (t * 4 + 1)) / (2 * t)} := by
      apply (Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero' (a := t) (b := 2 * t + 1)
        (c := t) (ha := ne_of_gt ht_pos)).2
      grind
    rw [hpoly]
    refine ⟨?_, ?_⟩
    · intro hzero
      simp_all
    · rw [Polynomial.splits_iff_card_roots, hroots,
        Polynomial.natDegree_quadratic (ne_of_gt ht_pos)]
      simp

/-- The gamma transform preserves real-rootedness on nonnegative-coefficient
inputs whose degree fits the ambient floor `d / 2`. -/
theorem isRealRooted_gammaTransform_of_isRealRooted_of_hasNonnegCoeffs
    {d : ℕ} {γ : ℝ[X]} (hγdeg : γ.natDegree ≤ d / 2)
    (hγ_ne : γ ≠ 0) (hγ_splits : γ.Splits) (hγnn : HasNonnegCoeffs γ) :
    ((gammaTransform d γ) ≠ 0 ∧ (gammaTransform d γ).Splits) := by
  let P : ℕ → Prop := fun n =>
    ∀ d : ℕ, ∀ γ : ℝ[X],
      γ.natDegree = n →
      γ.natDegree ≤ d / 2 →
      (γ ≠ 0 ∧ γ.Splits) →
      HasNonnegCoeffs γ →
      ((gammaTransform d γ) ≠ 0 ∧ (gammaTransform d γ).Splits)
  have hP : ∀ n : ℕ, P n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih d γ hγdeg_eq hbound hrr hnn
    by_cases hn0 : n = 0
    · have hγC : γ = C (γ.coeff 0) := by
        simpa [hn0] using
          (Polynomial.eq_C_of_natDegree_le_zero (show γ.natDegree ≤ 0 by lia))
      rw [hγC]
      have hcoeff_ne : γ.coeff 0 ≠ 0 := by grind
      have hgt :
          gammaTransform d (C (γ.coeff 0)) = C (γ.coeff 0) * (X + 1) ^ d := by
        simpa [gammaBasisTerm_zero] using
          (gammaTransform_monomial d 0 (γ.coeff 0))
      rw [hgt]
      exact isRealRooted_C_mul
        (isRealRooted_X_add_one_pow d).1 (isRealRooted_X_add_one_pow d).2 hcoeff_ne
    · have hroots_pos : 0 < γ.roots.card := by
        rw [Polynomial.splits_iff_card_roots.mp hrr.2, hγdeg_eq]
        lia
      obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
      have hr_root : γ.IsRoot r := (mem_roots hrr.1).mp hr_mem
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr_root
      have hq' : γ = (X - C r) * q := by lia
      have hq_dvd : q ∣ γ := ⟨X - C r, by grind⟩
      have hq_ne : q ≠ 0 := by simp_all
      have hr_nonpos : r ≤ 0 := roots_nonpos_of_hasNonnegCoeffs hnn r hr_mem
      have hq_rr : (q ≠ 0 ∧ q.Splits) := isRealRooted_of_dvd hrr.1 hrr.2 hq_ne hq_dvd
      have hγ_pos : HasPosLeadingCoeff γ := hnn.pos_leadingCoeff hrr.1
      have hq_pos : HasPosLeadingCoeff q :=
        hasPosLeadingCoeff_of_X_sub_C_mul (r := r) (by simp_all)
      have hq_nn : HasNonnegCoeffs q :=
        hasNonnegCoeffs_of_dvd_of_hasPosLeadingCoeff
          hrr.1 hnn hq_rr.1 hq_rr.2 hq_pos hq_dvd
      have hqdeg_lt : q.natDegree < n := by
        rw [hq', natDegree_mul (X_sub_C_ne_zero r) hq_ne, natDegree_X_sub_C] at hγdeg_eq
        lia
      have hqbound : q.natDegree ≤ (d - 2) / 2 := by lia
      have hd : d = (d - 2) + 2 := by lia
      rw [hd, hq', gammaTransform_X_sub_C_mul_two hqbound r]
      have hgqf := isRealRooted_gammaQuadraticFactor hr_nonpos
      have hih := ih q.natDegree hqdeg_lt (d - 2) q rfl hqbound hq_rr hq_nn
      exact isRealRooted_mul hgqf.1 hgqf.2 hih.1 hih.2
  grind

/-- The gamma transform of a polynomial with nonnegative coefficients has only
nonpositive roots. -/
theorem hasRootsNonpos_gammaTransform_of_hasNonnegCoeffs
    {d : ℕ} {γ : ℝ[X]} (hγnn : HasNonnegCoeffs γ) :
    HasRootsNonpos (gammaTransform d γ) := fun r hr =>
  roots_nonpos_of_hasNonnegCoeffs (hasNonnegCoeffs_gammaTransform hγnn) r hr

/-- A PF polynomial with positive constant coefficient has a simple gamma transform
exactly when its roots are simple and the ambient degree slack is at most one. -/
theorem nodup_roots_gammaTransform_iff
    {d : ℕ} {γ : ℝ[X]} (hγ : IsPFPolynomial γ) (hγ0 : 0 < γ.coeff 0)
    (hγdeg : γ.natDegree ≤ d / 2) :
    (gammaTransform d γ).roots.Nodup ↔
      γ.roots.Nodup ∧ d - 2 * γ.natDegree ≤ 1 := by
  classical
  have hγne : γ ≠ 0 := by
    intro hzero
    simp [hzero] at hγ0
  have hγneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    hγ.hasNonnegCoeffs (ne_of_gt hγ0)
  have hTneg := roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (hasNonnegCoeffs_gammaTransform hγ.hasNonnegCoeffs)
    (show (gammaTransform d γ).coeff 0 ≠ 0 by simpa using ne_of_gt hγ0)
  simp_rw [Multiset.nodup_iff_count_le_one, Polynomial.count_roots]
  constructor
  · intro hT
    refine ⟨?_, ?_⟩
    · intro y
      by_cases hy : y ∈ γ.roots
      · obtain ⟨x, hx, hxy⟩ := exists_mem_Ioo_gammaRootMap_eq (hγneg y hy)
        rw [← hxy, ← rootMultiplicity_gammaTransform_of_mem_Ioo hγdeg hγne hx]
        exact hT x
      · simpa only [← Polynomial.count_roots, Multiset.count_eq_zero_of_notMem hy]
          using (Nat.zero_le 1)
    · simpa only [rootMultiplicity_neg_one_gammaTransform hγdeg hγne] using hT (-1)
  · rintro ⟨hγsimple, hslack⟩ x
    by_cases hx : x ∈ (gammaTransform d γ).roots
    · by_cases hx1 : x = -1
      · subst x
        simpa only [rootMultiplicity_neg_one_gammaTransform hγdeg hγne] using hslack
      · rw [rootMultiplicity_gammaTransform_of_neg hγdeg hγne (hTneg x hx) hx1]
        exact hγsimple (gammaRootMap x)
    · simpa only [← Polynomial.count_roots, Multiset.count_eq_zero_of_notMem hx]
        using (Nat.zero_le 1)

/-- If the minimal gamma transform is nonzero, split, and has only nonpositive
roots, then its gamma polynomial has the same properties. -/
theorem isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_minimal
    {γ : ℝ[X]}
    (hp_ne : (gammaTransform (2 * γ.natDegree) γ) ≠ 0)
    (hp_splits : (gammaTransform (2 * γ.natDegree) γ).Splits)
    (hp_nonpos : HasRootsNonpos (gammaTransform (2 * γ.natDegree) γ)) :
    (γ ≠ 0 ∧ γ.Splits) ∧ HasRootsNonpos γ := by
  suffices H : ∀ n (δ : ℝ[X]), δ.natDegree = n → gammaTransform (2 * n) δ ≠ 0 →
      (gammaTransform (2 * n) δ).Splits → HasRootsNonpos (gammaTransform (2 * n) δ) →
      (δ ≠ 0 ∧ δ.Splits) ∧ HasRootsNonpos δ from H _ γ rfl hp_ne hp_splits hp_nonpos
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ hδdeg hp0 hps hpnp
  have hδ0 : δ ≠ 0 := fun h => by simp_all
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨isRealRooted_of_deg_zero hδ0 hδdeg, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero hδdeg] at hr
    simp at hr
  obtain ⟨y, hy, hyr⟩ : ∃ y ≤ 0, δ.IsRoot y := by
    by_cases hcoeff0 : δ.coeff 0 = 0
    · exact ⟨0, le_rfl, by rwa [IsRoot.def, ← coeff_zero_eq_eval_zero]⟩
    have htop : δ.coeff n ≠ 0 := hδdeg ▸ leadingCoeff_ne_zero.mpr hδ0
    have htop_deg : (gammaTransform (2 * n) δ).natDegree = 2 * n :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_gammaTransform_le (2 * n) δ)
        (by rwa [coeff_ambient_gammaTransform])
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (gammaTransform (2 * n) δ).roots.card by
        rw [splits_iff_card_roots.mp hps, htop_deg]; lia)
    have hx1 : x ≠ -1 := by
      rintro rfl
      exact htop ((gammaTransform_even_isRoot_neg_one_iff n δ).mp ((mem_roots hp0).mp hx))
    exact ⟨_, gammaUntransform_nonpos (hpnp x hx) hx1,
      isRoot_gamma_of_isRoot_gammaTransform (by lia) hx1 ((mem_roots hp0).mp hx)⟩
  obtain ⟨ε, hfac⟩ := dvd_iff_isRoot.mpr hyr
  have hε0 : ε ≠ 0 := by rintro rfl; simp_all
  have hεdeg : n = ε.natDegree + 1 := by
    rw [hfac, natDegree_mul (X_sub_C_ne_zero y) hε0, natDegree_X_sub_C] at hδdeg; lia
  have hq_eq : gammaTransform (2 * n) δ =
      (X - C y * (X + 1) ^ 2) * gammaTransform (2 * ε.natDegree) ε := by
    rw [hfac, show 2 * n = 2 * ε.natDegree + 2 by lia]
    exact gammaTransform_X_sub_C_mul_two (by lia) y
  have hq0 : gammaTransform (2 * ε.natDegree) ε ≠ 0 := fun h => hp0 (by rw [hq_eq, h, mul_zero])
  have hq_dvd : gammaTransform (2 * ε.natDegree) ε ∣ gammaTransform (2 * n) δ :=
    hq_eq ▸ dvd_mul_left _ _
  obtain ⟨hε_rr, hε_np⟩ := ih ε.natDegree (by lia) ε rfl hq0 (hps.of_dvd hp0 hq_dvd)
    (hasRootsNonpos_of_dvd hpnp hp0 hq_dvd hq0)
  rw [hfac]
  exact ⟨isRealRooted_mul (X_sub_C_ne_zero y) (Splits.X_sub_C y) hε_rr.1 hε_rr.2,
    (hasRootsNonpos_X_sub_C hy).mul hε_np (X_sub_C_ne_zero y) hε_rr.1⟩

theorem isRealRooted_of_isRealRooted_gammaTransform_minimal
    {γ : ℝ[X]}
    (hp_ne : (gammaTransform (2 * γ.natDegree) γ) ≠ 0)
    (hp_splits : (gammaTransform (2 * γ.natDegree) γ).Splits)
    (hp_nonpos : HasRootsNonpos (gammaTransform (2 * γ.natDegree) γ)) :
    (γ ≠ 0 ∧ γ.Splits) :=
  (isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_minimal
    hp_ne hp_splits hp_nonpos).1

theorem hasRootsNonpos_of_isRealRooted_gammaTransform_minimal
    {γ : ℝ[X]}
    (hp_ne : (gammaTransform (2 * γ.natDegree) γ) ≠ 0)
    (hp_splits : (gammaTransform (2 * γ.natDegree) γ).Splits)
    (hp_nonpos : HasRootsNonpos (gammaTransform (2 * γ.natDegree) γ)) :
    HasRootsNonpos γ :=
  (isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_minimal
    hp_ne hp_splits hp_nonpos).2

lemma hasRootsNonpos_gammaQuadraticFactor {r : ℝ} (hr : r ≤ 0) :
    HasRootsNonpos (X - C r * (X + 1) ^ 2) := fun s hs =>
  roots_nonpos_of_hasNonnegCoeffs (hasNonnegCoeffs_gammaQuadraticFactor hr) s hs

/-- Within the ambient degree bound, the gamma transform of a nonzero split
polynomial with only nonpositive roots has the same properties. -/
theorem isRealRooted_and_hasRootsNonpos_gammaTransform_of_isRealRooted_of_hasRootsNonpos
    {d : ℕ} {γ : ℝ[X]} (hγdeg : γ.natDegree ≤ d / 2)
    (hγ_ne : γ ≠ 0) (hγ_splits : γ.Splits) (hγ_nonpos : HasRootsNonpos γ) :
      ((gammaTransform d γ) ≠ 0 ∧
      (gammaTransform d γ).Splits) ∧
      HasRootsNonpos (gammaTransform d γ) := by
  let P : ℕ → Prop := fun n =>
    ∀ d : ℕ, ∀ γ : ℝ[X],
      γ.natDegree = n →
      γ.natDegree ≤ d / 2 →
      (γ ≠ 0 ∧ γ.Splits) →
      HasRootsNonpos γ →
      ((gammaTransform d γ) ≠ 0 ∧ (gammaTransform d γ).Splits) ∧
        HasRootsNonpos (gammaTransform d γ)
  have hP : ∀ n : ℕ, P n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih d δ hδdeg hbound hδ_rr hδ_nonpos
    by_cases hn0 : n = 0
    · have hδC : δ = C (δ.coeff 0) := by
        simpa [hn0] using
          (Polynomial.eq_C_of_natDegree_le_zero (show δ.natDegree ≤ 0 by lia))
      have hcoeff_ne : δ.coeff 0 ≠ 0 := by grind
      have hgt :
          gammaTransform d (C (δ.coeff 0)) = C (δ.coeff 0) * (X + 1) ^ d := by
        simpa [gammaBasisTerm_zero] using
          (gammaTransform_monomial d 0 (δ.coeff 0))
      rw [hδC, hgt]
      refine ⟨isRealRooted_C_mul
        (isRealRooted_X_add_one_pow d).1 (isRealRooted_X_add_one_pow d).2 hcoeff_ne, ?_⟩
      intro r hr
      rw [roots_C_mul _ hcoeff_ne] at hr
      exact roots_nonpos_of_hasNonnegCoeffs (hasNonnegCoeffs_X_add_one.pow d) r hr
    · have hroots_pos : 0 < δ.roots.card := by
        rw [Polynomial.splits_iff_card_roots.mp hδ_rr.2, hδdeg]
        lia
      obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
      have hr_root : δ.IsRoot r := (mem_roots hδ_rr.1).mp hr_mem
      have hr_nonpos : r ≤ 0 := hδ_nonpos r hr_mem
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr_root
      have hδq : δ = (X - C r) * q := by lia
      have hq_dvd : q ∣ δ := ⟨X - C r, by grind⟩
      have hq_ne : q ≠ 0 := by simp_all
      have hq_rr : (q ≠ 0 ∧ q.Splits) := isRealRooted_of_dvd hδ_rr.1 hδ_rr.2 hq_ne hq_dvd
      have hq_nonpos : HasRootsNonpos q :=
        hasRootsNonpos_of_dvd hδ_nonpos hδ_rr.1 hq_dvd hq_ne
      have hqdeg_lt : q.natDegree < n := by
        rw [hδq, natDegree_mul (X_sub_C_ne_zero r) hq_ne, natDegree_X_sub_C] at hδdeg
        lia
      have hqbound : q.natDegree ≤ (d - 2) / 2 := by lia
      have hd : d = (d - 2) + 2 := by lia
      have ihq : ((gammaTransform (d - 2) q) ≠ 0 ∧
            (gammaTransform (d - 2) q).Splits) ∧
            HasRootsNonpos (gammaTransform (d - 2) q) :=
        ih q.natDegree hqdeg_lt (d - 2) q rfl hqbound hq_rr hq_nonpos
      rw [hd, hδq, gammaTransform_X_sub_C_mul_two hqbound r]
      refine ⟨?_, ?_⟩
      · exact isRealRooted_mul (isRealRooted_gammaQuadraticFactor hr_nonpos).1
          (isRealRooted_gammaQuadraticFactor hr_nonpos).2 ihq.1.1 ihq.1.2
      · exact (hasRootsNonpos_gammaQuadraticFactor hr_nonpos).mul ihq.2
          (isRealRooted_gammaQuadraticFactor hr_nonpos).1 ihq.1.1
  grind

lemma gammaTransform_even_shift (m k : ℕ) (γ : ℝ[X]) (hγ : γ.natDegree ≤ m) :
    gammaTransform (2 * (m + k)) γ =
      (X + 1) ^ (2 * k) * gammaTransform (2 * m) γ := by
  induction k with
  | zero =>
      lia
  | succ k ih =>
      have hhalf : (2 * (m + k)) / 2 = m + k := by lia
      have hstep : γ.natDegree ≤ (2 * (m + k)) / 2 := by lia
      calc
        gammaTransform (2 * (m + k.succ)) γ
            = gammaTransform (2 * (m + k) + 2) γ := by lia
        _ = (X + 1) ^ 2 * gammaTransform (2 * (m + k)) γ := by
              simpa using gammaTransform_pad_two (d := 2 * (m + k)) (γ := γ) hstep
        _ = (X + 1) ^ 2 * ((X + 1) ^ (2 * k) * gammaTransform (2 * m) γ) := by lia
        _ = ((X + 1) ^ 2 * (X + 1) ^ (2 * k)) * gammaTransform (2 * m) γ := by grind
        _ = (X + 1) ^ (2 + 2 * k) * gammaTransform (2 * m) γ := by grind
        _ = (X + 1) ^ (2 * (k + 1)) * gammaTransform (2 * m) γ := by lia

lemma gammaTransform_minimal_dvd {d : ℕ} {γ : ℝ[X]}
    (hγdeg : γ.natDegree ≤ d / 2) :
    gammaTransform (2 * γ.natDegree) γ ∣ gammaTransform d γ :=
  Dvd.intro_left _ (gammaTransform_eq_X_add_one_pow_mul_minimal hγdeg).symm

/-- Within the ambient degree bound, if a gamma transform is nonzero, split,
and has only nonpositive roots, then its gamma polynomial has the same
properties. -/
theorem isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_of_natDegree_le
    {d : ℕ} {γ : ℝ[X]} (hγdeg : γ.natDegree ≤ d / 2)
    (hp_ne : (gammaTransform d γ) ≠ 0) (hp_splits : (gammaTransform d γ).Splits)
    (hp_nonpos : HasRootsNonpos (gammaTransform d γ)) :
    (γ ≠ 0 ∧ γ.Splits) ∧ HasRootsNonpos γ := by
  let q : ℝ[X] := gammaTransform (2 * γ.natDegree) γ
  have hq0 : q ≠ 0 := by
    intro hq_zero
    have hγ0 : γ = 0 :=
      (gammaTransform_eq_zero_iff_of_natDegree_le
        (d := 2 * γ.natDegree) (γ := γ) (by lia)).mp (by lia)
    simp_all
  have hqdvd : q ∣ gammaTransform d γ := by
    simpa [q] using gammaTransform_minimal_dvd (d := d) (γ := γ) hγdeg
  have hq_rr : (q ≠ 0 ∧ q.Splits) := isRealRooted_of_dvd hp_ne hp_splits hq0 hqdvd
  have hq_nonpos : HasRootsNonpos q := hasRootsNonpos_of_dvd hp_nonpos hp_ne hqdvd hq0
  simpa [q] using
    (isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_minimal
      (γ := γ) hq_rr.1 hq_rr.2 hq_nonpos)

/-- Gamma-polynomial real-rootedness criterion: if `p` has gamma-polynomial
`γ` in ambient degree `d`, then `γ` is real-rooted with nonpositive roots if
and only if `p` is.  No degree or symmetry hypothesis on `p` is needed, since
the gamma expansion `p = gammaTransform d γ` already forces both. -/
theorem IsGammaExpansion.isRealRooted_and_hasRootsNonpos_iff {d : ℕ} {p γ : ℝ[X]}
    (hγdeg : γ.natDegree ≤ d / 2) (hGamma : IsGammaExpansion d p γ) :
    ((γ ≠ 0 ∧ γ.Splits) ∧ HasRootsNonpos γ) ↔
      ((p ≠ 0 ∧ p.Splits) ∧ HasRootsNonpos p) := by
  unfold IsGammaExpansion at hGamma
  subst p
  constructor
  · intro hγ
    exact isRealRooted_and_hasRootsNonpos_gammaTransform_of_isRealRooted_of_hasRootsNonpos
      (d := d) (γ := γ) hγdeg hγ.1.1 hγ.1.2 hγ.2
  · intro hp
    exact isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_of_natDegree_le
      (d := d) (γ := γ) hγdeg hp.1.1 hp.1.2 hp.2

end RealRooted

open Polynomial

namespace RealRooted

/-- **Gamma real-rootedness criterion**: for `γ` of degree at most `d / 2`,
`γ` is real-rooted with nonpositive roots if and only if its gamma transform
is. -/
theorem GammaTransform.isRealRooted_and_roots_nonpos_iff {d : ℕ} {γ : ℝ[X]}
    (hγdeg : γ.natDegree ≤ d / 2) :
    ((γ ≠ 0 ∧ γ.Splits) ∧ ∀ r ∈ γ.roots, r ≤ 0) ↔
      ((gammaTransform d γ ≠ 0 ∧ (gammaTransform d γ).Splits) ∧
        ∀ r ∈ (gammaTransform d γ).roots, r ≤ 0) :=
  ⟨fun h ↦ isRealRooted_and_hasRootsNonpos_gammaTransform_of_isRealRooted_of_hasRootsNonpos
      hγdeg h.1.1 h.1.2 h.2,
    fun h ↦ isRealRooted_and_hasRootsNonpos_of_isRealRooted_gammaTransform_of_natDegree_le
      hγdeg h.1.1 h.1.2 h.2⟩

end RealRooted

open Polynomial

namespace RealRooted

/-- The gamma transform of a nonzero real-rooted polynomial with nonnegative
coefficients is real-rooted. -/
theorem GammaTransform.isRealRooted_gammaTransform_of_hasNonnegCoeffs {d : ℕ} {γ : ℝ[X]}
    (hγdeg : γ.natDegree ≤ d / 2) (hγ_ne : γ ≠ 0) (hγ_splits : γ.Splits)
    (hγ_nonneg : HasNonnegCoeffs γ) :
    gammaTransform d γ ≠ 0 ∧ (gammaTransform d γ).Splits :=
  isRealRooted_gammaTransform_of_isRealRooted_of_hasNonnegCoeffs hγdeg hγ_ne hγ_splits
    hγ_nonneg

end RealRooted
