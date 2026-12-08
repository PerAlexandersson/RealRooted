module

public import RealRooted.PositiveInverseAverage.Preservation
public import RealRooted.PositiveInverseAverage.Simplicity
public import RealRooted.AllCombo
import RealRooted.OperatorInterlacingUpgrade
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.BasisTransform
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-!
# Directed PF interlacing and sharp strictness for finite inverse averages

We prove real-rootedness of the entire pencil of consecutive basis rows from their
vanishing positive averages. The existing monomial-chain operator upgrade then yields
directed weak interlacing for every PF pair, including equal degrees and zeros.
Nonconcentration makes every nonzero basis pencil simple, excluding shared roots.

The source is issue #2681 and the unpublished proof in issue #2416, comment 7304885167.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*} [Fintype ι]

/-- The rising factorial vanishes at every appropriate grid point. -/
theorem eval_risingFactorialPolynomial_grid (h : ℝ) {m j : ℕ} (hj : j < m) :
    (risingFactorialPolynomial h m).eval (-(j : ℝ) * h) = 0 := by
  classical
  rw [risingFactorialPolynomial, eval_prod]
  apply Finset.prod_eq_zero (mem_range.mpr hj)
  simp only [eval_add, eval_X, eval_C]
  ring

private theorem grid_strictMono {h : ℝ} (hh : 0 < h) (n : ℕ) :
    StrictMono (fun i : Fin n => -((n - 1 - i.val : ℕ) : ℝ) * h) := by
  intro i j hij
  have hsub : n - 1 - j.val < n - 1 - i.val := by lia
  have hcast : ((n - 1 - j.val : ℕ) : ℝ) < ((n - 1 - i.val : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hsub
  exact mul_lt_mul_of_pos_right (neg_lt_neg hcast) hh

private theorem grid_gap {h : ℝ} (hh : 0 < h) (n : ℕ) (i j : Fin n) (hij : i < j) :
    -((n - 1 - i.val : ℕ) : ℝ) * h ≤ -((n - 1 - j.val : ℕ) : ℝ) * h - h := by
  have hsub : (n - 1 - j.val) + 1 ≤ n - 1 - i.val := by lia
  have hcast : ((n - 1 - j.val : ℕ) : ℝ) + 1 ≤ ((n - 1 - i.val : ℕ) : ℝ) := by
    exact_mod_cast hsub
  nlinarith

private theorem average_basis_pencil_grid (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h α β : ℝ) (n : ℕ) (i : Fin n) :
    (average w s (C α * transform w s hsum h (X ^ n) +
      C β * transform w s hsum h (X ^ (n + 1)))).IsRoot
        (-((n - 1 - i.val : ℕ) : ℝ) * h) := by
  rw [Polynomial.IsRoot.def, map_add, linearMap_C_mul, linearMap_C_mul,
    average_transform, average_transform, basisTransform_X_pow, basisTransform_X_pow]
  simp only [eval_add, eval_mul, eval_C,
    eval_risingFactorialPolynomial_grid h (by lia : n - 1 - i.val < n),
    eval_risingFactorialPolynomial_grid h (by lia : n - 1 - i.val < n + 1),
    mul_zero, add_zero]

private theorem natDegree_basis_pencil_le (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h α β : ℝ) (n : ℕ) :
    (C α * transform w s hsum h (X ^ n) +
      C β * transform w s hsum h (X ^ (n + 1))).natDegree ≤ n + 1 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_transform, natDegree_X_pow]; lia)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_transform, natDegree_X_pow])

/-- Every real pencil of consecutive basis rows splits, including point-mass averages. -/
theorem allComboRealRooted_transform_X_pow {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) (n : ℕ) :
    AllComboRealRooted (transform w s hsum h (X ^ n))
      (transform w s hsum h (X ^ (n + 1))) := by
  intro α β
  exact splits_of_average_roots hw hsum hs _ (grid_strictMono hh n)
    (average_basis_pencil_grid w s hsum h α β n)
    (fun i j hij => by simpa only [sub_zero] using grid_gap hh n i j hij)
    (natDegree_basis_pencil_le w s hsum h α β n)

/-- Consecutive basis rows are in directed weak interlacing for every positive average. -/
theorem strictInterl_transform_X_pow {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) (n : ℕ) :
    StrictInterl (transform w s hsum h (X ^ n))
      (transform w s hsum h (X ^ (n + 1))) := by
  have hall := allComboRealRooted_transform_X_pow hw hsum hs hh n
  have hfn := transform_ne_zero w s hsum h (pow_ne_zero n X_ne_zero)
  have hgn := transform_ne_zero w s hsum h (pow_ne_zero (n + 1) X_ne_zero)
  have hfd : (transform w s hsum h (X ^ n)).natDegree = n := by
    rw [natDegree_transform, natDegree_X_pow]
  have hgd : (transform w s hsum h (X ^ (n + 1))).natDegree = n + 1 := by
    rw [natDegree_transform, natDegree_X_pow]
  rcases strictInterl_of_allComboRealRooted hfn hall.left_splits hgn hall.right_splits hall
    (Or.inl (by lia)) with hfg | hgf
  · exact hfg
  · have := hgf.natDegree_le
    lia

/-- The finite inverse-average transform is the basis transform of its monomial images. -/
theorem transform_eq_basisTransform (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) (p : ℝ[X]) : transform w s hsum h p =
      basisTransform (fun n => transform w s hsum h (X ^ n)) p := by
  have heq : transform w s hsum h =
      basisTransformₗ (fun n => transform w s hsum h (X ^ n)) := by
    apply (Polynomial.basisMonomials ℝ).ext
    intro n
    simp only [Polynomial.coe_basisMonomials, monomial_one_right_eq_X_pow,
      basisTransformₗ_apply, basisTransform_X_pow]
  exact LinearMap.congr_fun heq p

/-- The finite inverse-average transform preserves the leading coefficient of every input. -/
theorem leadingCoeff_transform (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) (p : ℝ[X]) : (transform w s hsum h p).leadingCoeff = p.leadingCoeff := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  rw [Polynomial.leadingCoeff, natDegree_transform, transform_eq_basisTransform,
    coeff_basisTransform, Polynomial.sum_def]
  rw [sum_eq_single_of_mem p.natDegree (natDegree_mem_support_of_ne_zero hp)]
  · have hrow : (transform w s hsum h (X ^ p.natDegree)).coeff p.natDegree = 1 := by
      have hm := (monic_transform_X_pow w s hsum h p.natDegree).leadingCoeff
      rwa [Polynomial.leadingCoeff, natDegree_transform, natDegree_X_pow] at hm
    rw [hrow, mul_one, coeff_natDegree]
  · intro j hj hjne
    have hjlt : j < p.natDegree := lt_of_le_of_ne
      (le_natDegree_of_ne_zero (mem_support_iff.mp hj)) hjne
    have hcoeff : (transform w s hsum h (X ^ j)).coeff p.natDegree = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rwa [natDegree_transform, natDegree_X_pow]
    rw [hcoeff, mul_zero]

/-- Nonnegative coefficients are preserved because every basis row is PF. -/
theorem hasNonnegCoeffs_transform {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {p : ℝ[X]}
    (hp : HasNonnegCoeffs p) : HasNonnegCoeffs (transform w s hsum h p) := by
  rw [transform_eq_basisTransform]
  exact hp.basisTransform fun n =>
    (isPFPolynomial_transform hw hsum hs hh (isPFPolynomial_X_pow n)).hasNonnegCoeffs

/-- The finite inverse-average transform preserves directed nonzero PF interlacing,
including equal-degree pairs. -/
theorem strictInterl_transform {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) :
    StrictInterl (transform w s hsum h f) (transform w s hsum h g) := by
  apply strictInterl_map_of_pfShift hfg hf.hasNonnegCoeffs hg.hasNonnegCoeffs
    (Nat.le_refl g.natDegree) (fun _ hp => hasNonnegCoeffs_transform hw hsum hs hh hp)
    (fun p hp hp0 _ => ⟨transform_ne_zero w s hsum h hp0,
      (isPFPolynomial_transform hw hsum hs hh hp).splits⟩)
  apply preservesPFShiftInterlacingOnDegree_of_monomials
    (fun _ hp => hasNonnegCoeffs_transform hw hsum hs hh hp)
    (fun p hp hp0 _ => ⟨transform_ne_zero w s hsum h hp0,
      (isPFPolynomial_transform hw hsum hs hh hp).splits⟩)
  exact fun n _ => strictInterl_transform_X_pow hw hsum hs hh n

/-- Zero-aware directed PF interlacing is preserved by finite inverse averages. -/
theorem interl_transform {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {f g : ℝ[X]}
    (hfg : Interl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) :
    Interl (transform w s hsum h f) (transform w s hsum h g) := by
  rcases hfg with rfl | rfl | hfg
  · exact Or.inl (map_zero _)
  · exact Or.inr (Or.inl (map_zero _))
  · exact (strictInterl_transform hw hsum hs hh hfg hf hg).toInterl

/-- Every nonzero pencil of consecutive basis rows has simple roots for a
nonconcentrated finite average, including averages supported only at the endpoints. -/
theorem hasSimpleRoots_basis_pencil {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) (hnot : Nonconcentrated w s)
    (n : ℕ) (α β : ℝ)
    (hq : C α * transform w s hsum h (X ^ n) +
      C β * transform w s hsum h (X ^ (n + 1)) ≠ 0) :
    HasSimpleRoots (C α * transform w s hsum h (X ^ n) +
      C β * transform w s hsum h (X ^ (n + 1))) :=
  hasSimpleRoots_of_average_roots hw hs hnot hq _
    (average_basis_pencil_grid w s hsum h α β n)
    (fun i j hij => by simpa only [sub_zero] using grid_gap hh n i j hij)
    (natDegree_basis_pencil_le w s hsum h α β n)

/-- Each basis row has simple roots for a nonconcentrated finite average. -/
theorem hasSimpleRoots_transform_X_pow {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) (hnot : Nonconcentrated w s) (n : ℕ) :
    HasSimpleRoots (transform w s hsum h (X ^ n)) := by
  have hn := transform_ne_zero w s hsum h (pow_ne_zero n X_ne_zero)
  simpa only [C_1, C_0, one_mul, zero_mul, add_zero] using
    hasSimpleRoots_basis_pencil hw hsum hs hh hnot n 1 0
      (by simpa only [C_1, C_0, one_mul, zero_mul, add_zero] using hn)

/-- Consecutive basis rows have no common real root for a nonconcentrated average. -/
theorem no_common_root_transform_X_pow {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) (hnot : Nonconcentrated w s) (n : ℕ) :
    ∀ x : ℝ, ¬ ((transform w s hsum h (X ^ n)).IsRoot x ∧
      (transform w s hsum h (X ^ (n + 1))).IsRoot x) := by
  intro x hx
  let f := transform w s hsum h (X ^ n)
  let g := transform w s hsum h (X ^ (n + 1))
  have hfd : f.natDegree = n := by rw [natDegree_transform, natDegree_X_pow]
  have hgd : g.natDegree = n + 1 := by rw [natDegree_transform, natDegree_X_pow]
  have hfsimple := hasSimpleRoots_transform_X_pow hw hsum hs hh hnot n
  have hfx : f.derivative.eval x ≠ 0 := hfsimple.eval_derivative_ne_zero hx.1
  let c : ℝ := -g.derivative.eval x / f.derivative.eval x
  let q := C c * f + g
  have hqdeg : q.natDegree = n + 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · exact hgd
    · exact (natDegree_C_mul_le _ _).trans_lt (by lia)
  have hq : q ≠ 0 := by
    intro hq0
    rw [hq0, natDegree_zero] at hqdeg
    lia
  have hqsimple : HasSimpleRoots q := by
    simpa only [C_1, one_mul, q, f, g] using
      hasSimpleRoots_basis_pencil hw hsum hs hh hnot n c 1
        (by simpa only [C_1, one_mul] using hq)
  have hqx : q.IsRoot x := by
    simp only [q, f, g, Polynomial.IsRoot.def, eval_add, eval_mul, eval_C,
      Polynomial.IsRoot.def.mp hx.1, Polynomial.IsRoot.def.mp hx.2, mul_zero, add_zero]
  have hder : q.derivative.eval x = 0 := by
    simp only [q, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_add, eval_mul, eval_C]
    dsimp [c]
    field_simp
    ring
  exact hqsimple.eval_derivative_ne_zero hqx hder

/-- A nonconcentrated finite average gives exactly one simple basis-row root in each open
grid interval `(-j*h, -(j-1)*h)`, indexed here in increasing order. -/
theorem roots_transform_X_pow {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) (hnot : Nonconcentrated w s) (n : ℕ) :
    HasSimpleRoots (transform w s hsum h (X ^ n)) ∧
      ∃ z : Fin n → ℝ, StrictMono z ∧
        univ.val.map z = (transform w s hsum h (X ^ n)).roots ∧
        ∀ i, z i ∈ Set.Ioo (-((n - 1 - i.val : ℕ) : ℝ) * h - h)
          (-((n - 1 - i.val : ℕ) : ℝ) * h) := by
  classical
  let r : Fin n → ℝ := fun i => -((n - 1 - i.val : ℕ) : ℝ) * h
  let q := transform w s hsum h (X ^ n)
  have hq : q ≠ 0 := transform_ne_zero w s hsum h (pow_ne_zero n X_ne_zero)
  have hqdeg : q.natDegree = n := by rw [natDegree_transform, natDegree_X_pow]
  have hroot : ∀ i, (risingFactorialPolynomial h n).IsRoot (r i) :=
    fun i => eval_risingFactorialPolynomial_grid h (by lia : n - 1 - i.val < n)
  obtain ⟨_, _, z, hzmono, hzroots, hzloc⟩ := inverse_roots_Ico hw hsum hs
    (monic_risingFactorialPolynomial h n).ne_zero (natDegree_risingFactorialPolynomial h n)
    r hroot (fun i j hij => by simpa only [sub_zero] using grid_gap hh n i j hij)
    (hnot.exists_shift_gt hs)
  rw [← transform_X_pow] at hzroots
  have hy : ∀ i, ∃ y ∈ Set.Ioc (r i - h) (r i), q.IsRoot y := by
    intro i
    apply exists_zero_of_sum_eq_zero_Ioc hw
      (t := fun j => r i - s j) (f := fun x => q.eval x)
    · intro j
      exact ⟨sub_le_sub_left (hs j).2 _, sub_le_self _ (hs j).1⟩
    · exact q.continuous.continuousOn
    · rw [← eval_average]
      change (average w s (transform w s hsum h (X ^ n))).eval (r i) = 0
      rw [average_transform, basisTransform_X_pow]
      exact hroot i
    · obtain ⟨k, hkw, hks⟩ := hnot.exists_shift_lt hs
      exact ⟨k, hkw, sub_lt_sub_left hks (r i)⟩
  choose y hy using hy
  have hymono : StrictMono y := by
    intro i j hij
    exact ((hy i).1.2.trans (grid_gap hh n i j hij)).trans_lt (hy j).1.1
  have hysub : univ.val.map y ≤ q.roots := by
    apply (Multiset.le_iff_subset (univ.nodup.map hymono.injective)).mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hq).mpr (hy i).2
  have hyroots : univ.val.map y = q.roots := by
    apply Multiset.eq_of_le_of_card_le hysub
    simpa only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin, ← hqdeg]
      using card_roots' q
  have hrange : Set.range z = Set.range y := by
    apply Set.Subset.antisymm
    · rintro x ⟨i, rfl⟩
      have hx : z i ∈ q.roots := by rw [← hzroots]; simp
      rw [← hyroots] at hx
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hx
      exact ⟨j, hj⟩
    · rintro x ⟨i, rfl⟩
      have hx : y i ∈ q.roots := by rw [← hyroots]; simp
      rw [← hzroots] at hx
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hx
      exact ⟨j, hj⟩
  have hzy : z = y := hzmono.eq_of_range_eq hymono hrange
  refine ⟨hasSimpleRoots_transform_X_pow hw hsum hs hh hnot n,
    z, hzmono, hzroots, ?_⟩
  intro i
  exact ⟨by rw [congrFun hzy i]; exact (hy i).1.1, by simpa only [sub_zero] using (hzloc i).2⟩

end RealRooted.PositiveInverseAverage
