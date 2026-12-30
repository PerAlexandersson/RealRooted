/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.IntervalDifferential.EndpointWeight
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.IntervalDifferential.DiagonalNecessity
import RealRooted.IntervalDifferential.DiagonalSteps
import RealRooted.IntervalDifferential.EqualDegree
import RealRooted.BalancedArrays.Closure
import RealRooted.Linear
import RealRooted.PFPolynomial.PreserverClosure
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# The weak interval cone for diagonal steps

We prove sufficiency in the closed-interval classification of RealRooted issue #2669: for
`|b| ≤ d` and `0 ≤ k ≤ 1`, the pair `T = (X² - 1) ∂ + (d + k) X - (b - k)`,
`R = (X² - 1) ∂ + d X - b` maps every positive-leading pair `F ≪ E` with roots in `[-1, 1]`
to a zero-aware interlacing pair `Interl (T F) (R E)`. Equal and successor degrees, common,
repeated and endpoint roots, and constants are allowed. With the necessity theorem
`intervalLinearFactor_shift_of_forall_interl` this gives the classification
`intervalLinearFactor_interl_iff`: `c - d = b - a ∈ [0, 1]`.

The proof moves the merged ordered root list strictly into `(-1, 1)` by
`aᵢ ↦ (1 - δ) aᵢ + δ i / (i + 1)`, keeping degrees and leading coefficients, raises both
endpoint weights by `δ`, applies the strict theorem
`intervalLinearFactor_strictInterl_of_matched_shift`, and passes to the coefficientwise limit
with `BalancedArrays.strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff`. Constant pairs are
treated directly.
-/

public noncomputable section

open Polynomial Filter Topology

namespace RealRooted.IntervalDifferential

/-! ### Perturbing ordered root lists into the open interval -/

/-- A strictly increasing grid in `[0, 1)`, indexed by merged root positions. -/
private def rootGrid (p : ℕ) : ℝ := p / (p + 1)

private theorem rootGrid_nonneg (p : ℕ) : 0 ≤ rootGrid p := by
  unfold rootGrid
  positivity

private theorem rootGrid_lt_one (p : ℕ) : rootGrid p < 1 := by
  unfold rootGrid
  rw [div_lt_one (by positivity)]
  linarith

private theorem rootGrid_strictMono : StrictMono rootGrid := by
  intro p q hpq
  unfold rootGrid
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (p : ℝ) < q := by exact_mod_cast hpq
  nlinarith

/-- Move the root `x` a fraction `δ` toward the grid point of merged position `p`. -/
private def perturbRoot (δ x : ℝ) (p : ℕ) : ℝ := (1 - δ) * x + δ * rootGrid p

private theorem perturbRoot_lt {δ x y : ℝ} {p q : ℕ} (hδ : 0 < δ ∧ δ < 1) (hxy : x ≤ y)
    (hpq : p < q) : perturbRoot δ x p < perturbRoot δ y q := by
  unfold perturbRoot
  nlinarith [rootGrid_strictMono hpq, mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ 1 - δ)]

private theorem perturbRoot_mem {δ x : ℝ} (p : ℕ) (hδ : 0 < δ ∧ δ < 1)
    (hx : -1 ≤ x ∧ x ≤ 1) : -1 < perturbRoot δ x p ∧ perturbRoot δ x p < 1 := by
  unfold perturbRoot
  have h₁ := rootGrid_nonneg p
  have h₂ := rootGrid_lt_one p
  have h₃ := mul_le_mul_of_nonneg_left hx.1 (by linarith : 0 ≤ 1 - δ)
  have h₄ := mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ 1 - δ)
  constructor <;> nlinarith

/-- The root list `l` with its `i`-th entry moved toward the grid point of position `pos i`. -/
private def perturbList (δ : ℝ) (l : List ℝ) (pos : ℕ → ℕ) : List ℝ :=
  (List.range l.length).map fun i => perturbRoot δ (l.getD i 0) (pos i)

private theorem perturbList_length (δ : ℝ) (l : List ℝ) (pos : ℕ → ℕ) :
    (perturbList δ l pos).length = l.length := by
  simp [perturbList]

private theorem perturbList_getD {δ : ℝ} {l : List ℝ} {pos : ℕ → ℕ} {i : ℕ}
    (hi : i < l.length) :
    (perturbList δ l pos).getD i 0 = perturbRoot δ (l.getD i 0) (pos i) := by
  simp [perturbList, List.getD_eq_getElem?_getD, hi]

private theorem perturbList_zero (l : List ℝ) (pos : ℕ → ℕ) : perturbList 0 l pos = l := by
  refine List.ext_getElem (by simp [perturbList]) fun i h₁ h₂ => ?_
  simp [perturbList, perturbRoot, List.getElem?_eq_getElem h₂]

private theorem mem_perturbList {δ x : ℝ} {l : List ℝ} {pos : ℕ → ℕ}
    (hx : x ∈ perturbList δ l pos) :
    ∃ i < l.length, x = perturbRoot δ (l.getD i 0) (pos i) := by
  simp only [perturbList, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, hi, rfl⟩

private theorem getD_le_getD_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l.getD i 0 ≤ l.getD j 0 := by
  rcases hij.lt_or_eq with h | rfl
  · rw [List.getD_eq_getElem _ _ (h.trans hj), List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.1 hl i j (h.trans hj) hj h
  · exact le_rfl

private theorem getD_mem_Icc {l : List ℝ} (hl : ∀ x ∈ l, -1 ≤ x ∧ x ≤ 1) {i : ℕ}
    (hi : i < l.length) : -1 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 1 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hl _ (List.getElem_mem hi)

private theorem perturbList_pairwise {δ : ℝ} (hδ : 0 < δ ∧ δ < 1) {l : List ℝ}
    (hl : l.Pairwise (· ≤ ·)) {pos : ℕ → ℕ} (hpos : StrictMono pos) :
    (perturbList δ l pos).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [perturbList_length] at hi hj
  simp only [perturbList, List.getElem_map, List.getElem_range]
  exact (perturbRoot_lt hδ (getD_le_getD_of_pairwise hl hij.le hj) (hpos hij)).le

/-- The polynomial with leading coefficient `a` and roots `perturbList δ l pos`. -/
private def perturbPoly (a δ : ℝ) (l : List ℝ) (pos : ℕ → ℕ) : ℝ[X] :=
  C a * (((perturbList δ l pos : List ℝ) : Multiset ℝ).map fun x => X - C x).prod

private theorem perturbPoly_roots {a : ℝ} (ha : a ≠ 0) (δ : ℝ) (l : List ℝ) (pos : ℕ → ℕ) :
    (perturbPoly a δ l pos).roots = (perturbList δ l pos : Multiset ℝ) := by
  rw [perturbPoly, roots_C_mul _ ha, roots_multiset_prod_X_sub_C]

private theorem perturbPoly_splits (a δ : ℝ) (l : List ℝ) (pos : ℕ → ℕ) :
    (perturbPoly a δ l pos).Splits := by
  refine (Splits.multisetProd fun f hf => ?_).C_mul a
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hf
  exact Splits.X_sub_C x

private theorem perturbPoly_natDegree {a : ℝ} (ha : a ≠ 0) (δ : ℝ) (l : List ℝ)
    (pos : ℕ → ℕ) : (perturbPoly a δ l pos).natDegree = l.length := by
  rw [perturbPoly, natDegree_C_mul ha, natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.coe_card, perturbList_length]

private theorem perturbPoly_hasPosLeadingCoeff {a : ℝ} (ha : 0 < a) (δ : ℝ) (l : List ℝ)
    (pos : ℕ → ℕ) : HasPosLeadingCoeff (perturbPoly a δ l pos) := by
  change 0 < (perturbPoly a δ l pos).leadingCoeff
  rw [perturbPoly, leadingCoeff_mul, leadingCoeff_C,
    (monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x).leadingCoeff, mul_one]
  exact ha

/-- Coefficients of a product of linear factors depend continuously on the roots. -/
private theorem continuous_coeff_prod_X_sub_C (σ : ℕ → ℝ → ℝ)
    (hσ : ∀ i, Continuous (σ i)) (L : List ℕ) (j : ℕ) :
    Continuous fun δ => ((L.map fun i => X - C (σ i δ)).prod).coeff j := by
  induction L generalizing j with
  | nil => exact continuous_const
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases j with _ | j
    · simp only [mul_comm (X - C _), mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero,
        zero_sub]
      exact (ih 0).mul (hσ a).neg
    · simp only [mul_comm (X - C _), coeff_mul_X_sub_C]
      exact (ih j).sub ((ih (j + 1)).mul (hσ a))

private theorem continuous_coeff_perturbPoly (a : ℝ) (l : List ℝ) (pos : ℕ → ℕ) (j : ℕ) :
    Continuous fun δ => (perturbPoly a δ l pos).coeff j := by
  simp only [perturbPoly, coeff_C_mul, perturbList, Multiset.map_coe, Multiset.prod_coe,
    List.map_map, Function.comp_def]
  exact continuous_const.mul (continuous_coeff_prod_X_sub_C
    (fun i δ => perturbRoot δ (l.getD i 0) (pos i)) (fun i => by unfold perturbRoot; fun_prop)
    _ j)

/-- Perturbed interval pairs indexed by `δ ∈ (0, 1)`, with continuous coefficients and the
original pair at `δ = 0`. -/
private def StrictApprox (F E : ℝ[X]) (Fs Es : ℝ → ℝ[X]) : Prop :=
  (∀ δ : ℝ, 0 < δ → δ < 1 →
    StrictInterl (Fs δ) (Es δ) ∧ IsCoprime (Fs δ) (Es δ) ∧
      HasPosLeadingCoeff (Fs δ) ∧ HasPosLeadingCoeff (Es δ) ∧
      (∀ r ∈ (Fs δ).roots, -1 < r ∧ r < 1) ∧ (∀ r ∈ (Es δ).roots, -1 < r ∧ r < 1) ∧
      (Fs δ).natDegree = F.natDegree ∧ (Es δ).natDegree = E.natDegree) ∧
    (∀ j, Continuous fun δ => (Fs δ).coeff j) ∧ (∀ j, Continuous fun δ => (Es δ).coeff j) ∧
    Fs 0 = F ∧ Es 0 = E

/-- The perturbation of two interval root lists along interleaved merged positions is a
strict approximation. -/
private theorem strictApprox_perturbPoly {F E : ℝ[X]} {ss rs : List ℝ}
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hF : F.Splits) (hE : E.Splits)
    (hss : ss.Pairwise (· ≤ ·)) (hrs : rs.Pairwise (· ≤ ·))
    (hssr : (ss : Multiset ℝ) = F.roots) (hrsr : (rs : Multiset ℝ) = E.roots)
    (hFi : ∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) (hEi : ∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1)
    {posF posE : ℕ → ℕ} (hposF : StrictMono posF) (hposE : StrictMono posE)
    (hne : ∀ i j, posF i ≠ posE j)
    (hmerge : ∀ i < ss.length, ∀ j < rs.length,
      (posF i < posE j → ss.getD i 0 ≤ rs.getD j 0) ∧
        (posE j < posF i → rs.getD j 0 ≤ ss.getD i 0))
    (hshape : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ((perturbList δ ss posF).length + 1 = (perturbList δ rs posE).length ∧
          ListInterlaces (perturbList δ ss posF) (perturbList δ rs posE)) ∨
        ((perturbList δ ss posF).length = (perturbList δ rs posE).length ∧
          ListAlternates (perturbList δ ss posF) (perturbList δ rs posE))) :
    StrictApprox F E (fun δ => perturbPoly F.leadingCoeff δ ss posF)
      (fun δ => perturbPoly E.leadingCoeff δ rs posE) := by
  have hssl := hF.length_eq_natDegree_of_coe_eq_roots hssr
  have hrsl := hE.length_eq_natDegree_of_coe_eq_roots hrsr
  have hssI : ∀ x ∈ ss, -1 ≤ x ∧ x ≤ 1 := fun x hx => hFi x (hssr ▸ Multiset.mem_coe.2 hx)
  have hrsI : ∀ x ∈ rs, -1 ≤ x ∧ x ≤ 1 := fun x hx => hEi x (hrsr ▸ Multiset.mem_coe.2 hx)
  refine ⟨fun δ hδ₀ hδ₁ => ?_, continuous_coeff_perturbPoly _ _ _,
    continuous_coeff_perturbPoly _ _ _, ?_, ?_⟩
  · have hδ : 0 < δ ∧ δ < 1 := ⟨hδ₀, hδ₁⟩
    have hFr := perturbPoly_roots hFpos.ne' δ ss posF
    have hEr := perturbPoly_roots hEpos.ne' δ rs posE
    have hFp := perturbPoly_hasPosLeadingCoeff hFpos δ ss posF
    have hEp := perturbPoly_hasPosLeadingCoeff hEpos δ rs posE
    have hroots {l : List ℝ} (hl : ∀ x ∈ l, -1 ≤ x ∧ x ≤ 1) (pos : ℕ → ℕ) :
        ∀ x ∈ perturbList δ l pos, -1 < x ∧ x < 1 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_perturbList hx
      exact perturbRoot_mem _ hδ (getD_mem_Icc hl hi)
    refine ⟨⟨⟨hFp.ne_zero, perturbPoly_splits _ _ _ _⟩, ⟨hEp.ne_zero, perturbPoly_splits _ _ _ _⟩,
      _, _, perturbList_pairwise hδ hss hposF, perturbList_pairwise hδ hrs hposE, hFr.symm,
      hEr.symm, hshape δ hδ₀ hδ₁⟩, ?_, hFp, hEp, ?_, ?_, ?_, ?_⟩
    · refine isCoprime_of_no_common_real_root_of_isRealRooted hFp.ne_zero
        (perturbPoly_splits _ _ _ _) fun x hx hx' => ?_
      rw [← mem_roots hFp.ne_zero, hFr, Multiset.mem_coe] at hx
      rw [← mem_roots hEp.ne_zero, hEr, Multiset.mem_coe] at hx'
      obtain ⟨i, hi, rfl⟩ := mem_perturbList hx
      obtain ⟨j, hj, hij⟩ := mem_perturbList hx'
      rcases lt_or_gt_of_ne (hne i j) with h | h
      · exact (perturbRoot_lt hδ ((hmerge i hi j hj).1 h) h).ne hij
      · exact (perturbRoot_lt hδ ((hmerge i hi j hj).2 h) h).ne' hij
    · intro r hr
      rw [hFr, Multiset.mem_coe] at hr
      exact hroots hssI posF r hr
    · intro r hr
      rw [hEr, Multiset.mem_coe] at hr
      exact hroots hrsI posE r hr
    · rw [perturbPoly_natDegree hFpos.ne', hssl]
    · rw [perturbPoly_natDegree hEpos.ne', hrsl]
  · change perturbPoly _ 0 ss posF = F
    rw [perturbPoly, perturbList_zero, hssr]
    exact hF.eq_prod_roots.symm
  · change perturbPoly _ 0 rs posE = E
    rw [perturbPoly, perturbList_zero, hrsr]
    exact hE.eq_prod_roots.symm

/-- **Density of strict pairs.** Every positive-leading pair `F ≪ E` with roots in `[-1, 1]`
is a limit of coprime pairs of the same degrees with roots in `(-1, 1)`. -/
private theorem exists_strictApprox {F E : ℝ[X]} (hFE : StrictInterl F E)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) (hEi : ∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) :
    ∃ Fs Es : ℝ → ℝ[X], StrictApprox F E Fs Es := by
  obtain ⟨⟨-, hF⟩, ⟨-, hE⟩, ss, rs, hss, hrs, hssr, hrsr, hshape⟩ := hFE
  rcases hshape with ⟨hlen, hint⟩ | ⟨hlen, halt⟩
  · obtain ⟨h₁, h₂⟩ := listInterlaces_getD_bounds ss rs hint hlen
    refine ⟨_, _, strictApprox_perturbPoly (posF := fun i => 2 * i + 1) (posE := fun j => 2 * j)
      hFpos hEpos hF hE hss hrs hssr hrsr hFi hEi (fun _ _ h => by lia) (fun _ _ h => by lia)
      (fun _ _ => by lia) (fun i hi j hj => ⟨fun h => ?_, fun h => ?_⟩)
      (fun δ hδ₀ hδ₁ => Or.inl ⟨by rw [perturbList_length, perturbList_length, hlen], ?_⟩)⟩
    · exact (h₂ i hi).trans (getD_le_getD_of_pairwise hrs (by lia) hj)
    · exact (getD_le_getD_of_pairwise hrs (by lia) (by lia)).trans (h₁ i hi)
    · refine listInterlaces_of_getD_bounds _ _
        (by rw [perturbList_length, perturbList_length, hlen]) (fun i hi => ?_) (fun i hi => ?_)
      · rw [perturbList_length] at hi
        rw [perturbList_getD hi, perturbList_getD (by lia)]
        exact (perturbRoot_lt ⟨hδ₀, hδ₁⟩ (h₁ i hi) (by lia)).le
      · rw [perturbList_length] at hi
        rw [perturbList_getD hi, perturbList_getD (by lia)]
        exact (perturbRoot_lt ⟨hδ₀, hδ₁⟩ (h₂ i hi) (by lia)).le
  · obtain ⟨h₁, h₂⟩ := listAlternates_getD_bounds ss rs halt hlen
    refine ⟨_, _, strictApprox_perturbPoly (posF := fun i => 2 * i) (posE := fun j => 2 * j + 1)
      hFpos hEpos hF hE hss hrs hssr hrsr hFi hEi (fun _ _ h => by lia) (fun _ _ h => by lia)
      (fun _ _ => by lia) (fun i hi j hj => ⟨fun h => ?_, fun h => ?_⟩)
      (fun δ hδ₀ hδ₁ => Or.inr ⟨by rw [perturbList_length, perturbList_length, hlen], ?_⟩)⟩
    · exact (h₁ i hi).trans (getD_le_getD_of_pairwise hrs (by lia) hj)
    · exact (h₂ j (by lia)).trans (getD_le_getD_of_pairwise hss (by lia) hi)
    · refine listAlternates_of_getD_bounds _ _
        (by rw [perturbList_length, perturbList_length, hlen]) (fun i hi => ?_) (fun i hi => ?_)
      · rw [perturbList_length] at hi
        rw [perturbList_getD hi, perturbList_getD (by lia)]
        exact (perturbRoot_lt ⟨hδ₀, hδ₁⟩ (h₁ i hi) (by lia)).le
      · rw [perturbList_length] at hi
        rw [perturbList_getD (by lia), perturbList_getD hi]
        exact (perturbRoot_lt ⟨hδ₀, hδ₁⟩ (h₂ i hi) (by lia)).le

/-! ### Closure -/

/-- Increasing the endpoint weight by `δ` adds `δ X G`. -/
private theorem intervalLinearFactor_add_weight (c δ a : ℝ) (G : ℝ[X]) :
    intervalLinearFactor (c + δ) a G = intervalLinearFactor c a G + C δ * (X * G) := by
  simp only [intervalLinearFactor, intervalOperator_apply, C_add]
  ring

/-- Linear insertion is the linear map `intervalOperator c - a • id`. -/
private theorem intervalLinearFactor_eq_linearMap (c a : ℝ) (G : ℝ[X]) :
    intervalLinearFactor c a G = (intervalOperator c - a • LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) G := by
  simp [intervalLinearFactor, smul_eq_C_mul]

/-- Coefficientwise convergence passes through a linear insertion whose endpoint weight
converges. -/
private theorem tendsto_coeff_intervalLinearFactor (c a : ℝ) {G : ℕ → ℝ[X]} {G₀ : ℝ[X]}
    {N : ℕ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hdeg : ∀ i, (G i).natDegree ≤ N)
    (hG : ∀ j, Tendsto (fun i => (G i).coeff j) atTop (𝓝 (G₀.coeff j))) (j : ℕ) :
    Tendsto (fun i => (intervalLinearFactor (c + δ i) a (G i)).coeff j) atTop
      (𝓝 ((intervalLinearFactor c a G₀).coeff j)) := by
  have h₁ := tendsto_coeff_linearMap_apply_of_coeff_tendsto
    (intervalOperator c - a • LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]) hdeg hG j
  have h₂ := tendsto_coeff_linearMap_apply_of_coeff_tendsto (LinearMap.mulLeft ℝ X) hdeg hG j
  have h₃ := h₁.add (hδ.mul h₂)
  rw [zero_mul, add_zero, ← intervalLinearFactor_eq_linearMap] at h₃
  refine h₃.congr fun i => ?_
  rw [intervalLinearFactor_add_weight, coeff_add, coeff_C_mul, intervalLinearFactor_eq_linearMap]
  rfl

/-- A constant input gives an explicit linear output. -/
private theorem intervalLinearFactor_C (c a α : ℝ) (hc : c ≠ 0) :
    intervalLinearFactor c a (C α) = C (α * c) * (X + C (-(a / c))) := by
  have h : C (α * c) * C (-(a / c)) = -(C a * C α) := by
    rw [← C_mul, show α * c * -(a / c) = -(a * α) by field_simp, C_neg, C_mul]
  simp only [intervalLinearFactor, intervalOperator_apply, derivative_C, mul_zero, zero_add]
  rw [mul_add, h, C_mul]
  ring

/-- The weak-cone conclusion for two positive constants. -/
private theorem interl_of_matched_shift_const (d b k : ℝ) {F E : ℝ[X]} (hb : |b| ≤ d)
    (hk : 0 ≤ k) (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hF : F.natDegree = 0) (hE : E.natDegree = 0) :
    Interl (intervalLinearFactor (d + k) (b - k) F) (intervalLinearFactor d b E) := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have hF' : F = C F.leadingCoeff := by
    rw [leadingCoeff, hF]
    exact eq_C_of_natDegree_eq_zero hF
  have hE' : E = C E.leadingCoeff := by
    rw [leadingCoeff, hE]
    exact eq_C_of_natDegree_eq_zero hE
  rcases (show 0 ≤ d by linarith).eq_or_lt with hd | hd
  · refine Or.inr (Or.inl ?_)
    rw [hE', ← hd, show b = 0 by linarith]
    simp [intervalLinearFactor]
  · refine Or.inr (Or.inr ?_)
    rw [hF', hE', intervalLinearFactor_C _ _ _ (by linarith),
      intervalLinearFactor_C _ _ _ hd.ne']
    refine ((StrictInterl.X_add_C_iff.2 ?_).C_mul_left
      (mul_pos hFpos (by linarith)).ne').C_mul_right (mul_pos hEpos hd).ne'
    rw [neg_le_neg_iff, div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_nonneg hk (show 0 ≤ b + d by linarith)]

/-- **Weak-cone sufficiency.** For `|b| ≤ d` and `0 ≤ k ≤ 1`, the diagonal pair
`T = (X² - 1) ∂ + (d + k) X - (b - k)` and `R = (X² - 1) ∂ + d X - b`, so that
`T - R = k (X + 1)`, maps every positive-leading pair `F ≪ E` with roots in `[-1, 1]` to a
zero-aware interlacing pair. Equal and successor degrees, common, repeated and endpoint roots
and constant inputs are all allowed (RealRooted issue #2669, closed-interval extension).

The proof perturbs the merged root list into `(-1, 1)`, raises both endpoint weights, applies
`intervalLinearFactor_strictInterl_of_matched_shift`, and passes to the coefficientwise
limit. -/
theorem intervalLinearFactor_interl_of_matched_shift (d b k : ℝ) {F E : ℝ[X]}
    (hb : |b| ≤ d) (hk : 0 ≤ k ∧ k ≤ 1) (hFE : StrictInterl F E)
    (hFpos : HasPosLeadingCoeff F) (hEpos : HasPosLeadingCoeff E)
    (hFi : ∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) (hEi : ∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) :
    Interl (intervalLinearFactor (d + k) (b - k) F) (intervalLinearFactor d b E) := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have hdegs := hFE.natDegree_eq_or_eq_succ
  by_cases hm : E.natDegree = 0
  · exact interl_of_matched_shift_const d b k hb hk.1 hFpos hEpos (by lia) hm
  by_cases htop : 0 < (F.natDegree : ℝ) + (d + k)
  swap
  · left
    have hn : F.natDegree = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ F.natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      exact htop (by linarith)
    rw [hn, Nat.cast_zero] at htop
    rw [eq_C_of_natDegree_eq_zero hn, show d = 0 by linarith, show k = 0 by linarith,
      show b = 0 by linarith]
    simp [intervalLinearFactor]
  have hEtop : 0 < (E.natDegree : ℝ) + d := by
    have : (1 : ℝ) ≤ E.natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    linarith
  obtain ⟨Fs, Es, hgood, hFc, hEc, hF0, hE0⟩ := exists_strictApprox hFE hFpos hEpos hFi hEi
  set δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 2) with hδdef
  have hδ (i : ℕ) : 0 < δ i ∧ δ i < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [hδdef, div_lt_one (by positivity)]
    have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hconv {P : ℝ → ℝ[X]} {P₀ : ℝ[X]} (hc : ∀ j, Continuous fun δ => (P δ).coeff j)
      (h0 : P 0 = P₀) (j : ℕ) :
      Tendsto (fun i => (P (δ i)).coeff j) atTop (𝓝 (P₀.coeff j)) := by
    have := ((hc j).tendsto 0).comp hδlim
    simp only [Function.comp_def, h0] at this
    exact this
  have hFdeg (i : ℕ) : (Fs (δ i)).natDegree ≤ F.natDegree :=
    (hgood _ (hδ i).1 (hδ i).2).2.2.2.2.2.2.1.le
  have hEdeg (i : ℕ) : (Es (δ i)).natDegree ≤ E.natDegree :=
    (hgood _ (hδ i).1 (hδ i).2).2.2.2.2.2.2.2.le
  have hp := tendsto_coeff_intervalLinearFactor (d + k) (b - k) hδlim hFdeg (hconv hFc hF0)
  have hq := tendsto_coeff_intervalLinearFactor d b hδlim hEdeg (hconv hEc hE0)
  have hstrict (i : ℕ) : StrictInterl (intervalLinearFactor (d + k + δ i) (b - k) (Fs (δ i)))
      (intervalLinearFactor (d + δ i) b (Es (δ i))) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, h₈⟩ := hgood _ (hδ i).1 (hδ i).2
    have hδi := (hδ i).1
    have := (intervalLinearFactor_strictInterl_of_matched_shift (d + δ i) b k
      (abs_lt.2 ⟨by linarith, by linarith⟩) hk h₁ h₂ (by rw [h₈]; exact hm) h₃ h₄ h₅ h₆).1
    rwa [show d + δ i + k = d + k + δ i by ring] at this
  refine Or.inr (Or.inr (BalancedArrays.strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff
    (N := E.natDegree + 1) (fun i => ?_) (fun i => ?_) hp hq (Eventually.of_forall hstrict)
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
    (intervalLinearFactor_hasPosLeadingCoeff_of_pos _ _ hFpos htop)
    (intervalLinearFactor_hasPosLeadingCoeff_of_pos _ _ hEpos hEtop) ?_))
  · have hδi := (hδ i).1
    rw [intervalLinearFactor_natDegree _ _ _ (by linarith)
      (hgood _ (hδ i).1 (hδ i).2).2.2.1.ne_zero]
    rcases hdegs with h | h <;> linarith [hFdeg i]
  · have hδi := (hδ i).1
    rw [intervalLinearFactor_natDegree _ _ _ (by linarith)
      (hgood _ (hδ i).1 (hδ i).2).2.2.2.1.ne_zero]
    linarith [hEdeg i]
  · have hδi := (hδ i).1
    exact intervalLinearFactor_hasPosLeadingCoeff _ _ (by linarith)
      (hgood _ (hδ i).1 (hδ i).2).2.2.1
  · have hδi := (hδ i).1
    exact intervalLinearFactor_hasPosLeadingCoeff _ _ (by linarith)
      (hgood _ (hδ i).1 (hδ i).2).2.2.2.1
  · rw [(intervalLinearFactor_natDegree_leadingCoeff_of_pos _ _ hFpos.ne_zero htop).1,
      (intervalLinearFactor_natDegree_leadingCoeff_of_pos _ _ hEpos.ne_zero hEtop).1]
    rcases hdegs with h | h
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)

/-- **The weak interval cone (RealRooted issue #2669).** For `c ≥ |a|` and `d ≥ |b|`, the
diagonal pair `T = (X² - 1) ∂ + c X - a`, `R = (X² - 1) ∂ + d X - b` maps every
positive-leading pair `F ≪ E` with roots in `[-1, 1]` (equal or successor degree) to a
zero-aware interlacing pair if and only if `T - R = k (X + 1)` with `0 ≤ k ≤ 1`, that is,
`c - d = b - a ∈ [0, 1]`. -/
theorem intervalLinearFactor_interl_iff (c a d b : ℝ) (ha : |a| ≤ c) (hb : |b| ≤ d) :
    (∀ F E : ℝ[X], HasPosLeadingCoeff F → HasPosLeadingCoeff E → StrictInterl F E →
      (∀ r ∈ F.roots, -1 ≤ r ∧ r ≤ 1) → (∀ r ∈ E.roots, -1 ≤ r ∧ r ≤ 1) →
      Interl (intervalLinearFactor c a F) (intervalLinearFactor d b E)) ↔
      c - d = b - a ∧ 0 ≤ c - d ∧ c - d ≤ 1 := by
  refine ⟨intervalLinearFactor_shift_of_forall_interl c a d b ((abs_nonneg a).trans ha)
    ((abs_nonneg b).trans hb), fun ⟨h₁, h₂, h₃⟩ F E hFpos hEpos hFE hFi hEi => ?_⟩
  have := intervalLinearFactor_interl_of_matched_shift d b (c - d) hb ⟨h₂, h₃⟩ hFE hFpos
    hEpos hFi hEi
  rwa [show d + (c - d) = c by ring, show b - (c - d) = a by linarith] at this

end RealRooted.IntervalDifferential
