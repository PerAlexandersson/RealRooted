module

public import RealRooted.PositiveInverseAverage.Measure
public import RealRooted.PositiveInverseAverage.BasisRows
public import RealRooted.PositiveInverseAverage.LocalEdge
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Root location and interlacing for general measures

Issue #2681 (remaining item 1) asks for the finitely supported results of
`PositiveInverseAverage/{Finite,Preservation,Interlacing,BasisRows,LocalEdge}` for general
compactly supported probability measures `μ`. We reduce to the finite case by moment matching.

* `exists_discrete_moments_eq` (Tchakaloff's theorem in Carathéodory form): a probability
  measure on `[a,b]` has the same moments up to order `n` as a probability measure on `[a,b]`
  with at most `n + 2` atoms. The moment vector `∫ (s, s², …, sⁿ) dμ` lies in the convex hull
  of the moment curve over `[a,b]`, which is compact by Carathéodory's theorem.
* `measureInverse_eq_inverse`, `measureTransform_eq_transform`: on polynomials of degree at
  most `n`, `A_μ⁻¹` and `T_μ` coincide with the finite inverse average and transform of any
  atomic measure with the same moments up to order `n`.

Consequently, for a probability measure `μ` on `[0,h]`:

* `measureInverse_roots`: root location of `A_μ⁻¹ S` (support `[a,b]`, gaps `≥ b - a`);
* `isPFPolynomial_measureInverse`, `isPFPolynomial_measureTransform`: PF preservation;
* `strictInterl_measureTransform`, `interl_measureTransform`: directed weak PF interlacing;
* `interl_measureInverse_shift`, `strictInterl_measureTransform_X_add_C_mul`: the local edges;
* `strictInterl_measureTransform_X_pow`: consecutive basis rows interlace;
* `roots_measureTransform_X_pow`, `no_common_root_measureTransform_X_pow`: if `μ` is not a point
  mass, the basis rows have one simple root in each grid interval and consecutive rows have no
  common root;
* `measureTransform_X_pow_dirac`, `not_pointMass_iff_no_common_root`: this is sharp.
-/

public section

noncomputable section

open Polynomial Finset MeasureTheory

namespace RealRooted.PositiveInverseAverage

/-! ### Carathéodory: convex hulls of compact sets are closed -/

section Caratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem extend_cases {ι κ : Type*} {e : ι ↪ κ} {α : Type*} (f : ι → α) (g : κ → α)
    (P : α → Prop) (hf : ∀ i, P (f i)) (hg : ∀ j, P (g j)) (j : κ) :
    P (Function.extend e f g j) := by
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [e.injective.extend_apply]
    exact hf i
  · rw [Function.extend_apply' _ _ _ hj]
    exact hg j

private theorem isCompact_simplex (N : ℕ) :
    IsCompact {w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  have hsub : {w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ⊆ Set.Icc 0 1 :=
    fun w hw => ⟨fun i => hw.1 i,
      fun i => (single_le_sum (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Carathéodory: every point of the convex hull of `K` is a convex combination of `N` points
of `K`, for every `N > dim E`. -/
private theorem convexHull_subset_image {K : Set E} {N : ℕ}
    (hN : Module.finrank ℝ E + 1 ≤ N) :
    convexHull ℝ K ⊆ (fun wz : (Fin N → ℝ) × (Fin N → E) => ∑ i, wz.1 i • wz.2 i) ''
      ({w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ Set.univ.pi fun _ => K) := by
  classical
  intro x hx
  obtain ⟨ι, _, z, w, hzK, hz, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact hz.card_le_finrank_succ.trans ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hw1
  have hzero : ∀ j ∉ Set.range e, Function.extend e w 0 j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ (by simpa using hj)
  refine ⟨(Function.extend e w 0, Function.extend e z fun _ => z i₀),
    ⟨⟨fun j => extend_cases w 0 (0 ≤ ·) (fun i => (hw i).le) (fun _ => le_rfl) j, ?_⟩,
      fun j _ => extend_cases z _ (· ∈ K) (fun i => hzK ⟨i, rfl⟩) (fun _ => hzK ⟨i₀, rfl⟩) j⟩,
    ?_⟩
  · rw [← hw1]
    exact (Fintype.sum_of_injective e e.injective w _ hzero
      fun i => (e.injective.extend_apply w 0 i).symm).symm
  · rw [← hx]
    refine (Fintype.sum_of_injective e e.injective (fun i => w i • z i) _ (fun j hj => ?_)
      fun i => ?_).symm
    · simp only [hzero j hj, zero_smul]
    · simp only [e.injective.extend_apply]

/-- In a finite-dimensional space, the convex hull of a compact set is closed. -/
private theorem isClosed_convexHull_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsClosed (convexHull ℝ K) := by
  have hN := le_refl (Module.finrank ℝ E + 1)
  have himage := subset_antisymm (convexHull_subset_image (K := K) hN) (by
    rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
      fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i)))
  rw [himage]
  refine (((isCompact_simplex _).prod (isCompact_univ_pi fun _ => hK)).image ?_).isClosed
  fun_prop

end Caratheodory

/-! ### Moment matching -/

/-- **Finite moment matching** (Tchakaloff's theorem, Carathéodory form). A probability
measure on `[a,b]` has the same moments up to order `n` as a probability measure on `[a,b]`
with at most `n + 2` atoms. -/
theorem exists_discrete_moments_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc a b) (n : ℕ) :
    ∃ w t : Fin (n + 2) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, t i ∈ Set.Icc a b) ∧
      ∀ k ≤ n, ∫ s, s ^ k ∂μ = ∑ i, w i * t i ^ k := by
  let φ : ℝ → Fin (n + 1) → ℝ := fun s k => s ^ (k : ℕ)
  have hφ : Continuous φ := continuous_pi fun k => continuous_pow _
  have hmom := hasMoments_of_ae_mem_Icc hμ
  have hint : ∀ k, Integrable (fun s => φ s k) μ := fun k => hmom k
  have hmem : ∫ s, φ s ∂μ ∈ convexHull ℝ (φ '' Set.Icc a b) :=
    (convex_convexHull ℝ _).integral_mem
      (isClosed_convexHull_of_isCompact (isCompact_Icc.image hφ))
      (hμ.mono fun s hs => subset_convexHull ℝ _ (Set.mem_image_of_mem φ hs))
      (Integrable.of_eval hint)
  obtain ⟨⟨w, z⟩, ⟨hw, hz⟩, hwz⟩ := convexHull_subset_image
    (by rw [Module.finrank_fin_fun] : Module.finrank ℝ (Fin (n + 1) → ℝ) + 1 ≤ n + 2) hmem
  choose t ht hφt using fun i => hz i (Set.mem_univ i)
  have hzt : ∀ i, z i = fun j : Fin (n + 1) => t i ^ (j : ℕ) := fun i => (hφt i).symm
  refine ⟨w, t, hw.1, hw.2, ht, fun k hk => ?_⟩
  have hk' := congrFun hwz ⟨k, Nat.lt_succ_of_le hk⟩
  rw [eval_integral hint] at hk'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzt, φ] at hk'
  exact hk'.symm

variable {μ : Measure ℝ}

section Transfer

variable {ι : Type*} [Fintype ι] {w t : ι → ℝ} {n : ℕ}

private theorem integral_eval_eq_sum (hμ : HasMoments μ)
    (hmom : ∀ k ≤ n, ∫ s, s ^ k ∂μ = ∑ i, w i * t i ^ k) {r : ℝ[X]} (hr : r.natDegree ≤ n) :
    ∫ s, r.eval s ∂μ = ∑ i, w i * r.eval (t i) := by
  have hlt : r.natDegree < n + 1 := Nat.lt_succ_of_le hr
  simp_rw [eval_eq_sum_range' hlt]
  rw [integral_finsetSum _ fun k _ => (hμ k).const_mul _]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, hmom k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Matching moments up to order `n` give the same average on polynomials of degree `≤ n`. -/
theorem measureAverage_eq_average (hμ : HasMoments μ)
    (hmom : ∀ k ≤ n, ∫ s, s ^ k ∂μ = ∑ i, w i * t i ^ k) {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    measureAverage μ q = average w t q := by
  refine Polynomial.funext fun x => ?_
  have hr : ((taylor x q).comp (-X)).natDegree ≤ n := by
    rwa [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_taylor]
  have := integral_eval_eq_sum hμ hmom hr
  simp only [eval_comp, eval_neg, eval_X, taylor_eval, neg_add_eq_sub] at this
  rw [eval_measureAverage hμ, eval_average, this]

/-- Matching moments up to order `n` give the same inverse average on polynomials of degree
`≤ n`. -/
theorem measureInverse_eq_inverse [IsProbabilityMeasure μ] (hμ : HasMoments μ)
    (hsum : ∑ i, w i = 1) (hmom : ∀ k ≤ n, ∫ s, s ^ k ∂μ = ∑ i, w i * t i ^ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) : measureInverse μ p = inverse w t hsum p := by
  apply measureAverage_injective (μ := μ)
  rw [measureAverage_measureInverse,
    measureAverage_eq_average hμ hmom ((natDegree_inverse w t hsum p).trans_le hp),
    average_inverse]

/-- Matching moments up to order `n` give the same transform on polynomials of degree `≤ n`. -/
theorem measureTransform_eq_transform [IsProbabilityMeasure μ] (hμ : HasMoments μ)
    (hsum : ∑ i, w i = 1) (hmom : ∀ k ≤ n, ∫ s, s ^ k ∂μ = ∑ i, w i * t i ^ k) (h : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) : measureTransform μ h p = transform w t hsum h p := by
  have hG := natDegree_transform w t hsum h p
  change (inverse w t hsum (basisTransform (risingFactorialPolynomial h) p)).natDegree = _ at hG
  rw [natDegree_inverse] at hG
  exact measureInverse_eq_inverse hμ hsum hmom (hG.trans_le hp)

/-- With moments matching up to order `n ≥ 2`, the atomic measure is nonconcentrated exactly
when `μ` is not a point mass. -/
theorem nonconcentrated_iff_of_moments_eq (hμ : HasMoments μ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hn : 2 ≤ n)
    (hmom : ∀ k ≤ n, ∫ s, s ^ k ∂μ = ∑ i, w i * t i ^ k) :
    Nonconcentrated w t ↔ ¬ ∃ c, ∀ᵐ s ∂μ, s = c := by
  have hsq : ∀ c : ℝ, ∫ s, (c - s) ^ 2 ∂μ = ∑ i, w i * (c - t i) ^ 2 := fun c => by
    have hd : ((C c - X) ^ 2).natDegree ≤ n := by
      refine le_trans ?_ hn
      compute_degree
    simpa using integral_eval_eq_sum hμ hmom hd
  constructor
  · rintro hnc ⟨c, hc⟩
    have h0 : ∫ s, (c - s) ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae (hc.mono fun s hs => by simp [hs])
    have hpos := hnc.sum_sq_pos hw c 0
    simp only [sub_zero] at hpos
    linarith [hsq c]
  · intro hnot
    by_contra hnc
    obtain ⟨c, hc⟩ := exists_support_eq_of_not_nonconcentrated hw hsum hnc
    refine hnot ⟨c, ?_⟩
    have h0 : ∫ s, (c - s) ^ 2 ∂μ = 0 := by
      rw [hsq c]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : w i = 0
      · rw [hi, zero_mul]
      · rw [hc i hi, sub_self]
        ring
    have hint := hμ.integrable_eval ((C c - X) ^ 2)
    simp only [eval_pow, eval_sub, eval_C, eval_X] at hint
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (c - s)) hint).mp h0]
      with s hs
    have hs' : (c - s) ^ 2 = 0 := hs
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hs']

end Transfer

/-- A probability measure on `[a,b]` agrees, on polynomials of degree `≤ n`, with an atomic
probability measure on `[a,b]`, which is nonconcentrated if `n ≥ 2` and `μ` is not a point
mass. -/
private theorem exists_discrete_eq [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc a b) (n : ℕ) :
    ∃ (w t : Fin (n + 2) → ℝ) (hsum : ∑ i, w i = 1), (∀ i, 0 ≤ w i) ∧
      (∀ i, t i ∈ Set.Icc a b) ∧
      (∀ p : ℝ[X], p.natDegree ≤ n → measureInverse μ p = inverse w t hsum p) ∧
      (∀ (h : ℝ) (p : ℝ[X]), p.natDegree ≤ n →
        measureTransform μ h p = transform w t hsum h p) ∧
      (2 ≤ n → (Nonconcentrated w t ↔ ¬ ∃ c, ∀ᵐ s ∂μ, s = c)) := by
  obtain ⟨w, t, hw, hsum, ht, hmom⟩ := exists_discrete_moments_eq μ hμ n
  have hM := hasMoments_of_ae_mem_Icc hμ
  exact ⟨w, t, hsum, hw, ht, fun _ hp => measureInverse_eq_inverse hM hsum hmom hp,
    fun h _ hp => measureTransform_eq_transform hM hsum hmom h hp,
    fun hn => nonconcentrated_iff_of_moments_eq hM hw hsum hn hmom⟩

/-! ### Root location and PF preservation -/

variable [IsProbabilityMeasure μ]

/-- **Root location.** For a probability measure on `[a,b]` and input roots with consecutive
gaps at least `b - a`, `A_μ⁻¹ p` splits with one root, counted with multiplicity, in each
`[r i - b, r i - a]`. -/
theorem measureInverse_roots {a b : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc a b) {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree = n) (r : Fin n → ℝ) (hr : univ.val.map r = p.roots)
    (hmono : Monotone r) (hgap : ∀ i j, i < j → r i - a ≤ r j - b) :
    (measureInverse μ p).Splits ∧
      ∃ z : Fin n → ℝ, Monotone z ∧ univ.val.map z = (measureInverse μ p).roots ∧
        ∀ i, z i ∈ Set.Icc (r i - b) (r i - a) := by
  obtain ⟨w, t, hsum, hw, ht, hinv, -, -⟩ := exists_discrete_eq hμ n
  rw [hinv p hdegree.le]
  exact inverse_roots hw hsum ht hp hdegree r hr hmono hgap

/-- `A_μ⁻¹` preserves PF polynomials of mesh at least `h`. -/
theorem isPFPolynomial_measureInverse {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hmesh : p.MeshGE h) :
    IsPFPolynomial (measureInverse μ p) := by
  obtain ⟨w, t, hsum, hw, ht, hinv, -, -⟩ := exists_discrete_eq hμ p.natDegree
  rw [hinv p le_rfl]
  exact isPFPolynomial_inverse hw hsum ht hh hp hmesh

/-- **PF preservation.** `T_μ` preserves PF polynomials. -/
theorem isPFPolynomial_measureTransform {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    {p : ℝ[X]} (hp : IsPFPolynomial p) : IsPFPolynomial (measureTransform μ h p) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, -⟩ := exists_discrete_eq hμ p.natDegree
  rw [htr h p le_rfl]
  exact isPFPolynomial_transform hw hsum ht hh hp

/-! ### Interlacing -/

/-- **Directed PF interlacing.** `T_μ` preserves `StrictInterl` between PF polynomials. -/
theorem strictInterl_measureTransform {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    {f g : ℝ[X]} (hfg : StrictInterl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) :
    StrictInterl (measureTransform μ h f) (measureTransform μ h g) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, -⟩ := exists_discrete_eq hμ (max f.natDegree g.natDegree)
  rw [htr h f (le_max_left _ _), htr h g (le_max_right _ _)]
  exact strictInterl_transform hw hsum ht hh hfg hf hg

/-- **Zero-aware PF interlacing.** `T_μ` preserves `Interl` between PF polynomials. -/
theorem interl_measureTransform {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    {f g : ℝ[X]} (hfg : Interl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) :
    Interl (measureTransform μ h f) (measureTransform μ h g) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, -⟩ := exists_discrete_eq hμ (max f.natDegree g.natDegree)
  rw [htr h f (le_max_left _ _), htr h g (le_max_right _ _)]
  exact interl_transform hw hsum ht hh hfg hf hg

private theorem natDegree_X_mul_comp_le (S : ℝ[X]) (h : ℝ) :
    (X * S.comp (X + C h)).natDegree ≤ S.natDegree + 1 :=
  natDegree_mul_le.trans (by rw [natDegree_X, natDegree_comp, natDegree_X_add_C]; lia)

/-- **The local edge** `A_μ⁻¹ S ≼ A_μ⁻¹ (x S(x + h))` for nonzero mesh-`h` PF inputs. -/
theorem strictInterl_measureInverse_shift {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h)
    (hh : 0 < h) {S : ℝ[X]} (hS : IsPFPolynomial S) (hmesh : S.MeshGE h) (hS0 : S ≠ 0) :
    StrictInterl (measureInverse μ S) (measureInverse μ (X * S.comp (X + C h))) := by
  obtain ⟨w, t, hsum, hw, ht, hinv, -, -⟩ := exists_discrete_eq hμ (S.natDegree + 1)
  rw [hinv S (Nat.le_succ _), hinv _ (natDegree_X_mul_comp_le S h)]
  exact strictInterl_inverse_shift hw hsum ht hh hS hmesh hS0

/-- **The zero-aware local edge** `A_μ⁻¹ S ≼ A_μ⁻¹ (x S(x + h))` for mesh-`h` PF inputs. -/
theorem interl_measureInverse_shift {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    {S : ℝ[X]} (hS : IsPFPolynomial S) (hmesh : S.MeshGE h) :
    Interl (measureInverse μ S) (measureInverse μ (X * S.comp (X + C h))) := by
  obtain ⟨w, t, hsum, hw, ht, hinv, -, -⟩ := exists_discrete_eq hμ (S.natDegree + 1)
  rw [hinv S (Nat.le_succ _), hinv _ (natDegree_X_mul_comp_le S h)]
  exact interl_inverse_shift hw hsum ht hh hS hmesh

/-- **Linear-factor edges** `T_μ f ≼ T_μ((x + r) f)` for nonzero PF `f` and every real `r`. -/
theorem strictInterl_measureTransform_X_add_C_mul {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h)
    (hh : 0 < h) {f : ℝ[X]} (hf : IsPFPolynomial f) (hf0 : f ≠ 0) (r : ℝ) :
    StrictInterl (measureTransform μ h f) (measureTransform μ h ((X + C r) * f)) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, -⟩ := exists_discrete_eq hμ (f.natDegree + 1)
  have hd : ((X + C r) * f).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (by rw [natDegree_X_add_C]; lia)
  rw [htr h f (Nat.le_succ _), htr h _ hd]
  exact strictInterl_transform_X_add_C_mul hw hsum ht hh hf hf0 r

/-! ### Basis rows -/

/-- Consecutive basis rows `T_μ(Xⁿ)` and `T_μ(Xⁿ⁺¹)` interlace. -/
theorem strictInterl_measureTransform_X_pow {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h)
    (hh : 0 < h) (n : ℕ) :
    StrictInterl (measureTransform μ h (X ^ n)) (measureTransform μ h (X ^ (n + 1))) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, -⟩ := exists_discrete_eq hμ (n + 1)
  rw [htr h _ (by rw [natDegree_X_pow]; lia), htr h _ (by rw [natDegree_X_pow])]
  exact strictInterl_transform_X_pow hw hsum ht hh n

/-- **Sharp strictness of basis rows.** If `μ` is not a point mass, `T_μ(Xⁿ)` has simple
roots, exactly one in each grid interval `(-(j + 1) h, -j h)`, `j < n`. -/
theorem roots_measureTransform_X_pow {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    (hnot : ¬ ∃ c, ∀ᵐ s ∂μ, s = c) (n : ℕ) :
    HasSimpleRoots (measureTransform μ h (X ^ n)) ∧
      ∃ z : Fin n → ℝ, StrictMono z ∧
        univ.val.map z = (measureTransform μ h (X ^ n)).roots ∧
        ∀ i, z i ∈ Set.Ioo (-((n - 1 - i.val : ℕ) : ℝ) * h - h)
          (-((n - 1 - i.val : ℕ) : ℝ) * h) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, hnc⟩ := exists_discrete_eq hμ (n + 2)
  rw [htr h _ (by rw [natDegree_X_pow]; lia)]
  exact roots_transform_X_pow hw hsum ht hh ((hnc (by lia)).mpr hnot) n

/-- **Genuine strictness of consecutive rows.** If `μ` is not a point mass, `T_μ(Xⁿ)` and
`T_μ(Xⁿ⁺¹)` have no common root. -/
theorem no_common_root_measureTransform_X_pow {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h)
    (hh : 0 < h) (hnot : ¬ ∃ c, ∀ᵐ s ∂μ, s = c) (n : ℕ) (x : ℝ) :
    ¬ ((measureTransform μ h (X ^ n)).IsRoot x ∧
      (measureTransform μ h (X ^ (n + 1))).IsRoot x) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, hnc⟩ := exists_discrete_eq hμ (n + 2)
  rw [htr h _ (by rw [natDegree_X_pow]; lia), htr h _ (by rw [natDegree_X_pow]; lia)]
  exact no_common_root_transform_X_pow hw hsum ht hh ((hnc (by lia)).mpr hnot) n x

/-- **Sharpness.** For `n ≥ 1`, consecutive basis rows have no common root exactly when `μ` is
not a point mass. -/
theorem not_pointMass_iff_no_common_root {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (hh : 0 < h)
    {n : ℕ} (hn : n ≠ 0) :
    (¬ ∃ c, ∀ᵐ s ∂μ, s = c) ↔ ∀ x : ℝ,
      ¬ ((measureTransform μ h (X ^ n)).IsRoot x ∧
        (measureTransform μ h (X ^ (n + 1))).IsRoot x) := by
  obtain ⟨w, t, hsum, hw, ht, -, htr, hnc⟩ := exists_discrete_eq hμ (n + 2)
  rw [htr h _ (by rw [natDegree_X_pow]; lia), htr h _ (by rw [natDegree_X_pow]; lia),
    ← hnc (by lia)]
  exact nonconcentrated_iff_no_common_root hw hsum ht hh hn

/-- **Point masses.** For `μ = δ_c`, `T_μ(Xⁿ) = ∏_{j < n} (x + c + j h)`, so consecutive rows
share roots. -/
theorem measureTransform_X_pow_dirac (c h : ℝ) (n : ℕ) :
    measureTransform (Measure.dirac c) h (X ^ n) = ∏ j ∈ range n, (X + C (c + (j : ℝ) * h)) := by
  have hsum : ∑ _i : Fin 1, (1 : ℝ) = 1 := by simp
  have hmom : ∀ k ≤ n, ∫ s, s ^ k ∂Measure.dirac c = ∑ _i : Fin 1, 1 * c ^ k := fun k _ => by
    simp
  rw [measureTransform_eq_transform (fun _ => integrable_dirac eNorm_lt_top) hsum hmom h
    (by rw [natDegree_X_pow])]
  exact transform_X_pow_of_support hsum (fun _ _ => rfl) h n

end RealRooted.PositiveInverseAverage
