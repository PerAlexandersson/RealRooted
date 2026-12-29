module

public import RealRooted.BinomialConvolution
public import RealRooted.BinomialConvolutionAppell
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.RootLocation.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Data.List.TFAE
import RealRooted.BinomialConvolutionDomains
import RealRooted.BinomialConvolutionLinearDomains
import RealRooted.BinomialConvolutionDomainInterlacing
import RealRooted.BinomialConvolutionAppellWindows
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.RootLocation.DerivativeSigns
import RealRooted.FiniteFreeAdditive.LeakeRyderExtremal

/-!
# Invariant intervals for binomial convolution maps

We prove the two invariant-interval statements of RealRooted #2360.

* **Canonical derivative rows.** For `w = A X² + B X + D ≠ 0` with `A ≥ 0` and `θ > 0`,
  let `M_θ` be the canonical derivative sequence map, `W = {w ≤ 0}` and
  `J_θ = {w ≤ Δ / (4 θ)}`. A nonempty closed interval `I` (rays, singletons and the whole
  line included) satisfies `M_θ(I-rooted) ⊆ I-rooted` exactly when `W ⊆ I ⊆ J_θ`
  (`forall_isRealRootedIn_self_iff`). Sufficiency holds for every order-connected set: the
  source theorem gives real roots, and outside `I` the two terms of
  `(x - r) G + (w / θ) G'` have the same sign. Necessity uses the square images at the two
  endpoints, which force `w ≥ 0` there with outward-pointing derivative.
  We also package the existing source and interlacing domains as one list of equivalent
  conditions (`domain_tfae`).
* **Appell row windows.** The sequence map of a finite Appell family whose top row has root
  hull exactly `[L, U]` sends `[A, B]` into `[A', B']` exactly when
  `A' ≤ A + L` and `B + U ≤ B'` (`IsAppellUpTo.forall_basisTransform_Icc_iff`). Thus the
  unscaled map leaves `[A, B]` invariant only when `L ≥ 0 ≥ U`, and the affinely rescaled map
  `p ↦ (T p)(c x + d)`, `c > 0`, leaves it invariant exactly when
  `c A + d ≤ A + L` and `B + U ≤ c B + d`. This is the "further condition/scaling" of the
  issue, and we apply it to the binomial convolution of two Appell families.

Source: unpublished manuscript, RealRooted #2360, exact invariant intervals and the
Appell application.
-/

public section

open Polynomial Set

namespace RealRooted.CanonicalDerivative

/-- The square image is an explicit quadratic. -/
private theorem square_image (θ A B D l : ℝ) :
    derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X ((X - C l) ^ 2) =
      C (1 + θ⁻¹ * A) * X ^ 2 + C (θ⁻¹ * B - 2 * l) * X + C (l ^ 2 + θ⁻¹ * D) := by
  have hw : (C A * X ^ 2 + C B * X + C D : ℝ[X]).coeff 2 = A := by simp
  have hp := pair (C A * X ^ 2 + C B * X + C D) θ l l
  rw [hw, ← pow_two] at hp
  rw [hp]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The square image of a lower endpoint `l` of an invariant set forces `w(l) ≥ 0` and
`w'(l) ≤ 0`. -/
theorem lower_endpoint {θ A B D l : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (h : IsRealRootedIn (Ici l)
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X
        ((X - C l) ^ 2))) :
    0 ≤ A * l ^ 2 + B * l + D ∧ 2 * A * l + B ≤ 0 := by
  have hlc : 0 < 1 + θ⁻¹ * A := by positivity
  rw [square_image] at h
  have h0 := h.negOnePow_mul_eval_iterate_derivative_nonneg 0
  have h1 := h.negOnePow_mul_eval_iterate_derivative_nonneg 1
  rw [natDegree_quadratic hlc.ne', leadingCoeff_quadratic hlc.ne'] at h0 h1
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, derivative_add,
    derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, add_zero] at h0 h1
  have hθi : 0 < θ⁻¹ := inv_pos.mpr hθ
  constructor
  · have he : (-1 : ℝ) ^ (2 + 0) * (1 + θ⁻¹ * A) *
        ((1 + θ⁻¹ * A) * l ^ 2 + (θ⁻¹ * B - 2 * l) * l + (l ^ 2 + θ⁻¹ * D)) =
        ((1 + θ⁻¹ * A) * θ⁻¹) * (A * l ^ 2 + B * l + D) := by ring
    rw [he] at h0
    exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos hlc hθi)
  · have he : (-1 : ℝ) ^ (2 + 1) * (1 + θ⁻¹ * A) *
        ((1 + θ⁻¹ * A) * ((2 : ℕ) : ℝ) * l ^ (2 - 1) + (θ⁻¹ * B - 2 * l)) =
        -(((1 + θ⁻¹ * A) * θ⁻¹) * (2 * A * l + B)) := by
      push_cast
      ring
    rw [he, neg_nonneg] at h1
    exact nonpos_of_mul_nonpos_right h1 (mul_pos hlc hθi)

/-- The square image of an upper endpoint `u` of an invariant set forces `w(u) ≥ 0` and
`w'(u) ≥ 0`. -/
theorem upper_endpoint {θ A B D u : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (h : IsRealRootedIn (Iic u)
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X
        ((X - C u) ^ 2))) :
    0 ≤ A * u ^ 2 + B * u + D ∧ 0 ≤ 2 * A * u + B := by
  have hlc : 0 < 1 + θ⁻¹ * A := by positivity
  rw [square_image] at h
  have h0 := h.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
  have h1 := h.leadingCoeff_mul_eval_iterate_derivative_nonneg 1
  rw [leadingCoeff_quadratic hlc.ne'] at h0 h1
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, derivative_add,
    derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, add_zero] at h0 h1
  have hθi : 0 < θ⁻¹ := inv_pos.mpr hθ
  constructor
  · have he : (1 + θ⁻¹ * A) *
        ((1 + θ⁻¹ * A) * u ^ 2 + (θ⁻¹ * B - 2 * u) * u + (u ^ 2 + θ⁻¹ * D)) =
        ((1 + θ⁻¹ * A) * θ⁻¹) * (A * u ^ 2 + B * u + D) := by ring
    rw [he] at h0
    exact nonneg_of_mul_nonneg_right h0 (mul_pos hlc hθi)
  · have he : (1 + θ⁻¹ * A) *
        ((1 + θ⁻¹ * A) * ((2 : ℕ) : ℝ) * u ^ (2 - 1) + (θ⁻¹ * B - 2 * u)) =
        ((1 + θ⁻¹ * A) * θ⁻¹) * (2 * A * u + B) := by
      push_cast
      ring
    rw [he] at h1
    exact nonneg_of_mul_nonneg_right h1 (mul_pos hlc hθi)

/-- A nonzero quadratic with `A ≥ 0`, nonnegative at `l` with derivative pointing away
from `x ≠ l`, is positive at `x`. -/
private theorem pos_of_endpoint {A B D l x : ℝ} (hA : 0 ≤ A)
    (hw : ¬(A = 0 ∧ B = 0 ∧ D = 0)) (h0 : 0 ≤ A * l ^ 2 + B * l + D)
    (h1 : 0 ≤ (2 * A * l + B) * (x - l)) (hx : x ≠ l) : 0 < A * x ^ 2 + B * x + D := by
  have hid : A * x ^ 2 + B * x + D =
      (A * l ^ 2 + B * l + D) + (2 * A * l + B) * (x - l) + A * (x - l) ^ 2 := by ring
  have hsq : 0 < (x - l) ^ 2 := lt_of_le_of_ne (sq_nonneg _)
    (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hx)))
  by_contra hneg
  have hA0 : A * (x - l) ^ 2 = 0 := by nlinarith [mul_nonneg hA hsq.le]
  obtain rfl : A = 0 := (mul_eq_zero.mp hA0).resolve_right hsq.ne'
  have hB0 : B * (x - l) = 0 := by nlinarith
  obtain rfl : B = 0 := (mul_eq_zero.mp hB0).resolve_right (sub_ne_zero.mpr hx)
  exact hw ⟨rfl, rfl, by nlinarith⟩

/-- **Sufficiency.** An order-connected set `S` with `W ⊆ S ⊆ J_θ` is invariant under the
canonical derivative map. Rays, singletons, the whole line and open ends are allowed. -/
theorem isRealRootedIn_of_nonpos_subset {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    {S : Set ℝ} (hS : S.OrdConnected) (hW : {r | A * r ^ 2 + B * r + D ≤ 0} ⊆ S)
    (hJ : S ⊆ {r | A * r ^ 2 + B * r + D ≤ (B ^ 2 - 4 * A * D) / (4 * θ)})
    {p : ℝ[X]} (hp : IsRealRootedIn S p) :
    IsRealRootedIn S
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p) := by
  have hsrc := (forall_isRealRootedIn_iff hθ hA S).mpr hJ
  refine IsRealRootedIn.induction_on_X_sub_C (P := fun q ↦ IsRealRootedIn S
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X q))
    (fun a ha ↦ ?_) (fun r hr q hq ih ↦ ?_) hp
  · rw [derivProductPowMap_C]
    exact IsRealRootedIn.C ha
  · have himg := hsrc _ ((IsRealRootedIn.X_sub_C hr).mul hq)
    rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _)] at himg ⊢
    refine isRealRootedIn_derivProduct_of_splits (assocCoeff_zero _ _)
      (assocCoeff_nonneg (inv_nonneg.mpr hθ.le) hA) hS (fun x hx ↦ ?_)
      (IsRealRootedIn.X_sub_C hr) ih himg.ne_zero himg.splits
    have hxW : ¬(A * x ^ 2 + B * x + D ≤ 0) := fun h ↦ hx (hW h)
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact (lt_of_not_ge hxW).le

/-- **Necessity of `W ⊆ I`.** A nonempty closed invariant interval of a nonzero weight
contains the nonpositive region of the weight. -/
theorem nonpos_subset_of_invariant {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (hw : C A * X ^ 2 + C B * X + C D ≠ 0) {I : Set ℝ} (hne : I.Nonempty)
    (hcl : IsClosed I) (hI : I.OrdConnected)
    (h : ∀ p : ℝ[X], IsRealRootedIn I p → IsRealRootedIn I
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p)) :
    {r | A * r ^ 2 + B * r + D ≤ 0} ⊆ I := by
  have hw' : ¬(A = 0 ∧ B = 0 ∧ D = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    simp at hw
  intro x hx
  simp only [mem_ofPred_eq] at hx
  by_contra hxI
  obtain ⟨y, hy⟩ := hne
  rcases lt_or_gt_of_ne (fun e : x = y ↦ hxI (e ▸ hy)) with hxy | hxy
  · have hlow : ∀ z ∈ I, x < z := fun z hz ↦
      lt_of_not_ge fun hzx ↦ hxI (hI.out hz hy ⟨hzx, hxy.le⟩)
    have hbdd : BddBelow I := ⟨x, fun z hz ↦ (hlow z hz).le⟩
    have hl := hcl.csInf_mem ⟨y, hy⟩ hbdd
    have hsub : I ⊆ Ici (sInf I) := fun z hz ↦ csInf_le hbdd hz
    obtain ⟨h0, h1⟩ :=
      lower_endpoint hθ hA ((h _ ((IsRealRootedIn.X_sub_C hl).pow 2)).mono hsub)
    have hxl := hlow _ hl
    exact (not_le.mpr (pos_of_endpoint hA hw' h0
      (mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)) hxl.ne)) hx
  · have hup : ∀ z ∈ I, z < x := fun z hz ↦
      lt_of_not_ge fun hzx ↦ hxI (hI.out hy hz ⟨hxy.le, hzx⟩)
    have hbdd : BddAbove I := ⟨x, fun z hz ↦ (hup z hz).le⟩
    have hu := hcl.csSup_mem ⟨y, hy⟩ hbdd
    have hsub : I ⊆ Iic (sSup I) := fun z hz ↦ le_csSup hbdd hz
    obtain ⟨h0, h1⟩ :=
      upper_endpoint hθ hA ((h _ ((IsRealRootedIn.X_sub_C hu).pow 2)).mono hsub)
    have hxu := hup _ hu
    exact (not_le.mpr (pos_of_endpoint hA hw' h0
      (mul_nonneg h1 (by linarith)) hxu.ne')) hx

/-- **Exact invariant intervals.** For a nonzero weight with `A ≥ 0`, a nonempty closed
interval `I`, including rays, singletons and the whole line, is invariant under the canonical
derivative map exactly when `W ⊆ I ⊆ J_θ`. -/
theorem forall_isRealRootedIn_self_iff {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (hw : C A * X ^ 2 + C B * X + C D ≠ 0) {I : Set ℝ} (hne : I.Nonempty)
    (hcl : IsClosed I) (hI : I.OrdConnected) :
    (∀ p : ℝ[X], IsRealRootedIn I p → IsRealRootedIn I
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p)) ↔
      {r | A * r ^ 2 + B * r + D ≤ 0} ⊆ I ∧
        I ⊆ {r | A * r ^ 2 + B * r + D ≤ (B ^ 2 - 4 * A * D) / (4 * θ)} :=
  ⟨fun h ↦ ⟨nonpos_subset_of_invariant hθ hA hw hne hcl hI h,
      (forall_isRealRootedIn_iff hθ hA I).mp fun p hp ↦ (h p hp).mono (subset_univ _)⟩,
    fun h _ hp ↦ isRealRootedIn_of_nonpos_subset hθ hA hI h.1 h.2 hp⟩

/-- The compact case of the exact invariant-interval criterion. -/
theorem forall_isRealRootedIn_Icc_iff {θ A B D u v : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A)
    (hw : C A * X ^ 2 + C B * X + C D ≠ 0) (huv : u ≤ v) :
    (∀ p : ℝ[X], IsRealRootedIn (Icc u v) p → IsRealRootedIn (Icc u v)
      (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p)) ↔
      {r | A * r ^ 2 + B * r + D ≤ 0} ⊆ Icc u v ∧
        Icc u v ⊆ {r | A * r ^ 2 + B * r + D ≤ (B ^ 2 - 4 * A * D) / (4 * θ)} :=
  forall_isRealRootedIn_self_iff hθ hA hw (nonempty_Icc.mpr huv) isClosed_Icc ordConnected_Icc

/-- **Packaged source domains.** For every source set `J`, directed weak-interlacing
preservation, real-rootedness preservation for all integer multiples of the parameter,
mapping `J`-rooted inputs to `W`-rooted outputs, and `J ⊆ W` are equivalent. -/
theorem domain_tfae {θ A B D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (J : Set ℝ) :
    List.TFAE [
      ∀ f g : ℝ[X], IsRealRootedIn J f → IsRealRootedIn J g →
        HasPosLeadingCoeff f → HasPosLeadingCoeff g → StrictInterl f g →
        StrictInterl
          (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X f)
          (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X g),
      ∀ m : ℕ, m ≠ 0 → ∀ p : ℝ[X], IsRealRootedIn J p →
        IsRealRootedIn univ (derivProductPowMap (C A * X ^ 2 + C B * X + C D)
          (assocCoeff ((m : ℝ) * θ)⁻¹ A) X p),
      ∀ p : ℝ[X], IsRealRootedIn J p → IsRealRootedIn {r | A * r ^ 2 + B * r + D ≤ 0}
        (derivProductPowMap (C A * X ^ 2 + C B * X + C D) (assocCoeff θ⁻¹ A) X p),
      J ⊆ {r | A * r ^ 2 + B * r + D ≤ 0}] := by
  tfae_have 1 ↔ 4 := forall_strictInterl_iff hθ hA J
  tfae_have 2 ↔ 4 := forall_multiples_isRealRootedIn_iff hθ hA J
  tfae_have 3 → 4 := fun h r hr ↦ by
    have hi := h _ (IsRealRootedIn.X_sub_C hr)
    rw [derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at hi
    exact hi.mem_of_isRoot (root_X_sub_C.mpr rfl)
  tfae_have 4 → 3 := fun h _ hp ↦ isRealRootedIn_nonpos hθ hA (hp.mono h)
  tfae_finish

end RealRooted.CanonicalDerivative

namespace RealRooted

/-- The sequence map of a finite Appell family translates the top row on powers of a
linear factor of the full ambient degree. -/
theorem IsAppellUpTo.basisTransform_X_sub_C_pow {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hdeg : ∀ k ≤ N, (P k).natDegree ≤ k) (a : ℝ) :
    basisTransform P ((X - C a) ^ N) = (P N).comp (X - C a) := by
  rw [hP.basisTransform_eq_finiteFreeAdditive hdeg
      (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]),
    finiteFreeAdditiveConvolution_X_sub_C_pow_left N a (hdeg N le_rfl)]

/-- **Exact image windows of Appell maps.** If the top row has root hull exactly `[L, U]`,
the sequence map sends `[A, B]`-rooted inputs of degree at most `N` into `[A', B']` exactly
when `A' ≤ A + L` and `B + U ≤ B'`. The window `[A + L, B + U]` is therefore sharp. -/
theorem IsAppellUpTo.forall_basisTransform_Icc_iff {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hdeg : ∀ k ≤ N, (P k).natDegree = k) {L U A B A' B' : ℝ}
    (htop : IsRealRootedIn (Icc L U) (P N)) (hL : (P N).IsRoot L) (hU : (P N).IsRoot U)
    (hAB : A ≤ B) :
    (∀ p : ℝ[X], p.natDegree ≤ N → IsRealRootedIn (Icc A B) p →
      IsRealRootedIn (Icc A' B') (basisTransform P p)) ↔ A' ≤ A + L ∧ B + U ≤ B' := by
  have hdeg' : ∀ k ≤ N, (P k).natDegree ≤ k := fun k hk ↦ (hdeg k hk).le
  have hpow : ∀ a : ℝ, ((X - C a) ^ N).natDegree ≤ N := fun a ↦ by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hroot : ∀ a ρ : ℝ, (P N).IsRoot ρ → ((P N).comp (X - C a)).IsRoot (ρ + a) := by
    intro a ρ hρ
    simpa only [IsRoot.def, eval_comp, eval_sub, eval_X, eval_C, add_sub_cancel_right]
      using hρ
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h p hpdeg hp ↦
    (hP.basisTransform_Icc hdeg htop hpdeg hp).mono (Icc_subset_Icc h.1 h.2)⟩
  · have hi := h _ (hpow A)
      ((IsRealRootedIn.X_sub_C (show A ∈ Icc A B from ⟨le_rfl, hAB⟩)).pow N)
    rw [hP.basisTransform_X_sub_C_pow hdeg'] at hi
    linarith [(hi.mem_of_isRoot (hroot A L hL)).1]
  · have hi := h _ (hpow B)
      ((IsRealRootedIn.X_sub_C (show B ∈ Icc A B from ⟨hAB, le_rfl⟩)).pow N)
    rw [hP.basisTransform_X_sub_C_pow hdeg'] at hi
    linarith [(hi.mem_of_isRoot (hroot B U hU)).2]

/-- **Unscaled invariance.** The Appell sequence map leaves `[A, B]` invariant exactly when
the sharp root hull `[L, U]` of its top row satisfies `L ≥ 0 ≥ U`. -/
theorem IsAppellUpTo.forall_basisTransform_Icc_self_iff {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hdeg : ∀ k ≤ N, (P k).natDegree = k) {L U A B : ℝ}
    (htop : IsRealRootedIn (Icc L U) (P N)) (hL : (P N).IsRoot L) (hU : (P N).IsRoot U)
    (hAB : A ≤ B) :
    (∀ p : ℝ[X], p.natDegree ≤ N → IsRealRootedIn (Icc A B) p →
      IsRealRootedIn (Icc A B) (basisTransform P p)) ↔ 0 ≤ L ∧ U ≤ 0 := by
  rw [hP.forall_basisTransform_Icc_iff hdeg htop hL hU hAB, le_add_iff_nonneg_right,
    add_le_iff_nonpos_right]

/-- Substituting `c X + d` with `c > 0` pulls the root interval `[c A + d, c B + d]` back
to `[A, B]`. -/
private theorem isRealRootedIn_comp_Icc_iff {c : ℝ} (hc : 0 < c) (d A B : ℝ) (q : ℝ[X]) :
    IsRealRootedIn (Icc A B) (q.comp (C c * X + C d)) ↔
      IsRealRootedIn (Icc (c * A + d) (c * B + d)) q := by
  have hset : (fun x ↦ c * x + d) ⁻¹' Icc (c * A + d) (c * B + d) = Icc A B := by
    ext x
    simp only [mem_preimage, mem_Icc, add_le_add_iff_right, mul_le_mul_iff_right₀ hc]
  rw [← hset, IsRealRootedIn.comp_C_mul_X_add_C_iff d hc.ne']

/-- **Scaled invariance.** After the affine rescaling `p ↦ (T p)(c x + d)`, `c > 0`, the
Appell sequence map leaves `[A, B]` invariant exactly when
`c A + d ≤ A + L` and `B + U ≤ c B + d`, where `[L, U]` is the sharp root hull of its top
row. -/
theorem IsAppellUpTo.forall_basisTransform_comp_Icc_iff {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hdeg : ∀ k ≤ N, (P k).natDegree = k) {L U A B c d : ℝ}
    (htop : IsRealRootedIn (Icc L U) (P N)) (hL : (P N).IsRoot L) (hU : (P N).IsRoot U)
    (hAB : A ≤ B) (hc : 0 < c) :
    (∀ p : ℝ[X], p.natDegree ≤ N → IsRealRootedIn (Icc A B) p →
      IsRealRootedIn (Icc A B) ((basisTransform P p).comp (C c * X + C d))) ↔
      c * A + d ≤ A + L ∧ B + U ≤ c * B + d := by
  simp only [isRealRootedIn_comp_Icc_iff hc]
  exact hP.forall_basisTransform_Icc_iff hdeg htop hL hU hAB

/-- **Scaled invariance for binomial convolution.** For Appell families with root windows
`[L, U]` and `[V, W]` and weights `a + b = 1`, the rescaled convolution map
`p ↦ (R p)(c x + d)` leaves `[A, B]` invariant whenever the weighted window satisfies
`c A + d ≤ A + (a L + b V)` and `B + (a U + b W) ≤ c B + d`. -/
theorem IsAppellUpTo.binomialConvolution_comp_Icc
    {N : ℕ} {P Q : ℕ → ℝ[X]} (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q)
    (hP0 : P 0 = 1) (hQ0 : Q 0 = 1)
    (hPdeg : ∀ k ≤ N, (P k).natDegree = k)
    (hQdeg : ∀ k ≤ N, (Q k).natDegree = k)
    {a b L U V W A B c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hPN : IsRealRootedIn (Icc L U) (P N))
    (hQN : IsRealRootedIn (Icc V W) (Q N)) (hc : 0 < c)
    (hlow : c * A + d ≤ A + (a * L + b * V)) (hup : B + (a * U + b * W) ≤ c * B + d)
    {p : ℝ[X]} (hpdeg : p.natDegree ≤ N) (hp : IsRealRootedIn (Icc A B) p) :
    IsRealRootedIn (Icc A B)
      ((basisTransform (RealRooted.binomialConvolution P Q a b) p).comp (C c * X + C d)) :=
  (isRealRootedIn_comp_Icc_iff hc d A B _).mpr
    ((hP.binomialConvolution_map_Icc hQ hP0 hQ0 hPdeg hQdeg ha hb hab hPN hQN hpdeg hp).mono
      (Icc_subset_Icc hlow hup))

end RealRooted
