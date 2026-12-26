module

public import RealRooted.PositiveInverseAverage.Finite
public import RealRooted.PositiveInverseAverage.Rising
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.NarayanaTransformation.Rising
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# PF preservation by finite positive inverse averages

The inverse-average root bounds and rising-factorial mesh theorem give the finite-measure
milestone of issue #2681. We use the existing rising-factorial basis and PF predicates.
The source is the unpublished argument in issue #2416, comment 7303726050.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*} [Fintype ι]

/-- The basis map `A⁻¹ G_h` associated to a normalized finite average. -/
def transform (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (inverse w s hsum).toLinearMap ∘ₗ basisTransformₗ (risingFactorialPolynomial h)

/-- The finite inverse-average transform satisfies its defining average equation. -/
@[simp] theorem average_transform (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) (p : ℝ[X]) :
    average w s (transform w s hsum h p) =
      basisTransform (risingFactorialPolynomial h) p :=
  average_inverse w s hsum _

/-- The basis rows are inverse averages of rising factorials. -/
@[simp] theorem transform_X_pow (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) (n : ℕ) :
    transform w s hsum h (X ^ n) = inverse w s hsum (risingFactorialPolynomial h n) := by
  simp only [transform, LinearMap.comp_apply, LinearEquiv.coe_coe,
    basisTransformₗ_apply, basisTransform_X_pow]

/-- Every basis row is monic, independently of positivity of the weights or the step. -/
theorem monic_transform_X_pow (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) (n : ℕ) : (transform w s hsum h (X ^ n)).Monic := by
  change (transform w s hsum h (X ^ n)).leadingCoeff = 1
  rw [transform_X_pow, leadingCoeff_inverse]
  exact (monic_risingFactorialPolynomial h n).leadingCoeff

/-- The finite inverse-average transform fixes constants. -/
@[simp] theorem transform_C (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h c : ℝ) : transform w s hsum h (C c) = C c := by
  change inverse w s hsum (basisTransform (risingFactorialPolynomial h) (C c)) = C c
  simp only [basisTransform_C, risingFactorialPolynomial, prod_range_zero, mul_one, inverse_C]

/-- The inverse-average transform preserves nonzeroness. -/
theorem transform_ne_zero (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) {p : ℝ[X]} (hp : p ≠ 0) : transform w s hsum h p ≠ 0 := by
  have hG := basisTransform_ne_zero (natDegree_risingFactorialPolynomial h)
    (fun n => (monic_risingFactorialPolynomial h n).ne_zero) hp
  change inverse w s hsum (basisTransform (risingFactorialPolynomial h) p) ≠ 0
  simpa only [map_zero] using (inverse w s hsum).injective.ne hG

/-- The finite inverse-average transform preserves degree, including zero and constants. -/
theorem natDegree_transform (w s : ι → ℝ) (hsum : ∑ i, w i = 1)
    (h : ℝ) (p : ℝ[X]) : (transform w s hsum h p).natDegree = p.natDegree := by
  change (inverse w s hsum (basisTransform (risingFactorialPolynomial h) p)).natDegree = _
  rw [natDegree_inverse]
  by_cases hp : p = 0
  · simp [hp]
  · exact basisTransform_natDegree_eq (natDegree_risingFactorialPolynomial h)
      (fun n => (monic_risingFactorialPolynomial h n).ne_zero) hp

private theorem exists_ordered_roots_of_mesh {p : ℝ[X]} {h : ℝ}
    (hp : p.MeshGE h) (hh : 0 < h) :
    ∃ r : Fin p.natDegree → ℝ, StrictMono r ∧ univ.val.map r = p.roots ∧
      ∀ i j, i < j → r i + h ≤ r j := by
  classical
  have hnd := hp.roots_nodup hh
  have hcard : p.roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, splits_iff_card_roots.mp hp.1]
  have hmem := fun k => Multiset.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard k)
  refine ⟨p.roots.toFinset.orderEmbOfFin hcard, OrderEmbedding.strictMono _, ?_, fun i j hij => ?_⟩
  · have := congrArg Finset.val (Finset.map_orderEmbOfFin_univ p.roots.toFinset hcard)
    rwa [Finset.map_val, Multiset.toFinset_val, hnd.dedup] at this
  · have hlt := OrderEmbedding.strictMono (p.roots.toFinset.orderEmbOfFin hcard) hij
    have hdist := ((Polynomial.MeshGE.iff_roots_nodup_pairwise_gap hh).mp hp).2.2 _ (hmem i) _
      (hmem j) hlt.ne
    rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)] at hdist
    linarith

/-- A finite positive inverse average sends mesh-`h` PF polynomials to PF polynomials when
all shifts lie in `[0,h]`. This is a root-location consequence, not a coefficient test. -/
theorem isPFPolynomial_inverse {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hmesh : p.MeshGE h) :
    IsPFPolynomial (inverse w s hsum p) := by
  by_cases hp0 : p = 0
  · simpa only [hp0, map_zero] using IsPFPolynomial.zero
  obtain ⟨r, hrmono, hrroots, hgap⟩ := exists_ordered_roots_of_mesh hmesh hh
  obtain ⟨hqs, z, _, hzroots, hzloc⟩ := inverse_roots hw hsum hs hp0 rfl r hrroots
    hrmono.monotone (fun i j hij => by simpa only [sub_zero] using
      (le_sub_iff_add_le.mpr (hgap i j hij)))
  refine IsPFPolynomial.of_realRooted_nonneg
    ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hqs).mpr ⟨?_, fun x hx ↦ ?_⟩).1 hqs
  · simpa [HasPosLeadingCoeff, leadingCoeff_inverse] using hp.hasNonnegCoeffs.pos_leadingCoeff hp0
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (hzroots ▸ hx)
    exact ((hzloc i).2.trans_eq (sub_zero _)).trans (hp.roots_nonpos _
      (hrroots ▸ Multiset.mem_map_of_mem r (Finset.mem_univ_val i)))

/-- The finite positive inverse-average transform preserves every PF polynomial. -/
theorem isPFPolynomial_transform {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {p : ℝ[X]}
    (hp : IsPFPolynomial p) : IsPFPolynomial (transform w s hsum h p) :=
  isPFPolynomial_inverse hw hsum hs hh (generalizedRisingFactorialPreservesPF hh hp)
    (meshGE_risingFactorialTransform hh hp)

end RealRooted.PositiveInverseAverage
