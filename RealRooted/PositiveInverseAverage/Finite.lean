module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Finite positive averages of translations

We define the finite averaging operator from RealRooted issue #2681 and prove its
triangular invertibility. The weights may vanish and the listed shifts may repeat.
The root-location and interlacing proofs are described in the unpublished arguments
in issue #2416, comments 7303726050 and 7304885167.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*} [Fintype ι]

/-- The finite weighted average `q(x) ↦ ∑ i, w i * q(x - s i)`. -/
def average (w s : ι → ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  ∑ i, w i • taylor (-s i)

/-- Applying a finite average is a sum of translated polynomials. -/
theorem average_apply (w s : ι → ℝ) (q : ℝ[X]) :
    average w s q = ∑ i, w i • taylor (-s i) q := by
  simp only [average, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Evaluation of a finite average is the corresponding weighted sum of values. -/
theorem eval_average (w s : ι → ℝ) (q : ℝ[X]) (x : ℝ) :
    (average w s q).eval x = ∑ i, w i * q.eval (x - s i) := by
  simp only [average_apply, eval_finsetSum, eval_smul, smul_eq_mul, taylor_eval,
    sub_eq_add_neg]

/-- Finite translation averages never increase degree. -/
theorem natDegree_average_le (w s : ι → ℝ) (q : ℝ[X]) :
    (average w s q).natDegree ≤ q.natDegree := by
  rw [average_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_smul_le _ _).trans (natDegree_taylor q (-s i)).le

/-- A normalized average preserves the coefficient at the original top degree. -/
theorem coeff_average_natDegree (w s : ι → ℝ) (hw : ∑ i, w i = 1) (q : ℝ[X]) :
    (average w s q).coeff q.natDegree = q.leadingCoeff := by
  rw [average_apply]
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_taylor_natDegree]
  rw [← sum_mul, hw, one_mul]

/-- Normalized finite averages preserve degree, including zero and constants. -/
theorem natDegree_average (w s : ι → ℝ) (hw : ∑ i, w i = 1) (q : ℝ[X]) :
    (average w s q).natDegree = q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  exact le_antisymm (natDegree_average_le w s q)
    (le_natDegree_of_ne_zero (by
      rw [coeff_average_natDegree w s hw]
      exact leadingCoeff_ne_zero.mpr hq))

/-- Normalized finite averages preserve leading coefficients. -/
theorem leadingCoeff_average (w s : ι → ℝ) (hw : ∑ i, w i = 1) (q : ℝ[X]) :
    (average w s q).leadingCoeff = q.leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_average w s hw, coeff_average_natDegree w s hw]

/-- A normalized finite average is injective. -/
theorem average_injective (w s : ι → ℝ) (hw : ∑ i, w i = 1) :
    Function.Injective (average w s) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro q hq
  apply leadingCoeff_eq_zero.mp
  rw [← leadingCoeff_average w s hw, hq, leadingCoeff_zero]

/-- A normalized finite average is surjective by triangular polynomial spanning. -/
theorem average_surjective (w s : ι → ℝ) (hw : ∑ i, w i = 1) :
    Function.Surjective (average w s) := by
  let S : Polynomial.Sequence ℝ :=
    ⟨fun n => average w s (X ^ n), fun n => by
      rw [degree_eq_natDegree (fun h =>
        (pow_ne_zero n X_ne_zero) ((average_injective w s hw)
          (h.trans (map_zero (average w s)).symm))),
        natDegree_average w s hw, natDegree_X_pow]⟩
  have hspan : Submodule.span ℝ (Set.range S) = ⊤ :=
    S.span fun n => by
      change IsUnit (average w s (X ^ n)).leadingCoeff
      rw [leadingCoeff_average w s hw, leadingCoeff_X_pow]
      exact isUnit_one
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact ⟨X ^ n, rfl⟩

/-- The degree-triangular linear equivalence associated to a normalized average. -/
def averageEquiv (w s : ι → ℝ) (hw : ∑ i, w i = 1) : ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  LinearEquiv.ofBijective (average w s)
    ⟨average_injective w s hw, average_surjective w s hw⟩

/-- The inverse of a normalized finite average. -/
def inverse (w s : ι → ℝ) (hw : ∑ i, w i = 1) : ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  (averageEquiv w s hw).symm

/-- Applying the average after its inverse recovers the input. -/
@[simp] theorem average_inverse (w s : ι → ℝ) (hw : ∑ i, w i = 1) (p : ℝ[X]) :
    average w s (inverse w s hw p) = p :=
  (averageEquiv w s hw).apply_symm_apply p

/-- Applying the inverse after the average recovers the input. -/
@[simp] theorem inverse_average (w s : ι → ℝ) (hw : ∑ i, w i = 1) (p : ℝ[X]) :
    inverse w s hw (average w s p) = p :=
  (averageEquiv w s hw).symm_apply_apply p

/-- Normalized averages fix constants. -/
@[simp] theorem average_C (w s : ι → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    average w s (C c) = C c := by
  rw [average_apply]
  simp only [taylor_C]
  rw [← sum_smul, hw, one_smul]

/-- Inverse averages fix constants. -/
@[simp] theorem inverse_C (w s : ι → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    inverse w s hw (C c) = C c := by
  simpa only [average_C w s hw c] using inverse_average w s hw (C c)

/-- The inverse average preserves degree. -/
theorem natDegree_inverse (w s : ι → ℝ) (hw : ∑ i, w i = 1) (p : ℝ[X]) :
    (inverse w s hw p).natDegree = p.natDegree := by
  rw [← natDegree_average w s hw, average_inverse]

/-- The inverse average preserves the leading coefficient. -/
theorem leadingCoeff_inverse (w s : ι → ℝ) (hw : ∑ i, w i = 1) (p : ℝ[X]) :
    (inverse w s hw p).leadingCoeff = p.leadingCoeff := by
  rw [← leadingCoeff_average w s hw, average_inverse]

/-- A zero finite positive average of a continuous function on an interval forces a zero
inside the interval. No distinctness or positivity assumption on individual weights is needed. -/
theorem exists_zero_of_sum_eq_zero {w t : ι → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : ∀ i, t i ∈ Set.Icc a b) (hf : ContinuousOn f (Set.Icc a b))
    (hzero : ∑ i, w i * f (t i) = 0) :
    ∃ x ∈ Set.Icc a b, f x = 0 := by
  have hconv : Convex ℝ (f '' Set.Icc a b) :=
    (isPreconnected_Icc.image f hf).convex
  have hmem := hconv.sum_mem (fun i (_ : i ∈ univ) => hw i) hsum
    (fun i (_ : i ∈ univ) => Set.mem_image_of_mem f (ht i))
  simp only [smul_eq_mul, hzero] at hmem
  exact hmem

open Set

private theorem exists_zero_Ico_of_pos {ι : Type*} [Fintype ι]
    {w t : ι → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, t i ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hzero : ∑ i, w i * f (t i) = 0)
    (k : ι) (hk : 0 < w k) (hkb : t k < b) (hfk : 0 < f (t k)) :
    ∃ x ∈ Ico a b, f x = 0 := by
  by_contra hn
  have hnonneg : ∀ i, 0 ≤ f (t i) := by
    intro i
    by_contra hi
    have hi' : f (t i) < 0 := lt_of_not_ge hi
    by_cases hit : t i ≤ t k
    · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hit
        (hf.mono (Icc_subset_Icc (ht i).1 (ht k).2)) ⟨hi'.le, hfk.le⟩
      exact hn ⟨x, ⟨(ht i).1.trans hx.1, hx.2.trans_lt hkb⟩, hfx⟩
    · have hki : t k ≤ t i := le_of_not_ge hit
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Ico' hki
        (hf.mono (Icc_subset_Icc (ht k).1 (ht i).2)) ⟨hi', hfk.le⟩
      exact hn ⟨x, ⟨(ht k).1.trans hx.1, hx.2.trans_le (ht i).2⟩, hfx⟩
  have hpos : 0 < ∑ i, w i * f (t i) :=
    sum_pos' (fun i _ => mul_nonneg (hw i) (hnonneg i))
      ⟨k, mem_univ k, mul_pos hk hfk⟩
  linarith

/-- A zero finite positive average has a zero before the right endpoint if some active
sample lies before that endpoint. -/
theorem exists_zero_of_sum_eq_zero_Ico {ι : Type*} [Fintype ι]
    {w t : ι → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, t i ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hzero : ∑ i, w i * f (t i) = 0)
    (hk : ∃ k, 0 < w k ∧ t k < b) : ∃ x ∈ Ico a b, f x = 0 := by
  obtain ⟨k, hkw, hkt⟩ := hk
  rcases lt_trichotomy 0 (f (t k)) with hfpos | hfzero | hfneg
  · exact exists_zero_Ico_of_pos hw ht hf hzero k hkw hkt hfpos
  · exact ⟨t k, ⟨(ht k).1, hkt⟩, hfzero.symm⟩
  · obtain ⟨x, hx, hfx⟩ := exists_zero_Ico_of_pos hw ht hf.neg
      (by simpa only [Pi.neg_apply, mul_neg, sum_neg_distrib, neg_zero]
        using congrArg Neg.neg hzero)
      k hkw hkt (neg_pos.mpr hfneg)
    exact ⟨x, hx, neg_eq_zero.mp hfx⟩

/-- Every zero of a normalized positive average is explained by a zero of the averaged
polynomial in the reflected support interval. -/
theorem exists_isRoot_of_average_eq_zero {w s : ι → ℝ} {a b x : ℝ} {q : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (hx : (average w s q).IsRoot x) :
    ∃ z ∈ Set.Icc (x - b) (x - a), q.IsRoot z := by
  apply exists_zero_of_sum_eq_zero hw hsum
    (t := fun i => x - s i) (f := fun z => q.eval z)
  · intro i
    exact ⟨sub_le_sub_left (hs i).2 x, sub_le_sub_left (hs i).1 x⟩
  · exact q.continuous.continuousOn
  · rw [← eval_average]
    exact hx

/-- The inverse-average equation locates a root in every reflected support interval. -/
theorem exists_isRoot_inverse {w s : ι → ℝ} {a b x : ℝ} {p : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (hx : p.IsRoot x) :
    ∃ z ∈ Set.Icc (x - b) (x - a), (inverse w s hsum p).IsRoot z := by
  apply exists_isRoot_of_average_eq_zero hw hsum hs
  simpa only [average_inverse] using hx

private theorem roots_eq_of_injective {p : ℝ[X]} {n : ℕ} (hp : p ≠ 0)
    (hdeg : p.natDegree = n) (r : Fin n → ℝ) (hr : Function.Injective r)
    (hroot : ∀ i, p.IsRoot (r i)) :
    p.Splits ∧ p.roots.Nodup ∧ univ.val.map r = p.roots := by
  classical
  have hnodup : (univ.val.map r).Nodup :=
    univ.nodup.map hr
  have hsub : univ.val.map r ≤ p.roots := by
    apply (Multiset.le_iff_subset hnodup).mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hp).mpr (hroot i)
  have heq : univ.val.map r = p.roots := by
    apply Multiset.eq_of_le_of_card_le hsub
    simpa only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin, ← hdeg]
      using card_roots' p
  refine ⟨splits_iff_card_roots.mpr ?_, ?_, heq⟩
  · rw [← heq]
    simp only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin, hdeg]
  · rw [← heq]
    exact hnodup

/-- For strictly separated input roots, the inverse average has one simple root in each
reflected support interval, and these are all its roots. The closed-interval localization is
valid for arbitrary support intervals and arbitrary signs of the leading coefficient. -/
theorem inverse_roots_of_separated {w s : ι → ℝ} {a b : ℝ} {p : ℝ[X]} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (hp : p ≠ 0) (hdegree : p.natDegree = n)
    (r : Fin n → ℝ) (hr : ∀ i, p.IsRoot (r i))
    (hgap : ∀ i j, i < j → r i - a < r j - b) :
    (inverse w s hsum p).Splits ∧ (inverse w s hsum p).roots.Nodup ∧
      ∃ z : Fin n → ℝ, StrictMono z ∧
        (∀ i, z i ∈ Set.Icc (r i - b) (r i - a) ∧
          (inverse w s hsum p).IsRoot (z i)) ∧
        ∀ x ∈ (inverse w s hsum p).roots, ∃ i, x = z i := by
  classical
  let q := inverse w s hsum p
  have hq : q ≠ 0 := by
    simpa only [map_zero] using (inverse w s hsum).injective.ne hp
  have hqdeg : q.natDegree = n := (natDegree_inverse w s hsum p).trans hdegree
  have hz : ∀ i, ∃ x, x ∈ Set.Icc (r i - b) (r i - a) ∧ q.IsRoot x :=
    fun i => exists_isRoot_inverse hw hsum hs (hr i)
  choose z hz using hz
  have hzmono : StrictMono z := by
    intro i j hij
    exact ((hz i).1.2.trans_lt (hgap i j hij)).trans_le (hz j).1.1
  obtain ⟨hqsplit, hqnodup, hqroots⟩ :=
    roots_eq_of_injective hq hqdeg z hzmono.injective (fun i => (hz i).2)
  refine ⟨hqsplit, hqnodup, z, hzmono, hz, ?_⟩
  intro x hx
  rw [← hqroots] at hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨i, rfl⟩

/-- A normalized average supported at one shift is translation, even when zero weights
and repeated listed shifts are present. -/
theorem average_eq_taylor {w s : ι → ℝ} (hsum : ∑ i, w i = 1) {c : ℝ}
    (hs : ∀ i, w i ≠ 0 → s i = c) (q : ℝ[X]) :
    average w s q = taylor (-c) q := by
  rw [average_apply]
  calc
    ∑ i, w i • taylor (-s i) q = ∑ i, w i • taylor (-c) q := by
      apply sum_congr rfl
      intro i _
      by_cases hi : w i = 0
      · simp only [hi, zero_smul]
      · rw [hs i hi]
    _ = taylor (-c) q := by rw [← sum_smul, hsum, one_smul]

/-- The inverse average for a point mass is translation by the opposite shift. -/
theorem inverse_eq_taylor {w s : ι → ℝ} (hsum : ∑ i, w i = 1) {c : ℝ}
    (hs : ∀ i, w i ≠ 0 → s i = c) (p : ℝ[X]) :
    inverse w s hsum p = taylor c p := by
  apply average_injective w s hsum
  rw [average_inverse, average_eq_taylor hsum hs, taylor_taylor, neg_add_cancel, taylor_zero]

/-- A zero inverse average has a root before the right endpoint whenever an active shift
lies above the left support endpoint. This also applies when neighboring root intervals touch. -/
theorem exists_isRoot_inverse_Ico {w s : ι → ℝ} {a b x : ℝ} {p : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (hx : p.IsRoot x)
    (hk : ∃ k, 0 < w k ∧ a < s k) :
    ∃ z ∈ Set.Ico (x - b) (x - a), (inverse w s hsum p).IsRoot z := by
  apply exists_zero_of_sum_eq_zero_Ico hw
    (t := fun i => x - s i) (f := fun z => (inverse w s hsum p).eval z)
  · intro i
    exact ⟨sub_le_sub_left (hs i).2 x, sub_le_sub_left (hs i).1 x⟩
  · exact (inverse w s hsum p).continuous.continuousOn
  · rw [← eval_average, average_inverse]
    exact hx
  · obtain ⟨k, hkw, hks⟩ := hk
    exact ⟨k, hkw, sub_lt_sub_left hks x⟩

/-- Weakly separated roots give simple inverse roots in half-open reflected support
intervals when an active shift lies above the left support endpoint. -/
theorem inverse_roots_Ico {w s : ι → ℝ} {a b : ℝ} {p : ℝ[X]} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (hp : p ≠ 0) (hdegree : p.natDegree = n)
    (r : Fin n → ℝ) (hr : ∀ i, p.IsRoot (r i))
    (hgap : ∀ i j, i < j → r i - a ≤ r j - b)
    (hk : ∃ k, 0 < w k ∧ a < s k) :
    (inverse w s hsum p).Splits ∧ (inverse w s hsum p).roots.Nodup ∧
      ∃ z : Fin n → ℝ, StrictMono z ∧ univ.val.map z = (inverse w s hsum p).roots ∧
        ∀ i, z i ∈ Set.Ico (r i - b) (r i - a) := by
  classical
  let q := inverse w s hsum p
  have hq : q ≠ 0 := by
    simpa only [map_zero] using (inverse w s hsum).injective.ne hp
  have hqdeg : q.natDegree = n := (natDegree_inverse w s hsum p).trans hdegree
  have hz : ∀ i, ∃ x, x ∈ Set.Ico (r i - b) (r i - a) ∧ q.IsRoot x :=
    fun i => exists_isRoot_inverse_Ico hw hsum hs (hr i) hk
  choose z hz using hz
  have hzmono : StrictMono z := by
    intro i j hij
    exact ((hz i).1.2.trans_le (hgap i j hij)).trans_le (hz j).1.1
  obtain ⟨hqsplit, hqnodup, hqroots⟩ :=
    roots_eq_of_injective hq hqdeg z hzmono.injective (fun i => (hz i).2)
  exact ⟨hqsplit, hqnodup, z, hzmono, hqroots, fun i => (hz i).1⟩

/-- Inverting a normalized positive average localizes all roots, with multiplicity, in
`[r i - b, r i - a]`. The support interval may be a point, the input roots may repeat when
its width is zero, and constants are included. The gap hypothesis is the pairwise form of
consecutive gaps at least `b - a`. -/
theorem inverse_roots {w s : ι → ℝ} {a b : ℝ} {p : ℝ[X]} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (hp : p ≠ 0) (hdegree : p.natDegree = n)
    (r : Fin n → ℝ) (hr : univ.val.map r = p.roots) (hmono : Monotone r)
    (hgap : ∀ i j, i < j → r i - a ≤ r j - b) :
    (inverse w s hsum p).Splits ∧
      ∃ z : Fin n → ℝ, Monotone z ∧ univ.val.map z = (inverse w s hsum p).roots ∧
        ∀ i, z i ∈ Set.Icc (r i - b) (r i - a) := by
  classical
  have hrroot : ∀ i, p.IsRoot (r i) := by
    intro i
    apply (mem_roots hp).mp
    rw [← hr]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  by_cases hk : ∃ k, 0 < w k ∧ a < s k
  · obtain ⟨hqs, _, z, hzmono, hzroots, hzloc⟩ :=
      inverse_roots_Ico hw hsum hs hp hdegree r hrroot hgap hk
    exact ⟨hqs, z, hzmono.monotone, hzroots, fun i => ⟨(hzloc i).1, (hzloc i).2.le⟩⟩
  · have hsactive : ∀ i, w i ≠ 0 → s i = a := by
      intro i hi
      have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
      exact le_antisymm (le_of_not_gt (fun h => hk ⟨i, hwi, h⟩)) (hs i).1
    have hsplit : p.Splits := by
      apply splits_iff_card_roots.mpr
      rw [← hr]
      simp only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin, hdegree]
    rw [inverse_eq_taylor hsum hsactive]
    refine ⟨hsplit.comp_X_add_C a, fun i => r i - a, ?_, ?_, ?_⟩
    · intro i j hij
      exact sub_le_sub_right (hmono hij) a
    · rw [taylor_apply]
      simpa [← hr, Function.comp_def] using (roots_comp_C_mul_X_add_C p 1 a isUnit_one).symm
    · have hpos : ∃ i, 0 < w i := by
        by_contra! h
        have : ∑ i, w i ≤ 0 := sum_nonpos (fun i _ => h i)
        linarith
      obtain ⟨i, hi⟩ := hpos
      have hab : a ≤ b := (hsactive i hi.ne').symm ▸ (hs i).2
      intro j
      exact ⟨sub_le_sub_left hab (r j), le_rfl⟩

/-- Vanishing averages at separated sites select distinct ordered roots, including the
point-mass boundary case. No degree assumption is needed for this selection lemma. -/
theorem exists_ordered_roots_of_average {w s : ι → ℝ} {a b : ℝ} {q : ℝ[X]} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (r : Fin n → ℝ) (hrmono : StrictMono r)
    (hr : ∀ i, (average w s q).IsRoot (r i))
    (hgap : ∀ i j, i < j → r i - a ≤ r j - b) :
    ∃ z : Fin n → ℝ, StrictMono z ∧
      ∀ i, z i ∈ Set.Icc (r i - b) (r i - a) ∧ q.IsRoot (z i) := by
  classical
  by_cases hk : ∃ k, 0 < w k ∧ a < s k
  · have hz : ∀ i, ∃ z ∈ Set.Ico (r i - b) (r i - a), q.IsRoot z := by
      intro i
      simpa only [inverse_average] using exists_isRoot_inverse_Ico hw hsum hs (hr i) hk
    choose z hz using hz
    refine ⟨z, ?_, fun i => ⟨⟨(hz i).1.1, (hz i).1.2.le⟩, (hz i).2⟩⟩
    intro i j hij
    exact ((hz i).1.2.trans_le (hgap i j hij)).trans_le (hz j).1.1
  · have hsactive : ∀ i, w i ≠ 0 → s i = a := by
      intro i hi
      have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
      exact le_antisymm (le_of_not_gt (fun h => hk ⟨i, hwi, h⟩)) (hs i).1
    have hab : a ≤ b := by
      by_contra hab
      have hz : ∀ i, w i = 0 := by
        intro i
        by_contra hi
        exact hab ((hsactive i hi).symm ▸ (hs i).2)
      simp only [hz, sum_const_zero] at hsum
      norm_num at hsum
    refine ⟨fun i => r i - a, fun i j hij => sub_lt_sub_right (hrmono hij) a, ?_⟩
    intro i
    refine ⟨⟨sub_le_sub_left hab (r i), le_rfl⟩, ?_⟩
    have hi := hr i
    rw [average_eq_taylor hsum hsactive] at hi
    simpa only [Polynomial.IsRoot.def, taylor_eval, sub_eq_add_neg] using hi

/-- A polynomial of degree at most `n + 1` with zero positive averages at `n` separated
sites splits over the reals. The single remaining factor has degree at most one. -/
theorem splits_of_average_roots {w s : ι → ℝ} {a b : ℝ} {q : ℝ[X]} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc a b) (r : Fin n → ℝ) (hrmono : StrictMono r)
    (hr : ∀ i, (average w s q).IsRoot (r i))
    (hgap : ∀ i j, i < j → r i - a ≤ r j - b)
    (hdegree : q.natDegree ≤ n + 1) : q.Splits := by
  classical
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨z, hzmono, hz⟩ := exists_ordered_roots_of_average hw hsum hs r hrmono hr hgap
  have hsub : univ.val.map z ≤ q.roots := by
    apply (Multiset.le_iff_subset (univ.nodup.map hzmono.injective)).mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hq).mpr (hz i).2
  have hn : n ≤ q.roots.card := by
    simpa only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin]
      using Multiset.card_le_card hsub
  exact splits_of_natDegree_le_card_roots_add_one (by lia)

end RealRooted.PositiveInverseAverage
