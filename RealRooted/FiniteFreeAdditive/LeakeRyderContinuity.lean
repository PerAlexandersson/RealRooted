module

public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
public import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Approximation
import TauCeti.Topology.Algebra.Polynomial.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic

/-!
# Continuity of the largest root

For coefficient-continuous split polynomial families of fixed positive degree,
the largest root is continuous, including at multiple roots. This supplies the
continuity needed in Section 4 of Leake--Ryder, *On the Further Structure of the
Finite Free Convolutions*, arXiv:1811.06382v1. The proof uses Tau Ceti's
multiplicity-sensitive root matching theorem over the complex numbers.
-/

public section

open Polynomial Filter Topology

namespace RealRooted

/-- A matching of multisets supplies a partner for each member. -/
private theorem exists_related_of_mem {s t : Multiset ℝ} {R : ℝ → ℝ → Prop}
    (h : s.Rel R t) {x : ℝ} (hx : x ∈ s) : ∃ y ∈ t, R x y := by
  induction h with
  | zero => simp only [Multiset.notMem_zero] at hx
  | @cons a b s t hab h ih =>
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ⟨b, Multiset.mem_cons_self _ _, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, Multiset.mem_cons_of_mem hy, hxy⟩

/-- Close matched roots give close maxima, without a simple-root hypothesis. -/
private theorem abs_largestRoot_sub_lt_of_rel {p q : ℝ[X]} {ε : ℝ}
    (hp : p.roots ≠ 0) (hq : q.roots ≠ 0)
    (h : p.roots.Rel (fun x y => |x - y| < ε) q.roots) :
    |largestRoot p - largestRoot q| < ε := by
  obtain ⟨y, hy, hpy⟩ := exists_related_of_mem h (isGreatest_largestRoot hp).1
  have hsym : q.roots.Rel (fun x y => |x - y| < ε) p.roots :=
    (Multiset.rel_flip.mpr h).mono fun _ _ _ _ hxy => by
      simpa only [Function.flip_def, abs_sub_comm] using hxy
  obtain ⟨x, hx, hqx⟩ := exists_related_of_mem hsym (isGreatest_largestRoot hq).1
  have := le_largestRoot hx
  have := le_largestRoot hy
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hqx).2], by linarith [(abs_lt.mp hpy).2]⟩

/-- The largest root of a coefficient-continuous split family of fixed positive
degree is continuous, including at repeated roots and for either leading sign. -/
theorem continuousAt_largestRoot {B : Type*} [TopologicalSpace B]
    {F : B → ℝ[X]} {x₀ : B} {d : ℕ} (hd : 0 < d)
    (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d)
    (hs : ∀ᶠ x in 𝓝 x₀, (F x).Splits) :
    ContinuousAt (fun x => largestRoot (F x)) x₀ := by
  have hs₀ := hs.self_of_nhds
  have hdeg₀ : (F x₀).natDegree = d := natDegree_eq_of_degree_eq_some hdeg.self_of_nhds
  have hG : ∀ i ≤ d,
      ContinuousAt (fun x => ((F x).map Complex.ofRealHom).coeff i) x₀ := by
    intro i hi
    simp only [coeff_map]
    change ContinuousAt (fun x => ((F x).coeff i : ℂ)) x₀
    exact Complex.continuous_ofReal.continuousAt.comp (hF i hi)
  have hGdeg : ∀ᶠ x in 𝓝 x₀, ((F x).map Complex.ofRealHom).degree = d :=
    hdeg.mono fun x hx => by rw [degree_map, hx]
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [eventually_rel_roots_norm_sub_lt hG hGdeg hε, hs, hdeg]
    with x hrel hsx hdx
  rw [hs₀.roots_map Complex.ofRealHom, hsx.roots_map Complex.ofRealHom,
    Multiset.rel_map] at hrel
  have hreal : (F x₀).roots.Rel (fun a b => |a - b| < ε) (F x).roots := by
    change (F x₀).roots.Rel (fun a b : ℝ => ‖(a : ℂ) - (b : ℂ)‖ < ε) (F x).roots at hrel
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hrel
  have hdx' : (F x).natDegree = d := natDegree_eq_of_degree_eq_some hdx
  simpa only [Real.dist_eq, abs_sub_comm] using abs_largestRoot_sub_lt_of_rel
    (roots_ne_zero_of_splits_of_natDegree_pos hs₀ (by lia))
    (roots_ne_zero_of_splits_of_natDegree_pos hsx (by lia)) hreal

/-- The largest root remains continuous across a degree drop when the limit is
nonconstant and the real roots have a uniform upper bound. Roots escaping to
negative infinity are allowed; repeated roots need no additional hypothesis.
This is the continuity principle required in Leake--Ryder, Corollary 4.9. -/
theorem continuousAt_largestRoot_of_roots_le {B : Type*} [TopologicalSpace B]
    {F : B → ℝ[X]} {x₀ : B} {N : ℕ} {U : ℝ}
    (hF : ∀ i ≤ N, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ N)
    (hs : ∀ᶠ x in 𝓝 x₀, (F x).Splits)
    (hU : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ (F x).roots, t ≤ U)
    (hd : 0 < (F x₀).natDegree) :
    ContinuousAt (fun x => largestRoot (F x)) x₀ := by
  have hp : F x₀ ≠ 0 := by
    intro h
    simp only [h, natDegree_zero, lt_self_iff_false] at hd
  have hroot := largestRoot_mem_roots hs.self_of_nhds hd
  have hG : ∀ i ≤ N,
      ContinuousAt (fun x => ((F x).map Complex.ofRealHom).coeff i) x₀ := by
    intro i hi
    simp only [coeff_map]
    change ContinuousAt (fun x => ((F x).coeff i : ℂ)) x₀
    exact Complex.continuous_ofReal.continuousAt.comp (hF i hi)
  have hGdeg : ∀ᶠ x in 𝓝 x₀, ((F x).map Complex.ofRealHom).natDegree ≤ N :=
    hdeg.mono fun x hx => by rwa [natDegree_map]
  have hGzero : (F x₀).map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hp
  have hGroot : ((F x₀).map Complex.ofRealHom).IsRoot (largestRoot (F x₀) : ℂ) := by
    apply isRoot_of_mem_roots
    rw [hs.self_of_nhds.roots_map Complex.ofRealHom]
    exact Multiset.mem_map.mpr ⟨largestRoot (F x₀), hroot, rfl⟩
  have hn : ∀ᶠ x in 𝓝 x₀, F x ≠ 0 := by
    have hlc : (F x₀).coeff (F x₀).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
    filter_upwards [(hF _ hdeg.self_of_nhds).eventually_ne hlc] with x hx hzero
    exact hx (by simp only [hzero, coeff_zero])
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hfinite := TauCeti.eventually_exists_isRoot_norm_sub_lt hG hGdeg hGzero hGroot hε
  have hupper : ∀ᶠ x in 𝓝 x₀,
      ∀ y ∈ Set.Icc (largestRoot (F x₀) + ε) U, (F x).eval y ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hyne : (F x₀).eval y ≠ 0 := by
      intro hyzero
      have hyroot : y ∈ (F x₀).roots := (mem_roots hp).mpr hyzero
      have := le_largestRoot hyroot
      linarith [hy.1]
    have heval : ContinuousAt (fun z : B × ℝ => (F z.1).eval z.2) (x₀, y) :=
      Polynomial.continuousAt_eval (f := fun z : B × ℝ => F z.1)
        (r := fun z => z.2) (x₀ := (x₀, y)) (d := N)
        (fun i hi => (hF i hi).comp'
          (continuous_fst.continuousAt : ContinuousAt (fun z : B × ℝ => z.1) (x₀, y)))
        ((continuous_fst.continuousAt : ContinuousAt (fun z : B × ℝ => z.1)
          (x₀, y)).tendsto.eventually hdeg) continuousAt_snd
    exact heval.eventually_ne hyne
  filter_upwards [hfinite, hupper, hs, hU, hn] with x hx hupperx hsx hUx hnx
  obtain ⟨w, hw, hwdist⟩ := hx
  have hwmem : w ∈ ((F x).map Complex.ofRealHom).roots :=
    (mem_roots ((Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hnx)).mpr hw
  rw [hsx.roots_map Complex.ofRealHom] at hwmem
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hwmem
  have hvdist : |largestRoot (F x₀) - v| < ε := by
    change ‖(largestRoot (F x₀) : ℂ) - (v : ℂ)‖ < ε at hwdist
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hwdist
  have hmem : largestRoot (F x) ∈ (F x).roots :=
    (isGreatest_largestRoot (by intro h; simp only [h, Multiset.notMem_zero] at hv)).1
  have hlt : largestRoot (F x) < largestRoot (F x₀) + ε := by
    by_contra h
    exact hupperx _ ⟨le_of_not_gt h, hUx _ hmem⟩ (isRoot_of_mem_roots hmem).eq_zero
  have hvle := le_largestRoot hv
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hvdist).2], by linarith⟩

end RealRooted
