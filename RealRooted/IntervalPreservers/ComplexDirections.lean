module

public import RealRooted.IntervalPreservers.ComplexSlice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real perturbation directions with complex outputs

We keep the perturbation space real. The two maxima imply evaluation
injectivity and at most two interior roots (`lem:moveZero`).
-/

open Polynomial Set RealRooted Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Evaluation on the lower-degree factor is real linear (`lem:moveZero`). -/
@[expose] def complexFactorEvaluation (U : ℝ[X] →ₗ[ℝ] ℂ[X]) (q : ℝ[X]) (z : ℂ) (r : ℕ) :
    degreeLT ℝ r →ₗ[ℝ] ℂ where
  toFun h := (U (q * h.val)).eval z
  map_add' a b := by simp [mul_add]
  map_smul' c h := by
    change (U (q * (c • h.val))).eval z = c • _
    rw [mul_smul_comm, U.map_smul]
    simp

/-- The extremal input has no nonzero lower-degree direction killed by
output evaluation (`lem:moveZero`). -/
theorem ComplexOptimalInput.complexFactorEvaluation_injective {n : ℕ}
    {U : ℝ[X] →ₗ[ℝ] ℂ[X]} {p q g : ℝ[X]} {z : ℂ}
    {L : ℝ[X] →ₗ[ℝ] ℝ} (hopt : ComplexOptimalInput n U L p z) (hpdeg : p.natDegree = n)
    (hroot : (U p).IsRoot z) (heq : p = q * g)
    (hqm : q.Monic) (hqr : IsRealRootedIn (Icc (0 : ℝ) 1) q)
    (hgm : g.Monic) (hgr : IsRealRootedIn (Ioo (0 : ℝ) 1) g)
    (hgs : HasSimpleRoots g) :
    Function.Injective (complexFactorEvaluation U q z g.natDegree) := by
  intro a b hab
  apply sub_eq_zero.mp
  suffices ∀ h : degreeLT ℝ g.natDegree,
      complexFactorEvaluation U q z g.natDegree h = 0 → h = 0 by
    apply this (a - b)
    rw [map_sub, hab, sub_self]
  intro h hh
  by_cases hh0 : h = 0
  · exact hh0
  have hhval : h.val ≠ 0 := fun hzero => hh0 (Subtype.ext hzero)
  have hhdeg : h.val.natDegree < g.natDegree := by
    exact (natDegree_lt_iff_degree_lt hhval).mpr (mem_degreeLT.mp h.property)
  have hnear := eventually_interior_direction g h.val hgm hgr hgs hhdeg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hep := hball (show dist ε 0 < δ by simpa [Real.dist_eq, abs_of_pos hε] using
    (show ε < δ by dsimp [ε]; linarith))
  have hem := hball (show dist (-ε) 0 < δ by
    simpa [Real.dist_eq, abs_of_pos hε] using (show ε < δ by dsimp [ε]; linarith))
  let H := q * h.val
  have hform (t : ℝ) : q * (g + t • h.val) = p + t • H := by
    rw [heq, mul_add, mul_smul_comm]
  have hroot' (t : ℝ) : (U (p + t • H)).IsRoot z := by
    change (U (p + t • H)).eval z = 0
    change (U (q * h.val)).eval z = 0 at hh
    rw [U.map_add, U.map_smul,
      Polynomial.eval_add, Polynomial.eval_smul]
    change (U p).eval z + t • (U (q * h.val)).eval z = 0
    rw [hroot, hh, smul_zero, add_zero]
  have hdegree : q.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hqm.ne_zero hgm.ne_zero, ← heq, hpdeg]
  have hdata (t : ℝ) (ht : (g + t • h.val).Monic ∧
      (g + t • h.val).natDegree = g.natDegree ∧
      IsRealRootedIn (Ioo (0 : ℝ) 1) (g + t • h.val)) :
      (p + t • H).Monic ∧ (p + t • H).natDegree = n ∧
      IsRealRootedIn (Icc (0 : ℝ) 1) (p + t • H) := by
    rw [← hform]
    exact ⟨hqm.mul ht.1, by rw [natDegree_mul hqm.ne_zero ht.1.ne_zero, ht.2.1, hdegree],
      hqr.mul (ht.2.2.mono fun _ hx => ⟨hx.1.le, hx.2.le⟩)⟩
  have hp := hdata ε hep
  have hm := hdata (-ε) hem
  have hLp := hopt.1 _ hp.1 hp.2.1 hp.2.2 (hroot' ε)
  have hLm := hopt.1 _ hm.1 hm.2.1 hm.2.2 (hroot' (-ε))
  have hmass : L H = 0 := by
    simp only [map_add, map_smul, smul_eq_mul] at hLp hLm
    nlinarith
  have hmass' (t : ℝ) : L (p + t • H) = L p := by
    simp [hmass]
  have hQp := hopt.2 _ hp.1 hp.2.1 hp.2.2 (hroot' ε) (hmass' ε)
  have hQm := hopt.2 _ hm.1 hm.2.1 hm.2.2 (hroot' (-ε)) (hmass' (-ε))
  have hHdeg : H.natDegree ≤ n := by
    exact natDegree_mul_le.trans (by lia)
  have hHzero := eq_zero_of_opposite_squares_le n p H hHdeg ε hε hQp
    (by simpa only [neg_smul, sub_eq_add_neg] using hQm)
  exact (hhval ((mul_eq_zero.mp hHzero).resolve_left hqm.ne_zero)).elim

/-- Real dimension bounds the number of distinct interior roots of an
extremal input by two (`lem:moveZero`). -/
theorem ComplexOptimalInput.interior_degree_le_two {n : ℕ}
    {U : ℝ[X] →ₗ[ℝ] ℂ[X]} {p q g : ℝ[X]} {z : ℂ}
    {L : ℝ[X] →ₗ[ℝ] ℝ} (hopt : ComplexOptimalInput n U L p z) (hpdeg : p.natDegree = n)
    (hroot : (U p).IsRoot z) (heq : p = q * g)
    (hqm : q.Monic) (hqr : IsRealRootedIn (Icc (0 : ℝ) 1) q)
    (hgm : g.Monic) (hgr : IsRealRootedIn (Ioo (0 : ℝ) 1) g)
    (hgs : HasSimpleRoots g) : g.natDegree ≤ 2 := by
  have hinj := hopt.complexFactorEvaluation_injective hpdeg hroot heq hqm hqr hgm hgr hgs
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_eq_card_basis (degreeLT.basis ℝ g.natDegree),
    Fintype.card_fin, Complex.finrank_real_complex] using hd

end

end

end RealRooted.IntervalPreservers
