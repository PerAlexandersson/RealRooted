module

public import RealRooted.IntervalPreservers.InteriorFactor
public import RealRooted.IntervalPreservers.Perturbation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Injectivity at an extremal input

We implement the two opposite perturbations in `t:main`, §3.
-/

open Polynomial Set RealRooted Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Small lower-degree perturbations preserve a simple monic interior
factor, including its degree (`t:main`). -/
theorem eventually_interior_direction (g h : ℝ[X]) (hg : g.Monic)
    (hr : IsRealRootedIn (Ioo (0 : ℝ) 1) g) (hs : HasSimpleRoots g)
    (hdeg : h.natDegree < g.natDegree) :
    ∀ᶠ t : ℝ in 𝓝 0, (g + t • h).Monic ∧
      (g + t • h).natDegree = g.natDegree ∧
      IsRealRootedIn (Ioo (0 : ℝ) 1) (g + t • h) := by
  have hd (t : ℝ) : (t • h).natDegree < g.natDegree :=
    (natDegree_smul_le _ _).trans_lt hdeg
  have hnear := eventually_rooted_interior_of_continuous_coeff
    (fun t : ℝ => g + t • h) 0 g.natDegree
    (Eventually.of_forall fun t => (natDegree_add_eq_left_of_natDegree_lt (hd t)).le)
    (by simp) (by simpa using hg) (by simpa using hr) (by simpa using hs)
    (fun k => by
      simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      fun_prop)
  filter_upwards [hnear] with t ht
  exact ⟨hg.add_of_left (degree_lt_degree (hd t)),
    natDegree_add_eq_left_of_natDegree_lt (hd t), ht⟩

/-- The two objective maxima used for the input slice in `t:main`. -/
@[expose] def OptimalInput (n d : ℕ) (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (p : ℝ[X]) (z : ℂ) : Prop :=
  (∀ a : ℝ[X], a.Monic → a.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) a →
    (complexify (S a)).IsRoot z → (S a).coeff d ≤ (S p).coeff d) ∧
  ∀ a : ℝ[X], a.Monic → a.natDegree = n → IsRealRootedIn (Icc (0 : ℝ) 1) a →
    (complexify (S a)).IsRoot z → (S a).coeff d = (S p).coeff d →
    coefficientSquares n a ≤ coefficientSquares n p

/-- A tuple optimizer also optimizes over all monic interval-rooted inputs
of the same exact degree (`t:main`). -/
theorem optimalInput_of_tuple {n d : ℕ} (S : ℝ[X] →ₗ[ℝ] ℝ[X])
    (v : Fin n → ℝ) (z : ℂ)
    (hL : ∀ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) →
      (complexify (S (tupleInput w))).IsRoot z →
      (S (tupleInput w)).coeff d ≤ (S (tupleInput v)).coeff d)
    (hQ : ∀ w : Fin n → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) →
      (complexify (S (tupleInput w))).IsRoot z →
      (S (tupleInput w)).coeff d = (S (tupleInput v)).coeff d →
      coefficientSquares n (tupleInput w) ≤ coefficientSquares n (tupleInput v)) :
    OptimalInput n d S (tupleInput v) z := by
  constructor
  · intro a ha had har haz
    obtain ⟨w, hw, hwi⟩ := exists_tupleInput n a har ha had
    exact hw ▸ hL w hwi (hw.symm ▸ haz)
  · intro a ha had har haz hmass
    obtain ⟨w, hw, hwi⟩ := exists_tupleInput n a har ha had
    exact hw ▸ hQ w hwi (hw.symm ▸ haz) (hw.symm ▸ hmass)

/-- Evaluation on the lower-degree factor is real linear (`t:main`). -/
@[expose] def factorEvaluation (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (q : ℝ[X]) (z : ℂ) (r : ℕ) :
    degreeLT ℝ r →ₗ[ℝ] ℂ where
  toFun h := (complexify (S (q * h.val))).eval z
  map_add' a b := by simp [mul_add, complexify, Polynomial.map_add]
  map_smul' c h := by
    change (complexify (S (q * (c • h.val)))).eval z = c • _
    rw [mul_smul_comm, S.map_smul, complexify.map_smul]
    simp [complexify]

/-- The extremal input has no nonzero lower-degree direction killed by
output evaluation (`t:main`, AlexanderssonFormalizations issue 284). -/
theorem OptimalInput.factorEvaluation_injective {n d : ℕ}
    {S : ℝ[X] →ₗ[ℝ] ℝ[X]} {p q g : ℝ[X]} {z : ℂ}
    (hopt : OptimalInput n d S p z) (hpdeg : p.natDegree = n)
    (hroot : (complexify (S p)).IsRoot z) (heq : p = q * g)
    (hqm : q.Monic) (hqr : IsRealRootedIn (Icc (0 : ℝ) 1) q)
    (hgm : g.Monic) (hgr : IsRealRootedIn (Ioo (0 : ℝ) 1) g)
    (hgs : HasSimpleRoots g) :
    Function.Injective (factorEvaluation S q z g.natDegree) := by
  intro a b hab
  apply sub_eq_zero.mp
  suffices ∀ h : degreeLT ℝ g.natDegree,
      factorEvaluation S q z g.natDegree h = 0 → h = 0 by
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
  have hroot' (t : ℝ) : (complexify (S (p + t • H))).IsRoot z := by
    change (complexify (S (p + t • H))).eval z = 0
    change (complexify (S (q * h.val))).eval z = 0 at hh
    rw [S.map_add, S.map_smul, complexify.map_add, complexify.map_smul,
      Polynomial.eval_add, Polynomial.eval_smul]
    change (complexify (S p)).eval z + t • (complexify (S (q * h.val))).eval z = 0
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
  have hmass : (S H).coeff d = 0 := by
    simp only [map_add, map_smul, coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul] at hLp hLm
    nlinarith
  have hmass' (t : ℝ) : (S (p + t • H)).coeff d = (S p).coeff d := by
    simp [hmass]
  have hQp := hopt.2 _ hp.1 hp.2.1 hp.2.2 (hroot' ε) (hmass' ε)
  have hQm := hopt.2 _ hm.1 hm.2.1 hm.2.2 (hroot' (-ε)) (hmass' (-ε))
  have hHdeg : H.natDegree ≤ n := by
    exact natDegree_mul_le.trans (by lia)
  have hHzero := eq_zero_of_opposite_squares_le n p H hHdeg ε hε hQp
    (by simpa only [neg_smul, sub_eq_add_neg] using hQm)
  exact (hhval ((mul_eq_zero.mp hHzero).resolve_left hqm.ne_zero)).elim

/-- Real dimension bounds the number of distinct interior roots of an
extremal input by two (`t:main`). -/
theorem OptimalInput.interior_degree_le_two {n d : ℕ}
    {S : ℝ[X] →ₗ[ℝ] ℝ[X]} {p q g : ℝ[X]} {z : ℂ}
    (hopt : OptimalInput n d S p z) (hpdeg : p.natDegree = n)
    (hroot : (complexify (S p)).IsRoot z) (heq : p = q * g)
    (hqm : q.Monic) (hqr : IsRealRootedIn (Icc (0 : ℝ) 1) q)
    (hgm : g.Monic) (hgr : IsRealRootedIn (Ioo (0 : ℝ) 1) g)
    (hgs : HasSimpleRoots g) : g.natDegree ≤ 2 := by
  have hinj := hopt.factorEvaluation_injective hpdeg hroot heq hqm hqr hgm hgr hgs
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_eq_card_basis (degreeLT.basis ℝ g.natDegree),
    Fintype.card_fin, Complex.finrank_real_complex] using hd

end

end

end RealRooted.IntervalPreservers
