module

import RealRooted.RootContinuity
import RealRooted.RootContinuity.SimplePerturbation
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Real-rootedness along squarefree paths

If a family of real polynomials of constant degree depends continuously on a parameter in a
preconnected set and stays squarefree there, then real-rootedness at one parameter forces
real-rootedness at every parameter.

The set of parameters where the polynomial splits is clopen:

* **Open.** Squarefreeness gives simple roots, so
  `RealRooted.eventually_splits_of_continuous_coeff` supplies a neighborhood of split fibres.
* **Closed.** A coefficientwise limit of monic split polynomials of a fixed degree splits
  (`RealRooted.splits_of_monic_of_coeff_approx`).

The main statements are `RealRooted.splits_of_isPreconnected` and its unit-interval form
`RealRooted.splits_of_path`.
-/

public section

open Polynomial Set

namespace RealRooted

/-- The monic case of `RealRooted.splits_of_isPreconnected`. -/
private theorem splits_of_isPreconnected_of_monic {T : Type*} [TopologicalSpace T]
    {s : Set T} (hs : IsPreconnected s) {P : T → ℝ[X]} {d : ℕ}
    (hcoeff : ∀ k : ℕ, ContinuousOn (fun t => (P t).coeff k) s)
    (hdeg : ∀ t ∈ s, (P t).natDegree = d) (hmonic : ∀ t ∈ s, (P t).Monic)
    (hsqfree : ∀ t ∈ s, Squarefree (P t)) {a b : T} (ha : a ∈ s) (hb : b ∈ s)
    (hsplits : (P a).Splits) :
    (P b).Splits := by
  classical
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  set S : Set s := {u | (P u).Splits}
  have hcoeffC : ∀ k : ℕ, Continuous fun u : s => (P u).coeff k :=
    fun k => (hcoeff k).domRestrict
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact eventually_splits_of_continuous_coeff (fun v : s => P v)
      (.of_forall fun v => (hdeg _ v.2).le) (hdeg _ u.2) hu
      (HasSimpleRoots.of_roots_nodup (hmonic _ u.2).ne_zero
        (nodup_roots (PerfectField.separable_iff_squarefree.mpr (hsqfree _ u.2))))
      (fun k => (hcoeffC k).continuousAt)
  -- Closedness: coefficientwise limits of monic split polynomials of degree `d` split.
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun u₀ hu₀ => ?_
    refine splits_of_monic_of_coeff_approx (hmonic _ u₀.2) fun ε hε => ?_
    set V : Set s := ⋂ k ∈ Finset.range (d + 1),
      {u | |(P u).coeff k - (P u₀).coeff k| < ε} with hV
    have hVopen : IsOpen V :=
      isOpen_biInter_finset fun k _ =>
        isOpen_lt ((hcoeffC k).sub continuous_const).abs continuous_const
    have hu₀V : u₀ ∈ V := by
      simp only [hV, mem_iInter, mem_ofPred_eq, sub_self, abs_zero]
      exact fun _ _ => hε
    obtain ⟨u, huV, huS⟩ := mem_closure_iff.mp hu₀ V hVopen hu₀V
    refine ⟨P u, hmonic _ u.2, by rw [hdeg _ u.2, hdeg _ u₀.2], huS, fun i => ?_⟩
    by_cases hi : i ≤ d
    · rw [Real.norm_eq_abs]
      exact mem_iInter₂.mp huV i (Finset.mem_range.mpr (by lia))
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg _ u.2]; lia),
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg _ u₀.2]; lia), sub_zero, norm_zero]
      exact hε
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨a, ha⟩, hsplits⟩
  have hbS : (⟨b, hb⟩ : s) ∈ S := hS ▸ mem_univ _
  exact hbS

/-- **Real-rootedness transports along a squarefree family of constant degree.**

Let `P t` be real polynomials whose coefficients are continuous on a preconnected set `s`, of
constant degree on `s`, and squarefree at every point of `s`. If `P a` splits for some `a ∈ s`,
then `P b` splits for every `b ∈ s`. -/
theorem splits_of_isPreconnected {T : Type*} [TopologicalSpace T]
    {s : Set T} (hs : IsPreconnected s) {P : T → ℝ[X]} {d : ℕ}
    (hcoeff : ∀ k : ℕ, ContinuousOn (fun t => (P t).coeff k) s)
    (hdeg : ∀ t ∈ s, (P t).natDegree = d) (hsqfree : ∀ t ∈ s, Squarefree (P t))
    {a b : T} (ha : a ∈ s) (hb : b ∈ s) (hsplits : (P a).Splits) :
    (P b).Splits := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact Splits.of_natDegree_eq_zero (hdeg b hb)
  have hlc : ∀ t ∈ s, (P t).coeff d ≠ 0 := by
    intro t ht
    have hne : P t ≠ 0 := by
      rintro h
      exact hd (by rw [← hdeg t ht, h, natDegree_zero])
    rw [← hdeg t ht, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  -- Normalize by the leading coefficient.
  set Q : T → ℝ[X] := fun t => C ((P t).coeff d)⁻¹ * P t with hQ
  have hPQ : ∀ t ∈ s, P t = C ((P t).coeff d) * Q t := by
    intro t ht
    rw [hQ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hlc t ht), C_1, one_mul]
  have hQdeg : ∀ t ∈ s, (Q t).natDegree = d := fun t ht => by
    rw [hQ, natDegree_C_mul (inv_ne_zero (hlc t ht)), hdeg t ht]
  have hQmonic : ∀ t ∈ s, (Q t).Monic := fun t ht => by
    rw [Monic, ← coeff_natDegree, hQdeg t ht, hQ, coeff_C_mul, inv_mul_cancel₀ (hlc t ht)]
  have hQcoeff : ∀ k : ℕ, ContinuousOn (fun t => (Q t).coeff k) s := fun k => by
    simp only [hQ, coeff_C_mul]
    exact ((hcoeff d).inv₀ hlc).mul (hcoeff k)
  have hQsq : ∀ t ∈ s, Squarefree (Q t) := fun t ht =>
    (hsqfree t ht).squarefree_of_dvd (Dvd.intro_left _ (hPQ t ht).symm)
  have hQb := splits_of_isPreconnected_of_monic hs hQcoeff hQdeg hQmonic hQsq ha hb
    (hsplits.C_mul _)
  rw [hPQ b hb]
  exact hQb.C_mul _

/-- **Real-rootedness transports along a squarefree path of constant degree.**

If `P t` has coefficients continuous on `[0, 1]`, constant degree there, and is squarefree at
every `t ∈ [0, 1]`, then `P 1` splits whenever `P 0` does. -/
theorem splits_of_path (P : ℝ → ℝ[X]) {d : ℕ}
    (hcoeff : ∀ k : ℕ, ContinuousOn (fun t => (P t).coeff k) (Icc 0 1))
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, (P t).natDegree = d)
    (hsqfree : ∀ t ∈ Icc (0 : ℝ) 1, Squarefree (P t)) (h0 : (P 0).Splits) :
    (P 1).Splits :=
  splits_of_isPreconnected isPreconnected_Icc hcoeff hdeg hsqfree
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) h0

/-- The separable form of `RealRooted.splits_of_path`: over `ℝ`, separability of each fibre
is squarefreeness. Combined with `Polynomial.separable_of_discr_ne_zero`, it suffices that the
discriminant of `P t` does not vanish on `[0, 1]`. -/
theorem splits_of_path_of_separable (P : ℝ → ℝ[X]) {d : ℕ}
    (hcoeff : ∀ k : ℕ, ContinuousOn (fun t => (P t).coeff k) (Icc 0 1))
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, (P t).natDegree = d)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, (P t).Separable) (h0 : (P 0).Splits) :
    (P 1).Splits :=
  splits_of_path P hcoeff hdeg (fun t ht => (hsep t ht).squarefree) h0

end RealRooted
