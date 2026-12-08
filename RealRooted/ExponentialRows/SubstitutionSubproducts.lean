module

public import RealRooted.ExponentialRows.SubproductEuler
public import RealRooted.Hermite.Poulain
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionDifferential
import RealRooted.Hermite.PoulainSymbolDerivative
import RealRooted.Mathlib.Algebra.Polynomial.Splits.FinRoots
import RealRooted.PosCombo
import Mathlib.Tactic

/-!
# Differential subproducts controlled by an endpoint

We reuse the endpoint differential-chain theorem for an arbitrary endpoint,
then pass to nonnegative combinations and inverse Euler operators.
Source: the preservation proof in RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
-/

public section

open Polynomial Finset
open RealRooted.HermitePoulain

namespace RealRooted.ExponentialRows

/-- An endpoint comparison controls every prefix of a differential-factor list.
The zero-endpoint hypothesis is precisely the constant-image case of the chain theorem. -/
theorem interl_map_differential_prefix_of_endpoint
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (l : List ℝ) (hl : ∀ c ∈ l, 0 ≤ c)
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0) {D : ℕ}
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D)
    (hend : Interl (T (applyAsDifferentialOperator
      (l.map (fun c => X + C c)).prod p)) (T p))
    (hdeg : T (applyAsDifferentialOperator (l.map (fun c => X + C c)).prod p) = 0 →
      (T p).natDegree = 0) :
    ∀ j ≤ l.length, Interl (T (applyAsDifferentialOperator
      ((l.take j).map (fun c => X + C c)).prod p)) (T p) := by
  let Q (j : ℕ) := applyAsDifferentialOperator
    ((l.take j).map (fun c => X + C c)).prod p
  let c (j : ℕ) := l[j]?.getD 0
  have hstep (j : ℕ) (hj : j < l.length) :
      Q (j + 1) = (Q j).derivative + C (c j) * Q j := by
    simp only [Q, c, List.take_succ_eq_append_getElem hj, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton,
      List.getElem?_eq_getElem hj, Option.getD_some]
    rw [mul_comm _ (X + C l[j]), applyAsDifferentialOperator_mul,
      applyAsDifferentialOperator_X_add_C]
  have hc (j : ℕ) (hj : j < l.length) : 0 ≤ c j := by
    simpa only [c, List.getElem?_eq_getElem hj, Option.getD_some] using
      hl _ (List.getElem_mem hj)
  have hq0 : Q 0 = p := by
    simp only [Q, List.take_zero, List.map_nil, List.prod_nil,
      applyAsDifferentialOperator_one]
  have hpfpos : ∀ j ≤ l.length,
      IsPFPolynomial (Q j) ∧ (Q j ≠ 0 → 0 < (Q j).coeff 0) := by
    intro j
    induction j with
    | zero => exact fun _ => hq0 ▸ ⟨hp, fun _ => hp0⟩
    | succ j ih =>
      intro hj
      have hprev := ih (by lia)
      rw [hstep j (by lia)]
      refine ⟨(interl_derivative_add_C_mul hprev.1 (hc j (by lia))).1, ?_⟩
      intro hne
      have hprevne : Q j ≠ 0 := by
        intro hz
        simp only [hz, derivative_zero, mul_zero, add_zero, ne_eq, not_true_eq_false] at hne
      exact Or.resolve_left
        (eq_zero_or_coeff_zero_pos_derivative_add_C_mul hprev.1
          (hprev.2 hprevne) (hc j (by lia))) hne
  have hqdeg (j : ℕ) : (Q j).natDegree ≤ D :=
    (natDegree_applyAsDifferentialOperator_le _ _).trans hpdeg
  have h := interl_map_differential_chain T Q c l.length hstep
    (fun j hj => (hpfpos j hj).2) hTc
    (fun j hj => hinterl (hpfpos _ (by lia)).1 (hpfpos _ (by lia)).1 (hqdeg _) (hqdeg _)
      (by rw [hstep j hj]; exact (interl_derivative_add_C_mul
        (hpfpos _ (by lia)).1 (hc j hj)).2))
    (by simpa only [Q, List.take_length, hq0] using hend)
    (by simpa only [Q, List.take_length, hq0] using hdeg)
  simpa only [hq0] using h

/-- Every differential subproduct precedes the seed image if the full product
satisfies the endpoint comparison. Factors may repeat or have zero constant term. -/
theorem interl_map_differential_subproduct
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {ι : Type*}
    (r : ι → ℝ) (s t : Finset ι) (ht : t ⊆ s) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0) {D : ℕ}
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D)
    (hend : Interl (T (applyAsDifferentialOperator (∏ i ∈ s, (X + C (r i))) p)) (T p))
    (hdeg : T (applyAsDifferentialOperator (∏ i ∈ s, (X + C (r i))) p) = 0 →
      (T p).natDegree = 0) :
    Interl (T (applyAsDifferentialOperator (∏ i ∈ t, (X + C (r i))) p)) (T p) := by
  classical
  let l := t.toList.map r ++ (s \ t).toList.map r
  have hl : ∀ c ∈ l, 0 ≤ c := by
    intro c hc
    simp only [l, List.mem_append, List.mem_map, Finset.mem_toList] at hc
    rcases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hr i (ht hi)
    · exact hr i (mem_sdiff.mp hi).1
  have hprod : (l.map (fun c => X + C c)).prod = ∏ i ∈ s, (X + C (r i)) := by
    simp only [l, List.map_append, List.prod_append, List.map_map,
      Finset.prod_map_toList, Function.comp_def]
    rw [mul_comm]
    exact (Finset.prod_sdiff (f := fun j => X + C (r j)) ht)
  have H := interl_map_differential_prefix_of_endpoint T l hl hTc hinterl hp hp0 hpdeg
    (by simpa only [hprod] using hend) (by simpa only [hprod] using hdeg)
    (t.toList.map r).length (by
      simp only [l, List.length_append]
      lia)
  simpa only [l, List.take_left, List.map_map, Finset.prod_map_toList, Function.comp_def] using H

/-- The inverse Euler image of a PF symbol's derivative lies in every cone
containing the differential images of its subproducts. -/
theorem interl_map_applyDifferential_inverseEuler_derivative
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {P : ℝ[X]} (hP : IsPFPolynomial P) (hPne : P ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0) {D : ℕ}
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D)
    (hend : Interl (T (applyAsDifferentialOperator P p)) (T p))
    (hdeg : T (applyAsDifferentialOperator P p) = 0 → (T p).natDegree = 0) :
    Interl (T (applyAsDifferentialOperator (inverseEuler a b P.derivative) p)) (T p) := by
  classical
  let U : ℝ[X] →ₗ[ℝ] ℝ[X] :=
    { toFun := fun q => T (applyAsDifferentialOperator q p)
      map_add' := fun q r => by rw [applyAsDifferentialOperator_add, map_add]
      map_smul' := fun c q => by
        simp only [smul_eq_C_mul, applyAsDifferentialOperator_C_mul,
          Polynomial.linearMap_C_mul, RingHom.id_apply] }
  let S (q : ℝ[X]) := HasNonnegCoeffs q ∧ Interl (U q) (T p)
  have hzero : S 0 := by
    refine ⟨hasNonnegCoeffs_zero, ?_⟩
    have hUzero : U 0 = 0 := map_zero U
    rw [hUzero]
    exact interl_zero_left _
  have hadd {q v : ℝ[X]} (hq : S q) (hv : S v) : S (q + v) := by
    refine ⟨hq.1.add hv.1, ?_⟩
    rw [map_add]
    exact interl_add_left_of_common_right_of_nonneg hq.2 hv.2
      (hTnn _ (hasNonnegCoeffs_applyAsDifferentialOperator hq.1 hp.hasNonnegCoeffs))
      (hTnn _ (hasNonnegCoeffs_applyAsDifferentialOperator hv.1 hp.hasNonnegCoeffs))
  have hscale {c : ℝ} {q : ℝ[X]} (hc : 0 ≤ c) (hq : S q) : S (C c * q) := by
    refine ⟨hasNonnegCoeffs_C_mul hc hq.1, ?_⟩
    rw [Polynomial.linearMap_C_mul]
    exact hq.2.C_mul_left_of_nonneg hc
  have hsum {ι : Type} (s : Finset ι) (f : ι → ℝ[X])
      (hf : ∀ i ∈ s, S (f i)) : S (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using hzero
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact hadd (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))
  obtain ⟨z, hz, hfac⟩ := hP.splits.exists_fin_eq_C_mul_prod
  let r (i : Fin P.natDegree) : ℝ := -z i
  have hr (i : Fin P.natDegree) : 0 ≤ r i := by
    apply neg_nonneg.mpr
    apply hP.roots_nonpos
    rw [← hz]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hfac' : P = C P.leadingCoeff * ∏ i : Fin P.natDegree, (X + C (r i)) := by
    simpa only [r, sub_eq_add_neg, map_neg] using hfac
  have hc : 0 < P.leadingCoeff := hP.hasNonnegCoeffs.pos_leadingCoeff hPne
  have hfull : U (∏ i : Fin P.natDegree, (X + C (r i))) =
      C P.leadingCoeff⁻¹ * U P := by
    conv_rhs => arg 2; rw [hfac']
    rw [Polynomial.linearMap_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc.ne', map_one, one_mul]
  have hprod (s : Finset (Fin P.natDegree)) : S (∏ i ∈ s, (X + C (r i))) := by
    refine ⟨hasNonnegCoeffs_finsetProd _ _ (fun i _ => hasNonnegCoeffs_X_add_C (hr i)), ?_⟩
    apply interl_map_differential_subproduct T r univ s (subset_univ s) (fun i _ => hr i)
      hTc hinterl hp hp0 hpdeg
    · change Interl (U _) (T p)
      rw [hfull]
      exact hend.C_mul_left_of_nonneg (inv_nonneg.mpr hc.le)
    · intro he
      apply hdeg
      change U P = 0
      rw [hfac', Polynomial.linearMap_C_mul]
      exact mul_eq_zero_of_right _ he
  have hd : P.derivative = C P.leadingCoeff *
      ∑ i : Fin P.natDegree, ∏ j ∈ (univ : Finset (Fin P.natDegree)).erase i,
        (X + C (r j)) := by
    conv_lhs => rw [hfac']
    rw [derivative_C_mul, derivative_prod_finset]
    simp only [map_add, derivative_X, derivative_C, add_zero, mul_one]
  suffices h : S (inverseEuler a b P.derivative) from h.2
  rw [hd, Polynomial.linearMap_C_mul, map_sum]
  apply hscale hc.le
  apply hsum
  intro i _
  exact inverseEuler_mem_of_subproducts ha hb r (univ.erase i) (fun j _ => hr j)
    S hzero (fun hq hv => hadd hq hv) (fun hc hq => hscale hc hq)
    (fun s _ => hprod s)

end RealRooted.ExponentialRows
