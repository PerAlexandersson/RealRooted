module

import RealRooted.BasisTransform.GeneratorClassificationDegree
import RealRooted.BasisTransform.GeneratorClassificationLogarithm
public import RealRooted.BasisTransform.SemigroupClassification
public import RealRooted.RootLocation.Basic
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Rigidity of monic triangular embeddings on a bounded interval

For an arbitrary monic triangular map, every coefficient of its finite real
powers is a polynomial in time. If these powers preserve a bounded root
interval, monicity and the root bounds bound each coefficient uniformly in
nonnegative time. A bounded polynomial in time is constant. Shifted powers
based at an interval endpoint span the finite degree space, so the map is the
identity there.
Source: the bounded-interval monic corollary in RealRooted issue #2173,
unpublished manuscript. We prove it directly, without assuming the general
generator classification.
-/

public section

noncomputable section

open Polynomial Finset Filter Set

namespace RealRooted.GeneratorClassification

private theorem eval_eq_eval_zero_of_norm_bounded
    (P : ℝ[X]) (B : ℝ) (hB : ∀ t : ℝ, 0 ≤ t → ‖P.eval t‖ ≤ B) (t : ℝ) :
    P.eval t = P.eval 0 := by
  have hdeg : P.degree ≤ 0 := by
    by_contra h
    have hlim := P.tendsto_norm_atTop (lt_of_not_ge h) tendsto_norm_atTop_atTop
    obtain ⟨s, hs, hs0⟩ :=
      ((hlim.eventually (eventually_ge_atTop (B + 1))).and (eventually_ge_atTop 0)).exists
    have := hB s hs0
    linarith
  rw [P.eq_C_of_degree_le_zero hdeg]
  simp only [eval_C]

private theorem finiteEndomorphismPower_eq_self_of_interval_roots
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {l h : ℝ} {p : ℝ[X]} (hp : p.Monic) (hpdeg : p.natDegree ≤ N)
    (hroots : ∀ t : ℝ, 0 ≤ t → IsRealRootedIn (Icc l h) (finiteEndomorphismPower N t T p))
    (t : ℝ) : finiteEndomorphismPower N t T p = p := by
  ext k
  let P : ℝ[X] := ∑ j ∈ range (N + 1),
    monomial j (((finiteEndomorphismLog N T ^ j) p).coeff k / (j.factorial : ℝ))
  have heval (s : ℝ) : P.eval s = (finiteEndomorphismPower N s T p).coeff k := by
    simp only [P, eval_finsetSum, eval_monomial, finiteEndomorphismPower_apply,
      finsetSum_coeff, coeff_C_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hbound (s : ℝ) (hs : 0 ≤ s) :
      ‖P.eval s‖ ≤ (max |l| |h|) ^ (p.natDegree - k) * p.natDegree.choose k := by
    have hout := hroots s hs
    have hmono := finiteEndomorphismPower_monic T N hT s hp hpdeg
    have hdegree := finiteEndomorphismPower_natDegree T N hT s hp hpdeg
    have hr : ∀ r ∈ (finiteEndomorphismPower N s T p).roots, ‖r‖ ≤ max |l| |h| := by
      intro r hr
      obtain ⟨hlr, hrh⟩ := hout.mem_of_mem_roots hr
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := neg_abs_le l
        have := le_max_left |l| |h|
        linarith
      · exact hrh.trans ((le_abs_self h).trans (le_max_right |l| |h|))
    have hb := Polynomial.coeff_le_of_roots_le (f := RingHom.id ℝ) k hmono
      (by simpa only [Polynomial.map_id] using hout.splits)
      (by simpa only [Polynomial.map_id] using hr)
    rw [Polynomial.map_id, hdegree] at hb
    simpa only [heval] using hb
  rw [← heval, eval_eq_eval_zero_of_norm_bounded P _ hbound t, heval]
  have hpin : p ∈ degreeLT ℝ (N + 1) :=
    mem_degreeLT.mpr ((degree_le_of_natDegree_le hpdeg).trans_lt
      (by exact_mod_cast Nat.lt_succ_self N))
  rw [finiteEndomorphismPower_zero_apply N T hT hpin]

/-- On a bounded nonempty interval, an arbitrary monic triangular finite-log embedding
preserves standard rooted polynomials only if its time-one map is the identity.
The conclusion concerns every polynomial in the finite degree space. -/
theorem eq_self_of_finiteEndomorphismPower_preserves_interval
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {l h : ℝ} (hlh : l ≤ h)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Icc l h) p →
        IsRealRootedIn (Icc l h) (finiteEndomorphismPower N t T p))
    {p : ℝ[X]} (hpdeg : p.natDegree ≤ N) : T p = p := by
  have hshift (n : ℕ) (hn : n ≤ N) : T ((X - C l) ^ n) = (X - C l) ^ n := by
    have hm : ((X - C l) ^ n).Monic := (monic_X_sub_C l).pow n
    have hd : ((X - C l) ^ n).natDegree ≤ N := by simpa using hn
    have hr : IsRealRootedIn (Icc l h) ((X - C l) ^ n) :=
      (IsRealRootedIn.X_sub_C (S := Icc l h) ⟨le_rfl, hlh⟩).pow n
    have heq := finiteEndomorphismPower_eq_self_of_interval_roots T N hT hm hd
      (fun t ht => hpres t ht _ hd (by rw [hm.leadingCoeff]; norm_num) hr) 1
    have hpin : (X - C l) ^ n ∈ degreeLT ℝ (N + 1) :=
      mem_degreeLT.mpr ((degree_le_of_natDegree_le hd).trans_lt
        (by exact_mod_cast Nat.lt_succ_self N))
    rwa [finiteEndomorphismPower_one_apply N T hT hpin] at heq
  let q := taylor l p
  have hqdeg : q.natDegree ≤ N := by simpa only [q, natDegree_taylor] using hpdeg
  have hcomp : q.comp (X - C l) = p := by
    simp [q, Polynomial.taylor_apply, Polynomial.comp_assoc]
  rw [← hcomp]
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, map_sum,
    Polynomial.linearMap_C_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hshift n (by have := mem_range.mp hn; lia)]

/-- The general monic triangular finite-log embedding on a nonempty bounded interval
preserves standard rooted polynomials exactly when its time-one map is the identity. -/
theorem finiteEndomorphismPower_preserves_interval_iff
    (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    {l h : ℝ} (hlh : l ≤ h) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Icc l h) p →
        IsRealRootedIn (Icc l h) (finiteEndomorphismPower N t T p)) ↔
      ∀ p : ℝ[X], p.natDegree ≤ N → T p = p := by
  constructor
  · intro hpres p hp
    exact eq_self_of_finiteEndomorphismPower_preserves_interval T N hT hlh hpres hp
  · intro hfix t _ p hp _ hr
    rwa [finiteEndomorphismPower_eq_self_of_eq_self N T hT hfix t hp]

end RealRooted.GeneratorClassification
