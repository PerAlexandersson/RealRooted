/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Toeplitz.BandedLower
import RealRooted.Toeplitz.BandedSpectrumDilation
import RealRooted.Toeplitz.BandedCollision
import RealRooted.Mathlib.Algebra.Polynomial.Splits.FinRoots
public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedLimits
import RealRooted.Toeplitz.BandedDominance
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Limiting spectra at simple-root parameters of banded symbols

The lower inclusion in `BandedLower` and the generic upper inclusion identify
zero limits at simple-root parameters. We remove the primitive-support
hypothesis by writing `Q = expand ℂ d Q₀` and `r = d * r₀`, where
`d = gcd r (Q.support.gcd id)`. Power-map fibers have exactly `d` labels,
so a strict central gap of the reduced roots gives a strict central gap of
the original roots. A central tie therefore descends to the primitive symbol,
and its zero limits lift through the residue blocks in `BandedSpectrumDilation`.
A nonreal tie for a real symbol forces every sufficiently late characteristic
polynomial to fail to split over the reals.
Root-collision parameters remain open in the general-band extension of issue #2529.

The full spectral target is P. Schmidt and F. Spitzer, *The Toeplitz matrices
of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). The results here are preparatory or restricted as stated.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology Metric

namespace RealRooted.Toeplitz

/-- Coefficient maps commute with finite sections of a general banded symbol. -/
theorem laurentSection_bandedSymbol_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (Q : R[X]) (r n : ℕ) :
    laurentSection (bandedSymbol (Q.map f) r) n =
      (laurentSection (bandedSymbol Q r) n).map f := by
  ext i j
  simp only [laurentSection, bandedSymbol, Matrix.map_apply, coeff_map]
  split_ifs
  · exact (map_zero f).symm
  · rfl

/-- A strict central gap excludes late zeros near a simple-root parameter of
any general band, independently of a common divisor in the band exponents. -/
theorem eventually_ne_zero_bandedSymbol_of_modulus_gap {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ) (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t ≠ 0 := by
  apply eventually_ne_zero_bandedSymbol_of_simple_roots Q hN hr (by lia) hQ t₀ w hinj hf
    (largestRootSubset r s) (card_largestRootSubset r s)
  intro i hi j hj
  rw [mem_largestRootSubset] at hi hj
  exact (hmono (show i ≤ (⟨r - 1, by lia⟩ : Fin (r + s)) by
    change i.val ≤ r - 1; lia)).trans_lt
    (hgap.trans_le (hmono (show (⟨r, by lia⟩ : Fin (r + s)) ≤ j by
      change r ≤ j.val; lia)))

/-- Contraction inverts expansion when all supported exponents are divisible. -/
private theorem expand_contract_of_dvd_support (Q : ℂ[X]) {d : ℕ} (hd : 0 < d)
    (hdiv : ∀ k ∈ Q.support, d ∣ k) :
    expand ℂ d (Q.contract d) = Q := by
  ext k
  rw [coeff_expand hd]
  split_ifs with hk
  · rw [coeff_contract hd.ne', Nat.div_mul_cancel hk]
  · exact (notMem_support_iff.mp (fun h => hk (hdiv k h))).symm

/-- Every genuine negative bandwidth has a primitive polynomial expansion. -/
private theorem exists_coprime_bandedSymbol_expand (Q : ℂ[X]) {r : ℕ} (hr : 0 < r) :
    ∃ d r₀ : ℕ, ∃ Q₀ : ℂ[X], 0 < d ∧ 0 < r₀ ∧ r = d * r₀ ∧
      Q = expand ℂ d Q₀ ∧ Nat.Coprime r₀ (Q₀.support.gcd id) := by
  let g := Q.support.gcd id
  let d := r.gcd g
  have hd : 0 < d := Nat.gcd_pos_of_pos_left g hr
  have hdr : d ∣ r := Nat.gcd_dvd_left r g
  have hdg : d ∣ g := Nat.gcd_dvd_right r g
  have hdiv (k : ℕ) (hk : k ∈ Q.support) : d ∣ k :=
    hdg.trans (Finset.gcd_dvd hk)
  have he : expand ℂ d (Q.contract d) = Q :=
    expand_contract_of_dvd_support Q hd hdiv
  have hq : (Q.contract d).support.gcd id ∣ g / d := by
    apply (Nat.dvd_div_iff_mul_dvd hdg).mpr
    apply Finset.dvd_gcd_iff.mpr
    intro k hk
    have hdk := hdiv k hk
    have hk' : k / d ∈ (Q.contract d).support := by
      rw [mem_support_iff, coeff_contract hd.ne', Nat.div_mul_cancel hdk]
      exact mem_support_iff.mp hk
    have h : (Q.contract d).support.gcd id ∣ k / d := Finset.gcd_dvd hk'
    obtain ⟨a, ha⟩ := h
    refine ⟨a, ?_⟩
    change k = d * (Q.contract d).support.gcd id * a
    rw [← Nat.mul_div_cancel' hdk, ha, mul_assoc]
  refine ⟨d, r / d, Q.contract d, hd, ?_, (Nat.mul_div_cancel' hdr).symm, he.symm, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd hr hdr) hd
  · exact (Nat.coprime_div_gcd_div_gcd hd).of_dvd_right hq

/-- Separability descends through a positive polynomial expansion. -/
private theorem separable_of_expand {P : ℂ[X]} {d : ℕ} (hd : 0 < d)
    (h : (expand ℂ d P).Separable) : P.Separable := by
  rw [separable_def, derivative_expand] at h
  exact (isCoprime_expand hd.ne').mp h.of_mul_right_left

/-- A separable complex polynomial has a distinct root list sorted by modulus. -/
private theorem exists_sorted_roots {P : ℂ[X]} {N : ℕ} (hN : P.natDegree = N)
    (hsep : P.Separable) :
    ∃ v : Fin N → ℂ, Function.Injective v ∧ Monotone (fun i => ‖v i‖) ∧
      P = C P.leadingCoeff * ∏ i, (X - C (v i)) := by
  obtain ⟨u, hu, hf⟩ := (IsAlgClosed.splits P).exists_fin_eq_C_mul_prod
  have huj : Function.Injective u := by
    have hn := Polynomial.nodup_roots hsep
    rw [← hu, Multiset.nodup_map_iff_inj_on univ.nodup] at hn
    exact fun i j hij => hn i (mem_univ i) j (mem_univ j) hij
  let e : Fin N ≃ Fin P.natDegree := finCongr hN.symm
  let w := u ∘ e
  let σ := Tuple.sort (fun i => ‖w i‖)
  refine ⟨w ∘ σ, (huj.comp e.injective).comp σ.injective, ?_, ?_⟩
  · exact Tuple.monotone_sort (fun i => ‖w i‖)
  · calc
      P = C P.leadingCoeff * ∏ i, (X - C (u i)) := hf
      _ = _ := congrArg (C P.leadingCoeff * ·)
        (Fintype.prod_equiv (σ.trans e) _ _ (fun _ => rfl)).symm

/-- A degree-sized distinct root alphabet saturates every power-map fiber. -/
private theorem card_fiber_pow {N M d : ℕ} (hd : 0 < d) (hN : N = d * M)
    (w : Fin N → ℂ) (hw : Function.Injective w) (v : Fin M → ℂ)
    (f : Fin N → Fin M) (hf : ∀ i, w i ^ d = v (f i)) (j : Fin M) :
    #{i | f i = j} = d := by
  classical
  have hle (k : Fin M) : #{i | f i = k} ≤ d := by
    calc
      #{i | f i = k} = ((univ.filter fun i => f i = k).image w).card :=
        (card_image_of_injective _ hw).symm
      _ ≤ (nthRoots d (v k)).toFinset.card := by
        apply card_le_card
        intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        rw [Multiset.mem_toFinset, mem_nthRoots hd, hf, (mem_filter.mp hi).2]
      _ ≤ (nthRoots d (v k)).card := Multiset.toFinset_card_le _
      _ ≤ d := card_nthRoots d (v k)
  have hsum : (∑ k : Fin M, #{i | f i = k}) = ∑ _k : Fin M, d := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ, filter_true, card_univ, Fintype.card_fin,
      sum_const, smul_eq_mul, hN, Nat.mul_comm]
  exact (sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum j (mem_univ j)

/-- A strict gap in the reduced alphabet yields a strict gap in its power lifts. -/
private theorem modulus_gap_of_pow {N M r q d : ℕ} (hd : 0 < d)
    (hN : N = d * M) (hr : r = d * q) (hq : 0 < q) (hqM : q < M)
    (hrN : r < N) (w : Fin N → ℂ) (hw : Function.Injective w)
    (hmw : Monotone fun i => ‖w i‖) (v : Fin M → ℂ)
    (hmv : Monotone fun i => ‖v i‖) (f : Fin N → Fin M)
    (hf : ∀ i, w i ^ d = v (f i))
    (hgap : ‖v ⟨q - 1, by lia⟩‖ < ‖v ⟨q, hqM⟩‖) :
    ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, hrN⟩‖ := by
  classical
  have hrp : 0 < r := by rw [hr]; exact Nat.mul_pos hd hq
  let A := univ.filter fun i => f i < (⟨q, hqM⟩ : Fin M)
  have hA : A.card = r := by
    have he := sum_card_fiberwise_eq_card_filter univ (Iio (⟨q, hqM⟩ : Fin M)) f
    simp only [mem_Iio] at he
    change #{i | f i < (⟨q, hqM⟩ : Fin M)} = r
    rw [← he]
    simp only [card_fiber_pow hd hN w hw v f hf, sum_const, smul_eq_mul, Fin.card_Iio]
    exact (Nat.mul_comm q d).trans hr.symm
  obtain ⟨i, hi, hni⟩ := exists_mem_notMem_of_card_lt_card
    (show (Iio (⟨r - 1, by lia⟩ : Fin N)).card < A.card by
      rw [Fin.card_Iio, hA]; lia)
  obtain ⟨j, hj, hnj⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (Iic (⟨r, hrN⟩ : Fin N)).card by rw [Fin.card_Iic, hA]; lia)
  have hiq : (f i).val ≤ q - 1 := by
    have h := (mem_filter.mp hi).2
    change (f i).val < q at h
    lia
  have hjq : q ≤ (f j).val := by
    have h : ¬f j < (⟨q, hqM⟩ : Fin M) := by simpa only [A, mem_filter, mem_univ,
      true_and] using hnj
    exact le_of_not_gt h
  have hp : ‖w i‖ ^ d < ‖w j‖ ^ d := by
    rw [← norm_pow, hf, ← norm_pow, hf]
    exact (hmv hiq).trans_lt (hgap.trans_le (hmv hjq))
  have hri : (⟨r - 1, by lia⟩ : Fin N) ≤ i := by
    simpa only [mem_Iio, not_lt] using hni
  exact (hmw hri).trans_lt
    ((lt_of_pow_lt_pow_left₀ d (norm_nonneg _) hp).trans_le (hmw (mem_Iic.mp hj)))

/-- Central ties descend through expansion; power fibers retain multiplicities. -/
private theorem modulus_tie_of_expand {N M r q d : ℕ} (hd : 0 < d)
    (hN : N = d * M) (hr : r = d * q) (hq : 0 < q) (hqM : q < M)
    (hrN : r < N) (P : ℂ[X]) (a b : ℂ) (hb : b ≠ 0)
    (w : Fin N → ℂ) (hw : Function.Injective w)
    (hmw : Monotone fun i => ‖w i‖) (v : Fin M → ℂ)
    (hmv : Monotone fun i => ‖v i‖)
    (hfw : expand ℂ d P = C a * ∏ i, (X - C (w i)))
    (hfv : P = C b * ∏ i, (X - C (v i)))
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, hrN⟩‖) :
    ‖v ⟨q - 1, by lia⟩‖ = ‖v ⟨q, hqM⟩‖ := by
  classical
  have hex (i : Fin N) : ∃ j : Fin M, w i ^ d = v j := by
    have he : (expand ℂ d P).eval (w i) = 0 := by
      rw [hfw, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rw [prod_eq_zero (mem_univ i) (sub_self (w i)), mul_zero]
    rw [expand_eval, hfv, eval_mul, eval_C, eval_prod] at he
    have hp : ∏ j : Fin M, (w i ^ d - v j) = 0 := by
      simpa only [eval_sub, eval_X, eval_C] using (mul_eq_zero.mp he).resolve_left hb
    obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp hp
    exact ⟨j, sub_eq_zero.mp hj⟩
  choose f hf using hex
  by_contra ht
  have hgap := lt_of_le_of_ne (hmv (by change q - 1 ≤ q; lia)) ht
  exact (ne_of_lt (modulus_gap_of_pow hd hN hr hq hqM hrN w hw hmw v hmv f hf hgap)) htie

/-- The central modulus tie gives a zero limit for every band with simple roots. -/
theorem isLimitOfZeros_bandedSymbol_of_simple_modulus_tie {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ) (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ := by
  classical
  obtain ⟨d, q, P, hd, hq, hrq, hQP, hprim⟩ := exists_coprime_bandedSymbol_expand Q hr
  have hdeg : r + s = d * P.natDegree := by
    rw [← hN, hQP, natDegree_expand, Nat.mul_comm]
  have hqP : q < P.natDegree := Nat.lt_of_mul_lt_mul_left (by rw [← hrq, ← hdeg]; lia)
  let k := P.natDegree - q
  have hk : 0 < k := Nat.sub_pos_of_lt hqP
  have hNP : P.natDegree = q + k := by dsimp only [k]; lia
  have hP : P.coeff 0 ≠ 0 := by
    have he := coeff_expand_mul hd P 0
    rw [zero_mul, ← hQP] at he
    exact he ▸ hQ
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h; apply hQ; rw [h]; rfl)
  have hPa : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h; apply hP; rw [h]; rfl)
  let D := P - C t₀ * X ^ q
  have hexpand : expand ℂ d D = Q - C t₀ * X ^ r := by
    simp only [D, map_sub, map_mul, expand_C, map_pow, expand_X]
    rw [← pow_mul, ← hrq, ← hQP]
  have hsep : D.Separable := by
    apply separable_of_expand hd
    rw [hexpand, hf]
    exact (separable_prod_X_sub_C_iff.mpr hinj).unit_mul
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
  have hND : D.natDegree = q + k := (natDegree_banded_denominator P hqP t₀).trans hNP
  have hLD : D.leadingCoeff = P.leadingCoeff := by
    apply leadingCoeff_sub_of_degree_lt
    apply degree_lt_degree
    exact (natDegree_C_mul_le t₀ (X ^ q)).trans_lt (by rwa [natDegree_X_pow])
  obtain ⟨v, hv, hmv, hfv⟩ := exists_sorted_roots hND hsep
  have hfv' : P - C t₀ * X ^ q = C P.leadingCoeff * ∏ i, (X - C (v i)) := by
    simpa only [hLD] using hfv
  have hvtie : ‖v ⟨q - 1, by lia⟩‖ = ‖v ⟨q, by lia⟩‖ := by
    apply modulus_tie_of_expand hd (hdeg.trans (congrArg (d * ·) hNP)) hrq hq
      (by lia) (by lia) D Q.leadingCoeff P.leadingCoeff hPa w hinj hmono v hmv
    · rw [hexpand]
      exact hf
    · exact hfv'
    · exact htie
  have hlim := isLimitOfZeros_bandedSymbol_of_modulus_tie P hNP hq hk hP hprim t₀
    v hv hfv' hmv hvtie
  rw [hQP, hrq]
  exact isLimitOfZeros_bandedSymbol_expand P q hd hlim

/-- At every simple-root parameter of any general band, the liminf
zero-limit condition is exactly the central modulus tie. -/
theorem isLimitOfZeros_bandedSymbol_iff_of_simple_roots {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ ↔
      ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  constructor
  · intro hlim
    by_contra htie
    have hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖ :=
      lt_of_le_of_ne (hmono (by change r - 1 ≤ r; lia)) htie
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_bandedSymbol_of_modulus_gap Q hN hr hs
      hQ t₀ w hinj hf hmono hgap
    obtain ⟨n, hn, t, ht, hzero⟩ := (he.and (hlim δ hδ)).exists
    exact hn t ht hzero
  · exact isLimitOfZeros_bandedSymbol_of_simple_modulus_tie Q hN hr hs hQ t₀ w hinj hf hmono

/-- At simple-root parameters of arbitrary bands, subsequential zero limits
are exactly the same central modulus ties as liminf zero limits. -/
theorem frequently_isRoot_bandedSymbol_iff_of_simple_roots {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    (∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t = 0) ↔
      ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖ := by
  constructor
  · intro hlim
    by_contra htie
    have hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖ :=
      lt_of_le_of_ne (hmono (by change r - 1 ≤ r; lia)) htie
    obtain ⟨δ, hδ, he⟩ := eventually_ne_zero_bandedSymbol_of_modulus_gap Q hN hr hs
      hQ t₀ w hinj hf hmono hgap
    obtain ⟨n, ⟨t, ht, hzero⟩, hn⟩ := ((hlim δ hδ).and_eventually he).exists
    exact hn t ht hzero
  · intro htie δ hδ
    exact (isLimitOfZeros_bandedSymbol_of_simple_modulus_tie Q hN hr hs hQ t₀ w hinj hf
      hmono htie δ hδ).frequently

/-- Liminf and subsequential limsup zero limits agree at every simple-root parameter. -/
theorem isLimitOfZeros_iff_frequently_bandedSymbol_of_simple_roots {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ) (hinj : Function.Injective w)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖) :
    Complex.IsLimitOfZeros
        (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀ ↔
      ∀ δ > 0, ∃ᶠ n in atTop, ∃ t ∈ ball t₀ δ,
        (laurentSection (bandedSymbol Q r) n).charpoly.eval t = 0 := by
  exact (isLimitOfZeros_bandedSymbol_iff_of_simple_roots Q hN hr hs hQ t₀ w hinj hf hmono).trans
    (frequently_isRoot_bandedSymbol_iff_of_simple_roots Q hN hr hs hQ t₀ w hinj hf hmono).symm

/-- A nonreal central tie at a simple-root parameter of a real band
forces all sufficiently late characteristic polynomials to be nonsplit. -/
theorem eventually_not_splits_bandedSymbol_of_simple_roots {r s : ℕ} (Q : ℝ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    {t₀ : ℂ} (w : Fin (r + s) → ℂ)
    (hinj : Function.Injective w)
    (hf : Q.map Complex.ofRealHom - C t₀ * X ^ r =
      C (Q.map Complex.ofRealHom).leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (htie : ‖w ⟨r - 1, by lia⟩‖ = ‖w ⟨r, by lia⟩‖) (him : t₀.im ≠ 0) :
    ∀ᶠ n in atTop, ¬(laurentSection (bandedSymbol Q r) n).charpoly.Splits := by
  have hN' : (Q.map Complex.ofRealHom).natDegree = r + s := by
    rwa [natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hQ' : (Q.map Complex.ofRealHom).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero Complex.ofRealHom).mpr hQ
  have hlim := isLimitOfZeros_bandedSymbol_of_simple_modulus_tie (Q.map Complex.ofRealHom)
    hN' hr hs hQ' t₀ w hinj hf hmono htie
  have hmap (n : ℕ) :
      (laurentSection (bandedSymbol (Q.map Complex.ofRealHom) r) n).charpoly =
        ((laurentSection (bandedSymbol Q r) n).charpoly).map Complex.ofRealHom := by
    rw [laurentSection_bandedSymbol_map, Matrix.charpoly_map]
  simp_rw [hmap] at hlim
  exact RealRooted.eventually_not_splits_of_nonreal_limit him
    (Filter.Eventually.of_forall fun n => (Matrix.charpoly_monic _).ne_zero) hlim

end RealRooted.Toeplitz
