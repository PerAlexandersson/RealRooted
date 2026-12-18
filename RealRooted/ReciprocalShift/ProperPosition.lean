module

import RealRooted.Mathlib.Data.List.Interleave.Padding
import RealRooted.Mathlib.Data.List.Sort.Endpoint
import RealRooted.ReciprocalShift.Interlacing.Inversion
import RealRooted.ReciprocalShift.Interlacing
public import RealRooted.PFPolynomial

/-!
# Interlacing under reciprocal shifts

This module proves that a degree-padded reciprocal shift reverses a proper
position pair of PF polynomials. The generic list endpoint and inverse-root
transport facts live in lower layers.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Filtering the zero endpoint leaves a strictly negative list whose inverse
remains nonpositive. -/
private theorem filtered_inverse_data (l : List ℝ)
    (hsorted : l.Pairwise (· ≤ ·)) (hnonpos : ∀ x ∈ l, x ≤ 0) :
    let neg := l.filter (fun r ↦ decide (r ≠ 0))
    let inv := neg.reverse.map (fun r ↦ 1 / r)
    l = neg ++ List.replicate (l.count 0) 0 ∧
      (∀ x ∈ neg, x < 0) ∧
      neg.length + l.count 0 = l.length ∧
      ∀ x ∈ inv, x ≤ 0 := by
  dsimp only
  have hdecomp := List.eq_filter_ne_append_replicate_count hsorted hnonpos
  refine ⟨hdecomp, ?_, by grind, ?_⟩
  · grind
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_reverse] at hy
    exact (one_div_neg.mpr (by grind)).le

/-- Inverting interleaved lists allows equal padding or one extra zero on the first list. -/
private theorem padded_inverse_shapes {ss rs : List ℝ} (k : ℕ)
    (hss_sorted : ss.Pairwise (· ≤ ·)) (hrs_sorted : rs.Pairwise (· ≤ ·))
    (hss_nonpos : ∀ x ∈ ss, x ≤ 0) (hrs_nonpos : ∀ x ∈ rs, x ≤ 0)
    (h : List.Interleaves (· ≤ ·) ss rs) :
    let S := (ss.filter fun r ↦ decide (r ≠ 0)).reverse.map (fun r ↦ 1 / r)
    let R := (rs.filter fun r ↦ decide (r ≠ 0)).reverse.map (fun r ↦ 1 / r)
    let shape := fun a b : List ℝ ↦ (a.length + 1 = b.length ∧ ListInterlaces a b) ∨
      (a.length = b.length ∧ ListAlternates a b)
    shape (S ++ List.replicate k 0) (R ++ List.replicate k 0) ∧
      shape (R ++ List.replicate k 0) (S ++ List.replicate (k + 1) 0) := by
  dsimp only
  set ssneg := ss.filter (fun r ↦ decide (r ≠ 0))
  set rsneg := rs.filter (fun r ↦ decide (r ≠ 0))
  set Mss := ssneg.reverse.map (fun r ↦ 1 / r)
  set Mrs := rsneg.reverse.map (fun r ↦ 1 / r)
  obtain ⟨hss_decomp, hssneg_neg, _, hMss_neg⟩ :=
    filtered_inverse_data ss hss_sorted hss_nonpos
  obtain ⟨hrs_decomp, hrsneg_neg, _, hMrs_neg⟩ :=
    filtered_inverse_data rs hrs_sorted hrs_nonpos
  rw [hss_decomp, hrs_decomp] at h
  have hcore : List.Interleaves (· ≤ ·) ssneg rsneg :=
    h.drop_replicate_of_lt hssneg_neg hrsneg_neg
  have hcore_length := (List.interleaves_iff_length_isChain_interleave.mp hcore).1
  simp only [wcovBy_iff_eq_or_covBy, Nat.covBy_iff_add_one_eq] at hcore_length
  rcases hcore_length with hsame | hsucc
  · have hmap : List.Interleaves (· ≤ ·) Mrs Mss :=
      interleaves_reverse_map_one_div_of_length_eq ssneg rsneg
        hssneg_neg hrsneg_neg hsame hcore
    have hlen : Mrs.length = Mss.length := by simp [Mrs, Mss, hsame]
    obtain ⟨heq, hplus⟩ := hmap.append_replicate_right_of_length_eq hlen (le_refl 0)
      (fun x hx ↦ hx.elim (hMrs_neg x) (hMss_neg x)) k
    have he : (Mss ++ List.replicate k 0).length = (Mrs ++ List.replicate k 0).length := by
      simp [hlen]
    have hp : (Mrs ++ List.replicate k 0).length + 1 =
        (Mss ++ List.replicate (k + 1) 0).length := by simp [hlen, Nat.add_assoc]
    exact ⟨.inr ⟨he, listAlternates_of_interleaves_of_length he heq⟩,
      .inl ⟨hp, listInterlaces_of_interleaves_of_length hp hplus⟩⟩
  · have hmap : List.Interleaves (· ≤ ·) Mss Mrs :=
      interleaves_reverse_map_one_div_of_length_add_one_eq ssneg rsneg
        hssneg_neg hrsneg_neg hsucc hcore
    have hlen : Mss.length + 1 = Mrs.length := by simp [Mrs, Mss, hsucc]
    obtain ⟨heq, hplus⟩ := hmap.append_replicate_left_of_length_add_one_eq hlen (le_refl 0)
      (fun x hx ↦ hx.elim (hMss_neg x) (hMrs_neg x)) k
    have he : (Mss ++ List.replicate k 0).length + 1 = (Mrs ++ List.replicate k 0).length := by
      simp only [List.length_append, List.length_replicate]
      lia
    have hp : (Mrs ++ List.replicate k 0).length =
        (Mss ++ List.replicate (k + 1) 0).length := by
      simp only [List.length_append, List.length_replicate]
      lia
    exact ⟨.inl ⟨he, listInterlaces_of_interleaves_of_length he heq⟩,
      .inr ⟨hp, listAlternates_of_interleaves_of_length hp hplus⟩⟩

/-- A bounded PF reciprocal shift is nonzero and split when its input is nonzero. -/
private theorem reciprocalShift_ne_zero_and_splits {D : ℕ} {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hp0 : p ≠ 0) (hdeg : p.natDegree ≤ D) :
    reciprocalShift D p ≠ 0 ∧ (reciprocalShift D p).Splits := by
  have hpf := IsPFPolynomial.reciprocalShift hp hdeg
  refine ⟨fun hzero ↦ hp0 (Polynomial.reflect_eq_zero_iff.mp hzero), ?_⟩
  rcases hpf.2.1 with hzero | hsplits
  · simp_all
  · grind

/-- At a common degree bound, reciprocal shift reverses a strictly interlacing pair
of PF polynomials. -/
theorem reciprocalShift_reverses_strictInterl
    {D : ℕ} {p q : ℝ[X]} (hp : IsPFPolynomial p) (hq : IsPFPolynomial q)
    (hpd : p.natDegree ≤ D) (hqd : q.natDegree ≤ D) (hpq : StrictInterl p q) :
    StrictInterl (reciprocalShift D q) (reciprocalShift D p) := by
  obtain ⟨⟨hp_ne, hp_splits⟩, ⟨hq_ne, hq_splits⟩, ss, rs, hss_sorted, hrs_sorted,
    hss_roots, hrs_roots, hshape⟩ := hpq
  have hss_nonpos : ∀ x ∈ ss, x ≤ 0 :=
    fun x hx => hp.2.2 x (by rw [← hss_roots]; exact_mod_cast hx)
  have hrs_nonpos : ∀ x ∈ rs, x ≤ 0 :=
    fun x hx => hq.2.2 x (by rw [← hrs_roots]; exact_mod_cast hx)
  set SSout := (rs.filter fun r ↦ decide (r ≠ 0)).reverse.map (fun r ↦ 1 / r)
    ++ List.replicate (D - q.natDegree) 0 with hSSout
  set RSout := (ss.filter fun r ↦ decide (r ≠ 0)).reverse.map (fun r ↦ 1 / r)
    ++ List.replicate (D - p.natDegree) 0 with hRSout
  have hSSsorted : SSout.Pairwise (· ≤ ·) :=
    reciprocalShift_model_sorted rs _ hrs_sorted hrs_nonpos
  have hRSsorted : RSout.Pairwise (· ≤ ·) :=
    reciprocalShift_model_sorted ss _ hss_sorted hss_nonpos
  have hSSroots : (SSout : Multiset ℝ) = (reciprocalShift D q).roots :=
    reciprocalShift_model_roots hq_ne hq_splits hqd rs hrs_roots
  have hRSroots : (RSout : Multiset ℝ) = (reciprocalShift D p).roots :=
    reciprocalShift_model_roots hp_ne hp_splits hpd ss hss_roots
  have hrecipQ := reciprocalShift_ne_zero_and_splits hq hq_ne hqd
  have hrecipP := reciprocalShift_ne_zero_and_splits hp hp_ne hpd
  refine ⟨hrecipQ, hrecipP, SSout, RSout, hSSsorted, hRSsorted, hSSroots, hRSroots, ?_⟩
  have hss_length : ss.length = p.natDegree := by
    rw [← Multiset.coe_card, hss_roots, Polynomial.splits_iff_card_roots.mp hp_splits]
  have hrs_length : rs.length = q.natDegree := by
    rw [← Multiset.coe_card, hrs_roots, Polynomial.splits_iff_card_roots.mp hq_splits]
  rcases hshape with ⟨hlensucc, hinterlace⟩ | ⟨hlensame, halternates⟩
  · have he : D - p.natDegree = D - q.natDegree + 1 := by lia
    rw [hSSout, hRSout, he]
    exact (padded_inverse_shapes _ hss_sorted hrs_sorted hss_nonpos hrs_nonpos
      ((listInterlaces_iff_interleaves_of_length hlensucc).mp hinterlace)).2
  · have he : D - p.natDegree = D - q.natDegree := by lia
    rw [hSSout, hRSout, he]
    exact (padded_inverse_shapes _ hrs_sorted hss_sorted hrs_nonpos hss_nonpos
      ((listAlternates_iff_interleaves_of_length hlensame).mp halternates)).1

/-- At a common degree bound, reflection reverses an interlacing pair of PF polynomials. -/
theorem reciprocalShift_reverses_interl
    {n : ℕ} {p q : ℝ[X]}
    (hp : IsPFPolynomial p) (hq : IsPFPolynomial q)
    (hpdeg : p.natDegree ≤ n) (hqdeg : q.natDegree ≤ n)
    (hpq : Interl p q) :
    Interl (q.reflect n) (p.reflect n) := by
  rcases hpq with hpzero | hqzero | hpq
  · subst p
    simpa using interl_zero_right (q.reflect n)
  · subst q
    simpa using interl_zero_left (p.reflect n)
  · exact (reciprocalShift_reverses_strictInterl hp hq hpdeg hqdeg hpq).toInterl

end RealRooted

open Polynomial

namespace RealRooted

/-- The reciprocal `X ^ D p(1 / X)` reverses interlacing of PF polynomials of
degree at most `D`. -/
theorem StrictInterl.reciprocalShift {D : ℕ} {p q : ℝ[X]} (hp : IsPFPolynomial p)
    (hq : IsPFPolynomial q) (hpd : p.natDegree ≤ D) (hqd : q.natDegree ≤ D)
    (hpq : StrictInterl p q) :
    StrictInterl (reciprocalShift D q) (reciprocalShift D p) :=
  reciprocalShift_reverses_strictInterl hp hq hpd hqd hpq

end RealRooted
