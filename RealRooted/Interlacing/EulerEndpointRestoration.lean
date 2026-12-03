module

public import RealRooted.SimpleRoots
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Derivative.Interlacing
import RealRooted.Interlacing.Residue
import RealRooted.MaWang.StrictSigns.Assembly
import RealRooted.MaWang.StrictSigns.RootSigns
import RealRooted.DegreeDropReversal

/-!
# Restoring two endpoints after a reciprocal Euler step

The endpoint-restoration argument in the unpublished A099759 short proof.
The signs at a lower-degree reciprocal row give the interior roots. A negative
value between its last root and zero gives two exterior roots on the right;
reciprocity supplies two disjoint exterior roots on the left.
-/

public section

open Polynomial

namespace RealRooted

/-- Two right-hand sign changes and inversion give four disjoint exterior roots. -/
private theorem exists_exterior_roots_of_reciprocal_endpoint_signs
    {g P : ℝ[X]} (hg : HasPosLeadingCoeff g) (hs : g.Splits)
    (hgs : HasSimpleRoots g) (hgrec : g.reverse = g) (hPrec : P.reverse = P)
    (hP0 : 0 < P.eval 0)
    (hflux : ∀ r, g.IsRoot r → 0 < P.eval r * g.derivative.eval r)
    {rmax : ℝ} (hrmax : g.IsRoot rmax) (hmax : ∀ r, g.IsRoot r → r ≤ rmax)
    {s : ℝ} (hs0 : 0 < s) (hsmall : P.eval (-s) < 0)
    (hrootbound : ∀ r, g.IsRoot r → r < -s) :
    ∃ u v : ℝ, rmax < u ∧ u < v ∧ v < 0 ∧ P.IsRoot u ∧ P.IsRoot v ∧
      P.IsRoot u⁻¹ ∧ P.IsRoot v⁻¹ ∧ ∀ r, g.IsRoot r → u⁻¹ < r := by
  have hinv {p : ℝ[X]} (hp : p.reverse = p) {r : ℝ} (hr : p.IsRoot r) (hr0 : r ≠ 0) :
      p.IsRoot r⁻¹ := by
    have he := (DegreeDropReversal.isRoot_reflect_inv_iff (p := p) hr0 le_rfl).mpr hr
    change p.reverse.IsRoot r⁻¹ at he
    rwa [hp] at he
  have hcountP : g.roots.countP (rmax < ·) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro r hr
    exact not_lt_of_ge (hmax r (isRoot_of_mem_roots hr))
  have hdpos : 0 < g.derivative.eval rmax := by
    have he := deriv_at_root_sign hs hg rmax ((mem_roots hg.ne_zero).mpr hrmax)
      (Multiset.count_eq_one_of_mem hgs.roots_nodup ((mem_roots hg.ne_zero).mpr hrmax))
    simpa only [hcountP, pow_zero, mul_one] using he
  have hPrmax : 0 < P.eval rmax := by nlinarith only [hflux rmax hrmax, hdpos]
  obtain ⟨u, hru, hus, hPu⟩ := MaWang.exists_isRoot_between_of_eval_mul_neg
    (hrootbound rmax hrmax) (mul_neg_of_pos_of_neg hPrmax hsmall)
  obtain ⟨v, hsv, hv0, hPv⟩ := MaWang.exists_isRoot_between_of_eval_mul_neg
    (neg_neg_of_pos hs0) (mul_neg_of_neg_of_pos hsmall hP0)
  have hu0 : u < 0 := hus.trans (neg_neg_of_pos hs0)
  have huv : u < v := hus.trans hsv
  have hPui := hinv hPrec hPu hu0.ne
  have hPvi := hinv hPrec hPv hv0.ne
  have hleft : ∀ r, g.IsRoot r → u⁻¹ < r := by
    intro r hr
    have hr0 : r < 0 := (hrootbound r hr).trans (neg_neg_of_pos hs0)
    have hri := hinv hgrec hr hr0.ne
    have hri_u : r⁻¹ < u := (hmax _ hri).trans_lt hru
    simpa only [inv_inv] using
      (inv_lt_inv_of_neg hu0 (inv_neg''.mpr hr0)).mpr hri_u
  exact ⟨u, v, hru, huv, hv0, hPu, hPv, hPui, hPvi, hleft⟩

/-- A list of distinct negative roots exhausting the degree determines the full root multiset. -/
private theorem splits_nodup_neg_of_complete_root_list {P : ℝ[X]} {L : List ℝ}
    (hP : P ≠ 0) (hLnodup : L.Nodup) (hLroots : ∀ r ∈ L, P.IsRoot r ∧ r < 0)
    (hLlen : L.length = P.natDegree) :
    P.Splits ∧ P.roots.Nodup ∧ ∀ r ∈ P.roots, r < 0 := by
  have hsub : (L : Multiset ℝ) ≤ P.roots := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hLnodup)]
    intro r hr
    exact (mem_roots hP).mpr (hLroots r (Multiset.mem_coe.mp hr)).1
  have heq : (L : Multiset ℝ) = P.roots :=
    Multiset.eq_of_le_of_card_le hsub (by rw [Multiset.coe_card, hLlen]; exact card_roots' P)
  refine ⟨splits_iff_card_roots.mpr (by rw [← heq, Multiset.coe_card, hLlen]), ?_, ?_⟩
  · rw [← heq]
    exact Multiset.coe_nodup.mpr hLnodup
  · intro r hr
    rw [← heq] at hr
    exact (hLroots r (Multiset.mem_coe.mp hr)).2

/-- Reciprocal endpoint restoration across a degree gap of three. All roots
are simple and negative once the interior signs and a right-hand negative
witness are known. -/
theorem splits_nodup_neg_of_reciprocal_endpoint_signs
    {g P : ℝ[X]} (hg : HasPosLeadingCoeff g) (hs : g.Splits)
    (hgs : HasSimpleRoots g) (hgd : g.natDegree ≠ 0)
    (hgrec : g.reverse = g) (hPrec : P.reverse = P)
    (hP : P ≠ 0) (hdegree : P.natDegree = g.natDegree + 3)
    (hP0 : 0 < P.eval 0)
    (hflux : ∀ r, g.IsRoot r → 0 < P.eval r * g.derivative.eval r)
    {s : ℝ} (hs0 : 0 < s)
    (hsmall : P.eval (-s) < 0)
    (hrootbound : ∀ r, g.IsRoot r → r < -s) :
    P.Splits ∧ P.roots.Nodup ∧ ∀ r ∈ P.roots, r < 0 := by
  have hder := interlaces_derivative_of_pos_natDegree hg.ne_zero hs hg (by lia)
  obtain ⟨_, hderrr, _, rs, ss, hrs, _, hreq, hseq, hinter⟩ := hder
  have hrslen : rs.length = g.natDegree := by
    rw [← Multiset.coe_card, hreq, splits_iff_card_roots.mp hs]
  have hrsne : rs ≠ [] := by intro he; simp only [he, List.length_nil] at hrslen; lia
  have hroot {r : ℝ} (hr : r ∈ rs) : g.IsRoot r := by
    apply isRoot_of_mem_roots
    rw [← hreq]
    exact Multiset.mem_coe.mpr hr
  have hconsecutive : ∀ pre : List ℝ, ∀ {r₁ r₂ : ℝ} {rest : List ℝ},
      rs = pre ++ r₁ :: r₂ :: rest → P.eval r₁ * P.eval r₂ < 0 := by
    intro pre r₁ r₂ rest heq
    have hr₁ : g.IsRoot r₁ := hroot (by rw [heq]; simp)
    have hr₂ : g.IsRoot r₂ := hroot (by rw [heq]; simp)
    have hd := MaWang.eval_mul_eval_nonpos_of_interlacing_consecutive hderrr.2
      hrs hseq hinter heq
    have hdneg : g.derivative.eval r₁ * g.derivative.eval r₂ < 0 :=
      lt_of_le_of_ne hd (mul_ne_zero
        (hgs.eval_derivative_ne_zero hr₁) (hgs.eval_derivative_ne_zero hr₂))
    have he : 0 < (P.eval r₁ * P.eval r₂) *
        (g.derivative.eval r₁ * g.derivative.eval r₂) := by
      convert mul_pos (hflux r₁ hr₁) (hflux r₂ hr₂) using 1
      ring
    exact ((mul_pos_iff.mp he).resolve_left (by intro hp; linarith [hp.2])).1
  obtain ⟨inner, hinnerlen, hinnerinter, hinnerroot, hinnerorder⟩ :=
    MaWang.exists_roots_strictly_interlacing_of_consecutive_signs hrs hconsecutive
  let rmax := rs.getLast hrsne
  have hrmax : g.IsRoot rmax := hroot (List.getLast_mem hrsne)
  have hmax : ∀ r, g.IsRoot r → r ≤ rmax := by
    intro r hr
    apply hrs.rel_getLast
    apply Multiset.mem_coe.mp
    rw [hreq]
    exact (mem_roots hg.ne_zero).mpr hr
  obtain ⟨u, v, hru, huv, hv0, hPu, hPv, hPui, hPvi, hleft⟩ :=
    exists_exterior_roots_of_reciprocal_endpoint_signs hg hs hgs hgrec hPrec hP0
      hflux hrmax hmax hs0 hsmall hrootbound
  have hu0 : u < 0 := huv.trans hv0
  have hvui : v⁻¹ < u⁻¹ := (inv_lt_inv_of_neg hv0 hu0).mpr huv
  have hui0 : u⁻¹ < 0 := inv_neg''.mpr hu0
  have hvi0 : v⁻¹ < 0 := inv_neg''.mpr hv0
  have hinner_u : ∀ r ∈ inner, r < u := fun r hr =>
    (listInterlaces_all_le_getLast hrsne hrs hinnerinter r hr).trans_lt hru
  have hleftinner : ∀ r ∈ inner, u⁻¹ < r := by
    cases rs with
    | nil => exact False.elim (hrsne rfl)
    | cons r rs =>
      intro t ht
      exact (hleft r (hroot (by simp))).trans_le
        (listInterlaces_all_ge inner rs r hinnerinter t ht)
  let L := v⁻¹ :: u⁻¹ :: (inner ++ [u, v])
  have hright : (inner ++ [u, v]).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hinnerorder, by simpa using huv, ?_⟩
    intro r hr t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hinner_u r hr
    · exact (hinner_u r hr).trans huv
  have hleftall : ∀ t ∈ inner ++ [u, v], u⁻¹ < t := by
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | rfl
    · exact hleftinner t ht
    · exact (hleft rmax hrmax).trans hru
    · exact ((hleft rmax hrmax).trans hru).trans huv
  have hLorder : L.Pairwise (· < ·) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨hleftall, hright⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hvui
    · exact hvui.trans (hleftall t ht)
  have hLroots : ∀ r ∈ L, P.IsRoot r ∧ r < 0 := by
    intro r hr
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | hr | rfl | rfl
    · exact ⟨hPvi, hvi0⟩
    · exact ⟨hPui, hui0⟩
    · exact ⟨hinnerroot r hr, (hinner_u r hr).trans hu0⟩
    · exact ⟨hPu, hu0⟩
    · exact ⟨hPv, hv0⟩
  have hLnodup : L.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hLorder.imp (fun h => h.ne))
  have hLlen : L.length = P.natDegree := by
    simp only [L, List.length_cons, List.length_append,
      List.length_nil] at ⊢
    lia
  exact splits_nodup_neg_of_complete_root_list hP hLnodup hLroots hLlen

end RealRooted
