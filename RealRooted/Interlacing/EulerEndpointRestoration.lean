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
    exact fun r hr => not_lt_of_ge (hmax r (isRoot_of_mem_roots hr))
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
    exact fun r hr => (mem_roots hP).mpr (hLroots r (Multiset.mem_coe.mp hr)).1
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
  obtain ⟨_, hderrr, _, rs, ss, hrs, _, hreq, hseq, hinter⟩ :=
    interlaces_derivative_of_pos_natDegree hg.ne_zero hs hg (by lia)
  have hrslen : rs.length = g.natDegree := by
    rw [← Multiset.coe_card, hreq, splits_iff_card_roots.mp hs]
  have hroot {r : ℝ} (hr : r ∈ rs) : g.IsRoot r :=
    isRoot_of_mem_roots (hreq ▸ Multiset.mem_coe.mpr hr)
  obtain ⟨inner, hinnerlen, hinnerinter, hinnerroot, hinnerorder⟩ :=
    MaWang.exists_roots_strictly_interlacing_of_consecutive_signs hrs
      fun pre r₁ r₂ rest heq => by
        have hr₁ : g.IsRoot r₁ := hroot (by simp [heq])
        have hr₂ : g.IsRoot r₂ := hroot (by simp [heq])
        have hd : g.derivative.eval r₁ * g.derivative.eval r₂ < 0 :=
          (MaWang.eval_mul_eval_nonpos_of_interlacing_consecutive hderrr.2 hrs hseq hinter
            heq).lt_of_ne (mul_ne_zero (hgs.eval_derivative_ne_zero hr₁)
              (hgs.eval_derivative_ne_zero hr₂))
        nlinarith [mul_pos (hflux r₁ hr₁) (hflux r₂ hr₂)]
  have hrsne : rs ≠ [] := List.ne_nil_of_length_pos (by lia)
  have hrmax : g.IsRoot (rs.getLast hrsne) := hroot (List.getLast_mem hrsne)
  obtain ⟨u, v, hru, huv, hv0, hPu, hPv, hPui, hPvi, hleft⟩ :=
    exists_exterior_roots_of_reciprocal_endpoint_signs hg hs hgs hgrec hPrec hP0
      hflux hrmax (fun r hr => hrs.rel_getLast (by
        rw [← Multiset.mem_coe, hreq]; exact (mem_roots hg.ne_zero).mpr hr)) hs0 hsmall
      hrootbound
  have hI : ∀ t ∈ inner, u⁻¹ < t ∧ t < u := fun t ht =>
    ⟨(hleft _ (hroot (List.head_mem hrsne))).trans_le (listInterlaces_all_ge inner rs.tail _
      (by rwa [List.cons_head_tail]) t ht),
      (listInterlaces_all_le_getLast hrsne hrs hinnerinter t ht).trans_lt hru⟩
  have := (hleft _ hrmax).trans hru
  have := (inv_lt_inv_of_neg hv0 (huv.trans hv0)).mpr huv
  have := inv_neg''.mpr hv0
  refine splits_nodup_neg_of_complete_root_list (L := v⁻¹ :: u⁻¹ :: (inner ++ [u, v])) hP
    (List.nodup_iff_pairwise_ne.mpr (List.Pairwise.imp ne_of_lt ?_)) ?_ (by simp; lia)
  · simp only [List.pairwise_cons, List.pairwise_append, List.mem_cons, List.mem_append]
    grind
  · simp only [List.mem_cons, List.mem_append]
    grind

end RealRooted
