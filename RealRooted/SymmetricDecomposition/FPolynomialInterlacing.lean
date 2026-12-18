module

public import RealRooted.AffineFamily
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.PosCombo
public import RealRooted.ProductFamily
public import RealRooted.SymmetricDecomposition.FPolynomial
public import RealRooted.WagnerX
public import RealRooted.ObreschkoffContinuity

/-!
# Interlacing transport for the `f`-polynomial transform

Interlacing equivalences and positive-combination consequences of the
Brändén--Solus `f`-polynomial transform.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted

private theorem all_neg_one_lt_of_coe_eq_roots_map
    {p : ℝ[X]} (hp : HasNonnegCoeffs p) {l : List ℝ}
    (hl : (↑l : Multiset ℝ) = p.roots.map fun r => r / (1 - r)) :
    ∀ x ∈ l, -1 < x := by
  intro x hx
  have hx' : x ∈ (↑l : Multiset ℝ) := Multiset.mem_coe.mpr hx
  rw [hl] at hx'; obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx'
  exact neg_one_lt_transformedRoot (roots_nonpos_of_hasNonnegCoeffs hp r hr)

private theorem coe_map_untransformRoot_eq_roots
    {p : ℝ[X]} (hp : HasNonnegCoeffs p) {l : List ℝ}
    (hl : (↑l : Multiset ℝ) = p.roots.map fun r => r / (1 - r)) :
    (↑(l.map untransformRoot) : Multiset ℝ) = p.roots := by
  calc
    (↑(l.map untransformRoot) : Multiset ℝ) =
        (p.roots.map fun r => r / (1 - r)).map untransformRoot := by
      simpa using congrArg (fun t : Multiset ℝ => t.map untransformRoot) hl
    _ = p.roots.map (fun r => r) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r hr => ?_
      simp [untransformRoot_transformedRoot
        (roots_nonpos_of_hasNonnegCoeffs hp r hr)]
    _ = p.roots := by simp

private theorem roots_fPolynomial_eq_map_of_natDegree_eq
    {d : ℕ} {p : ℝ[X]} (hdeg : p.natDegree = d) (hne : p ≠ 0)
    (hsplits : p.Splits) (hnonneg : HasNonnegCoeffs p) :
    (fPolynomial d p).roots = p.roots.map fun r => r / (1 - r) := by
  simpa [hdeg] using
    roots_fPolynomial_eq_padding_map_of_isRealRooted_of_hasNonnegCoeffs
      hdeg.le hne hsplits hnonneg

theorem strictInterl_fPolynomial_of_strictInterl_of_hasNonnegCoeffs_of_minimal
    {d : ℕ} {u v : ℝ[X]}
    (hd : d = max u.natDegree v.natDegree)
    (h : StrictInterl u v)
    (hu_nonneg : HasNonnegCoeffs u)
    (hv_nonneg : HasNonnegCoeffs v) :
    StrictInterl (fPolynomial d u) (fPolynomial d v) := by
  rcases h with ⟨hu_rr, hv_rr, ss, rs, hss_sorted, hrs_sorted, hss_eq, hrs_eq, hshape⟩
  have hud : u.natDegree ≤ d := by simp_all
  have hvd : v.natDegree ≤ d := by simp_all
  have hss_len := hu_rr.2.length_eq_natDegree_of_coe_eq_roots hss_eq
  have hrs_len := hv_rr.2.length_eq_natDegree_of_coe_eq_roots hrs_eq
  have hnonpos {p : ℝ[X]} {l : List ℝ} (hp : HasNonnegCoeffs p) (hl : (↑l : Multiset ℝ) = p.roots) :
      ∀ s ∈ l, s ≤ 0 := fun s hs =>
    roots_nonpos_of_hasNonnegCoeffs hp s (by simpa [hl] using Multiset.mem_coe.mpr hs)
  have hroots {p : ℝ[X]} {l : List ℝ} (hp : p ≠ 0 ∧ p.Splits) (hpd : p.natDegree ≤ d)
      (hpn : HasNonnegCoeffs p) (hl : (↑l : Multiset ℝ) = p.roots) :
      ((List.replicate (d - p.natDegree) (-1 : ℝ) ++ l.map fun r : ℝ => r / (1 - r) :
        List ℝ) : Multiset ℝ) = (fPolynomial d p).roots := by
    rw [roots_fPolynomial_eq_padding_map_of_isRealRooted_of_hasNonnegCoeffs hpd hp.1 hp.2 hpn,
      ← hl, Multiset.map_coe, ← Multiset.coe_replicate, Multiset.coe_add]
  have hfu := hroots hu_rr hud hu_nonneg hss_eq
  have hfv := hroots hv_rr hvd hv_nonneg hrs_eq
  have hss_nonpos := hnonpos hu_nonneg hss_eq
  have hrs_nonpos := hnonpos hv_nonneg hrs_eq
  refine ⟨isRealRooted_fPolynomial_of_isRealRooted_of_hasNonnegCoeffs hud hu_rr.1 hu_rr.2 hu_nonneg,
    isRealRooted_fPolynomial_of_isRealRooted_of_hasNonnegCoeffs hvd hv_rr.1 hv_rr.2 hv_nonneg, ?_⟩
  rcases hshape with ⟨hlen, hint⟩ | ⟨hlen, halt⟩
  · obtain _ | ⟨r₁, rest⟩ := rs
    · simp at hlen
    have hu1 : d - u.natDegree = 1 := by grind
    have hv0 : d - v.natDegree = 0 := by lia
    simp only [hu1, hv0, List.replicate_one, List.singleton_append, List.replicate_zero,
      List.nil_append] at hfu hfv
    refine ⟨_, _, List.pairwise_cons.mpr ⟨List.forall_mem_map.2 fun s hs =>
      (neg_one_lt_transformedRoot (hss_nonpos s hs)).le,
      pairwise_map_transformedRoot_of_nonpos hss_sorted hss_nonpos⟩,
      pairwise_map_transformedRoot_of_nonpos hrs_sorted hrs_nonpos, hfu, hfv, Or.inr
      ⟨by simpa using hlen, listAlternates_neg_one_cons_map_of_listInterlaces_of_nonpos hint
        hrs_nonpos⟩⟩
  · have hu0 : d - u.natDegree = 0 := by simp_all
    have hv0 : d - v.natDegree = 0 := by lia
    simp only [hu0, hv0, List.replicate_zero, List.nil_append] at hfu hfv
    exact ⟨_, _, pairwise_map_transformedRoot_of_nonpos hss_sorted hss_nonpos,
      pairwise_map_transformedRoot_of_nonpos hrs_sorted hrs_nonpos, hfu, hfv, Or.inr
      ⟨by simp [hlen], listAlternates_map_transformedRoot_of_nonpos halt hrs_nonpos⟩⟩

theorem strictInterl_of_strictInterl_fPolynomial_of_sameDegree_of_isRealRooted_of_hasNonnegCoeffs
    {d : ℕ} {u v : ℝ[X]}
    (hud : u.natDegree = d) (hvd : v.natDegree = d)
    (hu_rr_ne : u ≠ 0) (hu_rr_splits : u.Splits)
    (hv_rr_ne : v ≠ 0) (hv_rr_splits : v.Splits)
    (h : StrictInterl (fPolynomial d u) (fPolynomial d v))
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    StrictInterl u v := by
  let φ := fun r : ℝ => r / (1 - r)
  rcases h with ⟨hfu_rr, hfv_rr, ss, rs, hss_sorted, hrs_sorted, hss_eq, hrs_eq, hshape⟩
  have hud_le : u.natDegree ≤ d := by lia
  have hvd_le : v.natDegree ≤ d := by lia
  have hfu_deg : (fPolynomial d u).natDegree = d :=
    fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hud_le hu_nonneg hu_rr_ne
  have hfv_deg : (fPolynomial d v).natDegree = d :=
    fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hvd_le hv_nonneg hv_rr_ne
  have hss_len : ss.length = d :=
    (hfu_rr.2.length_eq_natDegree_of_coe_eq_roots hss_eq).trans hfu_deg
  have hrs_len : rs.length = d :=
    (hfv_rr.2.length_eq_natDegree_of_coe_eq_roots hrs_eq).trans hfv_deg
  have hfu_roots :
      (fPolynomial d u).roots = u.roots.map φ :=
    roots_fPolynomial_eq_map_of_natDegree_eq hud hu_rr_ne hu_rr_splits hu_nonneg
  have hfv_roots :
      (fPolynomial d v).roots = v.roots.map φ :=
    roots_fPolynomial_eq_map_of_natDegree_eq hvd hv_rr_ne hv_rr_splits hv_nonneg
  have hss_eq_map : (↑ss : Multiset ℝ) = u.roots.map φ := by lia
  have hrs_eq_map : (↑rs : Multiset ℝ) = v.roots.map φ := by lia
  have hss_gt_neg_one := all_neg_one_lt_of_coe_eq_roots_map hu_nonneg hss_eq_map
  have hrs_gt_neg_one := all_neg_one_lt_of_coe_eq_roots_map hv_nonneg hrs_eq_map
  have hss'_sorted : (ss.map untransformRoot).Pairwise (· ≤ ·) :=
    pairwise_map_untransformRoot_of_neg_one_lt hss_sorted hss_gt_neg_one
  have hrs'_sorted : (rs.map untransformRoot).Pairwise (· ≤ ·) :=
    pairwise_map_untransformRoot_of_neg_one_lt hrs_sorted hrs_gt_neg_one
  have hss'_eq := coe_map_untransformRoot_eq_roots hu_nonneg hss_eq_map
  have hrs'_eq := coe_map_untransformRoot_eq_roots hv_nonneg hrs_eq_map
  rcases hshape with ⟨hlen, hint⟩ | ⟨hlen, halt⟩
  · lia
  · refine ⟨⟨hu_rr_ne, hu_rr_splits⟩, ⟨hv_rr_ne, hv_rr_splits⟩,
      ss.map untransformRoot, rs.map untransformRoot,
      hss'_sorted, hrs'_sorted, hss'_eq, hrs'_eq, Or.inr ?_⟩
    refine ⟨by simp_all, ?_⟩
    exact listAlternates_map_untransformRoot_of_neg_one_lt halt hss_gt_neg_one hrs_gt_neg_one

theorem strictInterl_of_strictInterl_fPolynomial_of_succDegree_of_isRealRooted_of_hasNonnegCoeffs
    {d : ℕ} {u v : ℝ[X]}
    (hud : u.natDegree + 1 = d) (hvd : v.natDegree = d)
    (hu_rr_ne : u ≠ 0) (hu_rr_splits : u.Splits)
    (hv_rr_ne : v ≠ 0) (hv_rr_splits : v.Splits)
    (h : StrictInterl (fPolynomial d u) (fPolynomial d v))
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    StrictInterl u v := by
  let φ := fun r : ℝ => r / (1 - r)
  rcases h with ⟨hfu_rr, hfv_rr, ss, rs, hss_sorted, hrs_sorted, hss_eq, hrs_eq, hshape⟩
  have hud_le : u.natDegree ≤ d := by lia
  have hvd_le : v.natDegree ≤ d := by lia
  have hud_pad : d - u.natDegree = 1 := by lia
  have hvd_pad : d - v.natDegree = 0 := by lia
  have hd_pos : 0 < d := by lia
  have hfu_deg : (fPolynomial d u).natDegree = d :=
    fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hud_le hu_nonneg hu_rr_ne
  have hfv_deg : (fPolynomial d v).natDegree = d :=
    fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hvd_le hv_nonneg hv_rr_ne
  have hss_len : ss.length = d :=
    (hfu_rr.2.length_eq_natDegree_of_coe_eq_roots hss_eq).trans hfu_deg
  have hrs_len : rs.length = d :=
    (hfv_rr.2.length_eq_natDegree_of_coe_eq_roots hrs_eq).trans hfv_deg
  have hfu_roots :
      (fPolynomial d u).roots = ({-1} : Multiset ℝ) + u.roots.map φ := by
    simpa [φ, hud_pad] using
      roots_fPolynomial_eq_padding_map_of_isRealRooted_of_hasNonnegCoeffs
        hud_le hu_rr_ne hu_rr_splits hu_nonneg
  have hfv_roots :
      (fPolynomial d v).roots = v.roots.map φ :=
    roots_fPolynomial_eq_map_of_natDegree_eq hvd hv_rr_ne hv_rr_splits hv_nonneg
  have hss_eq_full : (↑ss : Multiset ℝ) = ({-1} : Multiset ℝ) + u.roots.map φ := by lia
  have hrs_eq_map : (↑rs : Multiset ℝ) = v.roots.map φ := by lia
  cases ss with
  | nil =>
      simp_all
  | cons s ss' =>
      have hs_ge_neg_one : -1 ≤ s := by
        have hs_mem : s ∈ (↑(s :: ss') : Multiset ℝ) := by simp
        rw [hss_eq_full] at hs_mem
        rcases Multiset.mem_add.mp hs_mem with hs | hs
        · simp_all
        · rcases Multiset.mem_map.mp hs with ⟨r, hr, rfl⟩
          exact le_of_lt <|
            neg_one_lt_transformedRoot (roots_nonpos_of_hasNonnegCoeffs hu_nonneg r hr)
      have hs_eq : s = -1 := by
        have hminus_mem : (-1 : ℝ) ∈ s :: ss' := by
          have hminus_mem' : (-1 : ℝ) ∈ (↑(s :: ss') : Multiset ℝ) := by simp_all
          simpa using hminus_mem'
        rcases List.mem_cons.mp hminus_mem with hs | hs_tail
        · lia
        · have hs_le_neg_one : s ≤ -1 := List.rel_of_pairwise_cons hss_sorted hs_tail
          linarith
      have hss_tail_eq : (↑ss' : Multiset ℝ) = u.roots.map φ := by
        have hcons :
            ({-1} : Multiset ℝ) + (↑ss' : Multiset ℝ) =
              ({-1} : Multiset ℝ) + u.roots.map φ := by
          simp_all
        exact add_left_cancel hcons
      have hss_tail_sorted : ss'.Pairwise (· ≤ ·) := hss_sorted.tail
      have hss_tail_gt_neg_one :=
        all_neg_one_lt_of_coe_eq_roots_map hu_nonneg hss_tail_eq
      have hrs_gt_neg_one := all_neg_one_lt_of_coe_eq_roots_map hv_nonneg hrs_eq_map
      have hss'_sorted : (ss'.map untransformRoot).Pairwise (· ≤ ·) :=
        pairwise_map_untransformRoot_of_neg_one_lt hss_tail_sorted hss_tail_gt_neg_one
      have hrs'_sorted : (rs.map untransformRoot).Pairwise (· ≤ ·) :=
        pairwise_map_untransformRoot_of_neg_one_lt hrs_sorted hrs_gt_neg_one
      have hss'_eq := coe_map_untransformRoot_eq_roots hu_nonneg hss_tail_eq
      have hrs'_eq := coe_map_untransformRoot_eq_roots hv_nonneg hrs_eq_map
      rcases hshape with ⟨hlen, _⟩ | ⟨hlen, halt⟩
      · lia
      · cases rs with
        | nil =>
            simp_all
        | cons r rs' =>
            have hint : ListInterlaces ss' (r :: rs') := by
              have hhalt : -1 ≤ r ∧ ListInterlaces ss' (r :: rs') := by
                simpa [hs_eq, ListAlternates] using halt
              lia
            refine ⟨⟨hu_rr_ne, hu_rr_splits⟩, ⟨hv_rr_ne, hv_rr_splits⟩,
              ss'.map untransformRoot, (r :: rs').map untransformRoot,
              hss'_sorted, hrs'_sorted, hss'_eq, hrs'_eq, Or.inl ?_⟩
            refine ⟨?_, ?_⟩
            · simp_all
            · exact listInterlaces_map_untransformRoot_of_neg_one_lt
                hint hss_tail_gt_neg_one hrs_gt_neg_one

private theorem not_strictInterl_fPolynomial_of_right_degree_lt_of_sameDegree_left
    {d : ℕ} {u v : ℝ[X]}
    (hud : u.natDegree = d) (hvd : v.natDegree < d)
    (hu_rr_ne : u ≠ 0) (hu_rr_splits : u.Splits)
    (hv_rr_ne : v ≠ 0) (hv_rr_splits : v.Splits)
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    ¬ StrictInterl (fPolynomial d u) (fPolynomial d v) := by
  let φ := fun r : ℝ => r / (1 - r)
  intro h
  rcases h with ⟨hfu_rr, hfv_rr, ss, rs, hss_sorted, hrs_sorted, hss_eq, hrs_eq, hshape⟩
  have hud_le : u.natDegree ≤ d := by lia
  have hvd_le : v.natDegree ≤ d := le_of_lt hvd
  have hd_pos : 0 < d := by lia
  have hfu_deg : (fPolynomial d u).natDegree = d :=
    fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hud_le hu_nonneg hu_rr_ne
  have hfv_deg : (fPolynomial d v).natDegree = d :=
    fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hvd_le hv_nonneg hv_rr_ne
  have hss_len : ss.length = d :=
    (hfu_rr.2.length_eq_natDegree_of_coe_eq_roots hss_eq).trans hfu_deg
  have hrs_len : rs.length = d :=
    (hfv_rr.2.length_eq_natDegree_of_coe_eq_roots hrs_eq).trans hfv_deg
  have hud_pad : d - u.natDegree = 0 := by lia
  have hfu_roots :
      (fPolynomial d u).roots = u.roots.map φ :=
    roots_fPolynomial_eq_map_of_natDegree_eq hud hu_rr_ne hu_rr_splits hu_nonneg
  have hss_gt_neg_one := all_neg_one_lt_of_coe_eq_roots_map hu_nonneg (hss_eq.trans hfu_roots)
  have hminus_mem : (-1 : ℝ) ∈ rs := by
    have hminus_mem' : (-1 : ℝ) ∈ (fPolynomial d v).roots :=
      (mem_roots hfv_rr.1).2 (isRoot_neg_one_fPolynomial_of_natDegree_lt hvd)
    rw [← hrs_eq] at hminus_mem'; simpa using hminus_mem'
  cases rs with
  | nil =>
      simp_all
  | cons r rs' =>
      have hfv_roots :
          (fPolynomial d v).roots =
            Multiset.replicate (d - v.natDegree) (-1) + v.roots.map φ := by
        simpa [φ] using
          roots_fPolynomial_eq_padding_map_of_isRealRooted_of_hasNonnegCoeffs
            hvd_le hv_rr_ne hv_rr_splits hv_nonneg
      have hr_ge_neg_one : -1 ≤ r := by
        have hr_mem : r ∈ (fPolynomial d v).roots := by
          simpa [hrs_eq] using Multiset.mem_coe.mpr (by simp : r ∈ r :: rs')
        rw [hfv_roots] at hr_mem
        rcases Multiset.mem_add.mp hr_mem with hr | hr
        · have hr' : r = -1 := (Multiset.mem_replicate.mp hr).2
          simp_all
        · rcases Multiset.mem_map.mp hr with ⟨s, hs, rfl⟩
          exact le_of_lt <|
            neg_one_lt_transformedRoot (roots_nonpos_of_hasNonnegCoeffs hv_nonneg s hs)
      have hr_eq : r = -1 := by
        rcases List.mem_cons.mp hminus_mem with hr | hr_tail
        · lia
        · have hr_le_neg_one : r ≤ -1 := List.rel_of_pairwise_cons hrs_sorted hr_tail
          linarith
      cases ss with
      | nil =>
          simp_all
      | cons s ss' =>
          rcases hshape with ⟨hlen, _⟩ | ⟨hlen, halt⟩
          · lia
          · have hs_le_r : s ≤ r := by
              have hhalt : s ≤ r ∧ ListInterlaces ss' (r :: rs') := by
                simpa [ListAlternates] using halt
              lia
            have hs_gt_neg_one : -1 < s := hss_gt_neg_one s (by simp); linarith

private theorem not_strictInterl_fPolynomial_of_left_degree_le_sub_two_of_right_full
    {d : ℕ} {u v : ℝ[X]}
    (hud : u.natDegree + 2 ≤ d) (hvd : v.natDegree = d)
    (hu_rr_ne : u ≠ 0) (hu_rr_splits : u.Splits)
    (hv_rr_ne : v ≠ 0) (hv_rr_splits : v.Splits)
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    ¬ StrictInterl (fPolynomial d u) (fPolynomial d v) := by
  rintro ⟨hfu, hfv, ss, rs, -, -, hss_eq, hrs_eq, hshape⟩
  have hss_len := (hfu.2.length_eq_natDegree_of_coe_eq_roots hss_eq).trans
    (fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero (by lia) hu_nonneg hu_rr_ne)
  have hrs_len := (hfv.2.length_eq_natDegree_of_coe_eq_roots hrs_eq).trans
    (fPolynomial_natDegree_eq_of_hasNonnegCoeffs_of_ne_zero hvd.le hv_nonneg hv_rr_ne)
  have hcount : 2 ≤ (↑ss : Multiset ℝ).count (-1) := by
    rw [hss_eq, roots_fPolynomial_eq_padding_map_of_isRealRooted_of_hasNonnegCoeffs (by lia)
      hu_rr_ne hu_rr_splits hu_nonneg, Multiset.count_add, Multiset.count_replicate_self]
    lia
  have hrs := all_neg_one_lt_of_coe_eq_roots_map hv_nonneg
    (hrs_eq.trans (roots_fPolynomial_eq_map_of_natDegree_eq hvd hv_rr_ne hv_rr_splits hv_nonneg))
  rcases hshape with ⟨hlen, -⟩ | ⟨-, halt⟩
  · lia
  obtain _ | ⟨s, ss'⟩ := ss
  · simp at hcount
  obtain _ | ⟨r, rs'⟩ := rs
  · simp at hrs_len hss_len
    lia
  have hmem : (-1 : ℝ) ∈ ss' := by
    rw [Multiset.coe_count, List.count_cons] at hcount
    exact List.count_pos_iff.mp (by split_ifs at hcount <;> lia)
  exact (hrs r (by simp)).not_ge (listInterlaces_all_ge ss' rs' r halt.2 (-1) hmem)

theorem strictInterl_of_strictInterl_fPolynomial_of_minimal_of_isRealRooted_of_hasNonnegCoeffs
    {d : ℕ} {u v : ℝ[X]}
    (hd : d = max u.natDegree v.natDegree)
    (hu_rr_ne : u ≠ 0) (hu_rr_splits : u.Splits)
    (hv_rr_ne : v ≠ 0) (hv_rr_splits : v.Splits)
    (h : StrictInterl (fPolynomial d u) (fPolynomial d v))
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    StrictInterl u v := by
  have hud : u.natDegree ≤ d := by simp_all
  have hvd : v.natDegree ≤ d := by simp_all
  by_cases hv_eq : v.natDegree = d
  · by_cases hu_eq : u.natDegree = d
    · exact
        strictInterl_of_strictInterl_fPolynomial_of_sameDegree_of_isRealRooted_of_hasNonnegCoeffs
        hu_eq hv_eq hu_rr_ne hu_rr_splits hv_rr_ne hv_rr_splits h hu_nonneg hv_nonneg
    · have hu_lt : u.natDegree < d := lt_of_le_of_ne hud hu_eq
      by_cases hu_succ : u.natDegree + 1 = d
      · exact
          strictInterl_of_strictInterl_fPolynomial_of_succDegree_of_isRealRooted_of_hasNonnegCoeffs
          hu_succ hv_eq hu_rr_ne hu_rr_splits hv_rr_ne hv_rr_splits h hu_nonneg hv_nonneg
      · have hu_two : u.natDegree + 2 ≤ d := by lia
        exact False.elim <|
          not_strictInterl_fPolynomial_of_left_degree_le_sub_two_of_right_full
            hu_two hv_eq hu_rr_ne hu_rr_splits hv_rr_ne hv_rr_splits hu_nonneg hv_nonneg h
  · have hv_lt : v.natDegree < d := lt_of_le_of_ne hvd hv_eq
    have hu_eq : u.natDegree = d := by grind
    exact False.elim <|
      not_strictInterl_fPolynomial_of_right_degree_lt_of_sameDegree_left
        hu_eq hv_lt hu_rr_ne hu_rr_splits hv_rr_ne hv_rr_splits hu_nonneg hv_nonneg h

theorem strictInterl_iff_strictInterl_fPolynomial_of_minimal_of_isRealRooted_of_hasNonnegCoeffs
    {d : ℕ} {u v : ℝ[X]}
    (hd : d = max u.natDegree v.natDegree)
    (hu_rr_ne : u ≠ 0) (hu_rr_splits : u.Splits)
    (hv_rr_ne : v ≠ 0) (hv_rr_splits : v.Splits)
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    (StrictInterl (fPolynomial d u) (fPolynomial d v) ↔ StrictInterl u v) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact strictInterl_of_strictInterl_fPolynomial_of_minimal_of_isRealRooted_of_hasNonnegCoeffs
      hd hu_rr_ne hu_rr_splits hv_rr_ne hv_rr_splits h hu_nonneg hv_nonneg
  · exact strictInterl_fPolynomial_of_strictInterl_of_hasNonnegCoeffs_of_minimal
      hd h hu_nonneg hv_nonneg

/-- If `u ≺ v` and both have nonnegative coefficients, then their
Brändén--Solus `f`-polynomials form a positive-combination real-rooted pair. -/
theorem posComboRealRooted_fPolynomial_of_strictInterl
    {d : ℕ} {u v : ℝ[X]} (h : StrictInterl u v)
    (hud : u.natDegree ≤ d) (hvd : v.natDegree ≤ d)
    (hu_nonneg : HasNonnegCoeffs u) (hv_nonneg : HasNonnegCoeffs v) :
    PosComboRealRooted (fPolynomial d u) (fPolynomial d v) := by
  have hu_pos : HasPosLeadingCoeff u := hu_nonneg.pos_leadingCoeff h.1.1
  have hv_pos : HasPosLeadingCoeff v := hv_nonneg.pos_leadingCoeff h.2.1.1; intro lam μ hlam hμ
  have hcombo_rr : ((C lam * u + C μ * v) ≠ 0 ∧ (C lam * u + C μ * v).Splits) :=
    PosComboRealRooted.of_strictInterl h hu_pos hv_pos hlam hμ
  have hcombo_nonneg : HasNonnegCoeffs (C lam * u + C μ * v) :=
    (hasNonnegCoeffs_C_mul hlam.le hu_nonneg).add (hasNonnegCoeffs_C_mul hμ.le hv_nonneg)
  have hcombo_deg : (C lam * u + C μ * v).natDegree ≤ d := by
    have hud' : (C lam * u).natDegree ≤ d := by simpa [Polynomial.natDegree_C_mul hlam.ne']
    have hvd' : (C μ * v).natDegree ≤ d := by simpa [Polynomial.natDegree_C_mul hμ.ne']
    simpa using Polynomial.natDegree_add_le_of_le hud' hvd'
  simpa [fPolynomial_add, fPolynomial_C_mul] using
    isRealRooted_fPolynomial_of_isRealRooted_of_hasNonnegCoeffs
      hcombo_deg hcombo_rr.1 hcombo_rr.2 hcombo_nonneg

end RealRooted
