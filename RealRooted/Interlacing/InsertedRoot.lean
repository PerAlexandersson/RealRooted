module

public import RealRooted.SimpleRoots
public import RealRooted.Basic.Coefficients
import RealRooted.Interlacing.OuterDifference
import RealRooted.Interlacing.NegativeRoots
import RealRooted.MaWang.CriticalSign
import RealRooted.Linear

/-!
# Inserting a fixed root in a polynomial sequence

We formalize the general insertion argument of Shi-Mei Ma, *Interlacing of genus
polynomials for iterated 3-wheels and 3-prisms*, arXiv:2612.06072, Lemma 2.1.
The application polynomials are defined by recurrence; their identification with
embedding counts is in the paper and is not formalized.
The applications concern the GMTW conjecture and Stahl's Conjecture 6.9.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A positive value at zero keeps the right polynomial's roots negative in
both allowed degree shapes of an oriented interlacing. -/
theorem StrictInterl.roots_neg_of_eval_zero_pos {f g : ℝ[X]}
    (h : StrictInterl f g) (hg : HasPosLeadingCoeff g) (hzero : 0 < g.eval 0)
    (hf : ∀ r, f.IsRoot r → r < 0) : ∀ r, g.IsRoot r → r < 0 := by
  rcases h.natDegree_eq_or_eq_succ with heq | hsucc
  · obtain ⟨ss, rs, hss, hrs, hss_eq, hrs_eq, halt⟩ :=
      h.exists_listAlternates_of_natDegree_eq heq.symm
    have hsneg : ∀ s ∈ ss, s < 0 := by
      intro s hs
      exact hf s ((mem_roots h.1.1).mp (by simpa [hss_eq] using (Multiset.mem_coe.mpr hs)))
    have hdrop := listAlternates_dropLast_right_lt_zero_of_left_lt_zero halt hsneg
    by_cases hrnil : rs = []
    · intro r hr
      have := (mem_roots h.2.1.1).mpr hr
      simp [← hrs_eq, hrnil] at this
    · have hp : 0 < (rs.dropLast.map (0 - ·)).prod :=
        list_prod_pos_of_forall_pos (by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact sub_pos.mpr (hdrop r hr))
      have hev : g.eval 0 = g.leadingCoeff * (rs.map (0 - ·)).prod := by
        rw [h.2.1.2.eval_eq_prod_roots 0, ← hrs_eq]
        simp
      have hlast : rs.getLast hrnil < 0 := by
        rw [hev, ← List.dropLast_append_getLast hrnil, List.map_append,
          List.prod_append] at hzero
        simp only [List.map, List.prod_singleton] at hzero
        have := (mul_pos_iff_of_pos_left hg).mp hzero
        have := (mul_pos_iff_of_pos_left hp).mp this
        linarith
      intro r hr
      have hrmem : r ∈ rs := by
        have := (mem_roots h.2.1.1).mpr hr
        simpa [← hrs_eq] using this
      by_cases hr : r = rs.getLast hrnil
      · simpa [hr] using hlast
      · exact hdrop r (List.mem_dropLast_of_mem_of_ne_getLast hrmem hr)
  · exact roots_neg_of_interlaces_of_eval_zero_pos (h.toInterlaces hsucc.symm) hg hzero hf

/-- The strict sign test also records the absence of common roots. -/
theorem strictInterl_and_no_common_of_eval_mul_derivative_neg {f g : ℝ[X]}
    (hf : f.Splits) (hfpos : HasPosLeadingCoeff f) (hgpos : HasPosLeadingCoeff g)
    (hdeg : f.natDegree ≠ 0) (hlo : f.natDegree ≤ g.natDegree)
    (hhi : g.natDegree ≤ f.natDegree + 1)
    (hs : ∀ r, f.IsRoot r → g.eval r * f.derivative.eval r < 0) :
    StrictInterl f g ∧ ∀ r, f.IsRoot r → ¬g.IsRoot r := by
  refine ⟨strictInterl_of_eval_mul_derivative_neg hf hfpos hgpos hdeg hlo hhi hs, ?_⟩
  intro r hr hgr
  have := hs r hr
  rw [hgr.eq_zero, zero_mul] at this
  exact (lt_irrefl 0) this

/-- One step of the fixed-root insertion argument.  The adjacent outer
values have opposite signs at the current roots. -/
theorem strictInterl_insertedRoot_step {p f g : ℝ[X]} {a : ℝ}
    (hp : HasPosLeadingCoeff p) (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hprev : StrictInterl ((X - C a) * p) f)
    (hno : ∀ r, ((X - C a) * p).IsRoot r → ¬f.IsRoot r)
    (hlo : f.natDegree + 1 ≤ g.natDegree) (hhi : g.natDegree ≤ f.natDegree + 2)
    (ha : f.eval a * g.eval a < 0)
    (hs : ∀ r, f.IsRoot r → p.eval r * g.eval r < 0) :
    StrictInterl ((X - C a) * f) g ∧
      ∀ r, ((X - C a) * f).IsRoot r → ¬g.IsRoot r := by
  have hlin : HasPosLeadingCoeff (X - C a) :=
    hasPosLeadingCoeff_of_monic (monic_X_sub_C a)
  have hd : ((X - C a) * f).natDegree = f.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero a) hf.ne_zero, natDegree_X_sub_C]
    lia
  refine strictInterl_and_no_common_of_eval_mul_derivative_neg
    ((Splits.X_sub_C a).mul hprev.2.1.2) (hlin.mul hf) hg (by lia)
    (by lia) (by lia) ?_
  intro r hr
  have hrprod : (r - a) * f.eval r = 0 := by
    simpa [Polynomial.IsRoot.def] using hr
  rcases mul_eq_zero.mp hrprod with hr | hr
  · have hra : r = a := sub_eq_zero.mp hr
    subst r
    simpa [derivative_mul, mul_comm] using ha
  · have hr : f.IsRoot r := hr
    have hv := hprev.eval_mul_derivative_pos_of_right_root_of_no_common
      (hlin.mul hp) hf hno hr
    have hs' := hs r hr
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hv
    have he : (((X - C a) * f).derivative).eval r =
        (r - a) * f.derivative.eval r := by
      simp [derivative_mul, hr.eq_zero]
    rw [he]
    have hprod := mul_neg_of_pos_of_neg hv hs'
    have hp2 : 0 < (p.eval r) ^ 2 := sq_pos_of_ne_zero (by
      intro hz
      rw [hz, zero_mul] at hs'
      exact (lt_irrefl 0) hs')
    nlinarith [mul_assoc (g.eval r) (r - a) (f.derivative.eval r)]

/-- Alternation at a fixed negative point propagates an inserted-root
interlacing through every index. The starting index can be shifted in `F`. -/
theorem strictInterl_insertedRoot_sequence {F : ℕ → ℝ[X]} {a : ℝ}
    (ha : a < 0) (hpos : ∀ n, HasPosLeadingCoeff (F n))
    (hzero : ∀ n, 0 < (F n).eval 0)
    (hlo : ∀ n, (F n).natDegree + 1 ≤ (F (n + 1)).natDegree)
    (hhi : ∀ n, (F (n + 1)).natDegree ≤ (F n).natDegree + 2)
    (hbase : StrictInterl ((X - C a) * F 0) (F 1))
    (hbase_no : ∀ r, ((X - C a) * F 0).IsRoot r → ¬(F 1).IsRoot r)
    (hbase_neg : ∀ r, (F 1).IsRoot r → r < 0)
    (hlocal : ∀ n r, r < 0 → (F (n + 1)).IsRoot r →
      (F n).eval r * (F (n + 2)).eval r < 0)
    (halt : ∀ n, (F n).eval a * (F (n + 1)).eval a < 0) (n : ℕ) :
    (StrictInterl ((X - C a) * F n) (F (n + 1)) ∧
      ∀ r, ((X - C a) * F n).IsRoot r → ¬(F (n + 1)).IsRoot r) ∧
      HasSimpleRoots (F (n + 1)) ∧ ∀ r, (F (n + 1)).IsRoot r → r < 0 := by
  induction n with
  | zero =>
    exact ⟨⟨hbase, hbase_no⟩,
      (hbase.hasSimpleRoots_of_no_common_root (fun r hr => hbase_no r hr.1 hr.2)).2,
      hbase_neg⟩
  | succ n ih =>
    have hstep := strictInterl_insertedRoot_step (hpos n) (hpos (n + 1)) (hpos (n + 2))
      ih.1.1 ih.1.2 (hlo (n + 1)) (hhi (n + 1)) (halt (n + 1))
      (fun r hr => hlocal n r (ih.2.2 r hr) hr)
    have hlin : HasPosLeadingCoeff (X - C a) :=
      hasPosLeadingCoeff_of_monic (monic_X_sub_C a)
    have hnegative : ∀ r, ((X - C a) * F (n + 1)).IsRoot r → r < 0 := by
      intro r hr
      have hr' : (r - a) * (F (n + 1)).eval r = 0 := by
        simpa [Polynomial.IsRoot.def] using hr
      rcases mul_eq_zero.mp hr' with hr' | hr'
      · exact sub_eq_zero.mp hr' ▸ ha
      · exact ih.2.2 r hr'
    exact ⟨hstep,
      (hstep.1.hasSimpleRoots_of_no_common_root (fun r hr => hstep.2 r hr.1 hr.2)).2,
      hstep.1.roots_neg_of_eval_zero_pos (hpos (n + 2)) (hzero (n + 2)) hnegative⟩

/-- Lemma 2.1 of Ma: under the local opposite-sign condition, fixed-root
insertion at every index is equivalent to alternation of values there.
Strictness is expressed using the library's `StrictInterl` and no common root. -/
theorem strictInterl_insertedRoot_iff_eval_mul_eval_neg {F : ℕ → ℝ[X]} {a : ℝ}
    (ha : a < 0) (hpos : ∀ n, HasPosLeadingCoeff (F n))
    (hzero : ∀ n, 0 < (F n).eval 0)
    (hlo : ∀ n, (F n).natDegree + 1 ≤ (F (n + 1)).natDegree)
    (hhi : ∀ n, (F (n + 1)).natDegree ≤ (F n).natDegree + 2)
    (hbase : StrictInterl ((X - C a) * F 0) (F 1))
    (hbase_no : ∀ r, ((X - C a) * F 0).IsRoot r → ¬(F 1).IsRoot r)
    (hbase_neg : ∀ r, (F 1).IsRoot r → r < 0)
    (hlocal : ∀ n r, r < 0 → (F (n + 1)).IsRoot r →
      (F n).eval r * (F (n + 2)).eval r < 0) :
    (∀ n, StrictInterl ((X - C a) * F n) (F (n + 1)) ∧
      ∀ r, ((X - C a) * F n).IsRoot r → ¬(F (n + 1)).IsRoot r) ↔
      ∀ n, (F n).eval a * (F (n + 1)).eval a < 0 := by
  constructor
  · intro h n
    have hlin : HasPosLeadingCoeff (X - C a) :=
      hasPosLeadingCoeff_of_monic (monic_X_sub_C a)
    have hroot : ((X - C a) * F n).IsRoot a := by
      simp [Polynomial.IsRoot.def]
    have hs := (h n).1.eval_mul_derivative_neg_of_left_root_of_no_common
      (hlin.mul (hpos n)) (hpos (n + 1)) (h n).2 hroot
    simpa [derivative_mul, mul_comm] using hs
  · intro halt n
    exact (strictInterl_insertedRoot_sequence ha hpos hzero hlo hhi
      hbase hbase_no hbase_neg hlocal halt n).1

/-- The insertion criterion also gives simple negative real roots for every
member, including the initial member, which may be constant. -/
theorem strictInterl_insertedRoot_sequence_roots {F : ℕ → ℝ[X]} {a : ℝ}
    (ha : a < 0) (hpos : ∀ n, HasPosLeadingCoeff (F n))
    (hzero : ∀ n, 0 < (F n).eval 0)
    (hlo : ∀ n, (F n).natDegree + 1 ≤ (F (n + 1)).natDegree)
    (hhi : ∀ n, (F (n + 1)).natDegree ≤ (F n).natDegree + 2)
    (hbase : StrictInterl ((X - C a) * F 0) (F 1))
    (hbase_no : ∀ r, ((X - C a) * F 0).IsRoot r → ¬(F 1).IsRoot r)
    (hbase_neg : ∀ r, (F 1).IsRoot r → r < 0)
    (hlocal : ∀ n r, r < 0 → (F (n + 1)).IsRoot r →
      (F n).eval r * (F (n + 2)).eval r < 0)
    (halt : ∀ n, (F n).eval a * (F (n + 1)).eval a < 0) (n : ℕ) :
    (F n).Splits ∧ HasSimpleRoots (F n) ∧ ∀ r, (F n).IsRoot r → r < 0 := by
  have h := strictInterl_insertedRoot_sequence ha hpos hzero hlo hhi
    hbase hbase_no hbase_neg hlocal halt n
  have hne : (X - C a) * F n ≠ 0 := h.1.1.1.1
  have hs : HasSimpleRoots ((X - C a) * F n) :=
    (h.1.1.hasSimpleRoots_of_no_common_root (fun r hr => h.1.2 r hr.1 hr.2)).1
  have hnd := hs.roots_nodup
  rw [roots_mul hne] at hnd
  have hn : (F n).roots.Nodup := (Multiset.nodup_add.mp hnd).2.1
  have hleft : ∀ r, ((X - C a) * F n).IsRoot r → r < 0 := by
    rcases h.1.1.natDegree_eq_or_eq_succ with heq | hsucc
    · exact roots_neg_of_strictInterl_sameDegree_of_roots_neg h.1.1 heq.symm h.2.2
    · exact roots_neg_of_interlaces_of_right_roots_neg (h.1.1.toInterlaces hsucc.symm) h.2.2
  refine ⟨(splits_mul (X_sub_C_ne_zero a) (hpos n).ne_zero).mp h.1.1.1.2 |>.2,
    HasSimpleRoots.of_roots_nodup (hpos n).ne_zero hn, ?_⟩
  intro r hr
  exact hleft r (by simp [Polynomial.IsRoot.def, hr.eq_zero])

end RealRooted
