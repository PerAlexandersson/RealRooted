module

public import RealRooted.IntervalPreservers.DegreeConstancy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Comparing independent endpoint columns

The two-column comparison in `l:sign` of the interval-preserver manuscript.
-/

open Polynomial Set
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem combo_im_eq_zero {A B : ℝ[X]} (hAB : A ≠ B) {α β : ℂ}
    (hsum : α + β = 1)
    (hreal : ∀ k, ((α • A.map Complex.ofRealHom + β • B.map Complex.ofRealHom).coeff k).im
      = 0) : β.im = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, A.coeff k ≠ B.coeff k := by
    contrapose! hAB
    ext k
    exact hAB k
  have hs := congrArg Complex.im hsum
  have hr := hreal k
  simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, coeff_map, Complex.add_im,
    smul_eq_mul, Complex.mul_im, Complex.one_im, Complex.ofRealHom_eq_coe, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add] at hr hs
  have hmul : β.im * (B.coeff k - A.coeff k) = 0 := by
    linear_combination hr - A.coeff k * hs
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hk))

/-- Real monic parts of two independent columns determine real coordinates in
any real monic combination (`l:sign`). -/
theorem leadingCoeff_ratio_im_eq_zero {J : Set ℝ} {p q r : ℂ[X]}
    (hp : Admissible J p) (hq : Admissible J q) (hr : Admissible J r)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hind : ¬ ∃ c : ℂ, p = c • q)
    (d : ℕ) (hpd : p.natDegree = d) (hqd : q.natDegree = d) (hrd : r.natDegree = d)
    (a : ℂ) (b : ℝ) (hb : b ≠ 0) (heq : r = a • p + (b : ℂ) • q) :
    (r.leadingCoeff / q.leadingCoeff).im = 0 := by
  obtain ⟨A, hA, _, hpA⟩ := hp.exists_real_monic hp0
  obtain ⟨B, hB, _, hqB⟩ := hq.exists_real_monic hq0
  have hAB : A ≠ B := by
    intro h
    apply hind
    refine ⟨p.leadingCoeff / q.leadingCoeff, ?_⟩
    calc
      p = p.leadingCoeff • A.map Complex.ofRealHom := hpA
      _ = (p.leadingCoeff / q.leadingCoeff) •
          (q.leadingCoeff • B.map Complex.ofRealHom) := by
        rw [← h, smul_smul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq0)]
      _ = (p.leadingCoeff / q.leadingCoeff) • q :=
        congrArg (fun s : ℂ[X] => (p.leadingCoeff / q.leadingCoeff) • s) hqB.symm
  let α := a * p.leadingCoeff / r.leadingCoeff
  let β := (b : ℂ) * q.leadingCoeff / r.leadingCoeff
  have hlc : r.leadingCoeff = a * p.leadingCoeff + (b : ℂ) * q.leadingCoeff := by
    have h := congrArg (fun s : ℂ[X] => s.coeff d) heq
    have hpcoeff : p.coeff d = p.leadingCoeff := by rw [← hpd, coeff_natDegree]
    have hqcoeff : q.coeff d = q.leadingCoeff := by rw [← hqd, coeff_natDegree]
    have hrcoeff : r.coeff d = r.leadingCoeff := by rw [← hrd, coeff_natDegree]
    simpa only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, hpcoeff, hqcoeff, hrcoeff,
      smul_eq_mul]
      using h
  have hsum : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_div, ← hlc, div_self (leadingCoeff_ne_zero.mpr hr0)]
  have hrepr : r.leadingCoeff⁻¹ • r =
      α • A.map Complex.ofRealHom + β • B.map Complex.ofRealHom := by
    calc
      _ = r.leadingCoeff⁻¹ • (a • (p.leadingCoeff • A.map Complex.ofRealHom) +
          (b : ℂ) • (q.leadingCoeff • B.map Complex.ofRealHom)) := by
            exact congrArg (fun s : ℂ[X] => r.leadingCoeff⁻¹ • s)
              (heq.trans (congrArg₂ (· + ·) (congrArg (a • ·) hpA)
                (congrArg ((b : ℂ) • ·) hqB)))
      _ = _ := by
        simp only [smul_add, smul_smul, α, β, div_eq_mul_inv]
        congr 1 <;> congr 1 <;> ring
  have hβ : β.im = 0 := combo_im_eq_zero hAB hsum fun k => by
    rw [← hrepr]
    exact hr.monic_coeff_im hr0 k
  have hratio : r.leadingCoeff / q.leadingCoeff = (b : ℂ) / β := by
    dsimp only [β]
    field_simp [leadingCoeff_ne_zero.mpr hq0, leadingCoeff_ne_zero.mpr hr0,
      Complex.ofReal_ne_zero.mpr hb]
  rw [hratio, div_eq_mul_inv, Complex.mul_im, Complex.inv_im, hβ]
  simp

/-- The nonvanishing comparison path needs only its fixed degree and
reality of its monic parts (`lem:normalize`), with no compact target. -/
theorem positive_leadingCoeff_ratio_of_constant_degree (J : Set ℝ)
    (P : ℝ → ℂ[X]) (D : ℕ) (p q : ℂ[X]) (h0 : P 0 = p) (h1 : P 1 = q)
    (hexact : ∀ t ∈ Icc (0 : ℝ) 1, (P t).natDegree = D)
    (hadm : ∀ t ∈ Icc (0 : ℝ) 1, Admissible J (P t))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, P t ≠ 0)
    (hcoeff : ∀ k, ContinuousOn (fun t => (P t).coeff k) (Icc (0 : ℝ) 1))
    (hind : ¬ ∃ c : ℂ, p = c • q)
    (hspan : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a : ℂ, ∃ b : ℝ,
      0 < b ∧ P t = a • p + (b : ℂ) • q) :
    p.natDegree = q.natDegree ∧
      ∃ c : ℝ, 0 < c ∧ p.leadingCoeff = (c : ℂ) * q.leadingCoeff := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdegrees (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).natDegree = q.natDegree :=
    (hexact t ht).trans (by simpa only [h1] using (hexact 1 hone).symm)
  have hp0 : p ≠ 0 := by simpa only [h0] using hne 0 hzero
  have hq0 : q ≠ 0 := by simpa only [h1] using hne 1 hone
  have hpq : p.natDegree = q.natDegree := by simpa only [h0] using hdegrees 0 hzero
  let f : ℝ → ℂ := fun t => (P t).coeff q.natDegree / q.leadingCoeff
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (hcoeff q.natDegree).div_const q.leadingCoeff
  have hfne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    dsimp only [f]
    rw [← hdegrees t ht, coeff_natDegree]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr (hne t ht))
      (leadingCoeff_ne_zero.mpr hq0)
  have hfreal : EqOn (fun t => (f t).im) (fun _ => 0) (Ioo (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨a, b, hb, heq⟩ := hspan t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    dsimp only [f]
    rw [← hdegrees t ht', coeff_natDegree]
    exact leadingCoeff_ratio_im_eq_zero (by simpa only [h0] using hadm 0 hzero)
      (by simpa only [h1] using hadm 1 hone) (hadm t ht') hp0 hq0 (hne t ht')
      hind q.natDegree hpq rfl (hdegrees t ht') a b hb.ne' heq
  have hfreal' : EqOn (fun t => (f t).im) (fun _ => 0) (Icc (0 : ℝ) 1) := by
    apply hfreal.of_subset_closure (Complex.continuous_im.comp_continuousOn hf)
      continuousOn_const Ioo_subset_Icc_self
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hf1 : f 1 = 1 := by simp [f, h1, leadingCoeff_ne_zero.mpr hq0]
  have hpos : 0 < (f 0).re := by
    by_contra h
    have hle : (f 0).re ≤ 0 := le_of_not_gt h
    obtain ⟨t, ht, htre⟩ := intermediate_value_Icc zero_le_one
      (Complex.continuous_re.comp_continuousOn hf)
      (show (0 : ℝ) ∈ Icc (f 0).re (f 1).re by simp [hf1, hle])
    apply hfne t ht
    apply Complex.ext
    · simpa using htre
    · exact hfreal' ht
  refine ⟨hpq, (f 0).re, hpos, ?_⟩
  have hf0 : f 0 = ((f 0).re : ℂ) := by
    apply Complex.ext <;> simp [hfreal' hzero]
  have h : p.leadingCoeff / q.leadingCoeff = ((f 0).re : ℂ) := by
    simpa only [f, h0, ← hpq, coeff_natDegree] using hf0
  exact (div_eq_iff (leadingCoeff_ne_zero.mpr hq0)).mp h

/-- A nonvanishing admissible two-column path compares the endpoint phases by
a positive real scalar (`l:sign`). Intermediate columns may be complex multiples
of the first column. The compact target makes the degree constant along the path. -/
theorem positive_leadingCoeff_ratio_on_path (J : Set ℝ) (hJ : IsCompact J)
    (P : ℝ → ℂ[X]) (D : ℕ) (p q : ℂ[X]) (h0 : P 0 = p) (h1 : P 1 = q)
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, (P t).natDegree ≤ D)
    (hadm : ∀ t ∈ Icc (0 : ℝ) 1, Admissible J (P t))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, P t ≠ 0)
    (hcoeff : ∀ k, ContinuousOn (fun t => (P t).coeff k) (Icc (0 : ℝ) 1))
    (hind : ¬ ∃ c : ℂ, p = c • q)
    (hspan : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a : ℂ, ∃ b : ℝ,
      0 < b ∧ P t = a • p + (b : ℂ) • q) :
    p.natDegree = q.natDegree ∧
      ∃ c : ℝ, 0 < c ∧ p.leadingCoeff = (c : ℂ) * q.leadingCoeff :=
  positive_leadingCoeff_ratio_of_constant_degree J P q.natDegree p q h0 h1
    (fun t ht => by
      simpa only [h1] using natDegree_eq_on_path (Icc (0 : ℝ) 1) isPreconnected_Icc P D J hJ
        hdeg hadm hne hcoeff ht ⟨zero_le_one, le_rfl⟩)
    hadm hne hcoeff hind hspan

end

end

end RealRooted.IntervalPreservers
