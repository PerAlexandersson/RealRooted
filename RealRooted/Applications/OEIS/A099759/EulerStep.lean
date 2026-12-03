module

public import RealRooted.Applications.OEIS.A099759.EulerIntervals
import RealRooted.Interlacing.EulerReciprocalForcing

import RealRooted.Applications.OEIS.A099759.EulerCoefficients
import RealRooted.Applications.OEIS.A099759.EulerRows
import RealRooted.Interlacing.EulerPolynomialForcing

/-!
# The moving-interval Euler induction step for A099759

This instantiates the general polynomial forcing theorem with
`(κ,m,β) = (2,2,1/2)`. Reciprocal symmetry covers large root magnitudes,
and the positive-factor estimate excludes omitted small roots. The amplitude
alternative is then extended to the next, larger interval.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The stored interval and reciprocal images cover all roots of the current row. -/
theorem amplitudeDomain_covers_roots {n : ℕ} (hn : 8 ≤ n)
    (hs : (interiorRow (n + 1)).Splits)
    (hneg : ∀ r, (interiorRow (n + 1)).IsRoot r → r < 0) :
    ∀ r, (interiorRow (n + 1)).IsRoot r →
      -r ∈ amplitudeDomain n ∨ ∃ t ∈ amplitudeDomain n, t ≤ 1 ∧ r = (-t)⁻¹ := by
  have hrecip := interiorRow_reverse (n := n + 1) (by lia)
  have hcovered {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
      (hr : (interiorRow (n + 1)).IsRoot (-t)) : t ∈ amplitudeDomain n := by
    refine ⟨?_, ht1⟩
    by_contra! hsmall
    have he := interiorRow_next_eval_neg_pos hn hs ht hsmall.le
    rw [hr.eq_zero] at he
    exact lt_irrefl 0 he
  intro r hr
  have hrneg := hneg r hr
  by_cases hr1 : -r ≤ 1
  · left
    exact hcovered (neg_pos.mpr hrneg) hr1 (by simpa only [neg_neg] using hr)
  · right
    have ht : 0 < (-r)⁻¹ := inv_pos.mpr (neg_pos.mpr hrneg)
    have ht1 : (-r)⁻¹ ≤ 1 := (inv_le_one₀ (neg_pos.mpr hrneg)).mpr (by linarith)
    have hroot : (interiorRow (n + 1)).IsRoot (-((-r)⁻¹)) := by
      let : Invertible r := invertibleOfNonzero hrneg.ne
      have he := eval₂_reverse_eq_zero_iff (RingHom.id ℝ) r (interiorRow (n + 1))
      have hz := he.mpr (show (interiorRow (n + 1)).eval₂ (RingHom.id ℝ) r = 0 from hr)
      simpa only [eval₂_id, invOf_eq_inv, hrecip, inv_neg, neg_neg, IsRoot.def] using hz
    exact ⟨(-r)⁻¹, hcovered ht ht1 hroot, ht1, by simp only [inv_neg, inv_inv, neg_neg]⟩

/-- One complete step of the interior-row induction, with the endpoint-restoration margin. -/
theorem interiorRow_amplitude_step {n : ℕ} (hn : 8 ≤ n)
    (hi : StrictInterl (interiorRow n) (interiorRow (n + 1)))
    (hcop : IsCoprime (interiorRow n) (interiorRow (n + 1)))
    (hneg : ∀ r, (interiorRow n).IsRoot r → r < 0)
    (hneg' : ∀ r, (interiorRow (n + 1)).IsRoot r → r < 0)
    (hb : EulerAmplitudeBound (amplitudeDomain n) (1 / 2) (amplitudeBudget n)
      (interiorRow n) (interiorRow (n + 1))) :
    StrictInterl (interiorRow (n + 1)) (interiorRow (n + 2)) ∧
      IsCoprime (interiorRow (n + 1)) (interiorRow (n + 2)) ∧
      (∀ r, (interiorRow (n + 2)).IsRoot r → r < 0) ∧
      EulerAmplitudeBound (amplitudeDomain (n + 1)) (1 / 2) (amplitudeBudget (n + 1))
        (interiorRow (n + 1)) (interiorRow (n + 2)) ∧
      ∀ t ∈ amplitudeDomain n, (interiorRow (n + 1)).IsRoot (-t) →
        2 * amplitudeBudget n t <
          |2 * t * (1 + t) * (interiorRow (n + 1)).derivative.eval (-t)| := by
  have hf := interiorRow_degree_pos hn
  have hg := interiorRow_degree_pos (n := n + 1) (by lia)
  have hh := interiorRow_degree_pos (n := n + 2) (by lia)
  have hrec := interiorRow_succ (n := n + 1) (by lia)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel] at hrec
  have hI : ∀ t ∈ amplitudeDomain n, 0 < t :=
    fun _ ht => (amplitudeDomain_nonempty hn).1.trans_le ht.1
  have hD (k : ℕ) {t : ℝ} (ht : t ∈ amplitudeDomain n) :
      0 ≤ amplitudeBudget k t := by
    dsimp only [amplitudeBudget]
    positivity [hI t ht]
  obtain ⟨hi', hc', -, hneg'', hb', hm⟩ := hb.step_of_reciprocal
    (e := C (2 * ((n : ℝ) + 1)) * (1 + X ^ n)) hi hcop hf.2 hg.2 hh.2
    (by rw [hf.1, hg.1]; lia) (by rw [hg.1, hh.1]; lia) hneg hneg'
    (by simpa only [← coeff_zero_eq_eval_zero] using (interiorRow_coefficient_bounds hn).1)
    (by simpa only [← coeff_zero_eq_eval_zero] using
      (interiorRow_coefficient_bounds hn).2.2.1)
    (by simpa only [← coeff_zero_eq_eval_zero] using
      (interiorRow_coefficient_bounds (n := n + 2) (by lia)).1)
    (κ := 2) (m := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hI
    (amplitudeDomain_covers_roots hn hi.2.1.2 hneg')
    (interiorRow_reverse hn) (interiorRow_reverse (n := n + 1) (by lia))
    (interiorRow_reverse (n := n + 2) (by lia))
    (fun t ht => hD n ht) (fun t ht => hD (n + 1) ht)
    (fun _ ht => amplitudeBudget_growth hn ht) (fun _ ht => amplitudeBudget_forcing hn ht)
    hrec
  exact ⟨hi', hc', hneg'', amplitudeBound_extend hn hi.2.1.2 hb', hm⟩

end RealRooted.Applications.OEIS.A099759
