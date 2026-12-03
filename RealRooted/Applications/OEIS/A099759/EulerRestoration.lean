module

import RealRooted.Applications.OEIS.A099759.EulerInduction
public import RealRooted.Applications.OEIS.A099759.EulerEndpointRows
import RealRooted.Interlacing.EulerEndpointRestoration
import RealRooted.Interlacing.EulerReciprocalForcing
import RealRooted.Applications.OEIS.A099759.EulerStep

import RealRooted.Applications.OEIS.A099759.EulerCoefficients
import RealRooted.Applications.OEIS.A099759.EulerIntervals
import RealRooted.Applications.OEIS.A099759.EulerRows
import RealRooted.Applications.OEIS.A099759.EulerSeeds

/-!
# Uniform restoration of the A099759 endpoints

The derivative margin absorbs any common endpoint weight in `(0,1]`.
Reciprocity transports the root signs, and the product estimate supplies a
negative value to the right of every comparison root.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The derivative margin gives the positive endpoint flux on the covered interval. -/
private theorem endpointRow_flux_on_domain {n : ℕ} (hn : 8 ≤ n) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) {t : ℝ} (ht : t ∈ amplitudeDomain n)
    (hr : (interiorRow (n + 1)).IsRoot (-t)) :
    0 < (endpointRow (n + 2) c).eval (-t) *
      (interiorRow (n + 1)).derivative.eval (-t) := by
  have ht0 : 0 < t := (amplitudeDomain_nonempty hn).1.trans_le ht.1
  have hmargin := interiorRow_root_margin hn ht hr
  have he : |2 * ((n : ℝ) + 1) * (1 + (-t) ^ n)| ≤ 4 * ((n : ℝ) + 1) := by
    have hpow := pow_le_one₀ ht0.le ht.2 (n := n)
    have hb := abs_add_le (1 : ℝ) ((-t) ^ n)
    rw [abs_one, abs_pow, abs_neg, abs_of_pos ht0] at hb
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith
  have hendpoint : |c * (1 + (-t) ^ (n + 2))| ≤ 2 := by
    have hpow := pow_le_one₀ ht0.le ht.2 (n := n + 2)
    have hb := abs_add_le (1 : ℝ) ((-t) ^ (n + 2))
    rw [abs_one, abs_pow, abs_neg, abs_of_pos ht0] at hb
    rw [abs_mul, abs_of_pos hc]
    nlinarith [abs_nonneg (1 + (-t) ^ (n + 2))]
  let v := 2 * t * (1 + t) * (interiorRow (n + 1)).derivative.eval (-t)
  let q := c * (1 + (-t) ^ (n + 2)) -
    t * (2 * ((n : ℝ) + 1) * (1 + (-t) ^ n))
  have hq : |q| < t * |v| := by
    have hb := abs_sub (c * (1 + (-t) ^ (n + 2)))
      (t * (2 * ((n : ℝ) + 1) * (1 + (-t) ^ n)))
    rw [abs_mul t _, abs_of_pos ht0] at hb
    have he' := mul_le_mul_of_nonneg_left he ht0.le
    have hm := mul_lt_mul_of_pos_left hmargin ht0
    change t * (2 * amplitudeBudget n t) < t * |v| at hm
    have hD : t * (2 * amplitudeBudget n t) = 2 * t * (4 * (n : ℝ) + 5) + 2 := by
      dsimp only [amplitudeBudget]
      linear_combination 2 * (mul_inv_cancel₀ ht0.ne')
    rw [hD] at hm
    dsimp only [q]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hval : (endpointRow (n + 2) c).eval (-t) = t * v + q := by
    have hrec := interiorRow_succ (n := n + 1) (by lia)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel] at hrec
    change (X * interiorRow (n + 2) + C c * (1 + X ^ (n + 2))).eval (-t) = _
    rw [hrec]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, eval_sub, hr.eq_zero]
    dsimp only [v, q]
    ring
  have hprod : 0 < (t * v + q) * v := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at hq
      have hqlo := (abs_lt.mp hq).1
      have hvpos : 0 < v := by nlinarith [abs_nonneg q]
      exact mul_pos (by linarith) hvpos
    · rw [abs_of_nonpos hv] at hq
      have hqhi := (abs_lt.mp hq).2
      have hvneg : v < 0 := by nlinarith [abs_nonneg q]
      exact mul_pos_of_neg_of_neg (by linarith) hvneg
  have hflux : 0 < ((t * v + q) *
      (interiorRow (n + 1)).derivative.eval (-t)) * (2 * t * (1 + t)) := by
    convert hprod using 1
    dsimp only [v]
    ring
  have hfactor : 0 < 2 * t * (1 + t) := by positivity
  rw [hval]
  exact ((mul_pos_iff.mp hflux).resolve_right (by intro hp; linarith [hp.2])).1

/-- The endpoint flux has the same positive sign at every comparison root. -/
private theorem endpointRow_flux {n : ℕ} (hn : 8 ≤ n) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ r, (interiorRow (n + 1)).IsRoot r →
      0 < (endpointRow (n + 2) c).eval r *
        (interiorRow (n + 1)).derivative.eval r := by
  obtain ⟨hi, -, -, hneg, -⟩ := interiorRow_interlacing hn
  intro r hr
  rcases amplitudeDomain_covers_roots hn hi.2.1.2 hneg r hr with ht | ⟨t, ht, -, he⟩
  · simpa only [neg_neg] using endpointRow_flux_on_domain hn hc hc1 ht
      (by simpa only [neg_neg] using hr)
  · have ht0 := (amplitudeDomain_nonempty hn).1.trans_le ht.1
    have hg := interiorRow_reverse (n := n + 1) (by lia)
    have hroot : (interiorRow (n + 1)).IsRoot (-t) := by
      let : Invertible (-t) := invertibleOfNonzero (neg_ne_zero.mpr ht0.ne')
      have hz := (eval₂_reverse_eq_zero_iff (RingHom.id ℝ) (-t)
        (interiorRow (n + 1))).mp (by
          simpa only [eval₂_id, hg, invOf_eq_inv, ← he, IsRoot.def] using hr)
      simpa only [eval₂_id, invOf_eq_inv, hg, IsRoot.def] using hz
    rw [he]
    apply eval_mul_derivative_pos_of_reciprocal hg (endpointRow_reverse (by lia) hc)
      (by rw [endpointRow_degree (by lia) hc,
        (interiorRow_degree_pos (n := n + 1) (by lia)).1]; lia)
      (neg_neg_of_pos ht0) hroot
    exact endpointRow_flux_on_domain hn hc hc1 ht hroot

/-- The product lower bound gives a negative value to the right of the comparison roots. -/
private theorem endpointRow_negative_witness {n : ℕ} (hn : 8 ≤ n) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ (endpointRow (n + 2) c).eval (-s) < 0 ∧
      ∀ r, (interiorRow (n + 1)).IsRoot r → r < -s := by
  let s := 2 / (interiorRow (n + 2)).coeff 0
  have ha := (interiorRow_coefficient_bounds (n := n + 2) (by lia)).1
  have hs0 : 0 < s := div_pos (by norm_num) ha
  have hsa : s * (interiorRow (n + 2)).coeff 0 = 2 := div_mul_cancel₀ _ ha.ne'
  have hslt : s < 9 / 25 := by
    have hb := (interiorRow_low_coefficient_invariant (n := n + 2) (by lia)).1
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hb
    apply (div_lt_iff₀ ha).mpr
    linarith
  have hs1 : s ≤ 1 := by linarith
  have hsplit := (interiorRow_roots (n := n + 2) (by lia)).1
  have hprod := interiorRow_mul_eval_neg_ge (n := n + 2) (by lia) hsplit hs0.le
    (show s * (interiorRow (n + 2)).coeff 0 ≤ 21 / 5 by rw [hsa]; norm_num)
  rw [hsa] at hprod
  have hpow : s ^ (n + 2) ≤ s := by
    rw [show n + 2 = (n + 1) + 1 by lia, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hs0.le hs1) hs0.le).trans_eq
      (one_mul s)
  have hendpoint : c * (1 + (-s) ^ (n + 2)) ≤ 1 + s := by
    have hab := le_abs_self (1 + (-s) ^ (n + 2))
    have hb := abs_add_le (1 : ℝ) ((-s) ^ (n + 2))
    rw [abs_one, abs_pow, abs_neg, abs_of_pos hs0] at hb
    have hmul := mul_le_mul_of_nonneg_left (hab.trans hb) hc.le
    have hlast := mul_le_mul_of_nonneg_right hc1
      (by positivity : 0 ≤ 1 + s ^ (n + 2))
    linarith
  refine ⟨s, hs0, ?_, ?_⟩
  · change (X * interiorRow (n + 2) + C c * (1 + X ^ (n + 2))).eval (-s) < 0
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
    linarith
  · have hsle : s ≤ 2 / (interiorRow n).coeff 0 := by
      have ha0 := (interiorRow_coefficient_bounds hn).1
      have ha1 := (interiorRow_coefficient_bounds (n := n + 1) (by lia)).1
      have hgrow := (interiorRow_coefficient_bounds hn).2.2.1
      have hgrow' := (interiorRow_coefficient_bounds (n := n + 1) (by lia)).2.2.1
      apply (div_le_div_iff₀ ha ha0).mpr
      nlinarith only [hgrow, hgrow', ha1]
    intro r hr
    have hrneg := (interiorRow_interlacing hn).2.2.2.1 r hr
    by_contra! hcon
    have he := interiorRow_next_eval_neg_pos hn
      (interiorRow_interlacing hn).1.2.1.2 (neg_pos.mpr hrneg)
      (show -r ≤ 2 / (interiorRow n).coeff 0 by linarith)
    rw [neg_neg, hr.eq_zero] at he
    exact lt_irrefl 0 he

/-- From rank ten, every common endpoint weight in `(0,1]` gives distinct negative roots. -/
theorem endpointRow_high_roots {n : ℕ} (hn : 8 ≤ n) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    (endpointRow (n + 2) c).Splits ∧
      (endpointRow (n + 2) c).roots.card = n + 2 ∧
      (endpointRow (n + 2) c).roots.Nodup ∧
      ∀ r ∈ (endpointRow (n + 2) c).roots, r < 0 := by
  obtain ⟨s, hs0, hsneg, hsbound⟩ := endpointRow_negative_witness hn hc hc1
  obtain ⟨hi, hcop, -, -, -⟩ := interiorRow_interlacing hn
  have hg := interiorRow_degree_pos (n := n + 1) (by lia)
  have hP0 : 0 < (endpointRow (n + 2) c).eval 0 := by rw [endpointRow_eval_zero]; exact hc
  obtain ⟨hsplit, hsimple, hneg⟩ := splits_nodup_neg_of_reciprocal_endpoint_signs
    hg.2 hi.2.1.2 (hi.hasSimpleRoots_of_isCoprime hcop).2
    (by rw [hg.1]; lia) (interiorRow_reverse (n := n + 1) (by lia))
    (endpointRow_reverse (by lia) hc) (by intro he; simp only [he, eval_zero] at hP0; linarith)
    (by rw [endpointRow_degree (by lia) hc, hg.1]; lia) hP0
    (endpointRow_flux hn hc hc1) hs0 hsneg hsbound
  exact ⟨hsplit, (splits_iff_card_roots.mp hsplit).trans (endpointRow_degree (by lia) hc),
    hsimple, hneg⟩

end RealRooted.Applications.OEIS.A099759
