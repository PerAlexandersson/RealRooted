module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid

/-!
# Counting right half-plane zeros from a boundary sign

This module proves the boundary-sign root-count lemma of RealRooted issue #2736 (Section 3).
Let `P, Q` be real polynomials such that every complex zero of `Q` lies in the open left
half-plane, write `W = P / Q` and let `d ≥ 0`.  Assume

* `deg P - deg Q = 2d - 2` (stated as `deg P + 2 = deg Q + 2d`, so `d = 0` is included),
* the leading coefficients of `P` and `Q` have the same sign,
* `(-1)^d W(0) > 0` and `(-1)^(d+1) Im W(ir) > 0` for every `r > 0`.

Then `P` has exactly `d` complex zeros in the open right half-plane, counted with
multiplicity, and no zero on the imaginary axis.

The proof avoids contour integrals.  Factor `P` and `Q` over `ℂ`; each factor `ir - z` with
`Re z ≠ 0` has an explicit continuous argument (an arctangent) along the imaginary axis.  The
resulting continuous phase `Φ` of `W(ir)` satisfies `Φ(0) = p π`, where `p` is the number of
right half-plane zeros of `P` (the arctangent terms cancel by the conjugation symmetry of the
roots), and `Φ(r) → (d - 1) π` as `r → ∞`.  The sign hypothesis on `Im W(ir)` keeps `Φ(r)`
strictly between two consecutive multiples of `π` for `r > 0`, and the sign of `W(0)` fixes
the parity of `p`; together they force `p = d`.

## Main results

* `RealRooted.RootCounting.card_aroots_re_pos_of_boundary_sign`: the root count, together
  with the absence of zeros on the imaginary axis.
-/

@[expose] public section

open Polynomial Filter Topology Complex

noncomputable section

namespace RealRooted.RootCounting

/-- The continuous argument of the factor `I * r - z` along the imaginary axis, valid when
`Re z ≠ 0`. -/
private def factorAngle (z : ℂ) (r : ℝ) : ℝ :=
  if z.re < 0 then Real.arctan ((r - z.im) / -z.re) else Real.pi - Real.arctan ((r - z.im) / z.re)

private lemma sqrt_sq_add_sq_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    √(a ^ 2 + b ^ 2) = a * √(1 + (b / a) ^ 2) := by
  rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  congr 1
  field_simp

/-- Polar form of a factor `I * r - z` with `Re z ≠ 0`, with the explicit argument
`factorAngle z r`. -/
private lemma factor_eq_norm_mul_exp {z : ℂ} (hz : z.re ≠ 0) (r : ℝ) :
    I * r - z = (‖I * r - z‖ : ℂ) * exp (factorAngle z r * I) := by
  have hre : (I * r - z).re = -z.re := by simp
  have him : (I * r - z).im = r - z.im := by simp
  have hnorm := norm_eq_sqrt_sq_add_sq (I * r - z)
  rw [hre, him] at hnorm
  unfold factorAngle
  split_ifs with h
  · have ha : 0 < -z.re := by linarith
    have hs := sqrt_sq_add_sq_eq ha (r - z.im)
    have hpos : 0 < √(1 + ((r - z.im) / -z.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    apply Complex.ext
    · rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_arctan, hnorm, hs, hre]
      field_simp
    · rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_arctan, hnorm, hs, him]
      field_simp
  · have ha : 0 < z.re := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hz)
    have hs := sqrt_sq_add_sq_eq ha (r - z.im)
    have hpos : 0 < √(1 + ((r - z.im) / z.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [neg_sq] at hnorm
    apply Complex.ext
    · rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_arctan, hnorm, hs, hre]
      field_simp
    · rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arctan, hnorm, hs, him]
      field_simp

/-- Polar form of a product of factors `I * r - z` with `Re z ≠ 0`. -/
private lemma prod_factor_eq (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) (r : ℝ) :
    (s.map fun z ↦ I * r - z).prod =
      (((s.map fun z ↦ ‖I * r - z‖).prod : ℝ) : ℂ) *
        exp (((s.map fun z ↦ factorAngle z r).sum : ℝ) * I) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.sum_cons,
      ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)]
    conv_lhs => rw [factor_eq_norm_mul_exp (hs a (Multiset.mem_cons_self a s)) r]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring

private lemma prod_norm_pos (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) (r : ℝ) :
    0 < (s.map fun z ↦ ‖I * r - z‖).prod := by
  refine Multiset.prod_pos fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  refine norm_pos_iff.mpr fun h ↦ hs z hz ?_
  have := congrArg Complex.re h
  simpa using this

private lemma continuous_sum_factorAngle (s : Multiset ℂ) :
    Continuous fun r ↦ (s.map fun z ↦ factorAngle z r).sum := by
  refine continuous_multiset_sum s fun z _ ↦ ?_
  unfold factorAngle
  split_ifs
  · fun_prop
  · fun_prop

private lemma tendsto_factorAngle {z : ℂ} (hz : z.re ≠ 0) :
    Tendsto (factorAngle z) atTop (𝓝 (Real.pi / 2)) := by
  have harc : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hlin : ∀ c : ℝ, 0 < c → Tendsto (fun r : ℝ ↦ (r - z.im) / c) atTop atTop := fun c hc ↦
    (tendsto_atTop_add_const_right _ (-z.im) tendsto_id).atTop_div_const hc
  unfold factorAngle
  split_ifs with h
  · exact harc.comp (hlin _ (by linarith))
  · have := (harc.comp (hlin _ (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hz)))).const_sub Real.pi
    rwa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this

private lemma tendsto_sum_factorAngle (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) :
    Tendsto (fun r ↦ (s.map fun z ↦ factorAngle z r).sum) atTop
      (𝓝 (Multiset.card s * (Real.pi / 2))) := by
  have h := tendsto_multiset_sum s fun z hz ↦ tendsto_factorAngle (hs z hz)
  simpa using h

private lemma sum_factorAngle_zero (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) :
    (s.map fun z ↦ factorAngle z 0).sum =
      (s.map fun z ↦ Real.arctan (z.im / z.re)).sum +
        Multiset.card (s.filter fun z ↦ 0 < z.re) * Real.pi := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz), Multiset.filter_cons]
    unfold factorAngle
    split_ifs with h1 h2 h2
    · linarith
    · rw [Multiset.card_add, Multiset.card_zero, zero_add]
      rw [show (0 - a.im) / -a.re = a.im / a.re by ring]
      ring
    · rw [Multiset.card_add, Multiset.card_singleton]
      rw [show (0 - a.im) / a.re = -(a.im / a.re) by ring, Real.arctan_neg]
      push_cast
      ring
    · exact absurd (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm ha)) h2

/-- The roots of a real polynomial are closed under conjugation. -/
private lemma aroots_map_conj (P : ℝ[X]) : (P.aroots ℂ).map (starRingEnd ℂ) = P.aroots ℂ := by
  rw [aroots_def, roots_map_of_injective_of_card_eq_natDegree (RingHom.injective _)
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.map_map]
  congr 2
  ext x
  simp

private lemma sum_arctan_aroots (P : ℝ[X]) :
    ((P.aroots ℂ).map fun z ↦ Real.arctan (z.im / z.re)).sum = 0 := by
  have h : ((P.aroots ℂ).map fun z ↦ Real.arctan (z.im / z.re)).sum =
      -((P.aroots ℂ).map fun z ↦ Real.arctan (z.im / z.re)).sum := by
    conv_lhs => rw [← aroots_map_conj P, Multiset.map_map]
    rw [← Multiset.sum_map_neg]
    congr 1
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    simp [neg_div, Real.arctan_neg]
  linarith

/-- The topological core: a continuous phase starting at `p π`, tending to `(d - 1) π`,
avoiding the multiples of `π` with a fixed sign of `sin` on `(0, ∞)`, and with
`cos (Φ 0)` of sign `(-1)^d`, forces `p = d`. -/
private lemma eq_of_phase {Φ : ℝ → ℝ} (hc : Continuous Φ) {p d : ℕ} (h0 : Φ 0 = p * Real.pi)
    (hlim : Tendsto Φ atTop (𝓝 (((d : ℝ) - 1) * Real.pi)))
    (hsin : ∀ r, 0 < r → 0 < (-1) ^ (d + 1) * Real.sin (Φ r))
    (hcos : 0 < (-1) ^ d * Real.cos (Φ 0)) : p = d := by
  have hπ := Real.pi_pos
  have hne : ∀ r, 0 < r → ∀ n : ℤ, Φ r ≠ n * Real.pi := fun r hr n h ↦ by
    have := hsin r hr
    rw [h, Real.sin_int_mul_pi, mul_zero] at this
    exact lt_irrefl 0 this
  set m : ℤ := ⌊Φ 1 / Real.pi⌋ with hm
  have hm1 : (m : ℝ) * Real.pi < Φ 1 := by
    have h := Int.floor_le (Φ 1 / Real.pi)
    rw [← hm, le_div_iff₀ hπ] at h
    exact lt_of_le_of_ne h (hne 1 one_pos m).symm
  have hm2 : Φ 1 < ((m : ℝ) + 1) * Real.pi := by
    have h := Int.lt_floor_add_one (Φ 1 / Real.pi)
    rwa [← hm, div_lt_iff₀ hπ] at h
  have hstay : ∀ r, 0 < r → (m : ℝ) * Real.pi < Φ r ∧ Φ r < ((m : ℝ) + 1) * Real.pi := by
    intro r hr
    have hmin : 0 < min r 1 := lt_min hr one_pos
    have hivt := intermediate_value_uIcc (a := r) (b := 1) hc.continuousOn
    have hpos : ∀ c ∈ Set.uIcc r 1, 0 < c := fun c hc ↦ hmin.trans_le (Set.mem_uIcc.mp hc |>.elim
      (fun h ↦ (min_le_left r 1).trans h.1) fun h ↦ (min_le_right r 1).trans h.1)
    constructor
    · by_contra h
      push Not at h
      obtain ⟨c, hcI, hcv⟩ := hivt (Set.mem_uIcc.mpr (Or.inl ⟨h, hm1.le⟩))
      exact hne c (hpos c hcI) m hcv
    · by_contra h
      push Not at h
      obtain ⟨c, hcI, hcv⟩ := hivt (Set.mem_uIcc.mpr (Or.inr ⟨hm2.le, h⟩))
      exact hne c (hpos c hcI) (m + 1) (by rw [hcv]; push_cast; ring)
  have hevT : ∀ᶠ r in atTop, (m : ℝ) * Real.pi < Φ r ∧ Φ r < ((m : ℝ) + 1) * Real.pi :=
    (eventually_gt_atTop 0).mono hstay
  have hev0 : ∀ᶠ r in 𝓝[>] 0, (m : ℝ) * Real.pi < Φ r ∧ Φ r < ((m : ℝ) + 1) * Real.pi :=
    eventually_nhdsWithin_of_forall fun r hr ↦ hstay r hr
  have ht0 : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp1 := ge_of_tendsto ht0 (hev0.mono fun _ h ↦ h.1.le)
  have hp2 := le_of_tendsto ht0 (hev0.mono fun _ h ↦ h.2.le)
  have hd1 := ge_of_tendsto hlim (hevT.mono fun _ h ↦ h.1.le)
  have hd2 := le_of_tendsto hlim (hevT.mono fun _ h ↦ h.2.le)
  rw [h0] at hp1 hp2
  have hp1' : (m : ℝ) ≤ p := le_of_mul_le_mul_right hp1 hπ
  have hp2' : (p : ℝ) ≤ m + 1 := le_of_mul_le_mul_right hp2 hπ
  have hd1' : (m : ℝ) ≤ (d : ℝ) - 1 := le_of_mul_le_mul_right hd1 hπ
  have hd2' : (d : ℝ) - 1 ≤ m + 1 := le_of_mul_le_mul_right hd2 hπ
  have hp1z : m ≤ (p : ℤ) := by exact_mod_cast hp1'
  have hp2z : (p : ℤ) ≤ m + 1 := by exact_mod_cast hp2'
  have hd1z : m ≤ (d : ℤ) - 1 := by exact_mod_cast hd1'
  have hd2z : (d : ℤ) - 1 ≤ m + 1 := by exact_mod_cast hd2'
  -- the sign of `sin` on `(m π, (m + 1) π)`
  have hsinm : 0 < (-1) ^ m * Real.sin (Φ 1) := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := Φ 1 - m * Real.pi) (by linarith) (by linarith)
    rwa [Real.sin_sub_int_mul_pi] at h
  have hcos0 : Real.cos (Φ 0) = (-1) ^ p := by rw [h0, Real.cos_nat_mul_pi]
  have h1 := hsin 1 one_pos
  rw [hcos0] at hcos
  rcases (show (d : ℤ) - 1 = m ∨ (d : ℤ) - 1 = m + 1 by lia) with hdm | hdm
  · rcases (show (p : ℤ) = m ∨ (p : ℤ) = m + 1 by lia) with hpm | hpm
    · exfalso
      have hpd : d = p + 1 := by lia
      have key : (-1 : ℝ) ^ (p + 1) * (-1) ^ p = -1 := by
        rw [← pow_add]
        exact Odd.neg_one_pow ⟨p, by ring⟩
      rw [hpd, key] at hcos
      linarith
    · lia
  · exfalso
    have hme : m = (d : ℤ) - 2 := by lia
    have key : (-1 : ℝ) ^ ((d : ℤ) - 2) = (-1) ^ d := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast]
      norm_num
    rw [hme, key] at hsinm
    rw [pow_succ] at h1
    linarith

/-- Polar form of a real polynomial along the imaginary axis when no complex root lies on it. -/
private lemma aeval_I_mul_eq (R : ℝ[X]) (hR : ∀ z ∈ R.aroots ℂ, z.re ≠ 0) (r : ℝ) :
    aeval (I * r) R = ((R.leadingCoeff * ((R.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod : ℝ) : ℂ) *
      exp ((((R.aroots ℂ).map fun z ↦ factorAngle z r).sum : ℝ) * I) := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := R.map (algebraMap ℝ ℂ)))
  rw [← eval_map_algebraMap, ← hsplit, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  have hfun : (eval (I * (r : ℂ)) ∘ fun a ↦ X - C a) = fun z ↦ I * r - z := by
    funext z
    simp
  rw [hfun, ← aroots_def, prod_factor_eq _ hR r, leadingCoeff_map, Complex.coe_algebraMap]
  push_cast
  ring

private lemma aeval_zero_eq (P : ℝ[X]) : aeval (I * ((0 : ℝ) : ℂ)) P = ((P.eval 0 : ℝ) : ℂ) := by
  rw [Complex.ofReal_zero, mul_zero, ← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero]
  rfl

/-- **Boundary-sign root count** (issue #2736, Section 3).  Let `P, Q` be real polynomials such
that every complex zero of `Q` has negative real part, with `deg P - deg Q = 2d - 2`, leading
coefficients of the same sign, `(-1)^d W(0) > 0` and `(-1)^(d+1) Im W(ir) > 0` for `r > 0`,
where `W = P / Q`.  Then `P` has exactly `d` complex zeros with positive real part, counted with
multiplicity, and no zero on the imaginary axis. -/
theorem card_aroots_re_pos_of_boundary_sign {P Q : ℝ[X]} {d : ℕ}
    (hQ : ∀ z ∈ Q.aroots ℂ, z.re < 0) (hdeg : P.natDegree + 2 = Q.natDegree + 2 * d)
    (hlead : 0 < P.leadingCoeff * Q.leadingCoeff) (h0 : 0 < (-1) ^ d * (P.eval 0 / Q.eval 0))
    (him : ∀ r : ℝ, 0 < r → 0 < (-1) ^ (d + 1) * (aeval (I * r) P / aeval (I * r) Q).im) :
    Multiset.card ((P.aroots ℂ).filter fun z ↦ 0 < z.re) = d ∧ ∀ z ∈ P.aroots ℂ, z.re ≠ 0 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at h0
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at h0
  -- no zero of `P` on the imaginary axis
  have hzero : ∀ r : ℝ, 0 < r → aeval (I * r) P ≠ 0 := fun r hr h ↦ by
    have := him r hr
    rw [h, zero_div, zero_im, mul_zero] at this
    exact lt_irrefl 0 this
  have haxis : ∀ z ∈ P.aroots ℂ, z.re ≠ 0 := by
    intro z hz hre
    have hroot := (mem_aroots.mp hz).2
    have hz' : z = I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    rcases lt_trichotomy z.im 0 with hneg | hzer | hpos
    · refine hzero (-z.im) (by linarith) ?_
      have hc := aeval_algHom_apply (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) z P
      rw [hroot, map_zero] at hc
      have hconj : (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) z = I * ((-z.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hre]
      rwa [hconj] at hc
    · rw [hzer, Complex.ofReal_zero, mul_zero] at hz'
      have h00 := aeval_zero_eq P
      rw [Complex.ofReal_zero, mul_zero, ← hz', hroot] at h00
      rw [Complex.ofReal_eq_zero.mp h00.symm, zero_div, mul_zero] at h0
      exact lt_irrefl 0 h0
    · exact hzero z.im hpos (hz' ▸ hroot)
  refine ⟨?_, haxis⟩
  have hQ' : ∀ z ∈ Q.aroots ℂ, z.re ≠ 0 := fun z hz ↦ (hQ z hz).ne
  set Φ : ℝ → ℝ := fun r ↦ ((P.aroots ℂ).map fun z ↦ factorAngle z r).sum -
    ((Q.aroots ℂ).map fun z ↦ factorAngle z r).sum with hΦ
  set ρ : ℝ → ℝ := fun r ↦ (P.leadingCoeff * ((P.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod) /
    (Q.leadingCoeff * ((Q.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod) with hρ
  have hρpos : ∀ r, 0 < ρ r := fun r ↦ by
    have hNP := prod_norm_pos _ haxis r
    have hNQ := prod_norm_pos _ hQ' r
    have hden : Q.leadingCoeff * ((Q.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod ≠ 0 :=
      mul_ne_zero (leadingCoeff_ne_zero.mpr hQ0) hNQ.ne'
    simp only [hρ]
    rw [← mul_div_mul_right _ _ hden]
    refine div_pos ?_ (mul_self_pos.mpr hden)
    have := mul_pos (mul_pos hlead hNP) hNQ
    linarith [show P.leadingCoeff * ((P.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod *
      (Q.leadingCoeff * ((Q.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod) =
      P.leadingCoeff * Q.leadingCoeff * ((P.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod *
        ((Q.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod by ring]
  have hW : ∀ r : ℝ, aeval (I * r) P / aeval (I * r) Q = (ρ r : ℂ) * exp (Φ r * I) := by
    intro r
    rw [aeval_I_mul_eq P haxis r, aeval_I_mul_eq Q hQ' r]
    have hNQ := prod_norm_pos _ hQ' r
    have hden : ((Q.leadingCoeff * ((Q.aroots ℂ).map fun z ↦ ‖I * r - z‖).prod : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (leadingCoeff_ne_zero.mpr hQ0) hNQ.ne')
    simp only [hρ, hΦ]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
    field_simp
  have hsin : ∀ r, 0 < r → 0 < (-1) ^ (d + 1) * Real.sin (Φ r) := fun r hr ↦ by
    have h := him r hr
    rw [hW, im_ofReal_mul, exp_ofReal_mul_I_im, mul_left_comm] at h
    exact pos_of_mul_pos_right h (hρpos r).le
  have hcos : 0 < (-1) ^ d * Real.cos (Φ 0) := by
    have h := hW 0
    rw [aeval_zero_eq, aeval_zero_eq, ← Complex.ofReal_div] at h
    have hre := congrArg Complex.re h
    rw [Complex.ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re] at hre
    rw [hre, mul_left_comm] at h0
    exact pos_of_mul_pos_right h0 (hρpos 0).le
  have hcont : Continuous Φ :=
    (continuous_sum_factorAngle _).sub (continuous_sum_factorAngle _)
  have hΦ0 : Φ 0 = Multiset.card ((P.aroots ℂ).filter fun z ↦ 0 < z.re) * Real.pi := by
    have hQf : (Q.aroots ℂ).filter (fun z ↦ 0 < z.re) = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_lt.mpr (hQ z hz).le
    simp only [hΦ]
    rw [sum_factorAngle_zero _ haxis, sum_factorAngle_zero _ hQ', sum_arctan_aroots,
      sum_arctan_aroots, hQf]
    simp
  have hlim : Tendsto Φ atTop (𝓝 (((d : ℝ) - 1) * Real.pi)) := by
    have h := (tendsto_sum_factorAngle _ haxis).sub (tendsto_sum_factorAngle _ hQ')
    have hcP : Multiset.card (P.aroots ℂ) = P.natDegree := by
      rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
    have hcQ : Multiset.card (Q.aroots ℂ) = Q.natDegree := by
      rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
    rw [hcP, hcQ] at h
    have hdeg' : (P.natDegree : ℝ) + 2 = Q.natDegree + 2 * d := by exact_mod_cast hdeg
    convert h using 2
    linear_combination (-Real.pi / 2) * hdeg'
  exact eq_of_phase hcont hΦ0 hlim hsin hcos

end RealRooted.RootCounting
