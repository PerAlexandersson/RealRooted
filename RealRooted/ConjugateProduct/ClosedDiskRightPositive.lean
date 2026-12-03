/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRight

/-!
# Right-hand signs of radial polynomials

The right-hand sign convention in the coverage map of
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277
is positivity of the first nonzero Taylor coefficient. The zero polynomial does
not satisfy this condition. We identify it with strict positivity throughout a
sufficiently small interval to the right, including at a multiple root.
-/

@[expose] public section

namespace Polynomial

open Filter Topology

/-- The first nonzero Taylor coefficient of `p` at `r` is positive.
For the zero polynomial the trailing coefficient is zero, so this is false. -/
def RightPositive (p : ℝ[X]) (r : ℝ) : Prop :=
  0 < (taylor r p).trailingCoeff

/-- The right-hand sign uses precisely the first nonzero Taylor coefficient. -/
theorem rightPositive_iff_exists_coeff {p : ℝ[X]} {r : ℝ} :
    p.RightPositive r ↔ ∃ k : ℕ, 0 < (taylor r p).coeff k ∧
      ∀ j < k, (taylor r p).coeff j = 0 := by
  constructor
  · intro h
    exact ⟨_, h, fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj⟩
  · rintro ⟨k, hk, hzero⟩
    have hne : taylor r p ≠ 0 := by
      intro h
      rw [h, coeff_zero] at hk
      exact (lt_irrefl 0 hk)
    have hle : (taylor r p).natTrailingDegree ≤ k :=
      natTrailingDegree_le_of_ne_zero hk.ne'
    have heq : (taylor r p).natTrailingDegree = k := by
      by_contra h
      exact (coeff_natTrailingDegree_ne_zero.2 hne)
        (hzero _ (lt_of_le_of_ne hle h))
    change 0 < (taylor r p).coeff (taylor r p).natTrailingDegree
    rwa [heq]

/-- The right-hand sign is a finite Hasse-derivative certificate, bounded by
the polynomial degree. Vanishing derivatives before the first positive one
are retained, so multiple roots and zero coefficients are allowed. -/
theorem rightPositive_iff_exists_hasseDeriv {p : ℝ[X]} {r : ℝ} :
    p.RightPositive r ↔ ∃ k ≤ p.natDegree, 0 < (hasseDeriv k p).eval r ∧
      ∀ j < k, (hasseDeriv j p).eval r = 0 := by
  rw [rightPositive_iff_exists_coeff]
  constructor
  · rintro ⟨k, hk, hzero⟩
    have hdeg := le_natDegree_of_ne_zero hk.ne'
    rw [natDegree_taylor] at hdeg
    exact ⟨k, hdeg, by rwa [← taylor_coeff], fun j hj => by
      rw [← taylor_coeff]
      exact hzero j hj⟩
  · rintro ⟨k, _, hk, hzero⟩
    exact ⟨k, by rwa [taylor_coeff], fun j hj => by
      rw [taylor_coeff]
      exact hzero j hj⟩

/-- The Taylor sign is the value of the remaining factor after removing the
full power of `X - r`. No squarefree hypothesis is needed. -/
theorem rightPositive_iff_eval_divByMonic_pos (p : ℝ[X]) (r : ℝ) :
    p.RightPositive r ↔ 0 < (p /ₘ (X - C r) ^ p.rootMultiplicity r).eval r := by
  rw [RightPositive, eval_divByMonic_eq_trailingCoeff_comp, ← taylor_apply]

/-- Positivity of the first nonzero Taylor coefficient is equivalent to strict
positivity on a right-hand neighborhood. This includes singular endpoints. -/
theorem rightPositive_iff_eventually_pos (p : ℝ[X]) (r : ℝ) :
    p.RightPositive r ↔ ∀ᶠ s in 𝓝[>] r, 0 < p.eval s := by
  let q := p /ₘ (X - C r) ^ p.rootMultiplicity r
  have heval (s : ℝ) : p.eval s = (s - r) ^ p.rootMultiplicity r * q.eval s := by
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq p r]
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [rightPositive_iff_eval_divByMonic_pos]
  change 0 < q.eval r ↔ _
  constructor
  · intro h
    have hq : ∀ᶠ s in 𝓝 r, 0 < q.eval s := q.continuous.continuousAt.eventually_const_lt h
    filter_upwards [hq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsr
    rw [heval]
    exact mul_pos (pow_pos (sub_pos.2 hsr) _) hs
  · intro h
    have hp : p ≠ 0 := by
      intro hp
      simp only [hp, eval_zero, lt_self_iff_false, eventually_false_iff_eq_bot] at h
      exact (Filter.NeBot.ne inferInstance) h
    have hqne : q.eval r ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero r hp
    by_contra hq
    have hqneg : q.eval r < 0 := lt_of_le_of_ne (le_of_not_gt hq) hqne
    have hneg : ∀ᶠ s in 𝓝 r, q.eval s < 0 :=
      q.continuous.continuousAt.eventually_lt_const hqneg
    obtain ⟨s, hs, hqs, hsr⟩ :=
      (h.and ((hneg.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    rw [heval] at hs
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.2 hsr.le) _) hqs.le)) hs

/-- For a finite family of polynomials, right-hand positivity is simultaneous
strict positivity on one common right-hand neighborhood. -/
theorem forall_rightPositive_iff_eventually_pos {ι : Type*} [Finite ι]
    (p : ι → ℝ[X]) (r : ℝ) :
    (∀ i, (p i).RightPositive r) ↔ ∀ᶠ s in 𝓝[>] r, ∀ i, 0 < (p i).eval s := by
  simp only [rightPositive_iff_eventually_pos, eventually_all]

/-- A positive common scalar does not change the right-hand sign. -/
theorem rightPositive_C_mul_iff {a : ℝ} (ha : 0 < a) (p : ℝ[X]) (r : ℝ) :
    (C a * p).RightPositive r ↔ p.RightPositive r := by
  rw [rightPositive_iff_eventually_pos, rightPositive_iff_eventually_pos]
  apply eventually_congr
  exact Eventually.of_forall fun s => by
    rw [eval_mul, eval_C, mul_pos_iff_of_pos_left ha]

/-- Removing the radial monomial preserves the right-hand sign at every
nonnegative squared radius, including zero. -/
theorem rightPositive_X_pow_mul_iff (p : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (X ^ n * p).RightPositive r ↔ p.RightPositive r := by
  rw [rightPositive_iff_eventually_pos, rightPositive_iff_eventually_pos]
  apply eventually_congr
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [eval_mul, eval_pow, eval_X, mul_pos_iff_of_pos_left (pow_pos (hr.trans_lt hs) n)]

end Polynomial
