/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Multiplicity
public import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Analysis.Complex.Basic
import RealRooted.ConjugateProduct.Basic
import RealRooted.ConjugateProduct.TrinomialScaling
import RealRooted.ConjugateProduct.TrinomialReference
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# The Polytool trinomial dominance certificate

For `P(t) = t^d + b*t^m + c`, `d ≥ 3`, `0 < m < d`, and `gcd(d,m) = 1`,
the equation `b^d = (-1)^(d*(m+1))*c^(d-m)` with `c ≠ 0` gives two distinct
dominant root values. We use exactly `D = -(-1)^(d*m)*b` and `σ = c^u*D^v`,
where `d*u + (d-m)*v = 1`, to transport the reference conjugate pair.
This is the mathematical certificate used by `dominance/trinomial.rs`:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372069995.
The conclusion concerns characteristic roots; it assumes no BKW amplitude claim.
-/

public section

open scoped ComplexConjugate

namespace Polynomial

/-- The exact specialized trinomial certificate produces two distinct dominant values. -/
theorem trinomial_exists_distinct_dominant {d m : ℕ} (hd : 3 ≤ d)
    (hm : 0 < m) (hmd : m < d) (hcop : d.Coprime m) {b c : ℂ} (hc : c ≠ 0)
    (hbc : b ^ d = (-1 : ℂ) ^ (d * (m + 1)) * c ^ (d - m)) :
    ∃ z ∈ (trinomial 0 m d c b 1).dominantRoots,
      ∃ w ∈ (trinomial 0 m d c b 1).dominantRoots, z ≠ w := by
  have hdk : d.Coprime (d - m) := (Nat.coprime_self_sub_right hmd.le).mpr hcop
  have huv : (d : ℤ) * d.gcdA (d - m) + ((d - m : ℕ) : ℤ) * d.gcdB (d - m) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hdk.gcd_eq_one, Int.natCast_one]
  let σ := c ^ d.gcdA (d - m) * (-(-1 : ℂ) ^ (d * m) * b) ^ d.gcdB (d - m)
  obtain ⟨hσ, _, _, hscale⟩ :=
    trinomial_certificate_scale (by lia : d ≠ 0) hmd.le hc hbc huv
  change σ ≠ 0 at hσ
  let p := trinomial 0 m d c b 1
  let q := trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1
  change p.comp (C σ * X) = C c * q at hscale
  have hroots : q.roots.map (fun z => σ * z) = p.roots := by
    have he := map_roots_comp_C_mul_X_add_C p σ 0 (isUnit_iff_ne_zero.mpr hσ)
    simpa only [C_0, add_zero, hscale, roots_C_mul _ hc] using he
  obtain ⟨z, hz, hzi, hzn⟩ := trinomial_reference_exists_nonreal_dominant hm hmd
  have hzq : z ∈ q.roots := hz
  have hconj : conj z ∈ q.roots := by
    apply (mem_roots (trinomial_monic hm hmd).ne_zero).mpr
    have he := congrArg (starRingEnd ℂ) (isRoot_of_mem_roots hzq)
    simpa only [IsRoot, q, trinomial_def, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, eval_one, eval_neg, map_add, map_mul, map_one, map_neg, map_pow, map_zero,
      pow_zero, mul_one, one_mul, starRingEnd_apply] using he
  have hmax {w : ℂ} (hw : w ∈ q.roots) : ‖σ * w‖ ≤ ‖σ * z‖ := by
    calc
      ‖σ * w‖ = ‖σ‖ * ‖w‖ := norm_mul σ w
      _ ≤ ‖σ‖ * q.rootRadius :=
        mul_le_mul_of_nonneg_left (norm_le_rootRadius hw) (norm_nonneg σ)
      _ = ‖σ * z‖ := by rw [norm_mul σ z, hzn]
  have hdom {w : ℂ} (hw : w ∈ q.roots) (hwn : ‖w‖ = ‖z‖) :
      σ * w ∈ p.dominantRoots := by
    have hwp : σ * w ∈ p.roots := by
      rw [← hroots]
      exact Multiset.mem_map.mpr ⟨w, hw, rfl⟩
    apply mem_dominantRoots.mpr
    refine ⟨hwp, le_antisymm (norm_le_rootRadius hwp) ?_⟩
    obtain ⟨v, hv, hvn⟩ := exists_norm_eq_rootRadius
      (show p.natDegree ≠ 0 by rw [trinomial_natDegree hm hmd one_ne_zero]; lia)
    rw [← hroots, Multiset.mem_map] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    rw [← hvn]
    simpa only [norm_mul, hwn] using hmax hv'
  refine ⟨σ * z, hdom hzq rfl, σ * conj z, hdom hconj (Complex.norm_conj z), ?_⟩
  intro he
  have hzconj := mul_left_cancel₀ hσ he
  exact hzi (Complex.conj_eq_iff_im.mp hzconj.symm)

/-- A nonreal zero of the code's parameter equation, away from the zero constant
coefficient, certifies a nonreal parameter with distinct dominant roots. -/
theorem trinomial_parameter_certificate {d m : ℕ} (hd : 3 ≤ d)
    (hm : 0 < m) (hmd : m < d) (hcop : d.Coprime m) (B C : ℂ[X]) {x : ℂ}
    (hx : x.im ≠ 0) (hC : C.eval x ≠ 0)
    (hF : (B ^ d - Polynomial.C ((-1 : ℂ) ^ (d * (m + 1))) * C ^ (d - m)).IsRoot x) :
    x.im ≠ 0 ∧
      ∃ z ∈ (trinomial 0 m d (C.eval x) (B.eval x) 1).dominantRoots,
        ∃ w ∈ (trinomial 0 m d (C.eval x) (B.eval x) 1).dominantRoots, z ≠ w := by
  refine ⟨hx, trinomial_exists_distinct_dominant hd hm hmd hcop hC ?_⟩
  simpa only [IsRoot, eval_sub, eval_pow, eval_mul, eval_C, sub_eq_zero] using hF

end Polynomial
