module

public import RealRooted.Interlacing.EulerPolynomialForcing
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Reciprocal root coverage for polynomially forced Euler steps

The reciprocal alternative in Theorem 1 of the unpublished A099759 short-proof
manuscript. At a reflected root, a small pencil acquires the factor `t² ≤ 1`.
This transports the strict signs without imposing a forcing bound outside the
chosen domain.
-/

public section

open Polynomial

namespace RealRooted

/-- Evaluation of a reciprocal polynomial at an inverse point. -/
private theorem eval_inv_mul_pow_of_reverse_eq_self {p : ℝ[X]} (hp : p.reverse = p)
    {x : ℝ} (hx : x ≠ 0) : p.eval x⁻¹ * x ^ p.natDegree = p.eval x := by
  let : Invertible x := invertibleOfNonzero hx
  have he := eval₂_reverse_mul_pow (RingHom.id ℝ) x p
  simpa only [eval₂_id, invOf_eq_inv, hp] using he

/-- The derivative of a reciprocal polynomial at the inverse of one of its roots. -/
private theorem eval_derivative_inv_mul_pow_of_reverse_eq_self {p : ℝ[X]}
    (hp : p.reverse = p) {x : ℝ} (hx : x ≠ 0) (hr : p.IsRoot x) :
    p.derivative.eval x⁻¹ * x ^ p.natDegree = -x ^ 2 * p.derivative.eval x := by
  let : Invertible x := invertibleOfNonzero hx
  have hd := congrArg Polynomial.derivative hp
  rw [reverse, derivative_reflect p le_rfl] at hd
  have he := eval₂_reflect_mul_pow (RingHom.id ℝ) x p.natDegree
    (X * (C (p.natDegree : ℝ) * p - X * p.derivative))
    (natDegree_X_mul_C_mul_sub_X_mul_derivative_le le_rfl)
  rw [hd] at he
  simp only [eval₂_id, invOf_eq_inv, eval_mul, eval_sub, eval_C, eval_X,
    hr.eq_zero, mul_zero, zero_sub] at he
  nlinarith only [he]

/-- At reciprocal negative roots, the flux of a pencil has the sign of the
pencil with its lower-degree coefficient multiplied by the square of the point. -/
theorem eval_mul_derivative_neg_of_reciprocal
    {f g h : ℝ[X]} (hf : f.reverse = f) (hg : g.reverse = g) (hh : h.reverse = h)
    (hfg : g.natDegree = f.natDegree + 1) (hgh : h.natDegree = g.natDegree + 1)
    {x a : ℝ} (hx : x < 0) (hr : g.IsRoot x)
    (hsign : (h + C (a * x ^ 2) * f).eval x * g.derivative.eval x < 0) :
    (h + C a * f).eval x⁻¹ * g.derivative.eval x⁻¹ < 0 := by
  have heh := eval_inv_mul_pow_of_reverse_eq_self hh hx.ne
  have hef := eval_inv_mul_pow_of_reverse_eq_self hf hx.ne
  have hed := eval_derivative_inv_mul_pow_of_reverse_eq_self hg hx.ne hr
  rw [hgh, hfg, Nat.add_assoc] at heh
  rw [hfg] at hed
  have hxpow : x ^ (f.natDegree + 2) = x ^ 2 * x ^ f.natDegree := by
    rw [pow_add]
    ring
  have heq :
      (h + C a * f).eval x⁻¹ * g.derivative.eval x⁻¹ *
          x ^ ((f.natDegree + 2) + (f.natDegree + 1)) =
        -x ^ 2 * ((h + C (a * x ^ 2) * f).eval x * g.derivative.eval x) := by
    simp only [eval_add, eval_mul, eval_C]
    calc
      _ = ((h.eval x⁻¹ + a * f.eval x⁻¹) * x ^ (f.natDegree + 2)) *
          (g.derivative.eval x⁻¹ * x ^ (f.natDegree + 1)) := by rw [pow_add]; ring
      _ = (h.eval x⁻¹ * x ^ (f.natDegree + 2) +
          a * x ^ 2 * (f.eval x⁻¹ * x ^ f.natDegree)) *
          (g.derivative.eval x⁻¹ * x ^ (f.natDegree + 1)) := by rw [hxpow]; ring
      _ = _ := by rw [heh, hef, hed]; ring
  have hpos : 0 < -x ^ 2 *
      ((h + C (a * x ^ 2) * f).eval x * g.derivative.eval x) :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hx.ne)) hsign
  have hpow : x ^ ((f.natDegree + 2) + (f.natDegree + 1)) < 0 := by
    exact (show Odd ((f.natDegree + 2) + (f.natDegree + 1)) from
      ⟨f.natDegree + 1, by lia⟩).pow_neg hx
  rw [← heq] at hpos
  exact (mul_pos_iff.mp hpos).resolve_left (by intro hp; linarith [hp.2]) |>.1

/-- The positive root flux across a reciprocal degree gap of three is preserved
by inversion of a negative root. -/
theorem eval_mul_derivative_pos_of_reciprocal
    {g P : ℝ[X]} (hg : g.reverse = g) (hP : P.reverse = P)
    (hdeg : P.natDegree = g.natDegree + 3) {x : ℝ}
    (hx : x < 0) (hr : g.IsRoot x)
    (hsign : 0 < P.eval x * g.derivative.eval x) :
    0 < P.eval x⁻¹ * g.derivative.eval x⁻¹ := by
  have heP := eval_inv_mul_pow_of_reverse_eq_self hP hx.ne
  have hed := eval_derivative_inv_mul_pow_of_reverse_eq_self hg hx.ne hr
  have heq : P.eval x⁻¹ * g.derivative.eval x⁻¹ *
      x ^ (P.natDegree + g.natDegree) =
        -x ^ 2 * (P.eval x * g.derivative.eval x) := by
    rw [pow_add]
    calc
      _ = (P.eval x⁻¹ * x ^ P.natDegree) *
          (g.derivative.eval x⁻¹ * x ^ g.natDegree) := by ring
      _ = _ := by rw [heP, hed]; ring
  have hneg : P.eval x⁻¹ * g.derivative.eval x⁻¹ *
      x ^ (P.natDegree + g.natDegree) < 0 := by
    rw [heq]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hx.ne)) hsign
  have hpow : x ^ (P.natDegree + g.natDegree) < 0 := by
    rw [hdeg]
    exact (show Odd (g.natDegree + 3 + g.natDegree) from
      ⟨g.natDegree + 1, by lia⟩).pow_neg hx
  exact ((mul_neg_iff.mp hneg).resolve_right (by intro hp; linarith [hp.2])).1

/-- The polynomial forcing theorem with reciprocal coverage of omitted roots.
An omitted magnitude must be the inverse of a covered magnitude at most one. -/
theorem EulerAmplitudeBound.step_of_reciprocal
    {I : Set ℝ} {D D' : ℝ → ℝ} {f g h A e : ℝ[X]} {κ m β : ℝ}
    (hbound : EulerAmplitudeBound I β D f g)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hh : HasPosLeadingCoeff h)
    (hfgdeg : g.natDegree = f.natDegree + 1)
    (hghdeg : h.natDegree = g.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hgneg : ∀ r, g.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : m * f.eval 0 ≤ g.eval 0) (hh0 : 0 < h.eval 0)
    (hκ : 0 < κ) (hm : 0 < m) (hβ : 0 < β)
    (hκm : 3 ≤ κ * m) (hκmβ : 4 ≤ κ ^ 2 * m * β) (hmβ : 3 / 2 ≤ m - β)
    (hI : ∀ t ∈ I, 0 < t)
    (hcover : ∀ r, g.IsRoot r → -r ∈ I ∨ ∃ t ∈ I, t ≤ 1 ∧ r = (-t)⁻¹)
    (hfrec : f.reverse = f) (hgrec : g.reverse = g) (hhrec : h.reverse = h)
    (hD : ∀ t ∈ I, 0 ≤ D t) (hD' : ∀ t ∈ I, 0 ≤ D' t)
    (hratio : ∀ t ∈ I, (D' t) ^ 2 ≤ (3 / 2 : ℝ) * (D t) ^ 2)
    (he : ∀ t ∈ I, |e.eval (-t)| ≤ D t)
    (hrec : h = A * g + C κ * X * (1 - X) * g.derivative + e) :
    StrictInterl g h ∧ IsCoprime g h ∧ HasSimpleRoots h ∧
      (∀ r, h.IsRoot r → r < 0) ∧ EulerAmplitudeBound I β D' g h ∧
      ∀ t ∈ I, g.IsRoot (-t) →
        2 * D t < |κ * t * (1 + t) * g.derivative.eval (-t)| := by
  have hsign : ∀ r, g.IsRoot r → ∀ a : ℝ, |a| ≤ 3 / 2 →
      (h + C a * f).eval r * g.derivative.eval r < 0 := by
    intro r hr a ha
    rcases hcover r hr with hIt | ⟨t, hIt, ht1, hrt⟩
    · have hest := hbound.root_estimate hfg hc hf hg hfgdeg hfneg hf0 hg0
        hκ hm hβ hκm hκmβ he hrec (neg_pos.mpr (hgneg r hr)) hIt
        (by simpa only [neg_neg] using hr)
      simpa only [neg_neg] using hest.2 a ha
    · have ht := hI t hIt
      have hx : -t ≠ 0 := ne_of_lt (neg_neg_of_pos ht)
      have hroot : g.IsRoot (-t) := by
        have hev := eval_inv_mul_pow_of_reverse_eq_self hgrec hx
        rw [← hrt, hr.eq_zero, zero_mul] at hev
        exact hev.symm
      rw [hrt]
      apply eval_mul_derivative_neg_of_reciprocal hfrec hgrec hhrec hfgdeg hghdeg
        (neg_neg_of_pos ht) hroot
      have hest := hbound.root_estimate hfg hc hf hg hfgdeg hfneg hf0 hg0
        hκ hm hβ hκm hκmβ he hrec ht hIt hroot
      apply hest.2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (-t))]
      have hsquare : (-t) ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_right ha (sq_nonneg (-t))).trans
        (by nlinarith)
  obtain ⟨hi, hcop, hs, hneg, hb, -⟩ := hbound.propagate hfg hc hf hg hh hfgdeg hghdeg
    hfneg hgneg hf0 hg0 hh0 hβ hmβ hI hD hD' hratio hsign
  refine ⟨hi, hcop, hs, hneg, hb, ?_⟩
  intro t ht hr
  exact (hbound.root_estimate hfg hc hf hg hfgdeg hfneg hf0 hg0
    hκ hm hβ hκm hκmβ he hrec (hI t ht) ht hr).1

end RealRooted
