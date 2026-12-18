module

import RealRooted.JacobiDeformation.CriticalKernelSign
public import RealRooted.JacobiDeformation.ImageProduct
import RealRooted.JacobiDeformation.JacobiLowering
public import RealRooted.JacobiDeformation.KernelExpansion
import RealRooted.Jacobi
import RealRooted.IteratedDerivativeShift

/-!
# Strict signs at the critical points of the delta-zero deformation

Let `ξ` be a root of `F_0'`, where `F_0 = J_{m,0}` is the image product at
the roots of `p_m`, and let `0 < δ < 1`.  This file proves the strict sign

`F_δ(ξ) F_0''(ξ) < 0`

(`polynomial_eval_mul_imageProduct_secondDerivative_neg`).  The case split is
exhaustive.  If `F_0(ξ) ≠ 0`, the lowering identity turns the critical-point
condition into equality of the adjacent Jacobi ratios at the two coordinates
of `ξ`, the ordinary or exceptional kernel sign gives `F_δ(ξ) / F_0(ξ) > 0`,
and real-rootedness of `F_0` gives `F_0''(ξ) / F_0(ξ) < 0`.  If `ξ` is a
double root of `F_0`, its coordinates are roots of `p_m`, and the root kernel
sign is compared with the second-derivative sign at a double image root.
-/

public section

open Finset Polynomial

noncomputable section

namespace RealRooted.JacobiDeformation

/-! ## The nonroot critical boundary condition -/

/-- At a nonroot critical point of the image product, the two Jacobi values
in the coordinate identity are nonzero and their preceding-Jacobi ratios
agree.  The complete Jacobi node product is explicit bookkeeping input. -/
theorem imageProduct_critical_boundary_condition
    (n : ℕ) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1)
    {xi r z U V : ℝ}
    (hnodes : shiftedJacobiMonic (n + 1) α β =
      Finset.univ.prod (fun i : Fin (n + 1) => (X : ℝ[X]) - C (t i)))
    (hprod : xi * r * z = -U) (hcomp : xi * (1 - r) * (1 - z) = -V)
    (himage : (imageProduct U V t).eval xi ≠ 0)
    (hderivative : (imageProduct U V t).derivative.eval xi = 0) :
    (shiftedJacobiMonic (n + 1) α β).eval r ≠ 0 ∧
      (shiftedJacobiMonic (n + 1) α β).eval z ≠ 0 ∧
      (shiftedJacobiMonic n α β).eval r /
          (shiftedJacobiMonic (n + 1) α β).eval r =
        (shiftedJacobiMonic n α β).eval z /
          (shiftedJacobiMonic (n + 1) α β).eval z := by
  have hev (x : ℝ) := congrArg (eval x) hnodes
  simp only [eval_prod, eval_sub, eval_X, eval_C] at hev
  have hne := mul_ne_zero (mul_ne_zero (pow_ne_zero (n + 1) (by norm_num : (-1 : ℝ) ≠ 0))
    (prod_node_mul_one_sub_pos t ht).ne') himage
  rw [← imageProduct_coordinate_identity t ht hprod hcomp, ← hev, ← hev] at hne
  simp only [mul_ne_zero_iff] at hne
  obtain ⟨⟨-, hpr⟩, hpz⟩ := hne
  have hb := imageProduct_derivative_identity_of_derivative_eval_zero t ht hprod hcomp
    (hnodes ▸ hpr) (hnodes ▸ hpz) himage hderivative
  rw [← hnodes] at hb
  have hl := shiftedJacobiMonic_lowering_succ n hα hβ
  have hlr := congrArg (eval r) hl
  have hlz := congrArg (eval z) hl
  simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_C, eval_X, eval_one] at hlr hlz
  refine ⟨hpr, hpz, ?_⟩
  rw [div_eq_div_iff hpr hpz]
  apply mul_left_cancel₀ (shiftedJacobiMonic_lowering_succ_subdiag_pos n hα hβ).ne'
  field_simp at hb
  linear_combination hb - eval z (shiftedJacobiMonic (n + 1) α β) * hlr +
    eval r (shiftedJacobiMonic (n + 1) α β) * hlz

/-! ## Critical signs for the Jacobi deformation -/

private lemma mul_pos_of_div_pos {a b : ℝ} (h : 0 < a / b) : 0 < a * b := by
  rcases (div_pos_iff.mp h) with h | h
  · exact mul_pos h.1 h.2
  · exact mul_pos_of_neg_of_neg h.1 h.2

private lemma mul_pos_of_two_reference_products {a b c : ℝ}
    (hab : 0 < a * b) (hbc : 0 < b * c) : 0 < a * c := by
  rcases (mul_pos_iff.mp hab) with h | h <;>
    rcases (mul_pos_iff.mp hbc) with h' | h' <;> nlinarith

private lemma mul_neg_of_reference_products {a b c : ℝ}
    (hab : 0 < a * b) (hcb : c * b < 0) : a * c < 0 := by
  rcases (mul_pos_iff.mp hab) with h | h <;>
    rcases (mul_neg_iff.mp hcb) with h' | h' <;> nlinarith

private theorem eval_shiftedJacobiMonic_eq_node_product
    {m : ℕ} {α β x : ℝ} (t : Fin m → ℝ)
    (hnodes : shiftedJacobiMonic m α β =
      Finset.univ.prod (fun i : Fin m => (X : ℝ[X]) - C (t i))) :
    (shiftedJacobiMonic m α β).eval x =
      Finset.univ.prod (fun i : Fin m => x - t i) := by
  rw [hnodes, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp

/-- The ordinary and exceptional critical-ratio cases give the same normalized kernel sign. -/
private lemma rawJacobiKernel_div_eval_top_pos_of_ratio
    {m : ℕ} (hm : 2 ≤ m) {α β δ r z : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrz : r ≠ z)
    (hpr : (shiftedJacobiMonic m α β).eval r ≠ 0)
    (hpz : (shiftedJacobiMonic m α β).eval z ≠ 0)
    (hratio :
      (shiftedJacobiMonic (m - 1) α β).eval r /
          (shiftedJacobiMonic m α β).eval r =
        (shiftedJacobiMonic (m - 1) α β).eval z /
          (shiftedJacobiMonic m α β).eval z) :
    0 < rawJacobiKernel m δ α β r z /
      ((shiftedJacobiMonic m α β).eval r *
        (shiftedJacobiMonic m α β).eval z) := by
  by_cases hratio_ne :
      (shiftedJacobiMonic (m - 1) α β).eval r /
        (shiftedJacobiMonic m α β).eval r ≠ 0
  · simpa only [rawJacobiKernel] using
      ordinaryJacobi_kernelWeight_sum_div_eval_top_pos hm hα hβ hδ hδ1
        hpr hpz hratio hratio_ne
  · have hprevr : (shiftedJacobiMonic (m - 1) α β).eval r = 0 := by
      calc
        _ = ((shiftedJacobiMonic (m - 1) α β).eval r /
            (shiftedJacobiMonic m α β).eval r) *
              (shiftedJacobiMonic m α β).eval r := (div_mul_cancel₀ _ hpr).symm
        _ = 0 := by rw [not_ne_iff.mp hratio_ne, zero_mul]
    have hprevz : (shiftedJacobiMonic (m - 1) α β).eval z = 0 := by
      have hratio_z :
          (shiftedJacobiMonic (m - 1) α β).eval z /
            (shiftedJacobiMonic m α β).eval z = 0 := by
        rw [← hratio]
        exact not_ne_iff.mp hratio_ne
      exact (div_eq_zero_iff.mp hratio_z).resolve_right hpz
    have hm3 : 3 ≤ m := shiftedJacobiMonic_prev_two_roots_force_three hm hα hβ
      (by simpa only [Polynomial.IsRoot.def] using hprevr)
      (by simpa only [Polynomial.IsRoot.def] using hprevz) hrz
    simpa only [rawJacobiKernel] using
      (exceptional_prev_root_kernel_sign hm3 hα hβ hδ hδ1
        (by simpa only [Polynomial.IsRoot.def] using hprevr)
        (by simpa only [Polynomial.IsRoot.def] using hprevz)).2.2

/-- A negative-power coordinate identity transfers a positive top-product sign to its image. -/
private lemma mul_image_pos_of_coordinate_identity
    {m : ℕ} {xi P top image kernel : ℝ}
    (hxi : xi < 0) (hP : 0 < P) (himage : image ≠ 0)
    (hcoord : xi ^ m * top = (-1 : ℝ) ^ m * P * image)
    (hkernel : 0 < kernel * top) : 0 < kernel * image := by
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, show m + m = 2 * m by lia, pow_mul]
    norm_num
  have hscale : 0 < (-1 : ℝ) ^ m * xi ^ m := by
    rw [← mul_pow]
    exact pow_pos (by linarith) m
  have hcoord' :
      ((-1 : ℝ) ^ m * xi ^ m) * top = P * image := by
    calc
      _ = (-1 : ℝ) ^ m * (xi ^ m * top) := by ring
      _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * P * image) := by rw [hcoord]
      _ = _ := by rw [show (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * P * image) =
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * P * image by ring, hsign, one_mul]
  have htopImage : 0 < top * image := by
    have hright : 0 < P * image ^ 2 := mul_pos hP (sq_pos_of_ne_zero himage)
    have hleft : 0 < ((-1 : ℝ) ^ m * xi ^ m) * (top * image) := by
      calc
        _ = (((-1 : ℝ) ^ m * xi ^ m) * top) * image := by ring
        _ = (P * image) * image := by rw [hcoord']
        _ = P * image ^ 2 := by ring
        _ > 0 := hright
    exact pos_of_mul_pos_right hleft hscale.le
  exact mul_pos_of_two_reference_products hkernel htopImage

/-- At a nonroot critical point of the delta-zero image product, the
positive-`δ` deformation has sign opposite to the second derivative. -/
theorem polynomial_eval_mul_imageProduct_secondDerivative_neg_of_nonroot
    {m : ℕ} (hm : 2 ≤ m) {δ c d U V xi : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hU : 0 < U) (hV : 0 < V)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1)
    (hnodes : shiftedJacobiMonic m (c - 1) (d - 1) =
      Finset.univ.prod (fun i : Fin m => (X : ℝ[X]) - C (t i)))
    (hxi : xi < -(Real.sqrt U + Real.sqrt V) ^ 2)
    (himage : (imageProduct U V t).eval xi ≠ 0)
    (hderivative : (imageProduct U V t).derivative.eval xi = 0) :
    (polynomial m δ c d U V).eval xi *
        (imageProduct U V t).derivative.derivative.eval xi < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by lia⟩
  let α := c - 1
  let β := d - 1
  let K := rawJacobiKernel (n + 2) δ α β
  obtain ⟨r, z, hr, hrz, hz, hprod, hcomp⟩ :=
    exists_interior_coordinates_of_lt_neg_sqrt_threshold hU hV hxi
  have hα : -1 < α := by dsimp only [α]; linarith
  have hβ : -1 < β := by dsimp only [β]; linarith
  have hboundary := imageProduct_critical_boundary_condition (n + 1) hα hβ
    (t := t) ht (by simpa [α, β] using hnodes)
    hprod hcomp himage hderivative
  obtain ⟨hpr, hpz, hratio⟩ := by simpa [α, β] using hboundary
  have hkernel : 0 < K r z /
      ((shiftedJacobiMonic (n + 2) α β).eval r *
        (shiftedJacobiMonic (n + 2) α β).eval z) := by
    simpa only [K] using
      rawJacobiKernel_div_eval_top_pos_of_ratio hm hα hβ hδ hδ1 hrz.ne hpr hpz hratio
  have hKtop : 0 < K r z *
      ((shiftedJacobiMonic (n + 2) α β).eval r *
        (shiftedJacobiMonic (n + 2) α β).eval z) :=
    mul_pos_of_div_pos hkernel
  have hcoord := imageProduct_coordinate_identity t ht hprod hcomp
  have hreval := eval_shiftedJacobiMonic_eq_node_product t hnodes (x := r)
  have hzeval := eval_shiftedJacobiMonic_eq_node_product t hnodes (x := z)
  change shiftedJacobiMonic (n + 2) α β = _ at hnodes
  change (shiftedJacobiMonic (n + 2) α β).eval r = _ at hreval
  change (shiftedJacobiMonic (n + 2) α β).eval z = _ at hzeval
  rw [← hreval, ← hzeval] at hcoord
  let P := Finset.univ.prod (fun i : Fin (n + 2) => t i * (1 - t i))
  have hxiNeg : xi < 0 := by nlinarith [sq_nonneg (Real.sqrt U + Real.sqrt V)]
  have hP : 0 < P := by simpa only [P] using prod_node_mul_one_sub_pos t ht
  have hKImage : 0 < K r z * (imageProduct U V t).eval xi := by
    exact mul_image_pos_of_coordinate_identity (m := n + 2) hxiNeg hP himage
      (by simpa only [P, mul_assoc] using hcoord) hKtop
  have himageSecond :
      (imageProduct U V t).derivative.derivative.eval xi *
        (imageProduct U V t).eval xi < 0 := by
    have hstrict := deriv2_mul_lt_deriv_sq_at_non_root
      (imageProduct_splits U V t) (by rw [imageProduct_natDegree]; lia) himage
    rw [hderivative] at hstrict
    simpa using hstrict
  have hKSecond : K r z *
      (imageProduct U V t).derivative.derivative.eval xi < 0 :=
    mul_neg_of_reference_products hKImage himageSecond
  rw [polynomial_eval_eq_coordinateFactor_mul_rawJacobiKernel
    (n + 2) hc hd hprod hcomp]
  calc
    (((-1 : ℝ) ^ (n + 2) * xi ^ (n + 2) *
        shiftedJacobiMoment (c - 1) (d - 1) 0) * K r z) *
          (imageProduct U V t).derivative.derivative.eval xi =
      ((-1 : ℝ) ^ (n + 2) * xi ^ (n + 2) *
        shiftedJacobiMoment (c - 1) (d - 1) 0) *
          (K r z * (imageProduct U V t).derivative.derivative.eval xi) := by ring
    _ < 0 := mul_neg_of_pos_of_neg
      (coordinateFactor_pos (n + 2) hc hd hxiNeg) hKSecond

/-- At an inherited double root of the delta-zero image product, the
positive-`δ` deformation again has sign opposite to the second derivative. -/
theorem polynomial_eval_mul_imageProduct_secondDerivative_neg_of_doubleRoot
    {m : ℕ} (hm : 2 ≤ m) {δ c d U V xi : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hU : 0 < U) (hV : 0 < V)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : Fin m → ℝ) (htinj : Function.Injective t)
    (ht : ∀ i, 0 < t i ∧ t i < 1)
    (hnodes : shiftedJacobiMonic m (c - 1) (d - 1) =
      Finset.univ.prod (fun i : Fin m => (X : ℝ[X]) - C (t i)))
    (hroot : (imageProduct U V t).IsRoot xi)
    (hderivative : (imageProduct U V t).derivative.IsRoot xi) :
    (polynomial m δ c d U V).eval xi *
        (imageProduct U V t).derivative.derivative.eval xi < 0 := by
  have hα : -1 < c - 1 := by linarith
  have hβ : -1 < d - 1 := by linarith
  obtain ⟨a, b, hab, hxi, hprod, hcomp⟩ :=
    exists_imageProduct_double_nodes hU hV t htinj ht hroot hderivative
  have hnode (i : Fin m) : (shiftedJacobiMonic m (c - 1) (d - 1)).IsRoot (t i) := by
    rw [IsRoot.def, hnodes, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hl := shiftedJacobiMonic_lowering m (by lia) hα hβ
  have hsame (i : Fin m) : 0 < (shiftedJacobiMonic m (c - 1) (d - 1)).derivative.eval (t i) *
      (shiftedJacobiMonic (m - 1) (c - 1) (d - 1)).eval (t i) := by
    have h := congrArg (eval (t i)) hl
    simp only [eval_mul, eval_sub, eval_one, eval_X, eval_add, eval_neg, eval_C,
      (hnode i).eq_zero, mul_zero, zero_add] at h
    have hd := (shiftedJacobiMonic_hasSimpleRoots m hα hβ).eval_derivative_ne_zero (hnode i)
    refine pos_of_mul_pos_right ?_ (shiftedJacobiMonic_lowering_subdiag_pos m (by lia) hα hβ).le
    rw [mul_left_comm, ← h]
    nlinarith [mul_pos (mul_pos (ht i).1 (sub_pos.2 (ht i).2)) (sq_pos_of_ne_zero hd)]
  have hdouble := imageProduct_double_root_sign t U V xi htinj
    (fun i => (ht i).1) (fun i => (ht i).2) a b hab hxi hprod hcomp
  rw [← hnodes, mul_assoc] at hdouble
  rw [polynomial_eval_eq_coordinateFactor_mul_rawJacobiKernel m hc hd hprod hcomp, mul_assoc]
  exact mul_neg_of_pos_of_neg (coordinateFactor_pos m hc hd hxi)
    (mul_neg_of_reference_products (mul_pos_of_two_reference_products (mul_pos_of_div_pos
      (rootJacobi_kernelWeight_sum_div_eval_prev_pos hm hα hβ hδ hδ1 (hnode a) (hnode b)))
      (by nlinarith [mul_pos (hsame a) (hsame b)])) hdouble)

/-- The complete critical sign, with the nonroot and inherited-double
branches discharged internally. -/
theorem polynomial_eval_mul_imageProduct_secondDerivative_neg
    {m : ℕ} (hm : 2 ≤ m) {δ c d U V xi : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hU : 0 < U) (hV : 0 < V)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : Fin m → ℝ) (htinj : Function.Injective t)
    (ht : ∀ i, 0 < t i ∧ t i < 1)
    (hnodes : shiftedJacobiMonic m (c - 1) (d - 1) =
      Finset.univ.prod (fun i : Fin m => (X : ℝ[X]) - C (t i)))
    (hxi : xi < -(Real.sqrt U + Real.sqrt V) ^ 2)
    (hderivative : (imageProduct U V t).derivative.IsRoot xi) :
    (polynomial m δ c d U V).eval xi *
        (imageProduct U V t).derivative.derivative.eval xi < 0 := by
  by_cases himage : (imageProduct U V t).eval xi = 0
  · exact polynomial_eval_mul_imageProduct_secondDerivative_neg_of_doubleRoot
      hm hc hd hU hV hδ hδ1 t htinj ht hnodes
        (by simpa only [Polynomial.IsRoot.def] using himage) hderivative
  · apply polynomial_eval_mul_imageProduct_secondDerivative_neg_of_nonroot
      hm hc hd hU hV hδ hδ1 t ht hnodes hxi himage
    simpa only [Polynomial.IsRoot.def] using hderivative

end RealRooted.JacobiDeformation
