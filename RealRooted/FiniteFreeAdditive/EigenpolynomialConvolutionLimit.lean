module

public import RealRooted.FiniteFreeAdditive.Eigenpolynomials
import RealRooted.FiniteFreeAdditive.RootWindow
import Mathlib.Tactic

/-!
# The top additive-convolution eigenpolynomial as a limit of finite convolutions

Fix a monic kernel `g` of degree `D` and `c > 1`, and let `E_D` be the monic degree-`D`
eigenpolynomial (`finiteFreeAdditiveEigenpoly D g c D`) of `U f (x) = (f ⊞_D g) (c x)`.
[RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357) reads the scalar
factor `Φ` as the product of the kernel series `H (t / c ^ j)`, `j ≥ 1`, and concludes that
`E_D` is the limit of finite additive convolutions of the dilated kernels
`g_j (x) = c ^ (-j D) g (c ^ j x)` (`finiteFreeAdditiveDilatedKernel`).  This file proves that
conclusion:

* `tendsto_coeff_finiteFreeAdditiveDilatedConvolution`: the finite convolutions
  `g_1 ⊞_D (g_2 ⊞_D (⋯ ⊞_D (g_J ⊞_D X ^ D)))` (`finiteFreeAdditiveDilatedConvolution`) converge
  coefficientwise to `E_D` as `J → ∞`.

Dilation commutes with convolution: `c ^ D (p ⊞_D q) (c x) = p (c x) ⊞_D q (c x)`.  Hence the
`J`-th finite convolution is the normalized iterate `c ^ (-D J) U ^ J (X ^ D)`
(`finiteFreeAdditiveEigenOperator_pow_X_pow`), and the convergence of normalized iterates
(`tendsto_coeff_finiteFreeAdditiveEigenOperator_pow`) applies.  The coefficientwise product
statement for `∏ H (t / c ^ j)` itself is `tendsto_coeff_prod_finiteFreeAdditiveKernelSeries`.
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted

variable {D : ℕ} {g : ℝ[X]} {c : ℝ}

/-- The dilated kernel `g_j (x) = c ^ (-j D) g (c ^ j x)` of issue #2357; it is monic of degree
`D` when `g` is and `c ≠ 0`. -/
def finiteFreeAdditiveDilatedKernel (D : ℕ) (g : ℝ[X]) (c : ℝ) (j : ℕ) : ℝ[X] :=
  C ((c ^ j) ^ D)⁻¹ * g.comp (C (c ^ j) * X)

/-- `g_j = c ^ (-j D) g (c ^ j x)`. -/
theorem finiteFreeAdditiveDilatedKernel_eq (D : ℕ) (g : ℝ[X]) (c : ℝ) (j : ℕ) :
    finiteFreeAdditiveDilatedKernel D g c j = C ((c ^ j) ^ D)⁻¹ * g.comp (C (c ^ j) * X) := by
  rw [finiteFreeAdditiveDilatedKernel]

/-- The finite convolutions `g_s ⊞_D (g_{s+1} ⊞_D (⋯ ⊞_D (g_{s+J-1} ⊞_D X ^ D)))`. -/
private def dilatedFold (D : ℕ) (g : ℝ[X]) (c : ℝ) (s J : ℕ) : ℝ[X] :=
  (List.range' s J).foldr
    (fun j acc => finiteFreeAdditiveConvolution D (finiteFreeAdditiveDilatedKernel D g c j) acc)
    (X ^ D)

/-- The finite additive convolution `g_1 ⊞_D (g_2 ⊞_D (⋯ ⊞_D (g_J ⊞_D X ^ D)))` of the dilated
kernels `g_j (x) = c ^ (-j D) g (c ^ j x)`; for `J = 0` it is the unit `X ^ D`. -/
def finiteFreeAdditiveDilatedConvolution (D : ℕ) (g : ℝ[X]) (c : ℝ) (J : ℕ) : ℝ[X] :=
  (List.range' 1 J).foldr
    (fun j acc => finiteFreeAdditiveConvolution D (finiteFreeAdditiveDilatedKernel D g c j) acc)
    (X ^ D)

/-- Unfolding `finiteFreeAdditiveDilatedConvolution` as a right fold over `j = 1, …, J`. -/
theorem finiteFreeAdditiveDilatedConvolution_eq (D : ℕ) (g : ℝ[X]) (c : ℝ) (J : ℕ) :
    finiteFreeAdditiveDilatedConvolution D g c J =
      (List.range' 1 J).foldr (fun j acc =>
        finiteFreeAdditiveConvolution D (finiteFreeAdditiveDilatedKernel D g c j) acc)
        (X ^ D) := by
  rw [finiteFreeAdditiveDilatedConvolution]

/-- **Dilation commutes with convolution:** `a ^ D (p ⊞_D q) (a x) = p (a x) ⊞_D q (a x)`. -/
private theorem C_pow_mul_finiteFreeAdditiveConvolution_comp (D : ℕ) (a : ℝ) (p q : ℝ[X]) :
    C (a ^ D) * (finiteFreeAdditiveConvolution D p q).comp (C a * X) =
      finiteFreeAdditiveConvolution D (p.comp (C a * X)) (q.comp (C a * X)) := by
  ext m
  rw [coeff_C_mul, comp_C_mul_X_coeff, coeff_finiteFreeAdditiveConvolution,
    coeff_finiteFreeAdditiveConvolution]
  split_ifs with hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k ≤ D, m = D - k := ⟨D - m, by lia, by lia⟩
    rw [Nat.sub_sub_self hk, finiteFreeAdditiveConvolutionCoeff,
      finiteFreeAdditiveConvolutionCoeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
    have h : a ^ D * a ^ (D - k) = a ^ (D - i) * a ^ (D - (k - i)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      lia
    linear_combination (finiteFreeAdditiveConvolutionGamma D i (k - i) * p.coeff (D - i) *
      q.coeff (D - (k - i))) * h
  · rw [zero_mul, mul_zero]

/-- Dilation form used in the inductions: for `a ≠ 0`,
`(p ⊞_D q) (a x) = a ^ (-D) (p (a x) ⊞_D q (a x))`. -/
private theorem finiteFreeAdditiveConvolution_comp_C_mul_X {a : ℝ} (ha : a ≠ 0) (p q : ℝ[X]) :
    (finiteFreeAdditiveConvolution D p q).comp (C a * X) =
      C (a ^ D)⁻¹ * finiteFreeAdditiveConvolution D (p.comp (C a * X)) (q.comp (C a * X)) := by
  rw [← C_pow_mul_finiteFreeAdditiveConvolution_comp, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (pow_ne_zero D ha), C_1, one_mul]

/-- Dilating `g_s` by `c` gives `c ^ D g_{s+1}`. -/
private theorem finiteFreeAdditiveDilatedKernel_comp (hc : c ≠ 0) (s : ℕ) :
    (finiteFreeAdditiveDilatedKernel D g c s).comp (C c * X) =
      C (c ^ D) * finiteFreeAdditiveDilatedKernel D g c (s + 1) := by
  rw [finiteFreeAdditiveDilatedKernel, finiteFreeAdditiveDilatedKernel, mul_comp, C_comp,
    comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, pow_succ,
    mul_pow]
  congr 2
  field_simp

/-- Dilating the fold starting at `s` by `c` gives `c ^ D` times the fold starting at
`s + 1`. -/
private theorem dilatedFold_comp (hc : c ≠ 0) (J : ℕ) :
    ∀ s, (dilatedFold D g c s J).comp (C c * X) = C (c ^ D) * dilatedFold D g c (s + 1) J := by
  induction J with
  | zero =>
    intro s
    simp only [dilatedFold, List.range'_zero, List.foldr_nil, X_pow_comp, mul_pow, C_pow]
  | succ J ih =>
    intro s
    simp only [dilatedFold, List.range'_succ, List.foldr_cons] at ih ⊢
    rw [finiteFreeAdditiveConvolution_comp_C_mul_X hc, finiteFreeAdditiveDilatedKernel_comp hc,
      ih, finiteFreeAdditiveConvolution_C_mul_left, finiteFreeAdditiveConvolution_C_mul_right,
      ← mul_assoc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero D hc), C_1, one_mul]

/-- **Finite convolutions are normalized iterates:** `U ^ J (X ^ D) = c ^ (D J)` times the
`J`-th finite convolution of the dilated kernels. -/
theorem finiteFreeAdditiveEigenOperator_pow_X_pow (hc : c ≠ 0) (J : ℕ) :
    (finiteFreeAdditiveEigenOperator D g c ^ J) (X ^ D) =
      C ((c ^ D) ^ J) * finiteFreeAdditiveDilatedConvolution D g c J := by
  change _ = C ((c ^ D) ^ J) * dilatedFold D g c 1 J
  induction J with
  | zero => simp [dilatedFold]
  | succ J ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, finiteFreeAdditiveEigenOperator_apply,
      finiteFreeAdditiveConvolution_C_mul_left, mul_comp, C_comp,
      finiteFreeAdditiveConvolution_comp_C_mul_X hc, dilatedFold_comp hc,
      finiteFreeAdditiveConvolution_C_mul_left, finiteFreeAdditiveConvolution_comm,
      dilatedFold, dilatedFold, List.range'_succ, List.foldr_cons,
      finiteFreeAdditiveDilatedKernel, finiteFreeAdditiveConvolution_C_mul_left, pow_one]
    simp only [← mul_assoc, ← C_mul]
    congr 2
    field_simp
    ring

/-- **`E_D` is the limit of finite additive convolutions.** If `g` is monic of degree `D` and
`c > 1`, then `g_1 ⊞_D (g_2 ⊞_D (⋯ ⊞_D (g_J ⊞_D X ^ D)))`, with
`g_j (x) = c ^ (-j D) g (c ^ j x)`, converges coefficientwise to the top eigenpolynomial `E_D`
as `J → ∞`. -/
theorem tendsto_coeff_finiteFreeAdditiveDilatedConvolution (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) (m : ℕ) :
    Tendsto (fun J => (finiteFreeAdditiveDilatedConvolution D g c J).coeff m) atTop
      (𝓝 ((finiteFreeAdditiveEigenpoly D g c D).coeff m)) := by
  have hc0 : c ≠ 0 := by positivity
  refine (tendsto_coeff_finiteFreeAdditiveEigenOperator_pow hg hgD hc le_rfl (monic_X_pow D)
    (natDegree_X_pow D) m).congr fun J => ?_
  rw [finiteFreeAdditiveEigenOperator_pow_X_pow hc0, coeff_C_mul,
    inv_mul_cancel_left₀ (pow_ne_zero J (pow_ne_zero D hc0))]

end RealRooted
