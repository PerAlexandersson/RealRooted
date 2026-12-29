module

public import RealRooted.FiniteFreeAdditive.EigenpolynomialFormulas
public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-!
# Logarithmic form and product formula for convolution eigenpolynomials

Fix a monic kernel `g` of degree `D` and `c > 1`, and let `E_n`, `n ≤ D`, be the monic
eigenpolynomials of `U f (x) = (f ⊞_D g) (c x)` (`finiteFreeAdditiveEigenpoly`).  With the kernel
series `H (t) = ∑_{k ≤ D} g^{(D-k)}(0) t ^ k / D!` (`finiteFreeAdditiveKernelSeries`, `H (0) = 1`)
and the scalar factor `Φ (t) = ∑_{n ≤ D} E_n(0) t ^ n / n!`
(`finiteFreeAdditiveEigenScalarSeries`), the module
`RealRooted.FiniteFreeAdditive.EigenpolynomialFormulas` proves the truncated functional equation
`Φ (c t) ≡ H (t) Φ (t) mod t ^ (D + 1)`.  This file solves it in closed form, completing the
generating-function part of
[RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357).

Write `log H (t) = ∑_{k ≥ 1} ℓ_k t ^ k` (`PowerSeries.logOf`) and
`Λ (t) = ∑_{k ≥ 1} ℓ_k t ^ k / (c ^ k - 1)` (`finiteFreeAdditiveEigenLogSeries`).

* `rescale_finiteFreeAdditiveEigenExpSeries`: `Ψ = exp (Λ)` (`finiteFreeAdditiveEigenExpSeries`)
  satisfies `Ψ (c t) = H (t) Ψ (t)` exactly, since `Λ (c t) = log H (t) + Λ (t)`.
* `trunc_finiteFreeAdditiveEigenScalarSeries_eq_exp`: **the logarithmic form**
  `Φ ≡ exp (∑_k ℓ_k t ^ k / (c ^ k - 1)) mod t ^ (D + 1)`, by uniqueness of the solution of the
  truncated functional equation with constant term `1`.
* `trunc_egf_finiteFreeAdditiveEigenpoly_eq_exp`: hence
  `∑_{n ≤ D} E_n(x) t ^ n / n! ≡ exp (x t) exp (∑_k ℓ_k t ^ k / (c ^ k - 1)) mod t ^ (D + 1)`.
* `tendsto_coeff_prod_finiteFreeAdditiveKernelSeries`: **the product description**: the partial
  products `∏_{j=1}^{J} H (t / c ^ j)` converge coefficientwise to `Ψ`, and hence to `Φ` in
  degrees at most `D` (`tendsto_coeff_prod_kernelSeries_eigenScalarSeries`).

The convergence statement concerns the coefficients of the formal product.  The issue's further
reading of the partial products as finite additive convolutions of the rescaled kernels
`c ^ (-j D) g (c ^ j x)` is in `EigenpolynomialConvolutionLimit`, as a limit statement for the
nested convolutions.
-/

public section

open PowerSeries Filter Topology

noncomputable section

namespace RealRooted

/-! ### Two facts about formal exponentials -/

/-- A linear first-order equation `F' = M F` determines `F` from its constant term. -/
private theorem eq_of_derivative_eq_mul {F G M : PowerSeries ℝ} (hF : d⁄dX F = M * F)
    (hG : d⁄dX G = M * G) (h0 : constantCoeff F = constantCoeff G) : F = G := by
  suffices h : ∀ n, ∀ m ≤ n, coeff m F = coeff m G from ext fun n => h n n le_rfl
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [Nat.le_zero.1 hm, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      h0]
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · exact ih m (by lia)
    · have hFn := congrArg (coeff n) hF
      have hGn := congrArg (coeff n) hG
      rw [coeff_derivative, coeff_mul] at hFn hGn
      have hs : ∑ p ∈ Finset.antidiagonal n, coeff p.1 M * coeff p.2 F =
          ∑ p ∈ Finset.antidiagonal n, coeff p.1 M * coeff p.2 G :=
        Finset.sum_congr rfl fun p hp => by
          rw [ih p.2 (by have := Finset.mem_antidiagonal.1 hp; lia)]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hn (hFn.trans (hs.trans hGn.symm))

private theorem hasSubst_of_constantCoeff {A : PowerSeries ℝ} (hA : constantCoeff A = 0) :
    HasSubst A :=
  HasSubst.of_constantCoeff_zero' hA

private theorem constantCoeff_exp_subst {A : PowerSeries ℝ} (hA : constantCoeff A = 0) :
    constantCoeff ((exp ℝ).subst A) = 1 := by
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hA, constantCoeff_exp,
    map_one]

private theorem derivative_exp_subst {A : PowerSeries ℝ} (hA : constantCoeff A = 0) :
    d⁄dX ((exp ℝ).subst A) = d⁄dX A * (exp ℝ).subst A := by
  rw [derivative_subst (hasSubst_of_constantCoeff hA), derivative_exp, mul_comm]

/-- `exp (A + B) = exp A exp B` for power series without constant term. -/
private theorem exp_subst_add {A B : PowerSeries ℝ} (hA : constantCoeff A = 0)
    (hB : constantCoeff B = 0) :
    (exp ℝ).subst (A + B) = (exp ℝ).subst A * (exp ℝ).subst B := by
  have hAB : constantCoeff (A + B) = 0 := by rw [map_add, hA, hB, add_zero]
  refine eq_of_derivative_eq_mul (M := d⁄dX A + d⁄dX B) ?_ ?_ ?_
  · rw [derivative_exp_subst hAB, map_add]
  · rw [Derivation.leibniz, derivative_exp_subst hA, derivative_exp_subst hB, smul_eq_mul,
      smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_exp_subst hAB, constantCoeff_exp_subst hA,
      constantCoeff_exp_subst hB, one_mul]

/-- `exp (log f) = f` for a power series with constant term `1`. -/
private theorem exp_subst_logOf {f : PowerSeries ℝ} (hf : constantCoeff f = 1) :
    (exp ℝ).subst (logOf f) = f := by
  have hf1 : HasSubst (f - 1) :=
    hasSubst_of_constantCoeff (by rw [map_sub, hf, map_one, sub_self])
  rw [logOf_eq, ← subst_comp_subst_apply HasSubst.log hf1, subst_exp_log, subst_add hf1,
    subst_X hf1, ← coe_substAlgHom hf1, map_one, add_sub_cancel]

/-! ### The logarithmic series and the exponential solution -/

variable {D : ℕ} {g : Polynomial ℝ} {c : ℝ}

/-- The series `Λ (t) = ∑_{k ≥ 1} ℓ_k t ^ k / (c ^ k - 1)`, where
`log H (t) = ∑_k ℓ_k t ^ k` for the kernel series `H` (`finiteFreeAdditiveKernelSeries`). -/
def finiteFreeAdditiveEigenLogSeries (D : ℕ) (g : Polynomial ℝ) (c : ℝ) : PowerSeries ℝ :=
  mk fun k => coeff k (logOf (finiteFreeAdditiveKernelSeries D g)) / (c ^ k - 1)

/-- The exponential `Ψ = exp (Λ)` of `finiteFreeAdditiveEigenLogSeries`. -/
def finiteFreeAdditiveEigenExpSeries (D : ℕ) (g : Polynomial ℝ) (c : ℝ) : PowerSeries ℝ :=
  (exp ℝ).subst (finiteFreeAdditiveEigenLogSeries D g c)

/-- `Ψ = exp (Λ)`, as a substitution into the exponential series. -/
theorem finiteFreeAdditiveEigenExpSeries_eq (D : ℕ) (g : Polynomial ℝ) (c : ℝ) :
    finiteFreeAdditiveEigenExpSeries D g c =
      (exp ℝ).subst (finiteFreeAdditiveEigenLogSeries D g c) := by
  rw [finiteFreeAdditiveEigenExpSeries]

/-- The coefficients of `Λ`: `[t ^ k] Λ = ℓ_k / (c ^ k - 1)`. -/
theorem coeff_finiteFreeAdditiveEigenLogSeries (D : ℕ) (g : Polynomial ℝ) (c : ℝ) (k : ℕ) :
    coeff k (finiteFreeAdditiveEigenLogSeries D g c) =
      coeff k (logOf (finiteFreeAdditiveKernelSeries D g)) / (c ^ k - 1) :=
  coeff_mk _ _

/-- `Λ` has no constant term. -/
theorem constantCoeff_finiteFreeAdditiveEigenLogSeries (D : ℕ) (g : Polynomial ℝ) (c : ℝ) :
    constantCoeff (finiteFreeAdditiveEigenLogSeries D g c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_finiteFreeAdditiveEigenLogSeries, pow_zero,
    sub_self, div_zero]

private theorem pow_sub_one_ne_zero_of_one_lt (hc : 1 < c) {k : ℕ} (hk : k ≠ 0) : c ^ k - 1 ≠ 0 :=
  sub_ne_zero.2 (one_lt_pow₀ hc hk).ne'

/-- The constant term of the scalar factor: `Φ (0) = E_0 (0) = 1`. -/
theorem constantCoeff_finiteFreeAdditiveEigenScalarSeries (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) : constantCoeff (finiteFreeAdditiveEigenScalarSeries D g c) = 1 := by
  obtain ⟨hm, hd, -⟩ := finiteFreeAdditiveEigenpoly_spec hg hgD hc (Nat.zero_le D)
  have h := congrArg (fun p : Polynomial (Polynomial ℝ) => p.coeff 0)
    (trunc_egf_finiteFreeAdditiveEigenpoly hg hgD hc)
  simp only [coeff_trunc, Nat.zero_lt_succ, ↓reduceIte, coeff_mk, Nat.zero_le,
    coeff_zero_eq_constantCoeff_apply, map_mul] at h
  rw [Polynomial.eq_one_of_monic_natDegree_zero hm hd] at h
  rw [← Polynomial.C_inj, ← coeff_zero_eq_constantCoeff_apply, ← coeff_map,
    coeff_zero_eq_constantCoeff_apply]
  simpa using h.symm

/-- The constant term of the kernel series: `H (0) = 1`. -/
theorem constantCoeff_finiteFreeAdditiveKernelSeries (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) : constantCoeff (finiteFreeAdditiveKernelSeries D g) = 1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 0)
    (trunc_rescale_finiteFreeAdditiveEigenScalarSeries hg hgD hc)
  simp only [coeff_trunc, Nat.zero_lt_succ, ↓reduceIte, coeff_zero_eq_constantCoeff_apply,
    map_mul] at h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply,
    constantCoeff_finiteFreeAdditiveEigenScalarSeries hg hgD hc, mul_one] at h
  exact h.symm

/-- `Λ (c t) = log H (t) + Λ (t)`, i.e. `c ^ k ℓ_k / (c ^ k - 1) = ℓ_k + ℓ_k / (c ^ k - 1)`. -/
theorem rescale_finiteFreeAdditiveEigenLogSeries (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) :
    rescale c (finiteFreeAdditiveEigenLogSeries D g c) =
      logOf (finiteFreeAdditiveKernelSeries D g) + finiteFreeAdditiveEigenLogSeries D g c := by
  ext k
  rw [coeff_rescale, map_add, coeff_finiteFreeAdditiveEigenLogSeries]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, sub_self, div_zero, mul_zero, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_logOf (constantCoeff_finiteFreeAdditiveKernelSeries hg hgD hc), zero_add]
  · have h := pow_sub_one_ne_zero_of_one_lt hc hk.ne'
    field_simp
    ring

/-- **Exact functional equation of `Ψ = exp (Λ)`:** `Ψ (c t) = H (t) Ψ (t)`. -/
theorem rescale_finiteFreeAdditiveEigenExpSeries (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) :
    rescale c (finiteFreeAdditiveEigenExpSeries D g c) =
      finiteFreeAdditiveKernelSeries D g * finiteFreeAdditiveEigenExpSeries D g c := by
  have hH := constantCoeff_finiteFreeAdditiveKernelSeries hg hgD hc
  have hΛ := constantCoeff_finiteFreeAdditiveEigenLogSeries D g c
  rw [finiteFreeAdditiveEigenExpSeries, rescale_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff hΛ) (HasSubst.smul_X' c),
    ← rescale_eq_subst, rescale_finiteFreeAdditiveEigenLogSeries hg hgD hc,
    exp_subst_add (constantCoeff_logOf hH) hΛ, exp_subst_logOf hH]

/-- `Ψ (0) = 1`. -/
theorem constantCoeff_finiteFreeAdditiveEigenExpSeries (D : ℕ) (g : Polynomial ℝ) (c : ℝ) :
    constantCoeff (finiteFreeAdditiveEigenExpSeries D g c) = 1 :=
  constantCoeff_exp_subst (constantCoeff_finiteFreeAdditiveEigenLogSeries D g c)

/-! ### Uniqueness and the logarithmic form -/

/-- Solutions of `F (c t) ≡ H (t) F (t)` with `H (0) = 1` and `c ^ k ≠ 1` (`k ≥ 1`) agree in
degrees at most `D` once their constant terms agree. -/
private theorem coeff_eq_of_rescale_eq_mul {H F G : PowerSeries ℝ} (hc : 1 < c)
    (hH : constantCoeff H = 1)
    (hF : ∀ n ≤ D, coeff n (rescale c F) = coeff n (H * F))
    (hG : ∀ n ≤ D, coeff n (rescale c G) = coeff n (H * G))
    (h0 : constantCoeff F = constantCoeff G) : ∀ n ≤ D, coeff n F = coeff n G := by
  have key : ∀ (P : PowerSeries ℝ), (∀ n ≤ D, coeff n (rescale c P) = coeff n (H * P)) →
      ∀ n ≤ D, (c ^ n - 1) * coeff n P =
        ∑ k ∈ Finset.range n, coeff (k + 1) H * coeff (n - (k + 1)) P := by
    intro P hP n hn
    have h := hP n hn
    rw [coeff_rescale, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i H * coeff j P), Finset.sum_range_succ',
      coeff_zero_eq_constantCoeff_apply H, hH, one_mul, Nat.sub_zero] at h
    linear_combination h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0]
    · have hs : ∑ k ∈ Finset.range n, coeff (k + 1) H * coeff (n - (k + 1)) F =
          ∑ k ∈ Finset.range n, coeff (k + 1) H * coeff (n - (k + 1)) G :=
        Finset.sum_congr rfl fun k hk => by
          rw [ih (n - (k + 1)) (by have := Finset.mem_range.1 hk; lia) (by lia)]
      exact mul_left_cancel₀ (pow_sub_one_ne_zero_of_one_lt hc hpos.ne')
        ((key F hF n hn).trans (hs.trans (key G hG n hn).symm))

/-- **Logarithmic form, coefficientwise.** For `n ≤ D`, `[t ^ n] Φ = [t ^ n] exp (Λ)`. -/
theorem coeff_finiteFreeAdditiveEigenScalarSeries_eq_exp (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) {n : ℕ} (hn : n ≤ D) :
    coeff n (finiteFreeAdditiveEigenScalarSeries D g c) =
      coeff n (finiteFreeAdditiveEigenExpSeries D g c) := by
  refine coeff_eq_of_rescale_eq_mul hc (constantCoeff_finiteFreeAdditiveKernelSeries hg hgD hc)
    (fun m hm => ?_) (fun m hm => ?_) ?_ n hn
  · have h := congrArg (fun p : Polynomial ℝ => p.coeff m)
      (trunc_rescale_finiteFreeAdditiveEigenScalarSeries hg hgD hc)
    simpa only [coeff_trunc, show m < D + 1 by lia, ↓reduceIte] using h
  · rw [rescale_finiteFreeAdditiveEigenExpSeries hg hgD hc]
  · rw [constantCoeff_finiteFreeAdditiveEigenScalarSeries hg hgD hc,
      constantCoeff_finiteFreeAdditiveEigenExpSeries]

/-- **Logarithmic form of the scalar factor.** With `log H (t) = ∑_k ℓ_k t ^ k`,
`Φ ≡ exp (∑_{k ≥ 1} ℓ_k t ^ k / (c ^ k - 1))` modulo `t ^ (D + 1)`. -/
theorem trunc_finiteFreeAdditiveEigenScalarSeries_eq_exp (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) :
    trunc (D + 1) (finiteFreeAdditiveEigenScalarSeries D g c) =
      trunc (D + 1) ((exp ℝ).subst (mk fun k =>
        coeff k (logOf (finiteFreeAdditiveKernelSeries D g)) / (c ^ k - 1))) := by
  ext n
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · exact coeff_finiteFreeAdditiveEigenScalarSeries_eq_exp hg hgD hc (by lia)
  · rfl

/-- **Truncated exponential generating function, logarithmic form.**
`∑_{n ≤ D} E_n t ^ n / n! ≡ exp (X t) exp (∑_{k ≥ 1} ℓ_k t ^ k / (c ^ k - 1))` modulo
`t ^ (D + 1)`, as power series in `t` over `ℝ[X]`. -/
theorem trunc_egf_finiteFreeAdditiveEigenpoly_eq_exp (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) :
    trunc (D + 1) (mk fun n =>
        if n ≤ D then Polynomial.C ((n.factorial : ℝ)⁻¹) * finiteFreeAdditiveEigenpoly D g c n
        else 0) =
      trunc (D + 1)
        (mk (fun n => Polynomial.C ((n.factorial : ℝ)⁻¹) * Polynomial.X ^ n) *
          map Polynomial.C (finiteFreeAdditiveEigenExpSeries D g c)) := by
  rw [trunc_egf_finiteFreeAdditiveEigenpoly hg hgD hc]
  ext n : 2
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_antidiagonal.1 hp
    rw [coeff_map, coeff_map,
      coeff_finiteFreeAdditiveEigenScalarSeries_eq_exp hg hgD hc (by lia)]
  · rfl

/-! ### The infinite product -/

/-- Iterating `Ψ (t) = H (t / c) Ψ (t / c)`:
`Ψ = (∏_{j < J} H (t / c ^ (j + 1))) Ψ (t / c ^ J)`. -/
private theorem eq_prod_mul_rescale {H Ψ : PowerSeries ℝ} (hc : c ≠ 0)
    (hΨ : rescale c Ψ = H * Ψ) (J : ℕ) :
    Ψ = (∏ j ∈ Finset.range J, rescale (c ^ (j + 1))⁻¹ H) * rescale (c ^ J)⁻¹ Ψ := by
  induction J with
  | zero => rw [Finset.prod_range_zero, one_mul, pow_zero, inv_one, rescale_one, RingHom.id_apply]
  | succ J ih =>
    have h1 : Ψ = rescale c⁻¹ (H * Ψ) := by
      rw [← hΨ, rescale_rescale, mul_inv_cancel₀ hc, rescale_one, RingHom.id_apply]
    have h2 : rescale (c ^ J)⁻¹ Ψ =
        rescale (c ^ (J + 1))⁻¹ H * rescale (c ^ (J + 1))⁻¹ Ψ := by
      conv_lhs => rw [h1]
      rw [rescale_rescale, ← map_mul, pow_succ, mul_inv, mul_comm]
    rw [Finset.prod_range_succ, mul_assoc, ← h2, ← ih]

/-- If `Ψ (c t) = H (t) Ψ (t)`, `Ψ (0) = 1` and `c > 1`, then the partial products
`∏_{j ≤ J} H (t / c ^ j)` converge coefficientwise to `Ψ`. -/
private theorem tendsto_coeff_prod_rescale {H Ψ : PowerSeries ℝ} (hc : 1 < c)
    (hΨ : rescale c Ψ = H * Ψ) (hΨ0 : constantCoeff Ψ = 1) (n : ℕ) :
    Tendsto (fun J => coeff n (∏ j ∈ Finset.range J, rescale (c ^ (j + 1))⁻¹ H)) atTop
      (𝓝 (coeff n Ψ)) := by
  set P : ℕ → PowerSeries ℝ := fun J => ∏ j ∈ Finset.range J, rescale (c ^ (j + 1))⁻¹ H
  have hr : Tendsto (fun J : ℕ => (c ^ J)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hc)
  have hsplit : ∀ m J, coeff m (P J) = coeff m Ψ -
      ∑ k ∈ Finset.range m, coeff k (P J) * ((c ^ J)⁻¹ ^ (m - k) * coeff (m - k) Ψ) := by
    intro m J
    have h := congrArg (coeff m) (eq_prod_mul_rescale (one_pos.trans hc).ne' hΨ J)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (P J) * coeff j (rescale (c ^ J)⁻¹ Ψ)), Finset.sum_range_succ,
      Nat.sub_self, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply Ψ,
      hΨ0, mul_one] at h
    simp only [coeff_rescale] at h
    linear_combination -h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsum : Tendsto (fun J => ∑ k ∈ Finset.range n,
        coeff k (P J) * ((c ^ J)⁻¹ ^ (n - k) * coeff (n - k) Ψ)) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range n) (M := ℝ)]
      refine tendsto_finsetSum _ fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have h0 : coeff k Ψ * ((0 : ℝ) ^ (n - k) * coeff (n - k) Ψ) = 0 := by
        rw [zero_pow (by lia), zero_mul, mul_zero]
      rw [← h0]
      exact (ih k hk').mul ((hr.pow (n - k)).mul_const _)
    have h := (tendsto_const_nhds (x := coeff n Ψ)).sub hsum
    rw [sub_zero] at h
    exact h.congr fun J => (hsplit n J).symm

/-- **Product description of `Ψ = exp (Λ)`.** The partial products `∏_{j=1}^{J} H (t / c ^ j)`
converge coefficientwise to `Ψ`. -/
theorem tendsto_coeff_prod_finiteFreeAdditiveKernelSeries (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) (n : ℕ) :
    Tendsto (fun J => coeff n (∏ j ∈ Finset.range J,
        rescale (c ^ (j + 1))⁻¹ (finiteFreeAdditiveKernelSeries D g))) atTop
      (𝓝 (coeff n (finiteFreeAdditiveEigenExpSeries D g c))) :=
  tendsto_coeff_prod_rescale hc (rescale_finiteFreeAdditiveEigenExpSeries hg hgD hc)
    (constantCoeff_finiteFreeAdditiveEigenExpSeries D g c) n

/-- **Product description of the scalar factor.** For `n ≤ D`, the coefficients of
`∏_{j=1}^{J} H (t / c ^ j)` converge to `[t ^ n] Φ = E_n(0) / n!`. -/
theorem tendsto_coeff_prod_kernelSeries_eigenScalarSeries (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) {n : ℕ} (hn : n ≤ D) :
    Tendsto (fun J => coeff n (∏ j ∈ Finset.range J,
        rescale (c ^ (j + 1))⁻¹ (finiteFreeAdditiveKernelSeries D g))) atTop
      (𝓝 (coeff n (finiteFreeAdditiveEigenScalarSeries D g c))) := by
  rw [coeff_finiteFreeAdditiveEigenScalarSeries_eq_exp hg hgD hc hn]
  exact tendsto_coeff_prod_finiteFreeAdditiveKernelSeries hg hgD hc n

end RealRooted
