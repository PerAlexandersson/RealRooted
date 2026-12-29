module

public import RealRooted.FiniteFreeAdditive.Eigenpolynomials
public import RealRooted.Basic.ProperPosition
public import Mathlib.RingTheory.PowerSeries.Trunc
import RealRooted.Derivative.Interlacing
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# Interlacing, low-degree formulas and generating function of convolution eigenpolynomials

Fix a monic kernel `g` of degree `D` and `c > 1`, and let `E_n`, `n ≤ D`, be the monic
eigenpolynomials of `U f (x) = (f ⊞_D g) (c x)` (`finiteFreeAdditiveEigenpoly`, see
`RealRooted.FiniteFreeAdditive.Eigenpolynomials`).  This file completes the additive-convolution
application of [RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357).

* `interlaces_finiteFreeAdditiveEigenpoly`: if `g` is real-rooted, then `E_m` interlaces
  `E_{m+1}` (weakly), by Rolle from the Appell identity `E_{m+1}' = (m + 1) E_m`.  Strict
  interlacing is not claimed: `g = (x - b) ^ D` gives `E_n = (x - b / (c - 1)) ^ n`.
* `coeff_finiteFreeAdditiveEigenOperator_X_pow`: the matrix entries
  `a_{j,r} = c ^ j ((D - r + j)! / D!) g_{D - r + j} r! / j!` of `U`.
* `finiteFreeAdditiveEigenpoly_one`, `finiteFreeAdditiveEigenpoly_two`: with `μ` and `σ²` the
  mean and variance (divided by `D`) of the roots of `g`,
  `E_1 = x - μ / (c - 1)` and `E_2 = (x - μ / (c - 1)) ^ 2 - σ² / ((D - 1) (c ^ 2 - 1))`.
  The coefficient versions only need `g` monic; the root versions
  (`finiteFreeAdditiveEigenpoly_one_eq_mean`, `finiteFreeAdditiveEigenpoly_two_eq_variance`)
  use Vieta's formulas for a splitting `g`.
* `finiteFreeAdditiveEigenpoly_eq_sum_choose`: the Appell expansion
  `E_n = ∑_k (n choose k) E_{n-k}(0) x ^ k`, i.e.
  `∑_{n ≤ D} E_n t ^ n / n! ≡ exp (x t) Φ (t) mod t ^ (D + 1)` with
  `Φ (t) = ∑_{n ≤ D} E_n(0) t ^ n / n!` (`finiteFreeAdditiveEigenScalarSeries`); the power-series
  form is `trunc_egf_finiteFreeAdditiveEigenpoly`.
* `trunc_rescale_finiteFreeAdditiveEigenScalarSeries`: the functional equation
  `Φ (c t) ≡ H (t) Φ (t) mod t ^ (D + 1)`, where
  `H (t) = ∑_{k ≤ D} g^{(D-k)}(0) t ^ k / D!` (`finiteFreeAdditiveKernelSeries`).  Its
  coefficientwise form is `pow_mul_eval_zero_finiteFreeAdditiveEigenpoly`, the eigenvalue
  equation `U E_n = c ^ n E_n` evaluated at `0`.

The degree cap `n ≤ D` is retained throughout.  The closed logarithmic formula
`Φ = exp (∑_k ℓ_k t ^ k / (c ^ k - 1))` of the issue is not formalized here.
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

section Eigen

variable {D : ℕ} {g : ℝ[X]} {c : ℝ}

/-! ### Weak interlacing of consecutive eigenpolynomials -/

/-- **Consecutive eigenpolynomials interlace.** If `g` is monic of degree `D`, rooted in
`[a, b]`, and `c > 1`, then `E_m` interlaces `E_{m+1}` for `m + 1 ≤ D`: by the Appell identity
`E_{m+1}' = (m + 1) E_m` this is Rolle's theorem.  The interlacing is weak in general. -/
theorem interlaces_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D)
    {a b : ℝ} (hgab : IsRealRootedIn (Icc a b) g) (hc : 1 < c) {m : ℕ} (hm : m + 1 ≤ D) :
    Interlaces (finiteFreeAdditiveEigenpoly D g c m)
      (finiteFreeAdditiveEigenpoly D g c (m + 1)) := by
  have hR := isRealRootedIn_finiteFreeAdditiveEigenpoly hg hgD (by lia) hgab hc hm
  have hdeg := (finiteFreeAdditiveEigenpoly_spec hg hgD hc hm).2.1
  have h := derivative_interlaces_of_natDegree_ne_zero hR.splits (by rw [hdeg]; lia)
  rw [derivative_finiteFreeAdditiveEigenpoly hg hgD hc hm] at h
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h' := h.toStrictInterl.C_mul_left (inv_ne_zero hm1)
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hm1, C_1, one_mul] at h'
  refine h'.toInterlaces ?_
  rw [hdeg, (finiteFreeAdditiveEigenpoly_spec hg hgD hc (by lia : m ≤ D)).2.1]

private theorem isRealRootedIn_Icc_of_splits {g : ℝ[X]} (hg0 : g ≠ 0) (hgs : g.Splits) :
    IsRealRootedIn (Icc (-(g.roots.map abs).sum) (g.roots.map abs).sum) g := by
  refine ⟨hg0, hgs, fun r hr => ?_⟩
  have h : |r| ≤ (g.roots.map abs).sum :=
    Multiset.single_le_sum (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact abs_nonneg y) _ (Multiset.mem_map_of_mem _ hr)
  exact abs_le.1 h

/-- Consecutive eigenpolynomials interlace for every monic real-rooted kernel `g`. -/
theorem interlaces_finiteFreeAdditiveEigenpoly_of_splits (hg : g.Monic)
    (hgD : g.natDegree = D) (hgs : g.Splits) (hc : 1 < c) {m : ℕ} (hm : m + 1 ≤ D) :
    Interlaces (finiteFreeAdditiveEigenpoly D g c m)
      (finiteFreeAdditiveEigenpoly D g c (m + 1)) :=
  interlaces_finiteFreeAdditiveEigenpoly hg hgD (isRealRootedIn_Icc_of_splits hg.ne_zero hgs)
    hc hm

/-! ### Matrix entries and the low-degree eigenpolynomials -/

private theorem coeff_finiteFreeAdditiveConvolution_left {f : ℝ[X]}
    (hf : f.natDegree ≤ D) (g : ℝ[X]) (j : ℕ) :
    (finiteFreeAdditiveConvolution D f g).coeff j =
      ∑ i ∈ Finset.range (D + 1), ((D - i).factorial : ℝ) / D.factorial * g.coeff (D - i) *
        ((j + i).descFactorial i * f.coeff (j + i)) := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative_left hf, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_iterate_derivative, nsmul_eq_mul]

/-- **Matrix entries of `U`.** For `j ≤ r ≤ D`,
`[X ^ j] U (X ^ r) = c ^ j ((D - (r - j))! / D!) g_{D - (r - j)} r! / j!`. -/
theorem coeff_finiteFreeAdditiveEigenOperator_X_pow {r j : ℕ} (hr : r ≤ D) (hj : j ≤ r) :
    (finiteFreeAdditiveEigenOperator D g c (X ^ r)).coeff j =
      c ^ j * (((D - (r - j)).factorial : ℝ) / D.factorial * g.coeff (D - (r - j)) *
        r.descFactorial (r - j)) := by
  rw [finiteFreeAdditiveEigenOperator_apply, comp_C_mul_X_coeff,
    coeff_finiteFreeAdditiveConvolution_left ((natDegree_X_pow_le r).trans hr),
    Finset.sum_eq_single (r - j)]
  · rw [show j + (r - j) = r by lia, coeff_X_pow_self, mul_one, mul_comm]
  · intro i _ hi
    simp [coeff_X_pow, show j + i ≠ r by lia]
  · intro h
    simp only [Finset.mem_range] at h
    lia

private theorem factorial_sub_one_div (hD : 1 ≤ D) :
    ((D - 1).factorial : ℝ) / D.factorial = 1 / D := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by lia⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

private theorem factorial_sub_two_div (hD : 2 ≤ D) :
    ((D - 2).factorial : ℝ) / D.factorial = 1 / (D * (D - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by lia⟩
  have hk : ((k + 2 : ℕ) : ℝ) - 1 ≠ 0 := by
    push_cast
    intro h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) hk), Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

/-- **The first eigenpolynomial**, coefficient form: `E_1 = X + g_{D-1} / (D (c - 1))` for a
monic kernel of degree `D ≥ 1`. -/
theorem finiteFreeAdditiveEigenpoly_one (hg : g.Monic) (hgD : g.natDegree = D) (hD : 1 ≤ D)
    (hc : 1 < c) :
    finiteFreeAdditiveEigenpoly D g c 1 = X + C (g.coeff (D - 1) / (D * (c - 1))) := by
  obtain ⟨hEm, hEn, hUE⟩ := finiteFreeAdditiveEigenpoly_spec hg hgD hc hD
  set E := finiteFreeAdditiveEigenpoly D g c 1
  have hT := isTriangularOperator_finiteFreeAdditiveEigenOperator D g c
  have h1 : E.coeff 1 = 1 := by simpa [hEn] using hEm.coeff_natDegree
  have hrec := hT.sub_mul_coeff_eq_sum hEn.le
    (by rw [hUE, diagEntry_finiteFreeAdditiveEigenOperator hD hg hgD]) 0
  rw [diagEntry_finiteFreeAdditiveEigenOperator hD hg hgD,
    diagEntry_finiteFreeAdditiveEigenOperator (Nat.zero_le D) hg hgD,
    show Finset.Ioc 0 1 = {1} by rfl, Finset.sum_singleton,
    coeff_finiteFreeAdditiveEigenOperator_X_pow hD (Nat.zero_le 1), h1,
    show (1 : ℕ) - 0 = 1 by rfl, factorial_sub_one_div hD,
    show (1 : ℕ).descFactorial 1 = 1 by rfl] at hrec
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 hc.ne'
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have he0 : E.coeff 0 = g.coeff (D - 1) / (D * (c - 1)) := by
    rw [eq_div_iff (mul_ne_zero hD0 hc1)]
    linear_combination (norm := skip) (D : ℝ) * hrec
    field_simp
    ring
  rw [eq_X_add_C_of_natDegree_le_one hEn.le, h1, C_1, one_mul, he0]

/-- **The second eigenpolynomial**, coefficient form: for a monic kernel of degree `D ≥ 2`,
with `s₁ = g_{D-1}`, `s₂ = g_{D-2}`, `μ = -s₁ / D` and `σ² = ((D - 1) s₁ ^ 2 - 2 D s₂) / D ^ 2`,
`E_2 = (X - μ / (c - 1)) ^ 2 - σ² / ((D - 1) (c ^ 2 - 1))`. -/
theorem finiteFreeAdditiveEigenpoly_two (hg : g.Monic) (hgD : g.natDegree = D) (hD : 2 ≤ D)
    (hc : 1 < c) :
    finiteFreeAdditiveEigenpoly D g c 2 =
      (X - C (-g.coeff (D - 1) / D / (c - 1))) ^ 2 -
        C (((D - 1) * g.coeff (D - 1) ^ 2 - 2 * D * g.coeff (D - 2)) / D ^ 2 /
          ((D - 1) * (c ^ 2 - 1))) := by
  obtain ⟨hEm, hEn, hUE⟩ := finiteFreeAdditiveEigenpoly_spec hg hgD hc hD
  set E := finiteFreeAdditiveEigenpoly D g c 2
  have hT := isTriangularOperator_finiteFreeAdditiveEigenOperator D g c
  have hD1 : 1 ≤ D := by lia
  have h2 : E.coeff 2 = 1 := by simpa [hEn] using hEm.coeff_natDegree
  have hU : finiteFreeAdditiveEigenOperator D g c E =
      diagEntry (finiteFreeAdditiveEigenOperator D g c) 2 • E := by
    rw [hUE, diagEntry_finiteFreeAdditiveEigenOperator hD hg hgD]
  have hrec1 := hT.sub_mul_coeff_eq_sum hEn.le hU 1
  have hrec0 := hT.sub_mul_coeff_eq_sum hEn.le hU 0
  rw [diagEntry_finiteFreeAdditiveEigenOperator hD hg hgD,
    diagEntry_finiteFreeAdditiveEigenOperator hD1 hg hgD,
    show Finset.Ioc 1 2 = {2} by rfl, Finset.sum_singleton,
    coeff_finiteFreeAdditiveEigenOperator_X_pow hD (by norm_num : 1 ≤ 2), h2,
    show (2 : ℕ) - 1 = 1 by rfl, factorial_sub_one_div hD1,
    show (2 : ℕ).descFactorial 1 = 2 by rfl] at hrec1
  rw [diagEntry_finiteFreeAdditiveEigenOperator hD hg hgD,
    diagEntry_finiteFreeAdditiveEigenOperator (Nat.zero_le D) hg hgD,
    show Finset.Ioc 0 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num),
    coeff_finiteFreeAdditiveEigenOperator_X_pow hD1 (Nat.zero_le 1),
    coeff_finiteFreeAdditiveEigenOperator_X_pow hD (Nat.zero_le 2), h2,
    show (1 : ℕ) - 0 = 1 by rfl, show (2 : ℕ) - 0 = 2 by rfl, factorial_sub_one_div hD1,
    factorial_sub_two_div hD, show (1 : ℕ).descFactorial 1 = 1 by rfl,
    show (2 : ℕ).descFactorial 2 = 2 by rfl] at hrec0
  have hc0 : c ≠ 0 := (one_pos.trans hc).ne'
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 hc.ne'
  have hc2 : c + 1 ≠ 0 := by linarith
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have hc3 : c ^ 2 - 1 ≠ 0 := by
    have : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
    linarith
  have hD10 : (D : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have he1 : E.coeff 1 = 2 * g.coeff (D - 1) / (D * (c - 1)) := by
    rw [eq_div_iff (mul_ne_zero hD0 hc1)]
    linear_combination (norm := skip) ((D : ℝ) / c) * hrec1
    field_simp
    ring
  have he0 : E.coeff 0 = (2 * g.coeff (D - 1) ^ 2 / (D ^ 2 * (c - 1)) +
      2 * g.coeff (D - 2) / (D * (D - 1))) / ((c - 1) * (c + 1)) := by
    rw [he1] at hrec0
    rw [eq_div_iff (mul_ne_zero hc1 hc2)]
    linear_combination (norm := skip) hrec0
    field_simp
    ring
  have hE : E = X ^ 2 + C (E.coeff 1) * X + C (E.coeff 0) := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp [h2]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hEn]; lia)]
      simp [coeff_X_pow]
  have k1 : E.coeff 1 = -2 * (-g.coeff (D - 1) / D / (c - 1)) := by
    rw [he1]
    field_simp
  have k0 : E.coeff 0 = (-g.coeff (D - 1) / D / (c - 1)) ^ 2 -
      ((D - 1) * g.coeff (D - 1) ^ 2 - 2 * D * g.coeff (D - 2)) / D ^ 2 /
        ((D - 1) * (c ^ 2 - 1)) := by
    rw [he0]
    field_simp
    ring
  rw [hE, k1, k0]
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private theorem coeff_sub_one_eq_neg_sum_roots (hg : g.Monic) (hgD : g.natDegree = D)
    (hD : 1 ≤ D) (hgs : g.Splits) : g.coeff (D - 1) = -g.roots.sum := by
  rw [← hgs.nextCoeff_eq_neg_sum_roots_of_monic hg, nextCoeff_of_natDegree_pos (by lia), hgD]

private theorem coeff_sub_two_eq_esymm (hg : g.Monic) (hgD : g.natDegree = D)
    (hD : 2 ≤ D) (hgs : g.Splits) : g.coeff (D - 2) = g.roots.esymm 2 := by
  rw [coeff_eq_esymm_roots_of_card (splits_iff_card_roots.1 hgs) (by lia), hg.leadingCoeff,
    hgD, show D - (D - 2) = 2 by lia]
  ring

private theorem sq_sum_eq_sum_sq_add_esymm (s : Multiset ℝ) :
    s.sum ^ 2 = (s.map (· ^ 2)).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : (0 : Multiset ℝ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
    simp [h0]
  | cons a s ih =>
    have hm : (s.map fun x => a * x).sum = a * s.sum := by
      rw [Multiset.sum_map_mul_left, Multiset.map_id']
    have h2 : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one, hm]
    rw [h2, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

/-- **`E_1` via the mean of the roots.** For a monic real-rooted kernel `g` of degree `D ≥ 1`
with root mean `μ = (∑ roots) / D`, `E_1 = X - μ / (c - 1)`. -/
theorem finiteFreeAdditiveEigenpoly_one_eq_mean (hg : g.Monic) (hgD : g.natDegree = D)
    (hD : 1 ≤ D) (hgs : g.Splits) (hc : 1 < c) :
    finiteFreeAdditiveEigenpoly D g c 1 = X - C (g.roots.sum / D / (c - 1)) := by
  rw [finiteFreeAdditiveEigenpoly_one hg hgD hD hc, coeff_sub_one_eq_neg_sum_roots hg hgD hD hgs,
    sub_eq_add_neg X, ← C_neg]
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 hc.ne'
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  congr 2
  field_simp

/-- **`E_2` via the mean and variance of the roots.** For a monic real-rooted kernel `g` of
degree `D ≥ 2` with root mean `μ = (∑ r) / D` and variance `σ² = (∑ r ^ 2) / D - μ ^ 2`,
`E_2 = (X - μ / (c - 1)) ^ 2 - σ² / ((D - 1) (c ^ 2 - 1))`. -/
theorem finiteFreeAdditiveEigenpoly_two_eq_variance (hg : g.Monic) (hgD : g.natDegree = D)
    (hD : 2 ≤ D) (hgs : g.Splits) (hc : 1 < c) :
    finiteFreeAdditiveEigenpoly D g c 2 =
      (X - C (g.roots.sum / D / (c - 1))) ^ 2 -
        C (((g.roots.map (· ^ 2)).sum / D - (g.roots.sum / D) ^ 2) /
          ((D - 1) * (c ^ 2 - 1))) := by
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  rw [finiteFreeAdditiveEigenpoly_two hg hgD hD hc,
    coeff_sub_one_eq_neg_sum_roots hg hgD (by lia) hgs, coeff_sub_two_eq_esymm hg hgD hD hgs]
  have hsq := sq_sum_eq_sum_sq_add_esymm g.roots
  congr 3
  · rw [neg_neg]
  · rw [show (g.roots.map (· ^ 2)).sum = g.roots.sum ^ 2 - 2 * g.roots.esymm 2 by
      linear_combination -hsq]
    field_simp
    ring

/-! ### The truncated generating function -/

/-- **Appell expansion.** For `n ≤ D`, `E_n = ∑_k (n choose k) E_{n-k}(0) X ^ k`; equivalently
`∑_{n ≤ D} E_n t ^ n / n! ≡ exp (X t) ∑_{n ≤ D} E_n(0) t ^ n / n!` modulo `t ^ (D + 1)`. -/
theorem finiteFreeAdditiveEigenpoly_eq_sum_choose (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) {n : ℕ} (hn : n ≤ D) :
    finiteFreeAdditiveEigenpoly D g c n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : ℝ) * (finiteFreeAdditiveEigenpoly D g c (n - k)).eval 0) * X ^ k := by
  have hEn := (finiteFreeAdditiveEigenpoly_spec hg hgD hc hn).2.1
  ext i
  rw [finsetSum_coeff]
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i
      (fun k _ hk => by
        rw [coeff_C_mul_X_pow]
        exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hk))
      (fun h => absurd (Finset.mem_range.2 (by lia)) h), coeff_C_mul, coeff_X_pow_self, mul_one]
    have hit := iterate_derivative_finiteFreeAdditiveEigenpoly hg hgD hc
      (m := n - i) (k := i) (by lia)
    rw [show n - i + i = n by lia] at hit
    have h0 : (derivative^[i] (finiteFreeAdditiveEigenpoly D g c n)).coeff 0 =
        (C (n.descFactorial i : ℝ) * finiteFreeAdditiveEigenpoly D g c (n - i)).coeff 0 := by
      rw [hit]
    rw [coeff_iterate_derivative, coeff_C_mul, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
      Nat.descFactorial_eq_factorial_mul_choose] at h0
    push_cast at h0
    have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [← coeff_zero_eq_eval_zero]
    exact mul_left_cancel₀ hfi (by rw [h0]; ring)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hEn]; lia)]
    refine (Finset.sum_eq_zero fun k hk => ?_).symm
    simp only [Finset.mem_range] at hk
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.2 fun h => absurd h (by lia)

/-- **Scalar functional equation, coefficient form.** For `n ≤ D`,
`c ^ n E_n(0) = ∑_{k ≤ n} h_k n! / (n - k)! E_{n-k}(0)` with `h_k = (D - k)! g_{D-k} / D!`:
the eigenvalue equation `U E_n = c ^ n E_n` at `0`, through the Appell identity. -/
theorem pow_mul_eval_zero_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) {n : ℕ} (hn : n ≤ D) :
    c ^ n * (finiteFreeAdditiveEigenpoly D g c n).eval 0 =
      ∑ k ∈ Finset.range (n + 1), ((D - k).factorial : ℝ) / D.factorial * g.coeff (D - k) *
        (n.descFactorial k * (finiteFreeAdditiveEigenpoly D g c (n - k)).eval 0) := by
  obtain ⟨-, hEn, hUE⟩ := finiteFreeAdditiveEigenpoly_spec hg hgD hc hn
  have h := congrArg (eval 0) hUE
  rw [finiteFreeAdditiveEigenOperator_apply, eval_comp, smul_eq_C_mul, eval_mul, eval_C,
    finiteFreeAdditiveConvolution_eq_sum_iterate_derivative_left (hEn.le.trans hn),
    eval_finsetSum] at h
  simp only [eval_mul, eval_C, eval_X, mul_zero] at h
  rw [← h, ← Finset.sum_subset (Finset.range_subset_range.2 (by lia : n + 1 ≤ D + 1))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hit := iterate_derivative_finiteFreeAdditiveEigenpoly hg hgD hc
      (m := n - k) (k := k) (by lia)
    rw [show n - k + k = n by lia] at hit
    rw [hit, eval_mul, eval_C]
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [iterate_derivative_eq_zero (by lia), eval_zero, mul_zero]

/-- The scalar factor `Φ (t) = ∑_{n ≤ D} E_n(0) t ^ n / n!` of the exponential generating
function of the eigenpolynomials (coefficients above `D` are set to `0`). -/
def finiteFreeAdditiveEigenScalarSeries (D : ℕ) (g : ℝ[X]) (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    if n ≤ D then (finiteFreeAdditiveEigenpoly D g c n).eval 0 / n.factorial else 0

/-- The kernel series `H (t) = ∑_{k ≤ D} g^{(D-k)}(0) t ^ k / D!
= ∑_{k ≤ D} (D - k)! g_{D-k} t ^ k / D!` of issue #2357. -/
def finiteFreeAdditiveKernelSeries (D : ℕ) (g : ℝ[X]) : PowerSeries ℝ :=
  PowerSeries.mk fun k =>
    if k ≤ D then ((D - k).factorial : ℝ) / D.factorial * g.coeff (D - k) else 0

/-- **Scalar functional equation.** `Φ (c t) ≡ H (t) Φ (t)` modulo `t ^ (D + 1)`. -/
theorem trunc_rescale_finiteFreeAdditiveEigenScalarSeries (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) :
    PowerSeries.trunc (D + 1) (PowerSeries.rescale c (finiteFreeAdditiveEigenScalarSeries D g c)) =
      PowerSeries.trunc (D + 1)
        (finiteFreeAdditiveKernelSeries D g * finiteFreeAdditiveEigenScalarSeries D g c) := by
  ext n
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hn
  · have hnD : n ≤ D := by lia
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [finiteFreeAdditiveEigenScalarSeries, finiteFreeAdditiveKernelSeries,
      PowerSeries.coeff_mk, hnD, ↓reduceIte]
    rw [← mul_div_assoc, pow_mul_eval_zero_finiteFreeAdditiveEigenpoly hg hgD hc hnD,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [show k ≤ D by lia, show n - k ≤ D by lia, ↓reduceIte]
    have hfac : ((n - k).factorial : ℝ) * n.descFactorial k = n.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial (by lia)
    have hnk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hdk : (n.descFactorial k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.2 (by lia)).ne'
    rw [← hfac]
    field_simp
  · rfl

/-- **Truncated exponential generating function.**
`∑_{n ≤ D} E_n t ^ n / n! ≡ exp (X t) Φ (t)` modulo `t ^ (D + 1)`, as power series in `t` over
`ℝ[X]`. -/
theorem trunc_egf_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) :
    PowerSeries.trunc (D + 1) (PowerSeries.mk fun n =>
        if n ≤ D then C ((n.factorial : ℝ)⁻¹) * finiteFreeAdditiveEigenpoly D g c n else 0) =
      PowerSeries.trunc (D + 1)
        (PowerSeries.mk (fun n => C ((n.factorial : ℝ)⁻¹) * X ^ n) *
          PowerSeries.map C (finiteFreeAdditiveEigenScalarSeries D g c)) := by
  ext n : 2
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hn
  · have hnD : n ≤ D := by lia
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hnD, ↓reduceIte]
    rw [finiteFreeAdditiveEigenpoly_eq_sum_choose hg hgD hc hnD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, finiteFreeAdditiveEigenScalarSeries,
      show n - k ≤ D by lia, ↓reduceIte]
    rw [← mul_assoc, ← C_mul, mul_right_comm, ← C_mul]
    congr 2
    have hch : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by lia)
    have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hnk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hch0 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by lia)).ne'
    rw [← hch]
    field_simp
  · rfl

end Eigen

end RealRooted
