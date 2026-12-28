module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.RootLocation.TriangularEigenpolynomial
import RealRooted.FiniteFreeAdditive.LowerDegreeRootWindow
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import Mathlib.Tactic

/-!
# Eigenpolynomials of dilated finite-free additive convolution

Fix a monic kernel `g` of degree `D`, rooted in `[a, b]`, and `c > 1`.  The operator
`U f (x) = (f ⊞_D g) (c x)` (`finiteFreeAdditiveEigenOperator`) is triangular with diagonal
entries `c ^ n` for `n ≤ D`.  The general triangular theory of
`RealRooted.RootLocation.TriangularEigenpolynomial` therefore gives, for `n ≤ D`, a unique monic
eigenpolynomial `E_n` (`finiteFreeAdditiveEigenpoly`) of degree `n` for `c ^ n`, as the
coefficientwise limit of the normalized iterates `c ^ (-n k) U ^ k f` of any monic `f` of degree
`n`, and rooted in the invariant interval `[a / (c - 1), b / (c - 1)]`.

Since `∂ U = c U ∂` in the degree box, uniqueness yields the Appell identity
`E_n' = n E_{n-1}` (`derivative_finiteFreeAdditiveEigenpoly`), hence
`E_n = (n! / D!) E_D^{(D - n)} = X ^ n ⊞_D E_D` (`finiteFreeAdditiveEigenpoly_eq_convolution`):
the eigenbasis map `X ^ n ↦ E_n` is convolution with the top eigenpolynomial `E_D`.
The degree cap `n ≤ D` is essential.  This is the additive-convolution application of
[RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357); the fixed-point
construction is the case `p_A = (x - 1/c) ^ D` of Le Bihan–Kołodziejek, *Finite free
perpetuities* (arXiv:2606.19115), eq. (1.2).  The truncated exponential generating function of
the issue is not formalized here.
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

/-- Left finite-free additive convolution `f ↦ f ⊞_D g` as a linear map. -/
def finiteFreeAdditiveConvolutionLeft (D : ℕ) (g : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := finiteFreeAdditiveConvolution D p g
  map_add' p q := finiteFreeAdditiveConvolution_add_left D p q g
  map_smul' c p := by
    simpa only [smul_eq_C_mul, RingHom.id_apply] using
      finiteFreeAdditiveConvolution_C_mul_left D c p g

/-- `finiteFreeAdditiveConvolutionLeft D g f = f ⊞_D g`. -/
theorem finiteFreeAdditiveConvolutionLeft_apply (D : ℕ) (g f : ℝ[X]) :
    finiteFreeAdditiveConvolutionLeft D g f = finiteFreeAdditiveConvolution D f g := by
  simp [finiteFreeAdditiveConvolutionLeft]

/-- The dilated convolution operator `U f (x) = (f ⊞_D g) (c x)` of issue #2357. -/
def finiteFreeAdditiveEigenOperator (D : ℕ) (g : ℝ[X]) (c : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  dilateOutput (finiteFreeAdditiveConvolutionLeft D g) c

/-- The monic degree-`n` eigenpolynomial `E_n` of `U f (x) = (f ⊞_D g) (c x)`. -/
def finiteFreeAdditiveEigenpoly (D : ℕ) (g : ℝ[X]) (c : ℝ) (n : ℕ) : ℝ[X] :=
  triangularEigenpoly (finiteFreeAdditiveEigenOperator D g c) n

/-- `U f = (f ⊞_D g).comp (c X)`. -/
theorem finiteFreeAdditiveEigenOperator_apply (D : ℕ) (g : ℝ[X]) (c : ℝ) (f : ℝ[X]) :
    finiteFreeAdditiveEigenOperator D g c f =
      (finiteFreeAdditiveConvolution D f g).comp (C c * X) :=
  dilateOutput_apply _ c f

/-- In the degree box, convolution with `g` is the constant-coefficient differential operator
`∑ i, ((D - i)! / D!) g_{D-i} ∂^i`. -/
theorem finiteFreeAdditiveConvolution_eq_sum_iterate_derivative_left {D : ℕ} {f : ℝ[X]}
    (hf : f.natDegree ≤ D) (g : ℝ[X]) :
    finiteFreeAdditiveConvolution D f g =
      ∑ i ∈ Finset.range (D + 1),
        C (((D - i).factorial : ℝ) / D.factorial * g.coeff (D - i)) * derivative^[i] f := by
  rw [finiteFreeAdditiveConvolution_comm, finiteFreeAdditiveConvolution_eq_sum_iterate_derivative
    D g hf]

private theorem coeff_finiteFreeAdditiveConvolution_left {D : ℕ} {f : ℝ[X]}
    (hf : f.natDegree ≤ D) (g : ℝ[X]) (j : ℕ) :
    (finiteFreeAdditiveConvolution D f g).coeff j =
      ∑ i ∈ Finset.range (D + 1), ((D - i).factorial : ℝ) / D.factorial * g.coeff (D - i) *
        ((j + i).descFactorial i * f.coeff (j + i)) := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative_left hf, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_iterate_derivative, nsmul_eq_mul]

/-- Convolution with `g` in ambient degree `D` is triangular. -/
theorem isTriangularOperator_finiteFreeAdditiveConvolutionLeft (D : ℕ) (g : ℝ[X]) :
    IsTriangularOperator (finiteFreeAdditiveConvolutionLeft D g) := by
  intro n
  change (finiteFreeAdditiveConvolution D (X ^ n) g).natDegree ≤ n
  rcases le_or_gt n D with hn | hn
  · refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
    rw [coeff_finiteFreeAdditiveConvolution_left ((natDegree_X_pow_le n).trans hn)]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [coeff_X_pow, show j + i ≠ n by lia]
  · exact (natDegree_finiteFreeAdditiveConvolution_le D _ g).trans hn.le

/-- The diagonal entries of convolution with `g` are `[X ^ D] g` inside the degree box. -/
theorem diagEntry_finiteFreeAdditiveConvolutionLeft {D n : ℕ} (hn : n ≤ D) (g : ℝ[X]) :
    diagEntry (finiteFreeAdditiveConvolutionLeft D g) n = g.coeff D := by
  change (finiteFreeAdditiveConvolution D (X ^ n) g).coeff n = g.coeff D
  rw [coeff_finiteFreeAdditiveConvolution_left ((natDegree_X_pow_le n).trans hn),
    Finset.sum_eq_single 0]
  · have hD : (D.factorial : ℝ) ≠ 0 := by positivity
    simp [hD]
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · simp

/-- `U` is triangular. -/
theorem isTriangularOperator_finiteFreeAdditiveEigenOperator (D : ℕ) (g : ℝ[X]) (c : ℝ) :
    IsTriangularOperator (finiteFreeAdditiveEigenOperator D g c) :=
  (isTriangularOperator_finiteFreeAdditiveConvolutionLeft D g).dilateOutput c

/-- For a monic kernel of degree `D`, the diagonal entries of `U` are `c ^ n`, `n ≤ D`. -/
theorem diagEntry_finiteFreeAdditiveEigenOperator {D n : ℕ} (hn : n ≤ D) {g : ℝ[X]}
    (hg : g.Monic) (hgD : g.natDegree = D) (c : ℝ) :
    diagEntry (finiteFreeAdditiveEigenOperator D g c) n = c ^ n := by
  rw [finiteFreeAdditiveEigenOperator, diagEntry_dilateOutput,
    diagEntry_finiteFreeAdditiveConvolutionLeft hn, ← hgD, hg.coeff_natDegree, mul_one]

section Eigen

variable {D : ℕ} {g : ℝ[X]} {c : ℝ}

private theorem dist_of_one_lt (hg : g.Monic) (hgD : g.natDegree = D) (hc : 1 < c) {n : ℕ}
    (hn : n ≤ D) : ∀ j < n, diagEntry (finiteFreeAdditiveEigenOperator D g c) j ≠
      diagEntry (finiteFreeAdditiveEigenOperator D g c) n := fun j hj => by
  rw [diagEntry_finiteFreeAdditiveEigenOperator (by lia) hg hgD,
    diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD]
  exact (pow_lt_pow_right₀ hc hj).ne

private theorem dom_of_one_lt (hg : g.Monic) (hgD : g.natDegree = D) (hc : 1 < c) {n : ℕ}
    (hn : n ≤ D) : ∀ j < n, |diagEntry (finiteFreeAdditiveEigenOperator D g c) j| <
      |diagEntry (finiteFreeAdditiveEigenOperator D g c) n| := fun j hj => by
  rw [diagEntry_finiteFreeAdditiveEigenOperator (by lia) hg hgD,
    diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD, abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  exact pow_lt_pow_right₀ hc hj

/-- **Eigenpolynomials of dilated convolution.** For a monic kernel `g` of degree `D`, `c > 1`
and `n ≤ D`, `E_n` is monic of degree `n` with `U E_n = c ^ n E_n`. -/
theorem finiteFreeAdditiveEigenpoly_spec (hg : g.Monic) (hgD : g.natDegree = D) (hc : 1 < c)
    {n : ℕ} (hn : n ≤ D) :
    (finiteFreeAdditiveEigenpoly D g c n).Monic ∧
      (finiteFreeAdditiveEigenpoly D g c n).natDegree = n ∧
      finiteFreeAdditiveEigenOperator D g c (finiteFreeAdditiveEigenpoly D g c n) =
        c ^ n • finiteFreeAdditiveEigenpoly D g c n := by
  have hT := isTriangularOperator_finiteFreeAdditiveEigenOperator D g c
  have hd := dist_of_one_lt hg hgD hc hn
  refine ⟨hT.monic_triangularEigenpoly hd, hT.natDegree_triangularEigenpoly hd, ?_⟩
  rw [finiteFreeAdditiveEigenpoly, hT.apply_triangularEigenpoly hd,
    diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD]

/-- Every monic degree-`n` eigenpolynomial of `U` for `c ^ n` is `E_n` (`n ≤ D`). -/
theorem eq_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D) (hc : 1 < c)
    {n : ℕ} (hn : n ≤ D) {E : ℝ[X]} (hE : E.Monic) (hEn : E.natDegree = n)
    (hUE : finiteFreeAdditiveEigenOperator D g c E = c ^ n • E) :
    E = finiteFreeAdditiveEigenpoly D g c n :=
  (isTriangularOperator_finiteFreeAdditiveEigenOperator D g c).eq_triangularEigenpoly
    (dist_of_one_lt hg hgD hc hn) hE hEn
    (by rw [hUE, diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD])

/-- **Normalized iterates converge to `E_n`.** For monic `f` of degree `n ≤ D`,
`c ^ (-n k) U ^ k f → E_n` coefficientwise. -/
theorem tendsto_coeff_finiteFreeAdditiveEigenOperator_pow (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) {n : ℕ} (hn : n ≤ D) {f : ℝ[X]} (hf : f.Monic)
    (hfn : f.natDegree = n) (j : ℕ) :
    Filter.Tendsto
      (fun k => ((c ^ n) ^ k)⁻¹ * ((finiteFreeAdditiveEigenOperator D g c ^ k) f).coeff j)
      Filter.atTop (nhds ((finiteFreeAdditiveEigenpoly D g c n).coeff j)) := by
  have h := (isTriangularOperator_finiteFreeAdditiveEigenOperator D g c)
    |>.tendsto_coeff_pow_apply_eigenpoly
      (by rw [diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD]; positivity)
      (dom_of_one_lt hg hgD hc hn) hf hfn j
  rwa [diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD] at h

/-- **Invariant root interval.** If `g` is monic of degree `D ≥ 1` and rooted in `[a, b]`, and
`c > 1`, then `E_n` is rooted in `[a / (c - 1), b / (c - 1)]` for `n ≤ D`. -/
theorem isRealRootedIn_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D)
    (hD : 1 ≤ D) {a b : ℝ} (hgab : IsRealRootedIn (Icc a b) g) (hc : 1 < c) {n : ℕ}
    (hn : n ≤ D) :
    IsRealRootedIn (Icc (a / (c - 1)) (b / (c - 1))) (finiteFreeAdditiveEigenpoly D g c n) := by
  have hT := isTriangularOperator_finiteFreeAdditiveEigenOperator D g c
  have hc0 : 0 < c := one_pos.trans hc
  have hc1 : 0 < c - 1 := sub_pos.2 hc
  have hab : a ≤ b := by
    obtain ⟨r, hr⟩ : ∃ r, r ∈ g.roots := Multiset.card_pos_iff_exists_mem.1 (by
      rw [← hgab.splits.natDegree_eq_card_roots, hgD]
      lia)
    exact (hgab.mem_of_mem_roots hr).1.trans (hgab.mem_of_mem_roots hr).2
  have hmaps : MapsRealRootedIn (finiteFreeAdditiveEigenOperator D g c) n
      (Icc (a / (c - 1)) (b / (c - 1))) (Icc (a / (c - 1)) (b / (c - 1))) := by
    intro f hf hfI
    right
    have h := (IsRealRootedIn.finiteFreeAdditiveConvolution_Icc_of_natDegree_le
      (hf.trans hn) hgD hfI hgab).comp_C_mul_X_add_C_Icc_of_pos 0 hc0
    rw [finiteFreeAdditiveEigenOperator_apply]
    have hA : (a / (c - 1) + a) / c = a / (c - 1) := by field_simp; ring
    have hB : (b / (c - 1) + b) / c = b / (c - 1) := by field_simp; ring
    have h' : IsRealRootedIn (Icc ((a / (c - 1) + a) / c) ((b / (c - 1) + b) / c))
        ((finiteFreeAdditiveConvolution D f g).comp (C c * X)) := by simpa using h
    rwa [hA, hB] at h'
  exact hT.isRealRootedIn_triangularEigenpoly
    (by rw [diagEntry_finiteFreeAdditiveEigenOperator hn hg hgD]; positivity)
    (dom_of_one_lt hg hgD hc hn) isClosed_Icc (r := a / (c - 1))
    ⟨le_rfl, div_le_div_of_nonneg_right hab hc1.le⟩ hmaps

/-- In the degree box, differentiation commutes with convolution by `g`. -/
theorem derivative_finiteFreeAdditiveConvolution {f : ℝ[X]} (hf : f.natDegree ≤ D)
    (g : ℝ[X]) :
    derivative (finiteFreeAdditiveConvolution D f g) =
      finiteFreeAdditiveConvolution D (derivative f) g := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative_left hf,
    finiteFreeAdditiveConvolution_eq_sum_iterate_derivative_left
      ((natDegree_derivative_le f).trans (by lia)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative, Function.iterate_succ_apply]

/-- **`∂ U = c U ∂`** in the degree box. -/
theorem derivative_finiteFreeAdditiveEigenOperator {f : ℝ[X]} (hf : f.natDegree ≤ D) :
    derivative (finiteFreeAdditiveEigenOperator D g c f) =
      C c * finiteFreeAdditiveEigenOperator D g c (derivative f) := by
  rw [finiteFreeAdditiveEigenOperator_apply, finiteFreeAdditiveEigenOperator_apply,
    derivative_comp, derivative_C_mul_X, derivative_finiteFreeAdditiveConvolution hf]

/-- **Appell identity.** `E_{m+1}' = (m + 1) E_m` for `m + 1 ≤ D`. -/
theorem derivative_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) {m : ℕ} (hm : m + 1 ≤ D) :
    derivative (finiteFreeAdditiveEigenpoly D g c (m + 1)) =
      C ((m : ℝ) + 1) * finiteFreeAdditiveEigenpoly D g c m := by
  obtain ⟨hEm, hEn, hUE⟩ := finiteFreeAdditiveEigenpoly_spec hg hgD hc hm
  set E := finiteFreeAdditiveEigenpoly D g c (m + 1) with hEdef
  have hc0 : c ≠ 0 := (one_pos.trans hc).ne'
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hdeg : (derivative E).natDegree ≤ m := (natDegree_derivative_le E).trans (by lia)
  have hcoeff : (derivative E).coeff m = (m : ℝ) + 1 := by
    rw [coeff_derivative, ← hEn, hEm.coeff_natDegree, one_mul]
  -- `U E' = c ^ m E'`
  have hUd : finiteFreeAdditiveEigenOperator D g c (derivative E) = c ^ m • derivative E := by
    have h := derivative_finiteFreeAdditiveEigenOperator (g := g) (c := c) (hEn.le.trans hm)
    rw [hUE, smul_eq_C_mul, derivative_C_mul, pow_succ, C_mul, mul_comm (C (c ^ m)),
      mul_assoc] at h
    have h' := congrArg (fun p => C c⁻¹ * p) h
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul] at h'
    rw [smul_eq_C_mul, h']
  have hG : C ((m : ℝ) + 1)⁻¹ * derivative E = finiteFreeAdditiveEigenpoly D g c m := by
    refine eq_finiteFreeAdditiveEigenpoly hg hgD hc (by lia) ?_ ?_ ?_
    · rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hm1)]
      have hd : (derivative E).natDegree = m :=
        le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcoeff]; exact hm1))
      rw [hd, coeff_C_mul, hcoeff, inv_mul_cancel₀ hm1]
    · rw [natDegree_C_mul (inv_ne_zero hm1)]
      exact le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcoeff]; exact hm1))
    · rw [← smul_eq_C_mul, map_smul, hUd, smul_comm]
  rw [← hG, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hm1, C_1, one_mul]

/-- Iterated Appell identity: `∂^k E_{m+k} = (m + k)_k E_m` for `m + k ≤ D`. -/
theorem iterate_derivative_finiteFreeAdditiveEigenpoly (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) {m k : ℕ} (hmk : m + k ≤ D) :
    derivative^[k] (finiteFreeAdditiveEigenpoly D g c (m + k)) =
      C ((m + k).descFactorial k : ℝ) * finiteFreeAdditiveEigenpoly D g c m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← add_assoc,
      derivative_finiteFreeAdditiveEigenpoly hg hgD hc (by lia), iterate_derivative_C_mul,
      ih (by lia), ← mul_assoc, ← C_mul, Nat.succ_descFactorial_succ]
    push_cast
    ring_nf

/-- **The eigenbasis map is convolution by the top eigenpolynomial.** For `n ≤ D`,
`E_n = X ^ n ⊞_D E_D`. -/
theorem finiteFreeAdditiveEigenpoly_eq_convolution (hg : g.Monic) (hgD : g.natDegree = D)
    (hc : 1 < c) {n : ℕ} (hn : n ≤ D) :
    finiteFreeAdditiveEigenpoly D g c n =
      finiteFreeAdditiveConvolution D (X ^ n) (finiteFreeAdditiveEigenpoly D g c D) := by
  have hED := (finiteFreeAdditiveEigenpoly_spec hg hgD hc le_rfl).2.1
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative D (X ^ n) hED.le,
    Finset.sum_eq_single (D - n)]
  · have hit := iterate_derivative_finiteFreeAdditiveEigenpoly hg hgD hc
      (m := n) (k := D - n) (by lia)
    rw [show n + (D - n) = D by lia] at hit
    rw [hit, show D - (D - n) = n by lia, coeff_X_pow_self, mul_one, ← mul_assoc, ← C_mul]
    have hfac : ((D - (D - n)).factorial : ℝ) * (D.descFactorial (D - n) : ℝ) =
        D.factorial := by exact_mod_cast Nat.factorial_mul_descFactorial (by lia)
    rw [show D - (D - n) = n by lia] at hfac
    have hD : (D.factorial : ℝ) ≠ 0 := by positivity
    rw [show (n.factorial : ℝ) / D.factorial * (D.descFactorial (D - n) : ℝ) = 1 by
      rw [div_mul_eq_mul_div, hfac, div_self hD], C_1, one_mul]
  · intro i hi hne
    simp only [Finset.mem_range] at hi
    simp [coeff_X_pow, show D - i ≠ n by lia]
  · intro h
    simp only [Finset.mem_range] at h
    lia

/-- **Derivative normalization of the top eigenpolynomial.** For `n ≤ D`,
`E_n = (n! / D!) E_D^{(D - n)}`. -/
theorem finiteFreeAdditiveEigenpoly_eq_iterate_derivative (hg : g.Monic)
    (hgD : g.natDegree = D) (hc : 1 < c) {n : ℕ} (hn : n ≤ D) :
    finiteFreeAdditiveEigenpoly D g c n =
      C ((n.factorial : ℝ) / D.factorial) *
        derivative^[D - n] (finiteFreeAdditiveEigenpoly D g c D) := by
  have hit := iterate_derivative_finiteFreeAdditiveEigenpoly hg hgD hc
    (m := n) (k := D - n) (by lia)
  rw [show n + (D - n) = D by lia] at hit
  rw [hit, ← mul_assoc, ← C_mul]
  have hfac : ((D - (D - n)).factorial : ℝ) * (D.descFactorial (D - n) : ℝ) =
      D.factorial := by exact_mod_cast Nat.factorial_mul_descFactorial (by lia)
  rw [show D - (D - n) = n by lia] at hfac
  have hD : (D.factorial : ℝ) ≠ 0 := by positivity
  rw [show (n.factorial : ℝ) / D.factorial * (D.descFactorial (D - n) : ℝ) = 1 by
    rw [div_mul_eq_mul_div, hfac, div_self hD], C_1, one_mul]

end Eigen

end RealRooted
