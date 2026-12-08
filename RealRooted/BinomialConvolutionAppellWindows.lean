module

public import RealRooted.BinomialConvolution
public import RealRooted.BinomialConvolutionAppell
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.Stability
public import RealRooted.RootLocation.Basic
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.LowerDegreeRootWindow
import RealRooted.RootLocation.Derivative
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Root windows for binomial convolution of finite Appell families

The top row is finite-free additive convolution of root-rescaled input rows.
Rolle's theorem supplies the same interval for every lower Appell row.
The induced map adds this window to the input interval, rather than asserting
interval invariance. Source: RealRooted #2360, Appell application and root windows.
-/

public section

open Polynomial Finset Set

namespace RealRooted

private theorem additiveConvolution_X_pow {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    finiteFreeAdditiveConvolution n (X ^ n) p = p := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative n _ hp, sum_eq_single 0]
  · simp [div_self (by positivity : (n.factorial : ℝ) ≠ 0)]
  · intro k hk hk0
    have hkn : k ≤ n := mem_range_succ_iff.mp hk
    have hi : n - k ≠ n := by lia
    simp only [coeff_X_pow, ite_eq_right hi, mul_zero, map_zero, zero_mul]
  · simp

/-- Normalized differentiation recovers a lower row of a finite Appell family. -/
theorem IsAppellUpTo.derivativeNormalization {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) {n : ℕ} (hn : n ≤ N) :
    finiteFreeAdditiveDerivativeNormalization N n (P N) = P n := by
  rw [finiteFreeAdditiveDerivativeNormalization,
    hP.iterate_derivative le_rfl (Nat.sub_le N n), Nat.sub_sub_self hn,
    ← mul_assoc, ← C_mul]
  have hfac : (n.factorial : ℝ) * N.descFactorial (N - n) = N.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le N n)
    rw [Nat.sub_sub_self hn] at h
    exact_mod_cast h
  have hratio : (n.factorial : ℝ) / N.factorial * N.descFactorial (N - n) = 1 := by
    rw [div_mul_eq_mul_div, hfac, div_self (by positivity)]
  rw [hratio, C_1, one_mul]

/-- Every row of a finite Appell family stays in the root interval of its top row. -/
theorem IsAppellUpTo.isRealRootedIn_Icc {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hdeg : (P N).natDegree = N) {L U : ℝ}
    (htop : IsRealRootedIn (Icc L U) (P N)) {n : ℕ} (hn : n ≤ N) :
    IsRealRootedIn (Icc L U) (P n) := by
  rw [← hP.derivativeNormalization hn, finiteFreeAdditiveDerivativeNormalization]
  exact (htop.iterate_derivative_Icc (by rw [hdeg]; exact Nat.sub_le N n)).C_mul
    (by positivity)

/-- The sequence map of a finite Appell family is convolution by its top row
on the full ambient degree box. -/
theorem IsAppellUpTo.basisTransform_eq_finiteFreeAdditive
    {N : ℕ} {P : ℕ → ℝ[X]} (hP : IsAppellUpTo N P)
    (hdeg : ∀ k ≤ N, (P k).natDegree ≤ k) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    basisTransform P p = finiteFreeAdditiveConvolution N p (P N) := by
  let T : ℝ[X] →ₗ[ℝ] ℝ[X] :=
    { toFun := fun f => finiteFreeAdditiveConvolution N f (P N)
      map_add' := fun f g => finiteFreeAdditiveConvolution_add_left N f g (P N)
      map_smul' := fun c f => by
        simpa only [smul_eq_C_mul, RingHom.id_apply] using
          finiteFreeAdditiveConvolution_C_mul_left N c f (P N) }
  have hrow : ∀ k ≤ N, T (X ^ k) = P k := by
    intro k hk
    change finiteFreeAdditiveConvolution N (X ^ k) (P N) = P k
    rw [finiteFreeAdditiveConvolution_eq_lowerDegree hk (by simp),
      hP.derivativeNormalization hk, additiveConvolution_X_pow (hdeg k hk)]
  change basisTransformₗ P p = T p
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  simp only [map_sum, linearMap_C_mul]
  apply sum_congr rfl
  intro k hk
  rw [basisTransformₗ_apply, basisTransform_X_pow,
    hrow k (mem_range_succ_iff.mp hk)]

/-- The sequence map of an Appell family adds the root window of its top row
to the input interval, including lower-degree and constant inputs. -/
theorem IsAppellUpTo.basisTransform_Icc
    {N : ℕ} {P : ℕ → ℝ[X]} (hP : IsAppellUpTo N P)
    (hdeg : ∀ k ≤ N, (P k).natDegree = k) {L U A B : ℝ}
    (htop : IsRealRootedIn (Icc L U) (P N)) {p : ℝ[X]}
    (hpdeg : p.natDegree ≤ N) (hp : IsRealRootedIn (Icc A B) p) :
    IsRealRootedIn (Icc (A + L) (B + U)) (basisTransform P p) := by
  rw [hP.basisTransform_eq_finiteFreeAdditive (fun k hk => (hdeg k hk).le) hpdeg]
  exact hp.finiteFreeAdditiveConvolution_Icc_of_natDegree_le hpdeg (hdeg N le_rfl) htop

/-- The binomial convolution of finite Appell families has the weighted Minkowski
root window in every row, including the constant row. -/
theorem IsAppellUpTo.binomialConvolution_Icc
    {N : ℕ} {P Q : ℕ → ℝ[X]} (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q)
    (hPdeg : ∀ k ≤ N, (P k).natDegree = k)
    (hQdeg : ∀ k ≤ N, (Q k).natDegree = k)
    {a b L U V W : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hPN : IsRealRootedIn (Icc L U) (P N))
    (hQN : IsRealRootedIn (Icc V W) (Q N)) {n : ℕ} (hn : n ≤ N) :
    IsRealRootedIn (Icc (a * L + b * V) (a * U + b * W))
      (RealRooted.binomialConvolution P Q a b n) := by
  rw [hP.binomialConvolution_eq_finiteFreeAdditive hQ
    (fun k hk => (hPdeg k hk).le) (fun k hk => (hQdeg k hk).le) ha.ne' hb.ne' hab hn]
  have hpr := hP.isRealRootedIn_Icc (hPdeg N le_rfl) hPN hn
  have hqr := hQ.isRealRootedIn_Icc (hQdeg N le_rfl) hQN hn
  have hps : IsRealRootedIn (Icc (a * L) (a * U))
      (C (a ^ n) * (P n).comp (C a⁻¹ * X)) := by
    have h := hpr.comp_C_mul_X_add_C_Icc_of_pos 0 (inv_pos.mpr ha)
    simp only [map_zero, add_zero, sub_zero, div_inv_eq_mul] at h
    simpa only [mul_comm] using h.C_mul (pow_ne_zero n ha.ne')
  have hqs : IsRealRootedIn (Icc (b * V) (b * W))
      (C (b ^ n) * (Q n).comp (C b⁻¹ * X)) := by
    have h := hqr.comp_C_mul_X_add_C_Icc_of_pos 0 (inv_pos.mpr hb)
    simp only [map_zero, add_zero, sub_zero, div_inv_eq_mul] at h
    simpa only [mul_comm] using h.C_mul (pow_ne_zero n hb.ne')
  apply IsRealRootedIn.finiteFreeAdditiveConvolution_Icc ?_ ?_ hps hqs
  · rw [natDegree_C_mul (pow_ne_zero n ha.ne'), natDegree_comp,
      natDegree_C_mul (inv_ne_zero ha.ne'), natDegree_X, mul_one, hPdeg n hn]
  · rw [natDegree_C_mul (pow_ne_zero n hb.ne'), natDegree_comp,
      natDegree_C_mul (inv_ne_zero hb.ne'), natDegree_X, mul_one, hQdeg n hn]

/-- The Appell convolution sequence map adds its weighted row window to the
source interval. The constant-row normalization is the monic Appell convention. -/
theorem IsAppellUpTo.binomialConvolution_map_Icc
    {N : ℕ} {P Q : ℕ → ℝ[X]} (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q)
    (hP0 : P 0 = 1) (hQ0 : Q 0 = 1)
    (hPdeg : ∀ k ≤ N, (P k).natDegree = k)
    (hQdeg : ∀ k ≤ N, (Q k).natDegree = k)
    {a b L U V W A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hPN : IsRealRootedIn (Icc L U) (P N))
    (hQN : IsRealRootedIn (Icc V W) (Q N))
    {p : ℝ[X]} (hpdeg : p.natDegree ≤ N) (hp : IsRealRootedIn (Icc A B) p) :
    IsRealRootedIn (Icc (A + (a * L + b * V)) (B + (a * U + b * W)))
      (basisTransform (RealRooted.binomialConvolution P Q a b) p) := by
  have hR := hP.binomialConvolution hQ hab
  have hR0 : RealRooted.binomialConvolution P Q a b 0 = 1 := by
    rw [binomialConvolution_zero, hP0, hQ0, one_mul]
  apply hR.basisTransform_Icc ?_
    (hP.binomialConvolution_Icc hQ hPdeg hQdeg ha hb hab hPN hQN le_rfl) hpdeg hp
  intro k hk
  apply natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_binomialConvolution_le (fun j hj => (hPdeg j (hj.trans hk)).le)
      (fun j hj => (hQdeg j (hj.trans hk)).le))
  rw [hR.coeff hk le_rfl, Nat.sub_self, hR0]
  simp

end RealRooted
