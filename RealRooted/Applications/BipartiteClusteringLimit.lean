module

public import RealRooted.Applications.BipartiteClusteringMoments
public import RealRooted.Applications.BipartiteClusteringHermite
public import RealRooted.SimpleRoots.NegativeRootSigns
import RealRooted.Applications.BipartiteClusteringGaussian
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import RealRooted.Bezoutian.RootEvaluation
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges

/-!
# Hermite limits and eventual strict interlacing for bipartite block models

This file completes RealRooted issue #2683 (the theorem of #2646, comment 7304912667).
Let `B = ∑ b_{i,j} x^i y^j` with `B(x, 0) = 0` and support in `i + j ≤ d + 1`, let
`a = b_{d,1}`, `b = b_{d-1,2}` and `v = d² + 2b/a` (`blockVariance`). For the block rows
`P_{m,n} = blockRow B m n` we prove:

* `tendsto_coeff_scaledBlockRow`: `m^{n/2} P_{m,n}((-1 + z/√m)/(a m^d)) → Hₙ(z; v)`
  coefficientwise (only `a ≠ 0` is needed here);
* `eventually_hasSimpleNegativeRoots_blockRow`: for fixed `n` and large `m`, `P_{m,n}` has
  degree `n` and `n` simple negative roots;
* `tendsto_sortedRoot_blockRow`: the roots satisfy
  `ρ_{m,n,k} = -1/(a m^d) + h_{n,k}/(a m^{d+1/2}) + o(m^{-d-1/2})`;
* `eventually_strictInterlaces_blockRow_succ`, `..._succ_succ`, `..._succ_left`: eventually
  `P_{m,n}` strictly interlaces `P_{m,n+1}`, `P_{m+1,n+1}` and `P_{m+1,n}`.

The proof writes the exponential generating function as a truncated exponential
(`eval_blockRow`), rescales `x = s² + s u`, `y = s Y` with `s = √m` (`blockRescale_X_add`), and
observes that the rescaled row is a polynomial in `ε = 1/√m` (`scaledBlockRow_eq_map_limitKernel`),
so no negative powers of `ε` survive. At `ε = 0` the Gaussian contraction of
`BipartiteClusteringGaussian` gives the Hermite polynomial (`limitKernel_map_zero`). Simple roots
then follow from sign changes; the equal-degree comparison uses that consecutive scaled
coordinates differ by `-d/√m + o(1/√m)` (`tendsto_zcoord_succ_sub`).
-/

public section
noncomputable section
open Polynomial Filter Topology
namespace RealRooted.BipartiteClustering

/-- The degree-`N` truncation of the exponential series. -/
def truncExp {A : Type*} [Ring A] [Module ℚ A] (N : ℕ) (a : A) : A :=
  ∑ k ∈ Finset.range (N + 1), (k.factorial : ℚ)⁻¹ • a ^ k

/-- Ring homomorphisms commute with truncated exponentials. -/
theorem map_truncExp {A B F : Type*} [Ring A] [Module ℚ A] [Ring B] [Module ℚ B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (N : ℕ) (a : A) :
    f (truncExp N a) = truncExp N (f a) := by
  simp [truncExp, map_sum, map_rat_smul, map_pow]

section Truncation

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
private theorem coeff_eq_of_mk_eq {p q : A[X]} {n : ℕ}
    (h : Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ (n + 1)}) p =
      Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ (n + 1)}) q) {k : ℕ} (hk : k ≤ n) :
    p.coeff k = q.coeff k := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  rw [← sub_eq_zero, ← coeff_sub, hr, coeff_X_pow_mul', ite_eq_right (by lia)]

private theorem mk_truncExp {f : A[X]} (hf : X ∣ f) {n N : ℕ} (hN : n ≤ N) :
    Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ (n + 1)}) (truncExp N f) =
      IsNilpotent.exp (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ (n + 1)}) f) := by
  have hpow : (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ (n + 1)}) f) ^ (N + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow (X : A[X]) (by lia)).trans (pow_dvd_pow_of_dvd hf _)
  rw [IsNilpotent.exp_eq_sum hpow, map_truncExp, truncExp]

omit [Algebra ℚ A] in
private theorem isNilpotent_mk {f : A[X]} (hf : X ∣ f) (n : ℕ) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ (n + 1)}) f) :=
  ⟨n + 1, by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd hf _⟩

/-- Low coefficients of a truncated exponential do not depend on the truncation order. -/
theorem coeff_truncExp_eq {f : A[X]} (hf : X ∣ f) {n N N' : ℕ} (hN : n ≤ N) (hN' : n ≤ N') :
    (truncExp N f).coeff n = (truncExp N' f).coeff n :=
  coeff_eq_of_mk_eq (by rw [mk_truncExp hf hN, mk_truncExp hf hN']) le_rfl

/-- Truncated exponentials are multiplicative in every coefficient below the truncation. -/
theorem coeff_truncExp_add {f g : A[X]} (hf : X ∣ f) (hg : X ∣ g) {n N : ℕ} (hN : n ≤ N) :
    (truncExp N (f + g)).coeff n = (truncExp N f * truncExp N g).coeff n := by
  refine coeff_eq_of_mk_eq ?_ le_rfl
  rw [map_mul, mk_truncExp (dvd_add hf hg) hN, mk_truncExp hf hN, mk_truncExp hg hN, map_add,
    IsNilpotent.exp_add_of_commute (Commute.all _ _) (isNilpotent_mk hf n) (isNilpotent_mk hg n)]

private theorem derivative_truncExp (f : A[X]) (N : ℕ) :
    derivative (truncExp (N + 1) f) = derivative f * truncExp N f := by
  rw [truncExp, truncExp, map_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [map_rat_smul, derivative_pow, pow_zero, derivative_one, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : C ((k + 1 : ℕ) : A) * f ^ k * derivative f =
      ((k + 1 : ℕ) : ℚ) • (derivative f * f ^ k) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_natCast]
    ring
  rw [Nat.add_sub_cancel, h, smul_smul, mul_smul_comm, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

/-- The truncated exponential of `aY + sY²` has homogeneous Hermite coefficients. -/
theorem factorial_mul_coeff_truncExp (a s : A) (n : ℕ) :
    (n.factorial : A) * (truncExp n (C a * X + C s * X ^ 2)).coeff n =
      hermiteHomogeneous a s n := by
  set f : A[X] := C a * X + C s * X ^ 2
  have hf : X ∣ f := ⟨C a + C s * X, by ring⟩
  have hrec (k : ℕ) : (truncExp (k + 2) f).coeff (k + 2) * (k + 2) =
      a * (truncExp (k + 1) f).coeff (k + 1) + 2 * s * (truncExp k f).coeff k := by
    have h := congrArg (fun p : A[X] => p.coeff (k + 1)) (derivative_truncExp f (k + 1))
    have hd : derivative f = C a + C (2 * s) * X := by
      simp only [f, derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow, map_mul]
      norm_num
      ring
    simp only [coeff_derivative, hd, add_mul, coeff_add, coeff_C_mul, mul_assoc,
      coeff_X_mul] at h
    rw [coeff_truncExp_eq hf (N := k + 1) (N' := k) (by lia) le_rfl] at h
    push_cast at h
    linear_combination h
  induction n using Nat.twoStepInduction with
  | zero => simp [truncExp]
  | one => simp [truncExp, f, Finset.sum_range_succ, coeff_one]
  | more k ih ih' =>
    have h1 : ((k + 2).factorial : A) = (k + 2) * (k + 1).factorial := by
      push_cast [Nat.factorial_succ]
      ring
    have h2 : ((k + 1).factorial : A) = (k + 1) * k.factorial := by
      push_cast [Nat.factorial_succ]
      ring
    rw [hermiteHomogeneous_add_two, ← ih, ← ih', h1]
    push_cast
    linear_combination ((k + 1).factorial : A) * hrec k +
      2 * s * (truncExp k f).coeff k * h2

/-- Coefficients of the truncated exponential of the variable. -/
theorem coeff_truncExp_X {n i : ℕ} (hi : i ≤ n) :
    (truncExp n (X : A[X])).coeff i = algebraMap ℚ A (i.factorial : ℚ)⁻¹ := by
  simp only [truncExp, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp; lia)]
  simp [Algebra.algebraMap_eq_smul_one]

end Truncation

/-- A real scalar acting on a bivariate polynomial is a constant factor. -/
private theorem C_C_mul (c : ℝ) (p : ℝ[X][X]) : C (C c) * p = c • p := by
  ext i j
  simp [coeff_C_mul]

/-- Evaluating a block row is the falling-factorial functional of a truncated exponential. -/
theorem eval_blockRow (B : ℝ[X][X]) (m n : ℕ) (t : ℝ) :
    (blockRow B m n).eval t =
      bivariateFactorialFunctional m n (truncExp n (C (C t) * B)) := by
  simp only [blockRow, eval_finsetSum, eval_monomial, truncExp, map_sum, map_rat_smul,
    C_C_mul, smul_pow, map_smul, smul_eq_mul, Rat.smul_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- Extracting the right-vertex count with a truncated exponential. -/
theorem bivariateFactorialFunctional_eq_truncExp (m : ℝ) (n : ℕ) (G : ℝ[X][X]) :
    bivariateFactorialFunctional m n G =
      (n.factorial : ℝ) * factorialFunctional m ((truncExp n X * G).coeff n) := by
  rw [bivariateFactorialFunctional_eq_factorial_coeff, PowerSeries.coeff_mul, coeff_mul]
  congr 2
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; lia
  rw [PowerSeries.coeff_exp, coeff_coe, coeff_truncExp_X hp1, one_div]

/-- Exact exponential splitting for the right-vertex variable. -/
theorem bivariateFactorialFunctional_truncExp {B : ℝ[X][X]} (hB : B.coeff 0 = 0)
    (m : ℝ) (n : ℕ) (t : ℝ) :
    bivariateFactorialFunctional m n (truncExp n (C (C t) * B)) =
      (n.factorial : ℝ) * factorialFunctional m
        ((truncExp n (X + C (C t) * B)).coeff n) := by
  rw [bivariateFactorialFunctional_eq_truncExp, coeff_truncExp_add dvd_rfl
    (dvd_mul_of_dvd_right (X_dvd_iff.mpr hB) _) le_rfl]

/-- The substitution `x = s² + s u`, `y = s Y` of the bipartite block model. -/
def blockRescale (s : ℝ) : ℝ[X][X] →+* ℝ[X][X] :=
  (compRingHom (C (C s) * X)).comp (mapRingHom (compRingHom (C (s ^ 2) + C s * X)))

/-- Coefficients of the rescaled bivariate polynomial. -/
theorem coeff_blockRescale (s : ℝ) (G : ℝ[X][X]) (n : ℕ) :
    (blockRescale s G).coeff n = C (s ^ n) * (G.coeff n).comp (C (s ^ 2) + C s * X) := by
  simp [blockRescale, coeff_map]
  ring

/-- The falling-factorial functional in the centered square-root coordinate. -/
theorem factorialFunctional_sq_eq {s : ℝ} (hs : s ≠ 0) (g : ℝ[X]) :
    factorialFunctional (s ^ 2) g =
      centeredFactorialFunctional (s ^ 2) s (g.comp (C (s ^ 2) + C s * X)) := by
  have hX : (C (s ^ 2) + C s * X).comp (C s⁻¹ * (X - C (s ^ 2))) = X := by
    simp only [add_comp, C_comp, mul_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hs,
      C_1, one_mul]
    ring
  rw [centeredFactorialFunctional_apply, comp_assoc, hX, comp_X]

/-- The block polynomial with its leading piece `a x^d y` removed. -/
def blockRest (B : ℝ[X][X]) (d : ℕ) : ℝ[X][X] :=
  B - monomial 1 (monomial d ((B.coeff 1).coeff d))

/-- The non-leading pieces after the scaling `t = (-1 + zε) ε^{2d} / a`, `x = ε⁻²(1 + εu)`,
`y = ε⁻¹Y`, with the factor `(-1 + zε)/a` removed. -/
def scaledRest (B : ℝ[X][X]) (d : ℕ) {K : Type*} [CommRing K] [Algebra ℝ K] (ε : K) :
    K[X][X] :=
  (blockRest B d).sum fun j q => q.sum fun i c =>
    monomial j (C (algebraMap ℝ K c * ε ^ (2 * d - 2 * i - j)) * (1 + C ε * X) ^ i)

/-- The scaled exponent `Y + tB`, a polynomial in `z`, `ε`, `u`, `Y`. The leading piece
cancels the singular part of `e^Y`. -/
def blockExponent (B : ℝ[X][X]) (d : ℕ) {K : Type*} [CommRing K] [Algebra ℝ K] (z ε : K) :
    K[X][X] :=
  monomial 1 (C z * (1 + C ε * X) ^ d - X * ∑ i ∈ Finset.range d, (1 + C ε * X) ^ i) +
    C (C ((-1 + z * ε) * algebraMap ℝ K ((B.coeff 1).coeff d)⁻¹)) * scaledRest B d ε

private theorem blockRescale_monomial {s : ℝ} (hs : s ≠ 0) (j i : ℕ) (c : ℝ) :
    blockRescale s (monomial j (monomial i c)) =
      monomial j (C (c * s ^ (2 * i + j)) * (1 + C s⁻¹ * X) ^ i) := by
  have hA : C (s ^ 2) + C s * X = C (s ^ 2) * (1 + C s⁻¹ * X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, pow_two, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  simp only [blockRescale, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom,
    Polynomial.map_monomial, coe_compRingHom_apply, monomial_comp, hA, mul_pow, ← C_pow,
    ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
  rw [mul_comm, monomial_mul_C, ← mul_assoc, ← C_mul]
  congr 3
  ring

private theorem blockRescale_eq_sum {s : ℝ} (hs : s ≠ 0) (p : ℝ[X][X]) :
    blockRescale s p = p.sum fun j q => q.sum fun i c =>
      monomial j (C (c * s ^ (2 * i + j)) * (1 + C s⁻¹ * X) ^ i) := by
  conv_lhs => rw [← p.sum_monomial_eq]
  simp only [Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← (p.coeff j).sum_monomial_eq]
  simp only [Polynomial.sum_def, map_sum, blockRescale_monomial hs]

/-- Support facts for the non-leading pieces. -/
private theorem support_blockRest {B : ℝ[X][X]} {d : ℕ}
    (hB0 : B.coeff 0 = 0) (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    {i j : ℕ} (h : ((blockRest B d).coeff j).coeff i ≠ 0) :
    i + j ≤ d + 1 ∧ j ≠ 0 ∧ ¬(i = d ∧ j = 1) := by
  by_cases hij : i = d ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hij
    simp [blockRest] at h
  · have hb : (B.coeff j).coeff i ≠ 0 := by
      convert h using 1
      rcases eq_or_ne j 1 with rfl | hj
      · have hi : d ≠ i := fun h => hij ⟨h.symm, rfl⟩
        simp [blockRest, coeff_monomial, hi]
      · simp [blockRest, coeff_monomial, hj.symm]
    have hj : j ≠ 0 := by rintro rfl; simp [hB0] at hb
    exact ⟨hsupp i j hb, hj, hij⟩

/-- The substitution `x = s² + s u`, `y = sY`, `t = (-1 + z/s)/(a s^{2d})` turns
`y + tB` into the polynomial exponent `blockExponent` at `ε = 1/s`. -/
theorem blockRescale_X_add {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (ha : (B.coeff 1).coeff d ≠ 0) {s : ℝ} (hs : s ≠ 0) (z : ℝ) :
    blockRescale s (X + C (C ((-1 + z * s⁻¹) * s⁻¹ ^ (2 * d) * ((B.coeff 1).coeff d)⁻¹)) * B) =
      blockExponent B d z s⁻¹ := by
  set a := (B.coeff 1).coeff d
  set t := (-1 + z * s⁻¹) * s⁻¹ ^ (2 * d) * a⁻¹
  set y : ℝ[X] := 1 + C s⁻¹ * X
  have hB : B = monomial 1 (monomial d a) + blockRest B d := by simp [blockRest, a]
  have hCt : blockRescale s (C (C t)) = C (C t) := by simp [blockRescale]
  have hX : blockRescale s X = monomial 1 (C s) := by
    simp [blockRescale, C_mul_X_eq_monomial]
  have hlead : C s + C (t * (a * s ^ (2 * d + 1))) * y ^ d =
      C z * y ^ d - X * ∑ i ∈ Finset.range d, y ^ i := by
    have ht : t * (a * s ^ (2 * d + 1)) = z - s := by
      simp only [t, inv_pow]
      field_simp
      ring
    have hg := geom_sum_mul y d
    have hcs : C s * C s⁻¹ = (1 : ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
    rw [ht, map_sub]
    linear_combination (C s) * hg + (-(X * ∑ i ∈ Finset.range d, y ^ i)) * hcs
  have hrest : C (C t) * blockRescale s (blockRest B d) =
      C (C ((-1 + z * s⁻¹) * a⁻¹)) * scaledRest B d s⁻¹ := by
    rw [blockRescale_eq_sum hs, scaledRest]
    simp only [Polynomial.sum_def, Finset.mul_sum, C_mul_monomial, ← mul_assoc, ← C_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    have hle : 2 * i + j ≤ 2 * d := by
      have := support_blockRest hB0 hsupp (Polynomial.mem_support_iff.mp hi)
      lia
    have h1 : s⁻¹ ^ (2 * i + j) * s ^ (2 * i + j) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
    have hpow : s⁻¹ ^ (2 * d) = s⁻¹ ^ (2 * d - 2 * i - j) * s⁻¹ ^ (2 * i + j) := by
      rw [← pow_add]
      congr 1
      lia
    have key : t * ((blockRest B d).coeff j).coeff i * s ^ (2 * i + j) =
        (-1 + z * s⁻¹) * a⁻¹ * ((blockRest B d).coeff j).coeff i *
          s⁻¹ ^ (2 * d - 2 * i - j) := by
      simp only [t, hpow]
      linear_combination ((-1 + z * s⁻¹) * s⁻¹ ^ (2 * d - 2 * i - j) * a⁻¹ *
        ((blockRest B d).coeff j).coeff i) * h1
    rw [key, Algebra.algebraMap_self, RingHom.id_apply]
  conv_lhs => rw [hB]
  rw [mul_add, map_add, map_add, map_mul (blockRescale s), map_mul (blockRescale s), hCt, hX,
    blockRescale_monomial hs, hrest, C_mul_monomial, ← add_assoc, ← map_add, ← mul_assoc, ← C_mul,
    blockExponent]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 2

/-- The polynomial in `1/s` giving the `k`-th centered falling-factorial moment. -/
def centeredMomentPoly (k : ℕ) : ℝ[X] :=
  (exists_polynomial_centeredFactorialFunctional k).choose

/-- At zero reciprocal scale the centered moment is the Hermite moment. -/
theorem centeredMomentPoly_eval_zero (k : ℕ) :
    (centeredMomentPoly k).eval 0 = (hermiteReal k).eval 0 :=
  (exists_polynomial_centeredFactorialFunctional k).choose_spec.2.1

/-- The centered moments are the moment polynomials at the reciprocal scale. -/
theorem centeredFactorialFunctional_X_pow_eq {m s : ℝ} (hs : s ≠ 0) (hm : s ^ 2 = m)
    (k : ℕ) : centeredFactorialFunctional m s (X ^ k) = (centeredMomentPoly k).eval s⁻¹ :=
  (exists_polynomial_centeredFactorialFunctional k).choose_spec.2.2 m s hs hm

/-- The centered falling-factorial functional with a formal reciprocal scale `ε`. -/
def blockMomentFunctional {K : Type*} [CommRing K] [Algebra ℝ K] (ε : K) (w : K[X]) : K :=
  w.sum fun k c => c * aeval ε (centeredMomentPoly k)

section MomentFunctional

variable {K : Type*} [CommRing K] [Algebra ℝ K]

/-- The moment functional on a monomial. -/
@[simp] theorem blockMomentFunctional_monomial (ε : K) (k : ℕ) (c : K) :
    blockMomentFunctional ε (monomial k c) = c * aeval ε (centeredMomentPoly k) := by
  simp [blockMomentFunctional, sum_monomial_index]

/-- The moment functional is additive. -/
@[simp] theorem blockMomentFunctional_add (ε : K) (p q : K[X]) :
    blockMomentFunctional ε (p + q) = blockMomentFunctional ε p + blockMomentFunctional ε q :=
  sum_add_index _ _ _ (by simp) fun _ _ _ => by ring

/-- Constants factor out of the moment functional. -/
theorem blockMomentFunctional_C_mul (ε c : K) (w : K[X]) :
    blockMomentFunctional ε (C c * w) = c * blockMomentFunctional ε w := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial k b => simp [C_mul_monomial, mul_assoc]

/-- Algebra homomorphisms commute with the moment functional. -/
theorem map_blockMomentFunctional {K' : Type*} [CommRing K'] [Algebra ℝ K'] (f : K →ₐ[ℝ] K')
    (ε : K) (w : K[X]) :
    f (blockMomentFunctional ε w) = blockMomentFunctional (f ε) (w.map (f : K →+* K')) := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k b => simp [aeval_algHom_apply]

end MomentFunctional

/-- At a real scale the moment functional is the centered falling-factorial functional. -/
theorem centeredFactorialFunctional_eq_blockMomentFunctional {s : ℝ} (hs : s ≠ 0) (w : ℝ[X]) :
    centeredFactorialFunctional (s ^ 2) s w = blockMomentFunctional s⁻¹ w := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k b =>
    rw [centeredFactorialFunctional_monomial, centeredFactorialFunctional_X_pow_eq hs rfl,
      blockMomentFunctional_monomial, coe_aeval_eq_eval]

/-- At zero scale the moment functional is the Gaussian functional of parameter `-1/2`. -/
theorem blockMomentFunctional_zero (w : ℝ[X]) :
    blockMomentFunctional (0 : ℝ) w = (gaussianEval (-1 / 2) (w.map Complex.ofRealHom)).re := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k b =>
    rw [blockMomentFunctional_monomial, coe_aeval_eq_eval, centeredMomentPoly_eval_zero,
      Polynomial.map_monomial, gaussianEval_monomial, hermiteHomogeneous_zero_eq_hermiteReal]
    simp

/-- Algebra homomorphisms commute with the scaled exponent. -/
theorem map_blockExponent (B : ℝ[X][X]) (d : ℕ) {K K' : Type*} [CommRing K] [Algebra ℝ K]
    [CommRing K'] [Algebra ℝ K'] (f : K →ₐ[ℝ] K') (z ε : K) :
    (blockExponent B d z ε).map (mapRingHom (f : K →+* K')) =
      blockExponent B d (f z) (f ε) := by
  simp [blockExponent, scaledRest, Polynomial.sum_def, Polynomial.map_sum, Polynomial.map_pow]

/-- The kernel `F(z, ε)`, with outer variable `z` and coefficients polynomial in `ε`.
Its specializations give the scaled block rows and, at `ε = 0`, the Hermite limit. -/
def limitKernel (B : ℝ[X][X]) (d n : ℕ) : ℝ[X][X] :=
  (n.factorial : ℝ[X][X]) * blockMomentFunctional (C X : ℝ[X][X])
    ((truncExp n (blockExponent B d (X : ℝ[X][X]) (C X))).coeff n)

/-- Evaluating the kernel at real `z` and `ε`. -/
theorem eval_map_limitKernel (B : ℝ[X][X]) (d n : ℕ) (z ε : ℝ) :
    ((limitKernel B d n).map (evalRingHom ε)).eval z =
      (n.factorial : ℝ) * blockMomentFunctional ε
        ((truncExp n (blockExponent B d z ε)).coeff n) := by
  let f : ℝ[X][X] →ₐ[ℝ] ℝ := (aeval z).comp (mapAlgHom (aeval ε))
  have hf (F : ℝ[X][X]) : (F.map (evalRingHom ε)).eval z = f F := by
    simp [f, coe_aeval_eq_eval]
  rw [hf, limitKernel, map_mul, map_natCast, map_blockMomentFunctional, ← coe_mapRingHom,
    ← coeff_map, ← coe_mapRingHom, map_truncExp, coe_mapRingHom, map_blockExponent]
  congr <;> simp [f]

/-- The scaled block row `m^{n/2} P_{m,n}((-1 + z/√m)/(a m^d))`, as a polynomial in `z`.
Here `a = b_{d,1}` is the coefficient of `x^d y` in `B`. -/
def scaledBlockRow (B : ℝ[X][X]) (d m n : ℕ) : ℝ[X] :=
  C (√(m : ℝ) ^ n) * (blockRow B m n).comp
    (C (((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ))⁻¹) * X +
      C (-((B.coeff 1).coeff d * (m : ℝ) ^ d)⁻¹))

/-- **Exact Laurent cancellation.** For `m ≥ 1` the scaled row is the specialization of the
fixed kernel at `ε = 1/√m`; in particular it depends polynomially on `1/√m`. -/
theorem scaledBlockRow_eq_map_limitKernel {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (ha : (B.coeff 1).coeff d ≠ 0) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    scaledBlockRow B d m n = (limitKernel B d n).map (evalRingHom (√(m : ℝ))⁻¹) := by
  refine Polynomial.funext fun z => ?_
  rw [scaledBlockRow]
  set a := (B.coeff 1).coeff d
  set s := √(m : ℝ)
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hm2 : s ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hL (c : ℝ) (p : ℝ[X]) : centeredFactorialFunctional (s ^ 2) s (C c * p) =
      c * centeredFactorialFunctional (s ^ 2) s p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have ht : (a * (m : ℝ) ^ d * s)⁻¹ * z + -(a * (m : ℝ) ^ d)⁻¹ =
      (-1 + z * s⁻¹) * s⁻¹ ^ (2 * d) * a⁻¹ := by
    rw [← hm2, inv_pow]
    field_simp
    ring
  rw [eval_map_limitKernel, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C,
    eval_X, eval_C, ht, eval_blockRow, bivariateFactorialFunctional_truncExp hB0, ← hm2,
    factorialFunctional_sq_eq hs, ← blockRescale_X_add hB0 hsupp ha hs z, ← map_truncExp,
    coeff_blockRescale, ← centeredFactorialFunctional_eq_blockMomentFunctional hs, hL]
  ring

/-- At `ε = 0` only the piece `x^{d-1} y²` survives among the non-leading pieces. -/
theorem scaledRest_zero {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) :
    scaledRest B d (0 : ℝ) = monomial 2 (C ((B.coeff 2).coeff (d - 1))) := by
  have hb : (B.coeff 2).coeff (d - 1) = ((blockRest B d).coeff 2).coeff (d - 1) := by
    simp [blockRest, coeff_monomial]
  rw [hb, scaledRest, Polynomial.sum_def]
  simp only [map_zero, zero_mul, add_zero, one_pow, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [Finset.sum_eq_single 2]
  · rw [Polynomial.sum_def, Finset.sum_eq_single (d - 1)]
    · rw [show 2 * d - 2 * (d - 1) - 2 = 0 by lia, pow_zero, mul_one]
    · intro i hi hid
      have := support_blockRest hB0 hsupp (Polynomial.mem_support_iff.mp hi)
      rw [zero_pow (by lia), mul_zero, map_zero, monomial_zero_right]
    · intro hi
      rw [Polynomial.notMem_support_iff.mp hi, zero_mul, map_zero, monomial_zero_right]
  · intro j hj hj2
    refine Finset.sum_eq_zero fun i hi => ?_
    have := support_blockRest hB0 hsupp (Polynomial.mem_support_iff.mp hi)
    dsimp only
    rw [zero_pow (by lia), mul_zero, map_zero, monomial_zero_right]
  · intro hj
    simp [Polynomial.notMem_support_iff.mp hj]

/-- At `ε = 0` the exponent is `(z - d u) Y - (b/a) Y²`. -/
theorem blockExponent_zero {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (z : ℝ) :
    blockExponent B d z (0 : ℝ) = C (C z - C (d : ℝ) * X) * X +
      C (C (-((B.coeff 2).coeff (d - 1) / (B.coeff 1).coeff d))) * X ^ 2 := by
  rw [blockExponent, scaledRest_zero hB0 hsupp, ← C_mul_X_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp only [map_zero, zero_mul, add_zero, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← mul_assoc, ← C_mul, ← C_mul]
  congr 4
  · simp [mul_comm]
  · ring

/-- The limiting variance `v = d² + 2b/a`, where `a = b_{d,1}` and `b = b_{d-1,2}` are the
coefficients of `x^d y` and `x^{d-1} y²` in `B`. -/
def blockVariance (B : ℝ[X][X]) (d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 + 2 * (B.coeff 2).coeff (d - 1) / (B.coeff 1).coeff d

/-- The limiting variance is positive when `d ≥ 1`, `a > 0` and `b ≥ 0`. -/
theorem blockVariance_pos {B : ℝ[X][X]} {d : ℕ} (hd : d ≠ 0) (ha : 0 < (B.coeff 1).coeff d)
    (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) : 0 < blockVariance B d :=
  variance_pos hd ha hb

/-- **The Hermite kernel.** At `ε = 0` the kernel is `Hₙ(z; v)` with `v = d² + 2b/a`,
where `a = b_{d,1}` and `b = b_{d-1,2}`. -/
theorem limitKernel_map_zero {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (n : ℕ) :
    (limitKernel B d n).map (evalRingHom 0) =
      hermiteHomogeneous X (C (-blockVariance B d / 2)) n := by
  rw [blockVariance]
  refine Polynomial.funext fun z => ?_
  have hc := map_hermiteHomogeneous Complex.ofRealHom z
    (-((d : ℝ) ^ 2 + 2 * (B.coeff 2).coeff (d - 1) / (B.coeff 1).coeff d) / 2) n
  simp only [Complex.ofRealHom_eq_coe] at hc
  push_cast at hc
  rw [eval_map_limitKernel, blockExponent_zero hB0 hsupp, eval_hermiteHomogeneous,
    ← blockMomentFunctional_C_mul, map_natCast, factorial_mul_coeff_truncExp,
    blockMomentFunctional_zero, ← coe_mapRingHom, map_hermiteHomogeneous]
  simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X,
    Complex.ofRealHom_eq_coe]
  push_cast
  rw [← neg_div, gaussianEval_hermiteHomogeneous_variance, ← hc, Complex.ofReal_re]

/-- **Coefficientwise Hermite limit** (RealRooted #2683). For fixed `n`, the scaled rows
`m^{n/2} P_{m,n}((-1 + z/√m)/(a m^d))` converge coefficientwise to `Hₙ(z; d² + 2b/a)`. -/
theorem tendsto_coeff_scaledBlockRow {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (ha : (B.coeff 1).coeff d ≠ 0) (n k : ℕ) :
    Tendsto (fun m : ℕ => (scaledBlockRow B d m n).coeff k) atTop
      (𝓝 ((hermiteHomogeneous X (C (-blockVariance B d / 2)) n).coeff k)) := by
  have hε : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [← limitKernel_map_zero hB0 hsupp n, coeff_map]
  refine ((((limitKernel B d n).coeff k).continuous.tendsto 0).comp hε).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [scaledBlockRow_eq_map_limitKernel hB0 hsupp ha hm, coeff_map]
  rfl

/-! ### Roots of coefficientwise convergent polynomial families -/

section Perturbation

variable {ι : Type*} {l : Filter ι}

/-- Coefficientwise convergence with bounded degree gives convergence of values along
convergent arguments. -/
theorem tendsto_eval_of_tendsto_coeff {Q : ι → ℝ[X]} {H : ℝ[X]} {N : ℕ}
    (hdeg : ∀ m, (Q m).natDegree ≤ N)
    (hcoeff : ∀ k, Tendsto (fun m => (Q m).coeff k) l (𝓝 (H.coeff k)))
    {x : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun m => (Q m).eval (x m)) l (𝓝 (H.eval x₀)) := by
  set M := max N H.natDegree + 1
  rw [eval_eq_sum_range' (n := M) (by lia)]
  refine (tendsto_finsetSum _ fun k _ => (hcoeff k).mul (hx.pow k)).congr fun m => ?_
  rw [eval_eq_sum_range' (n := M) (by have := hdeg m; lia)]

/-- Perturbed polynomials have roots near every simple root of the limit. -/
theorem eventually_roots_near {Q : ι → ℝ[X]} {H : ℝ[X]} {n : ℕ}
    (hdeg : ∀ m, (Q m).natDegree ≤ n)
    (hcoeff : ∀ k, Tendsto (fun m => (Q m).coeff k) l (𝓝 (H.coeff k)))
    (hHn : H.coeff n ≠ 0) (h : Fin n → ℝ) (hh : StrictMono h) (hroot : ∀ i, H.IsRoot (h i))
    (hder : ∀ i, H.derivative.eval (h i) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in l, (Q m).natDegree = n ∧ ∃ r : Fin n → ℝ, StrictMono r ∧
      ∀ i, (Q m).IsRoot (r i) ∧ |r i - h i| < δ := by
  have hsign (i : Fin n) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      H.eval (h i - t) * H.eval (h i + t) < 0 := by
    set D := H.derivative.eval (h i)
    have hD := ((H.hasDerivAt (h i)).tendsto_slope_zero.const_mul D).eventually
      (lt_mem_nhds (mul_self_pos.mpr (hder i)))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hD)
    filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
    have h1 := hball (by simpa [abs_of_pos ht.1] using ht.2) (ht.1.ne' : t ≠ 0)
    have h2 := hball (y := -t) (by simpa [abs_of_pos ht.1] using ht.2)
      (neg_ne_zero.mpr ht.1.ne')
    simp only [(hroot i).eq_zero, sub_zero, smul_eq_mul] at h1 h2
    rw [← sub_eq_add_neg] at h2
    rw [mul_left_comm] at h1 h2
    have hp : 0 < D * H.eval (h i + t) := (pos_iff_pos_of_mul_pos h1).mp (inv_pos.mpr ht.1)
    have hn : D * H.eval (h i - t) < 0 :=
      neg_of_mul_pos_right h2 (inv_nonpos.mpr (neg_nonpos.mpr ht.1.le))
    nlinarith [mul_neg_of_pos_of_neg hp hn, mul_self_pos.mpr (hder i)]
  have hsep (i j : Fin n) : ∀ᶠ t in 𝓝[>] (0 : ℝ), i < j → h i + t < h j - t := by
    by_cases hij : i < j
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr (hh hij)))] with t ht _
      linarith [ht.2]
    · exact Eventually.of_forall fun _ h => absurd h hij
  obtain ⟨t, ⟨ht0, htδ⟩, hsep', hsign'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ)
    ((eventually_all.2 fun i => eventually_all.2 (hsep i)).and (eventually_all.2 hsign))).exists
  have hQsign (i : Fin n) : ∀ᶠ m in l, (Q m).eval (h i - t) * (Q m).eval (h i + t) < 0 :=
    ((tendsto_eval_of_tendsto_coeff hdeg hcoeff tendsto_const_nhds).mul
      (tendsto_eval_of_tendsto_coeff hdeg hcoeff tendsto_const_nhds)).eventually
      (gt_mem_nhds (hsign' i))
  filter_upwards [(hcoeff n).eventually_ne hHn, eventually_all.2 hQsign] with m hm hQ
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (hdeg m) hm, ?_⟩
  choose r hr using fun i =>
    exists_isRoot_Ioo_of_eval_mul_neg (by linarith : h i - t < h i + t) (hQ i)
  refine ⟨r, fun i j hij => ?_, fun i => ⟨(hr i).2, ?_⟩⟩
  · linarith [(hr i).1.2, (hr j).1.1, hsep' i j hij]
  · rw [abs_sub_lt_iff]
    constructor <;> linarith [(hr i).1.1, (hr i).1.2]

/-- First-order expansion along coefficientwise convergent families: differences of values
scaled by `c` converge to the derivative times the limiting scaled increment. -/
theorem tendsto_eval_sub_mul {Q : ι → ℝ[X]} {H : ℝ[X]} {N : ℕ}
    (hdeg : ∀ m, (Q m).natDegree ≤ N)
    (hcoeff : ∀ k, Tendsto (fun m => (Q m).coeff k) l (𝓝 (H.coeff k)))
    {x y c : ι → ℝ} {x₀ c₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 x₀))
    (hc : Tendsto (fun m => (x m - y m) * c m) l (𝓝 c₀)) :
    Tendsto (fun m => ((Q m).eval (x m) - (Q m).eval (y m)) * c m) l
      (𝓝 (c₀ * H.derivative.eval x₀)) := by
  set M := max N H.natDegree + 1
  have hD : Tendsto (fun m => ∑ k ∈ Finset.range M, (Q m).coeff k *
      ∑ i ∈ Finset.range k, x m ^ i * y m ^ (k - 1 - i)) l
      (𝓝 (H.derivative.eval x₀)) := by
    have he : H.derivative.eval x₀ = ∑ k ∈ Finset.range M, H.coeff k *
        ∑ i ∈ Finset.range k, x₀ ^ i * x₀ ^ (k - 1 - i) := by
      rw [derivative_eval, sum_over_range' _ (fun _ => by simp) M (by lia)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun i hi => (pow_add x₀ i (k - 1 - i)).symm.trans
        (by rw [show i + (k - 1 - i) = k - 1 by have := Finset.mem_range.mp hi; lia])]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [he]
    exact tendsto_finsetSum _ fun k _ => (hcoeff k).mul
      (tendsto_finsetSum _ fun i _ => (hx.pow i).mul (hy.pow _))
  rw [mul_comm c₀]
  refine (hD.mul hc).congr fun m => ?_
  rw [← mul_assoc, Finset.sum_mul, eval_eq_sum_range' (n := M) (by have := hdeg m; lia),
    eval_eq_sum_range' (n := M) (by have := hdeg m; lia), ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, geom_sum₂_mul]
  ring

end Perturbation

/-! ### Sign patterns of the Hermite limits -/

private theorem sign_prod_sub {κ : Type*} (s : Finset κ) (g : κ → ℝ) {x : ℝ}
    (hx : ∀ j ∈ s, x ≠ g j) :
    0 < (-1 : ℝ) ^ (s.filter fun j => x < g j).card * ∏ j ∈ s, (x - g j) := by
  rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j hj => ?_
  rcases lt_or_gt_of_ne (hx j hj) with h | h
  · simp only [h, ite_true, pow_one, neg_one_mul, neg_sub]
    linarith
  · simp [not_lt.mpr h.le, sub_pos.mpr h]

private theorem sort_roots_eq {p : ℝ[X]} {n : ℕ} {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    (hlp : (l : Multiset ℝ) = p.roots) (hp : p ≠ 0) (hdeg : p.natDegree = n) (r : Fin n → ℝ)
    (hr : StrictMono r) (hrr : ∀ i, p.IsRoot (r i)) : l = List.map r (List.finRange n) := by
  rw [← Polynomial.roots_sort_eq_of_isRoot hp hdeg r hrr hr, ← hlp, Multiset.coe_sort,
    List.mergeSort_eq_self]
  simpa using hl

/-- Strict differ-by-one interlacing in indexed form. -/
private theorem lt_of_interlaces {f g : ℝ[X]} {n : ℕ} (hfg : Interlaces f g)
    (hno : ∀ x, ¬(f.IsRoot x ∧ g.IsRoot x)) (hf : f.natDegree = n) (r : Fin n → ℝ)
    (hr : StrictMono r) (hrr : ∀ i, f.IsRoot (r i)) (q : Fin (n + 1) → ℝ) (hq : StrictMono q)
    (hqr : ∀ i, g.IsRoot (q i)) (i : Fin n) : q i.castSucc < r i ∧ r i < q i.succ := by
  obtain ⟨⟨hg0, -⟩, ⟨hf0, -⟩, hdeg, rs, ss, hrs, hss, hrs_eq, hss_eq, hli⟩ := hfg
  have hrs' := sort_roots_eq hrs hrs_eq hg0 (by lia) q hq hqr
  have hss' := sort_roots_eq hss hss_eq hf0 hf r hr hrr
  obtain ⟨h1, h2⟩ := listInterlaces_getD_bounds ss rs hli (by simp [hrs', hss'])
  have a := h1 i (by simp [hss'])
  have b := h2 i (by simp [hss'])
  simp only [hrs', List.getD_eq_getElem?_getD, List.length_map, List.length_finRange,
    Order.lt_add_one_iff, Fin.is_le', getElem?_pos, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Option.getD_some, hss', Fin.is_lt, Fin.eta, Order.add_one_le_iff] at a b
  refine ⟨lt_of_le_of_ne a fun h => hno (r i) ⟨hrr i, ?_⟩,
    lt_of_le_of_ne b fun h => hno (r i) ⟨hrr i, ?_⟩⟩
  · convert hqr i.castSucc using 1
    exact h.symm
  · convert hqr i.succ using 1

private theorem hermite_prod {v : ℝ} (hv : 0 < v) {n : ℕ} (h : Fin n → ℝ) (hh : StrictMono h)
    (hroot : ∀ i, (hermiteHomogeneous X (C (-v / 2)) n).IsRoot (h i)) :
    hermiteHomogeneous X (C (-v / 2)) n = C 1 * ∏ j, (X - C (h j)) := by
  have hm := hermiteHomogeneous_isMonicOfDegree v n
  conv_lhs => rw [Polynomial.splits_eq_C_mul_prod (hermiteHomogeneous_isSimpleRealRooted hv n).1
    hm.natDegree_eq h hroot hh.injective, hm.monic.leadingCoeff]

/-- Every positive-variance Hermite polynomial has an increasing list of its `n` roots. -/
theorem exists_hermiteHomogeneous_roots {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∃ h : Fin n → ℝ, StrictMono h ∧ ∀ i, (hermiteHomogeneous X (C (-v / 2)) n).IsRoot (h i) :=
  have hs := hermiteHomogeneous_isSimpleRealRooted hv n
  Polynomial.exists_strictMono_roots hs.2.1 (hermiteHomogeneous_isMonicOfDegree v n).natDegree_eq
    hs.2.2.roots_nodup

/-- The next Hermite polynomial alternates in sign at the ordered roots. -/
theorem hermiteHomogeneous_succ_sign {v : ℝ} (hv : 0 < v) {n : ℕ} (h : Fin n → ℝ)
    (hh : StrictMono h) (hroot : ∀ i, (hermiteHomogeneous X (C (-v / 2)) n).IsRoot (h i))
    (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - i) * (hermiteHomogeneous X (C (-v / 2)) (n + 1)).eval (h i) := by
  obtain ⟨q, hq, hqr⟩ := exists_hermiteHomogeneous_roots hv (n + 1)
  have hint := hermiteHomogeneous_interlaces hv n
  have hlt := lt_of_interlaces hint.1 hint.2 (hermiteHomogeneous_isMonicOfDegree v n).natDegree_eq
    h hh hroot q hq hqr i
  have hfilter : (Finset.univ.filter fun j => h i < q j) = Finset.Ioi i.castSucc := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · intro hj
      by_contra hle
      have := hq.monotone (not_lt.mp hle)
      linarith [hlt.1]
    · intro hj
      linarith [hq.monotone (Fin.castSucc_lt_iff_succ_le.mp hj), hlt.2]
  have hsign := sign_prod_sub Finset.univ q (x := h i) fun j _ hj =>
    hint.2 (h i) ⟨hroot i, hj ▸ hqr j⟩
  rw [hfilter, Fin.card_Ioi, Fin.val_castSucc, Nat.add_sub_cancel] at hsign
  rw [hermite_prod hv q hq hqr]
  simpa [eval_prod] using hsign

/-- The derivative of a Hermite polynomial alternates in sign at its ordered roots. -/
theorem hermiteHomogeneous_derivative_sign {v : ℝ} (hv : 0 < v) {n : ℕ} (h : Fin n → ℝ)
    (hh : StrictMono h) (hroot : ∀ i, (hermiteHomogeneous X (C (-v / 2)) n).IsRoot (h i))
    (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - i) *
      (hermiteHomogeneous X (C (-v / 2)) n).derivative.eval (h i) := by
  have hfilter : ((Finset.univ.erase i).filter fun j => h i < h j) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
      hh.lt_iff_lt]
    exact ⟨fun hj => hj.2, fun hj => ⟨hj.ne', hj⟩⟩
  have hsign := sign_prod_sub (Finset.univ.erase i) h (x := h i) fun j hj hij =>
    (Finset.mem_erase.mp hj).1 (hh.injective hij).symm
  rw [hfilter, Fin.card_Ioi] at hsign
  rw [hermite_prod hv h hh hroot, Polynomial.eval_derivative_C_mul_prod_X_sub_C_univ_at_root,
    one_mul]
  exact hsign

/-! ### Comparing the coordinates of consecutive left-vertex counts -/

private theorem zcoord_succ_identity {m : ℝ} (hm : 0 < m) (a t : ℝ) (d : ℕ) :
    √m * (√(m + 1) * (1 + a * (m + 1) ^ d * t) - √m * (1 + a * m ^ d * t)) =
      1 / (√(m + 1) / √m + 1) + a * m ^ d * t * (1 / (√(m + 1) / √m + 1) +
        √(m + 1) / √m * ∑ i ∈ Finset.range d, ((m + 1) / m) ^ i) := by
  have hs : 0 < √m := Real.sqrt_pos.mpr hm
  have hs' : 0 < √(m + 1) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : √m * √m = m := Real.mul_self_sqrt hm.le
  have hs'2 : √(m + 1) * √(m + 1) = m + 1 := Real.mul_self_sqrt (by linarith)
  have hA : 1 / (√(m + 1) / √m + 1) = √m * √(m + 1) - m := by
    rw [div_add_one hs.ne', one_div_div, div_eq_iff (by positivity)]
    linear_combination (-√m) * hs'2 + (-√(m + 1)) * hs2
  have hρ : (m + 1) ^ d = ((m + 1) / m) ^ d * m ^ d := by
    rw [← mul_pow, div_mul_cancel₀ _ hm.ne']
  have hg := geom_sum_mul ((m + 1) / m) d
  have hm1 : (m + 1) / m - 1 = 1 / m := by field_simp; ring
  rw [hm1] at hg
  set S := ∑ i ∈ Finset.range d, ((m + 1) / m) ^ i
  have hS : ((m + 1) / m) ^ d = 1 + S / m := by linear_combination -hg
  rw [hA, hρ, hS]
  field_simp
  linear_combination (a * m ^ d * t * S * √(m + 1) - a * m ^ d * t * m * √m - √m * m) * hs2

private theorem tendsto_sqrt_succ_div_sqrt :
    Tendsto (fun m : ℕ => √((m : ℝ) + 1) / √(m : ℝ)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h1
  have h := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.sqrt_div (by positivity), add_div, div_self hm'.ne']
  rfl

/-- In the `z`-coordinate of `m`, the `z`-coordinate of `m + 1` is shifted by `-d/√m`
to first order, uniformly along convergent sequences. -/
theorem tendsto_zcoord_succ_sub {a : ℝ} {d : ℕ} {t : ℕ → ℝ} {z₀ : ℝ}
    (ht : Tendsto (fun m : ℕ => √(m : ℝ) * (1 + a * (m : ℝ) ^ d * t m)) atTop (𝓝 z₀)) :
    Tendsto (fun m : ℕ => √(m : ℝ) * (√((m : ℝ) + 1) * (1 + a * ((m : ℝ) + 1) ^ d * t m) -
      √(m : ℝ) * (1 + a * (m : ℝ) ^ d * t m))) atTop (𝓝 (-(d : ℝ))) := by
  have hinv : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun m : ℕ => a * (m : ℝ) ^ d * t m) atTop (𝓝 (-1)) := by
    have h := (ht.mul hinv).sub_const 1
    rw [mul_zero, zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm)
    field_simp
    ring
  have hρ : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / m) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [add_div, div_self hm']
  have hq := tendsto_sqrt_succ_div_sqrt
  have hA : Tendsto (fun m : ℕ => 1 / (√((m : ℝ) + 1) / √(m : ℝ) + 1)) atTop
      (𝓝 (1 / (1 + 1))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div (hq.add_const 1) (by norm_num)
  have hS : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range d, (((m : ℝ) + 1) / m) ^ i) atTop
      (𝓝 (d : ℝ)) := by
    simpa using tendsto_finsetSum (Finset.range d) fun i _ => hρ.pow i
  have hlim := hA.add (hu.mul (hA.add (hq.mul hS)))
  rw [show (1 / (1 + 1) : ℝ) + -1 * (1 / (1 + 1) + 1 * d) = -d by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (zcoord_succ_identity (by exact_mod_cast hm) a (t m) d).symm

/-! ### Eventual roots of the block rows -/

/-- The `i`-th smallest root of `p`, listed with multiplicity, and `0` past the last root. -/
def sortedRoot (p : ℝ[X]) (i : ℕ) : ℝ :=
  (p.roots.sort (· ≤ ·)).getD i 0

/-- An increasing list of all roots is the sorted root list. -/
theorem sortedRoot_eq {p : ℝ[X]} {n : ℕ} (hp : p ≠ 0) (hdeg : p.natDegree = n) (r : Fin n → ℝ)
    (hr : StrictMono r) (hrr : ∀ i, p.IsRoot (r i)) (i : Fin n) : sortedRoot p i = r i := by
  rw [sortedRoot, Polynomial.roots_sort_eq_of_isRoot hp hdeg r hrr hr]
  simp [List.getD_eq_getElem?_getD]

private theorem hasSimpleNegativeRoots_of_fin {P : ℝ[X]} {n : ℕ} (hlc : 0 < P.leadingCoeff)
    (hdeg : P.natDegree = n) (r : Fin n → ℝ) (hr : StrictMono r)
    (hroot : ∀ i, r i < 0 ∧ P.eval (r i) = 0) : HasSimpleNegativeRoots P := by
  subst hdeg
  exact ⟨hlc, r, hr, hroot⟩

/-- A block row in the scaled coordinate `z = √m (1 + a m^d t)`. -/
theorem eval_blockRow_eq_scaled (B : ℝ[X][X]) (d : ℕ) {m : ℕ} (hm : m ≠ 0)
    (ha : (B.coeff 1).coeff d ≠ 0) (n : ℕ) (t : ℝ) :
    (blockRow B m n).eval t = (√(m : ℝ) ^ n)⁻¹ *
      (scaledBlockRow B d m n).eval (√(m : ℝ) * (1 + (B.coeff 1).coeff d * (m : ℝ) ^ d * t)) := by
  have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hmd : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  rw [scaledBlockRow, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C,
    inv_mul_cancel_left₀ (pow_ne_zero _ hs)]
  congr 1
  field_simp
  ring

private theorem natDegree_scaledBlockRow (B : ℝ[X][X]) (d : ℕ) {m : ℕ} (hm : m ≠ 0)
    (ha : (B.coeff 1).coeff d ≠ 0) (n : ℕ) :
    (scaledBlockRow B d m n).natDegree = (blockRow B m n).natDegree := by
  have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hmd : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  rw [scaledBlockRow, natDegree_C_mul (pow_ne_zero _ hs), natDegree_comp,
    natDegree_linear (by positivity), mul_one]

private theorem natDegree_scaledBlockRow_le (B : ℝ[X][X]) (d m n : ℕ) :
    (scaledBlockRow B d m n).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
    (by nlinarith [natDegree_blockRow_le B m n, natDegree_linear_le (a :=
      ((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ))⁻¹) (b := -((B.coeff 1).coeff d *
        (m : ℝ) ^ d)⁻¹)]))

/-- **Pointwise Hermite limit.** The scaled rows converge to `Hₙ(z; v)` at every point. -/
theorem tendsto_eval_scaledBlockRow {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (ha : (B.coeff 1).coeff d ≠ 0)
    (n : ℕ) (z : ℝ) :
    Tendsto (fun m : ℕ => (scaledBlockRow B d m n).eval z) atTop
      (𝓝 ((hermiteHomogeneous X (C (-blockVariance B d / 2)) n).eval z)) :=
  tendsto_eval_of_tendsto_coeff (natDegree_scaledBlockRow_le B d · n)
    (tendsto_coeff_scaledBlockRow hB0 hsupp ha n) tendsto_const_nhds

private theorem coeff_scaledBlockRow_natDegree (B : ℝ[X][X]) (d : ℕ) {m : ℕ} (hm : m ≠ 0)
    (ha : (B.coeff 1).coeff d ≠ 0) {n : ℕ} (hdeg : (blockRow B m n).natDegree = n) :
    (scaledBlockRow B d m n).coeff n = √(m : ℝ) ^ n * ((blockRow B m n).leadingCoeff *
      ((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ))⁻¹ ^ n) := by
  have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hmd : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  have hlin : (C (((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ))⁻¹) * X +
      C (-((B.coeff 1).coeff d * (m : ℝ) ^ d)⁻¹)).natDegree = 1 :=
    natDegree_linear (by positivity)
  rw [scaledBlockRow, coeff_C_mul]
  congr 1
  have hc : ((blockRow B m n).comp (C (((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ))⁻¹) * X +
      C (-((B.coeff 1).coeff d * (m : ℝ) ^ d)⁻¹))).coeff n =
      ((blockRow B m n).comp (C (((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ))⁻¹) * X +
      C (-((B.coeff 1).coeff d * (m : ℝ) ^ d)⁻¹))).leadingCoeff := by
    rw [leadingCoeff, natDegree_comp, hlin, mul_one, hdeg]
  rw [hc, leadingCoeff_comp (by rw [hlin]; exact one_ne_zero),
    leadingCoeff_linear (by positivity), hdeg]

private theorem eventually_blockRow_roots {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (ha : 0 < (B.coeff 1).coeff d) (hv : 0 < blockVariance B d) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, HasSimpleNegativeRoots (blockRow B m n) ∧
      (blockRow B m n).natDegree = n ∧ ∀ i : Fin n,
        |√(m : ℝ) * (1 + (B.coeff 1).coeff d * (m : ℝ) ^ d * sortedRoot (blockRow B m n) i) -
          sortedRoot (hermiteHomogeneous X (C (-blockVariance B d / 2)) n) i| < δ := by
  set a := (B.coeff 1).coeff d
  obtain ⟨h, hh, hroot⟩ := exists_hermiteHomogeneous_roots hv n
  have hHs := hermiteHomogeneous_isSimpleRealRooted hv n
  have hHm := hermiteHomogeneous_isMonicOfDegree (blockVariance B d) n
  have hHn : (hermiteHomogeneous X (C (-blockVariance B d / 2)) n).coeff n = 1 := by
    have := hHm.monic.leadingCoeff
    rwa [leadingCoeff, hHm.natDegree_eq] at this
  have hcoeff := tendsto_coeff_scaledBlockRow hB0 hsupp ha.ne' n
  have hroots := eventually_roots_near (natDegree_scaledBlockRow_le B d · n) hcoeff
    (by rw [hHn]; exact one_ne_zero) h hh hroot
    (fun i => hHs.2.2.eval_derivative_ne_zero (hroot i)) hδ
  have hlc := (hcoeff n).eventually (lt_mem_nhds (by rw [hHn]; exact one_pos))
  have hbig : ∀ᶠ m : ℕ in atTop, ∀ i, h i + δ < √(m : ℝ) := eventually_all.2 fun i =>
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  filter_upwards [hroots, hlc, hbig, eventually_ne_atTop 0] with m ⟨hQdeg, r, hr, hrr⟩ hQlc hbig hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmd : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  set β := (a * (m : ℝ) ^ d * √(m : ℝ))⁻¹
  set α := -(a * (m : ℝ) ^ d)⁻¹
  have hβ : 0 < β := by positivity
  have hPdeg : (blockRow B m n).natDegree = n :=
    (natDegree_scaledBlockRow B d hm ha.ne' n).symm.trans hQdeg
  have hz (x : ℝ) : √(m : ℝ) * (1 + a * (m : ℝ) ^ d * (β * x + α)) = x := by
    simp only [β, α]
    field_simp
    ring
  have hρroot (i : Fin n) : (blockRow B m n).IsRoot (β * r i + α) := by
    rw [IsRoot.def, eval_blockRow_eq_scaled B d hm ha.ne', hz, (hrr i).1.eq_zero, mul_zero]
  have hρmono : StrictMono fun i => β * r i + α := fun i j hij => by
    simpa using mul_lt_mul_of_pos_left (hr hij) hβ
  have hρneg (i : Fin n) : β * r i + α < 0 := by
    have hri : r i < √(m : ℝ) := by linarith [(abs_lt.mp (hrr i).2).2, hbig i]
    have : β * r i + α = (a * (m : ℝ) ^ d)⁻¹ * (r i / √(m : ℝ) - 1) := by
      simp only [β, α]
      field_simp
      ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) (by rw [sub_neg, div_lt_one hs]; exact hri)
  have hlcP : 0 < (blockRow B m n).leadingCoeff := by
    rw [coeff_scaledBlockRow_natDegree B d hm ha.ne' hPdeg] at hQlc
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hQlc (by positivity)) (by positivity)
  refine ⟨hasSimpleNegativeRoots_of_fin hlcP hPdeg _ hρmono fun i => ⟨hρneg i, hρroot i⟩,
    hPdeg, fun i => ?_⟩
  rw [sortedRoot_eq (blockRow_ne_zero B m n) hPdeg _ hρmono hρroot i,
    sortedRoot_eq hHs.1 hHm.natDegree_eq h hh hroot i, hz]
  exact (hrr i).2

/-- **Eventual simple negative roots** (RealRooted #2683). For fixed `n` and all sufficiently
large `m`, the row `P_{m,n}` has degree `n`, positive leading coefficient and `n` simple
negative roots. -/
theorem eventually_hasSimpleNegativeRoots_blockRow {B : ℝ[X][X]} {d : ℕ}
    (hB0 : B.coeff 0 = 0) (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (hd : d ≠ 0) (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, HasSimpleNegativeRoots (blockRow B m n) ∧
      (blockRow B m n).natDegree = n :=
  (eventually_blockRow_roots hB0 hsupp ha (blockVariance_pos hd ha hb) n one_pos).mono
    fun _ h => ⟨h.1, h.2.1⟩

/-- **Root asymptotics** (RealRooted #2683). The `k`-th root of `P_{m,n}` satisfies
`ρ_{m,n,k} = -1/(a m^d) + h_{n,k}/(a m^{d+1/2}) + o(m^{-d-1/2})`, where `h_{n,k}` is the `k`-th
root of `Hₙ(z; v)`: in the scaled coordinate the roots converge to the Hermite roots. -/
theorem tendsto_sortedRoot_blockRow {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (hd : d ≠ 0)
    (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) (i : Fin n) :
    Tendsto (fun m : ℕ => √(m : ℝ) *
        (1 + (B.coeff 1).coeff d * (m : ℝ) ^ d * sortedRoot (blockRow B m n) i)) atTop
      (𝓝 (sortedRoot (hermiteHomogeneous X (C (-blockVariance B d / 2)) n) i)) :=
  Metric.tendsto_nhds.mpr fun _ hδ =>
    (eventually_blockRow_roots hB0 hsupp ha (blockVariance_pos hd ha hb) n hδ).mono
      fun _ h => by rw [Real.dist_eq]; exact h.2.2 i

private theorem strictInterlaces_of_signs {f g : ℝ[X]} {n : ℕ} (hf : HasSimpleNegativeRoots f)
    (hfdeg : f.natDegree = n) (hglc : 0 < g.leadingCoeff) (hg0 : 0 < g.eval 0)
    (hdeg : g.natDegree = n + 1 ∨ g.natDegree = n)
    (hs : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - i) * g.eval (sortedRoot f i)) :
    StrictInterlaces f g := by
  subst hfdeg
  refine (strictInterlaces_and_simpleNeg_of_root_signs hf hglc hg0 hdeg
    fun rf hrf hroot i => ?_).2
  rw [← sortedRoot_eq hf.isRealRooted.1 rfl rf hrf hroot i]
  exact hs i

private theorem eval_zero_blockRow (B : ℝ[X][X]) (m n : ℕ) : 0 < (blockRow B m n).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_blockRow]
  exact one_pos

private theorem isRoot_sortedRoot {f : ℝ[X]} {n : ℕ} (hf : HasSimpleNegativeRoots f)
    (hfdeg : f.natDegree = n) (i : Fin n) : f.IsRoot (sortedRoot f i) := by
  subst hfdeg
  obtain ⟨-, rf, hrf, hroot⟩ := id hf
  rw [sortedRoot_eq hf.isRealRooted.1 rfl rf hrf (fun j => (hroot j).2) i]
  exact (hroot i).2

/-- **Strict interlacing in the number of right vertices** (RealRooted #2683). Eventually
`P_{m,n}` strictly interlaces `P_{m,n+1}`. -/
theorem eventually_strictInterlaces_blockRow_succ {B : ℝ[X][X]} {d : ℕ}
    (hB0 : B.coeff 0 = 0) (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (hd : d ≠ 0) (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, StrictInterlaces (blockRow B m n) (blockRow B m (n + 1)) := by
  have hv := blockVariance_pos hd ha hb
  obtain ⟨h, hh, hroot⟩ := exists_hermiteHomogeneous_roots hv n
  have hHs := hermiteHomogeneous_isSimpleRealRooted hv n
  have hHm := hermiteHomogeneous_isMonicOfDegree (blockVariance B d) n
  have hsig (i : Fin n) : ∀ᶠ m : ℕ in atTop, 0 < (-1 : ℝ) ^ (n - i) *
      (scaledBlockRow B d m (n + 1)).eval (√(m : ℝ) *
        (1 + (B.coeff 1).coeff d * (m : ℝ) ^ d * sortedRoot (blockRow B m n) i)) := by
    have hx := tendsto_sortedRoot_blockRow hB0 hsupp hd ha hb n i
    rw [sortedRoot_eq hHs.1 hHm.natDegree_eq h hh hroot i] at hx
    exact ((tendsto_eval_of_tendsto_coeff (natDegree_scaledBlockRow_le B d · (n + 1))
      (tendsto_coeff_scaledBlockRow hB0 hsupp ha.ne' (n + 1)) hx).const_mul _).eventually
      (lt_mem_nhds (hermiteHomogeneous_succ_sign hv h hh hroot i))
  filter_upwards [eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb n,
    eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb (n + 1),
    eventually_all.2 hsig, eventually_ne_atTop 0] with m ⟨hf, hfdeg⟩ ⟨hg, hgdeg⟩ hsig hm
  refine strictInterlaces_of_signs hf hfdeg hg.1 (eval_zero_blockRow B m _) (Or.inl hgdeg)
    fun i => ?_
  rw [eval_blockRow_eq_scaled B d hm ha.ne', mul_left_comm]
  exact mul_pos (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)) (hsig i)

private theorem tendsto_zcoord_succ {B : ℝ[X][X]} {d : ℕ} {t : ℕ → ℝ} {z₀ : ℝ}
    (ht : Tendsto (fun m : ℕ => √(m : ℝ) * (1 + (B.coeff 1).coeff d * (m : ℝ) ^ d * t m))
      atTop (𝓝 z₀)) :
    Tendsto (fun m : ℕ => √((m + 1 : ℕ) : ℝ) *
      (1 + (B.coeff 1).coeff d * ((m + 1 : ℕ) : ℝ) ^ d * t m)) atTop (𝓝 z₀) := by
  have hinv : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := ht.add ((tendsto_zcoord_succ_sub ht).mul hinv)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm)
  push_cast
  field_simp
  ring

/-- **Strict interlacing along the diagonal** (RealRooted #2683). Eventually `P_{m,n}`
strictly interlaces `P_{m+1,n+1}`. -/
theorem eventually_strictInterlaces_blockRow_succ_succ {B : ℝ[X][X]} {d : ℕ}
    (hB0 : B.coeff 0 = 0) (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (hd : d ≠ 0) (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, StrictInterlaces (blockRow B m n) (blockRow B (m + 1) (n + 1)) := by
  have hv := blockVariance_pos hd ha hb
  obtain ⟨h, hh, hroot⟩ := exists_hermiteHomogeneous_roots hv n
  have hHs := hermiteHomogeneous_isSimpleRealRooted hv n
  have hHm := hermiteHomogeneous_isMonicOfDegree (blockVariance B d) n
  have hsig (i : Fin n) : ∀ᶠ m : ℕ in atTop, 0 < (-1 : ℝ) ^ (n - i) *
      (scaledBlockRow B d (m + 1) (n + 1)).eval (√((m + 1 : ℕ) : ℝ) *
        (1 + (B.coeff 1).coeff d * ((m + 1 : ℕ) : ℝ) ^ d * sortedRoot (blockRow B m n) i)) := by
    have hx := tendsto_sortedRoot_blockRow hB0 hsupp hd ha hb n i
    rw [sortedRoot_eq hHs.1 hHm.natDegree_eq h hh hroot i] at hx
    exact ((tendsto_eval_of_tendsto_coeff (Q := fun m => scaledBlockRow B d (m + 1) (n + 1))
      (fun m => natDegree_scaledBlockRow_le B d (m + 1) (n + 1))
      (fun k => (tendsto_coeff_scaledBlockRow hB0 hsupp ha.ne' (n + 1) k).comp
        (tendsto_add_atTop_nat 1)) (tendsto_zcoord_succ hx)).const_mul _).eventually
      (lt_mem_nhds (hermiteHomogeneous_succ_sign hv h hh hroot i))
  filter_upwards [eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb n,
    (tendsto_add_atTop_nat 1).eventually
      (eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb (n + 1)),
    eventually_all.2 hsig] with m ⟨hf, hfdeg⟩ ⟨hg, hgdeg⟩ hsig
  refine strictInterlaces_of_signs hf hfdeg hg.1 (eval_zero_blockRow B _ _) (Or.inl hgdeg)
    fun i => ?_
  rw [eval_blockRow_eq_scaled B d (Nat.succ_ne_zero m) ha.ne', mul_left_comm]
  exact mul_pos (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)) (hsig i)

private theorem tendsto_inv_sqrt_succ_sub :
    Tendsto (fun m : ℕ => ((√((m + 1 : ℕ) : ℝ))⁻¹ - (√(m : ℝ))⁻¹) * √(m : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_sqrt_succ_div_sqrt.inv₀ one_ne_zero).sub_const 1
  rw [inv_one, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm)
  have hs' : √((m : ℝ) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  push_cast
  field_simp

private theorem eval_scaledBlockRow_eq_sum {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (ha : (B.coeff 1).coeff d ≠ 0)
    {m : ℕ} (hm : m ≠ 0) (n : ℕ) (z : ℝ) :
    (scaledBlockRow B d m n).eval z =
      ∑ k ∈ Finset.range ((limitKernel B d n).natDegree + 1),
        ((limitKernel B d n).coeff k).eval (√(m : ℝ))⁻¹ * z ^ k := by
  rw [scaledBlockRow_eq_map_limitKernel hB0 hsupp ha hm,
    eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
  simp [coeff_map]

/-- **Strict interlacing in the number of left vertices** (RealRooted #2683). Eventually
`P_{m,n}` strictly interlaces `P_{m+1,n}`: `ρ_{m,n,k} < ρ_{m+1,n,k} < ρ_{m,n,k+1}` and
`ρ_{m,n,n} < ρ_{m+1,n,n} < 0`. -/
theorem eventually_strictInterlaces_blockRow_succ_left {B : ℝ[X][X]} {d : ℕ}
    (hB0 : B.coeff 0 = 0) (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1)
    (hd : d ≠ 0) (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, StrictInterlaces (blockRow B m n) (blockRow B (m + 1) n) := by
  set a := (B.coeff 1).coeff d
  have hv := blockVariance_pos hd ha hb
  obtain ⟨h, hh, hroot⟩ := exists_hermiteHomogeneous_roots hv n
  have hHs := hermiteHomogeneous_isSimpleRealRooted hv n
  have hHm := hermiteHomogeneous_isMonicOfDegree (blockVariance B d) n
  set F := limitKernel B d n
  have hε : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hε' : Tendsto (fun m : ℕ => (√((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    hε.comp (tendsto_add_atTop_nat 1)
  have hsig (i : Fin n) : ∀ᶠ m : ℕ in atTop,
      (blockRow B m n).IsRoot (sortedRoot (blockRow B m n) i) →
      0 < (-1 : ℝ) ^ (n - i) * ((scaledBlockRow B d (m + 1) n).eval (√((m + 1 : ℕ) : ℝ) *
        (1 + a * ((m + 1 : ℕ) : ℝ) ^ d * sortedRoot (blockRow B m n) i)) * √(m : ℝ)) := by
    set t : ℕ → ℝ := fun m => sortedRoot (blockRow B m n) i
    have hx := tendsto_sortedRoot_blockRow hB0 hsupp hd ha hb n i
    rw [sortedRoot_eq hHs.1 hHm.natDegree_eq h hh hroot i] at hx
    have hx' := tendsto_zcoord_succ hx
    have hc : Tendsto (fun m : ℕ => (√((m + 1 : ℕ) : ℝ) * (1 + a * ((m + 1 : ℕ) : ℝ) ^ d * t m) -
        √(m : ℝ) * (1 + a * (m : ℝ) ^ d * t m)) * √(m : ℝ)) atTop (𝓝 (-(d : ℝ))) := by
      refine (tendsto_zcoord_succ_sub hx).congr fun m => ?_
      push_cast
      ring
    have h1 := tendsto_eval_sub_mul (Q := fun m => scaledBlockRow B d (m + 1) n)
      (fun m => natDegree_scaledBlockRow_le B d (m + 1) n)
      (fun k => (tendsto_coeff_scaledBlockRow hB0 hsupp ha.ne' n k).comp
        (tendsto_add_atTop_nat 1)) hx' hx hc
    have h2 : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (F.natDegree + 1),
        ((F.coeff k).eval (√((m + 1 : ℕ) : ℝ))⁻¹ - (F.coeff k).eval (√(m : ℝ))⁻¹) *
          √(m : ℝ) * (√(m : ℝ) * (1 + a * (m : ℝ) ^ d * t m)) ^ k) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range (F.natDegree + 1)) fun k _ =>
        (tendsto_eval_sub_mul (Q := fun _ => F.coeff k) (fun _ => le_rfl)
          (fun _ => tendsto_const_nhds) hε' hε tendsto_inv_sqrt_succ_sub).mul (hx.pow k)
      simpa using this
    have hpos : (0 : ℝ) < (-1 : ℝ) ^ (n - i) *
        (-(d : ℝ) * (hermiteHomogeneous X (C (-blockVariance B d / 2)) n).derivative.eval (h i) +
          0) := by
      have hs := hermiteHomogeneous_derivative_sign hv h hh hroot i
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
      rw [show n - i = (n - 1 - i) + 1 by have := i.2; lia, pow_succ, add_zero]
      nlinarith
    have hlim := ((h1.add h2).const_mul ((-1 : ℝ) ^ (n - i))).eventually (lt_mem_nhds hpos)
    filter_upwards [hlim, eventually_ne_atTop 0] with m hm hm0 hroot_m
    set z := √(m : ℝ) * (1 + a * (m : ℝ) ^ d * t m)
    set z' := √((m + 1 : ℕ) : ℝ) * (1 + a * ((m + 1 : ℕ) : ℝ) ^ d * t m)
    have hm' : 0 < (-1 : ℝ) ^ (n - i) * (((scaledBlockRow B d (m + 1) n).eval z' -
        (scaledBlockRow B d (m + 1) n).eval z) * √(m : ℝ) +
        ∑ k ∈ Finset.range (F.natDegree + 1),
          ((F.coeff k).eval (√((m + 1 : ℕ) : ℝ))⁻¹ - (F.coeff k).eval (√(m : ℝ))⁻¹) *
            √(m : ℝ) * z ^ k) := hm
    have hQ0 : (scaledBlockRow B d m n).eval z = 0 := by
      have h0 := hroot_m.eq_zero
      rw [eval_blockRow_eq_scaled B d hm0 ha.ne'] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero _
        (Real.sqrt_ne_zero'.mpr (by positivity))))
    have hsum : ∑ k ∈ Finset.range (F.natDegree + 1),
        ((F.coeff k).eval (√((m + 1 : ℕ) : ℝ))⁻¹ - (F.coeff k).eval (√(m : ℝ))⁻¹) *
          √(m : ℝ) * z ^ k =
        ((scaledBlockRow B d (m + 1) n).eval z - (scaledBlockRow B d m n).eval z) *
          √(m : ℝ) := by
      rw [eval_scaledBlockRow_eq_sum hB0 hsupp ha.ne' (Nat.succ_ne_zero m) n,
        eval_scaledBlockRow_eq_sum hB0 hsupp ha.ne' hm0 n, ← Finset.sum_sub_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, hQ0] at hm'
    convert hm' using 2
    ring
  filter_upwards [eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb n,
    (tendsto_add_atTop_nat 1).eventually
      (eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb n),
    eventually_all.2 hsig, eventually_ne_atTop 0] with m ⟨hf, hfdeg⟩ ⟨hg, hgdeg⟩ hsig hm
  refine strictInterlaces_of_signs hf hfdeg hg.1 (eval_zero_blockRow B _ _) (Or.inr hgdeg)
    fun i => ?_
  have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < m by positivity)
  have hs' := Real.sqrt_pos.mpr (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)
  have := hsig i (isRoot_sortedRoot hf hfdeg i)
  rw [eval_blockRow_eq_scaled B d (Nat.succ_ne_zero m) ha.ne']
  set Q := (scaledBlockRow B d (m + 1) n).eval (√((m + 1 : ℕ) : ℝ) *
    (1 + a * ((m + 1 : ℕ) : ℝ) ^ d * sortedRoot (blockRow B m n) i))
  have key : (-1 : ℝ) ^ (n - i) * ((√((m + 1 : ℕ) : ℝ) ^ n)⁻¹ * Q) =
      ((-1 : ℝ) ^ (n - i) * (Q * √(m : ℝ))) * ((√((m + 1 : ℕ) : ℝ) ^ n)⁻¹ * (√(m : ℝ))⁻¹) := by
    field_simp
  rw [key]
  exact mul_pos this (by positivity)

end RealRooted.BipartiteClustering
