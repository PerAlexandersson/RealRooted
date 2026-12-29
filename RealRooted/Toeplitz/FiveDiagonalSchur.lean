/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.SchurRootTransfer
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Alternant
import RealRooted.Toeplitz.BandedSpectrum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Toeplitz--Schur identity for balanced five-diagonal sections

For a symbol `b(z) = Q(z) / z²` with `Q` of degree at most four, suppose that
`z² (b(z) - t) = b₂ (z - ρ₀)(z - ρ₁)(z - ρ₂)(z - ρ₃)`. We prove, in every section size
`n`, that `det(t I - T_n(b)) = (-b₂)^n s_(n,n)(ρ₀, ρ₁, ρ₂, ρ₃)`. Repeated roots are
allowed: the Schur polynomial is Tau Ceti's tableau polynomial, not a bialternant quotient.
The roots are the roots of `z² (b(z) - t)` themselves, not their negative reciprocals: we
reduce to `eval_charpoly_bandedSymbol_eq_schur` for the reflected symbol, whose section is
the transpose. For pairwise distinct roots `s a, s c, s z, s w` the right side equals
`(-b₂)^n s^(2n)` times `rectangularSchurQuotient n a c z w`.

With this identity, the root-transfer theorem `splits_of_schurParametrization` applies to
the actual characteristic polynomial of a real section. This proves Proposition 3 of the
unpublished manuscript *Real limiting spectra for balanced five-diagonal Toeplitz matrices*
(2026-10-29), tracked in RealRooted issue #2157: a continuous root parametrization with
strictly monotone central phase gives simple real spectrum in every size, strictly inside
the image of the open phase interval. The analytic construction of such a parametrization
from a real limiting spectrum is not part of this module.

For the symmetrizable (Hermitian) alternative in Section 5 of the manuscript, we prove the
strict Rayleigh containment: if `f(θ) = d + 2a cos θ + 2s cos 2θ` is nonconstant and
`m ≤ f ≤ M`, every eigenvalue of every section lies in `(m, M)`. The proof is finite: the
quadratic form is `d P₀ + 2a P₁ + 2s P₂` in the autocorrelations `P_k` of the
zero-extended eigenvector, and two sums of squares give `P₂ < P₀` and
`2 P₁² < P₀ (P₀ + P₂)`, which place the spectral moments strictly inside the convex hull
of the arc `u ↦ (u, u²)`, `|u| ≤ 1`. No integral or Fourier series is used.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace RealRooted.Toeplitz

/-- The transpose of a Laurent Toeplitz section is the section of the reversed symbol. -/
theorem laurentSection_transpose {R : Type*} (b : ℤ → R) (n : ℕ) :
    (laurentSection b n).transpose = laurentSection (fun k => b (-k)) n := by
  ext i j
  simp only [Matrix.transpose_apply, laurentSection, neg_sub]

/-- Reversing the Laurent variable of `Q(z) / z^r` gives `Q^rev(z) / z^(N-r)`, where `Q^rev`
is the reflection of `Q` in degree `N`. -/
theorem bandedSymbol_neg {R : Type*} [CommRing R] (Q : R[X]) {r N : ℕ} (hr : r ≤ N)
    (hQ : Q.natDegree ≤ N) (k : ℤ) :
    bandedSymbol Q r (-k) = bandedSymbol (Q.reflect N) (N - r) k := by
  simp only [bandedSymbol, coeff_reflect]
  split_ifs with h1 h2 h2
  · rfl
  · rw [revAt_eq_self_of_lt (by lia), coeff_eq_zero_of_natDegree_lt (by lia)]
  · rw [coeff_eq_zero_of_natDegree_lt (by lia)]
  · rw [revAt_le (by lia)]
    congr 1
    lia

/-- A section of `Q(z) / z^r` and the section of its reflected symbol have the same
characteristic polynomial, since they are transposes of each other. -/
theorem charpoly_laurentSection_bandedSymbol_reflect {R : Type*} [CommRing R] (Q : R[X])
    {r N : ℕ} (hr : r ≤ N) (hQ : Q.natDegree ≤ N) (n : ℕ) :
    (laurentSection (bandedSymbol (Q.reflect N) (N - r)) n).charpoly =
      (laurentSection (bandedSymbol Q r) n).charpoly := by
  rw [← Matrix.charpoly_transpose (laurentSection (bandedSymbol Q r) n),
    laurentSection_transpose]
  simp only [bandedSymbol_neg Q hr hQ]

private theorem natDegree_prod_X_sub_C_le {R : Type*} [CommRing R] {N : ℕ}
    (ρ : Fin N → R) : (∏ i, (X - C (ρ i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ρ i)).trans (by simp)

private theorem reflect_prod_X_sub_C {R : Type*} [CommRing R] :
    ∀ {N : ℕ} (ρ : Fin N → R),
      reflect N (∏ i, (X - C (ρ i))) = ∏ i, (1 + C (-ρ i) * X)
  | 0, ρ => by simp [reflect_one]
  | N + 1, ρ => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      reflect_mul _ _ (natDegree_prod_X_sub_C_le _) (natDegree_X_sub_C_le _),
      reflect_prod_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one, C_neg, neg_mul,
      sub_eq_add_neg]

/-- **Toeplitz--Schur identity**, with repeated roots allowed. If the roots of
`z² (b(z) - t)` are `ρ₀, …, ρ₃` and its leading coefficient is `a`, then every section of
`b(z) = Q(z) / z²` satisfies `det(t I - T_n(b)) = (-a)^n s_(n,n)(ρ)`. -/
theorem eval_charpoly_bandedSymbol_two_eq_schur {R : Type*} [CommRing R] (Q : R[X])
    (t a : R) (ρ : Fin 4 → R) (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (ρ i))) (n : ℕ) :
    (laurentSection (bandedSymbol Q 2) n).charpoly.eval t =
      (-a) ^ n * MvPolynomial.eval ρ (TauCeti.diagramSchurPoly 4 R (YoungDiagram.rect 2 n)) := by
  have hQ : Q.natDegree ≤ 4 := by
    rw [show Q = C a * ∏ i, (X - C (ρ i)) + C t * X ^ 2 by rw [← hf]; ring]
    exact natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (natDegree_prod_X_sub_C_le ρ))
      ((natDegree_C_mul_X_pow_le t 2).trans (by norm_num))
  have hf' : Q.reflect 4 - C t * X ^ 2 = C a * ∏ i, (1 + C (-ρ i) * X) := by
    have h := congrArg (reflect 4) hf
    rwa [reflect_sub, reflect_C_mul_X_pow, reflect_C_mul, reflect_prod_X_sub_C,
      revAt_le (by norm_num)] at h
  rw [← charpoly_laurentSection_bandedSymbol_reflect Q (show 2 ≤ 4 by norm_num) hQ,
    show 4 - 2 = 2 from rfl,
    eval_charpoly_bandedSymbol_eq_schur (Q.reflect 4) 2 t a (fun i => -ρ i) hf' n]
  congr 1
  rw [show (fun i => -ρ i) = (-1 : R) • ρ by ext i; simp,
    (TauCeti.isHomogeneous_diagramSchurPoly (N := 4) (R := R)
      (μ := YoungDiagram.rect 2 n)).eval_smul, YoungDiagram.card_rect, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- **Toeplitz--Schur identity at distinct roots.** If `z² (b(z) - t)` has leading
coefficient `b₂` and pairwise distinct roots `s a, s c, s z, s w`, then
`det(t I - T_n(b)) = (-b₂)^n s^(2n)` times the four-variable bialternant quotient. -/
theorem eval_charpoly_bandedSymbol_two_eq_schurQuotient (Q : ℂ[X]) (t b₂ s a c z w : ℂ)
    (hac : a ≠ c) (haz : a ≠ z) (haw : a ≠ w) (hcz : c ≠ z) (hcw : c ≠ w) (hzw : z ≠ w)
    (hf : Q - C t * X ^ 2 = C b₂ * ((X - C (s * a)) * (X - C (s * c)) *
      (X - C (s * z)) * (X - C (s * w)))) (n : ℕ) :
    (laurentSection (bandedSymbol Q 2) n).charpoly.eval t =
      (-b₂) ^ n * s ^ (2 * n) * rectangularSchurQuotient n a c z w := by
  rw [eval_charpoly_bandedSymbol_two_eq_schur Q t b₂ (s • ![a, c, z, w])
      (by rw [hf, Fin.prod_univ_four]; simp) n,
    (TauCeti.isHomogeneous_diagramSchurPoly (N := 4) (R := ℂ)
      (μ := YoungDiagram.rect 2 n)).eval_smul, YoungDiagram.card_rect, mul_assoc]
  congr 2
  have hb := congrArg (MvPolynomial.eval ![a, c, z, w])
    (TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) 4 (YoungDiagram.rect 2 n)
      (by simp only [YoungDiagram.colLen_rect]; split_ifs <;> lia))
  simp only [map_mul, TauCeti.alternant_def, RingHom.map_det, YoungDiagram.betaNumber_def,
    YoungDiagram.rowLen_rect, RingHom.mapMatrix_apply, Matrix.map, Matrix.of_apply, map_pow,
    MvPolynomial.eval_X] at hb
  have hV : Matrix.det !![a ^ 3, c ^ 3, z ^ 3, w ^ 3; a ^ 2, c ^ 2, z ^ 2, w ^ 2;
      a, c, z, w; 1, 1, 1, 1] ≠ 0 := by
    rw [Matrix.det_vandermonde_four]
    simp [sub_ne_zero, *]
  rw [rectangularSchurQuotient, eq_div_iff hV, ← Matrix.det_transpose, ← Matrix.det_transpose
    !![a ^ (n + 3), c ^ (n + 3), z ^ (n + 3), w ^ (n + 3);
      a ^ (n + 2), c ^ (n + 2), z ^ (n + 2), w ^ (n + 2); a, c, z, w; 1, 1, 1, 1]]
  convert hb using 3 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private theorem ofReal_ne_exp (u θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (u : ℂ) ≠ Complex.exp ((θ : ℂ) * Complex.I) ∧
      (u : ℂ) ≠ Complex.exp ((-θ : ℝ) * Complex.I) ∧
      Complex.exp ((θ : ℂ) * Complex.I) ≠ Complex.exp ((-θ : ℝ) * Complex.I) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have hi := congrArg Complex.im h <;>
    simp only [Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at hi <;> linarith

private theorem eval_charpoly_eq_of_schurParam (Q : ℝ[X]) (b : ℝ) (n : ℕ) (x u v r θ : ℝ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (huv : u ≠ v)
    (hroot : Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
      C (b : ℂ) * ((X - C ((r : ℂ) * u)) * (X - C ((r : ℂ) * v)) *
        (X - C ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (X - C ((r : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I))))) :
    (((laurentSection (bandedSymbol Q 2) n).charpoly.eval x : ℝ) : ℂ) =
      (((-b) ^ n * r ^ (2 * n) : ℝ) : ℂ) *
        rectangularSchurQuotient n u v (Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((-θ : ℝ) * Complex.I)) := by
  obtain ⟨hu1, hu2, hzw⟩ := ofReal_ne_exp u θ hθ
  obtain ⟨hv1, hv2, -⟩ := ofReal_ne_exp v θ hθ
  have h := eval_charpoly_bandedSymbol_two_eq_schurQuotient _ _ _ _ _ _ _ _
    (by exact_mod_cast huv) hu1 hu2 hv1 hv2 hzw hroot n
  rw [laurentSection_bandedSymbol_map, Matrix.charpoly_map, eval_map, ← Complex.ofRealHom_eq_coe,
    eval₂_hom] at h
  rw [Complex.ofRealHom_eq_coe] at h
  rw [h]
  push_cast
  ring

/-- **Proposition 3 of the manuscript, for actual Toeplitz sections.** Let `b(z) = Q(z)/z²`
be real, and suppose that on the open phase interval the roots of `z² (b(z) - x(θ))` are
`r a, r c, r e^(iθ), r e^(-iθ)`, with leading coefficient `b₂ ≠ 0`, `|a| < 1 < |c|`,
`r > 0`, `c` continuous and `x` strictly increasing. Then every finite section has `n`
simple real eigenvalues, strictly between the images of the first and last grid angles. -/
theorem splits_charpoly_bandedSymbol_of_schurParam (Q : ℝ[X]) (b₂ : ℝ) (hb₂ : b₂ ≠ 0)
    (n : ℕ) (x a c r : ℝ → ℝ)
    (hx : StrictMonoOn x (Set.Ioo 0 Real.pi))
    (hccont : ContinuousOn c (Set.Ioo 0 Real.pi))
    (ha : ∀ θ ∈ Set.Ioo 0 Real.pi, |a θ| < 1)
    (hc : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < |c θ|)
    (hr : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < r θ)
    (hroot : ∀ θ ∈ Set.Ioo 0 Real.pi,
      Q.map Complex.ofRealHom - C (x θ : ℂ) * X ^ 2 =
        C (b₂ : ℂ) * ((X - C ((r θ : ℂ) * a θ)) * (X - C ((r θ : ℂ) * c θ)) *
          (X - C ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (X - C ((r θ : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I))))) :
    (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.roots.Nodup ∧
      ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots,
        x (Real.pi / (n + 2)) < z ∧ z < x (((n : ℝ) + 1) * Real.pi / (n + 2)) :=
  splits_of_schurParametrization (Matrix.charpoly_monic _).ne_zero
    ((Matrix.charpoly_natDegree_eq_dim _).trans_le (by simp)) x a c r ((-b₂) ^ n)
    (pow_ne_zero _ (neg_ne_zero.2 hb₂)) hx hccont ha hc hr fun θ hθ =>
      eval_charpoly_eq_of_schurParam Q b₂ n _ _ _ _ θ hθ
        (fun h => by linarith [ha θ hθ, hc θ hθ, h ▸ (ha θ hθ)]) (hroot θ hθ)

/-- The decreasing-phase version of `splits_charpoly_bandedSymbol_of_schurParam`. The
bounding grid points occur in the opposite order. -/
theorem splits_charpoly_bandedSymbol_of_schurParam_anti (Q : ℝ[X]) (b₂ : ℝ) (hb₂ : b₂ ≠ 0)
    (n : ℕ) (x a c r : ℝ → ℝ)
    (hx : StrictAntiOn x (Set.Ioo 0 Real.pi))
    (hccont : ContinuousOn c (Set.Ioo 0 Real.pi))
    (ha : ∀ θ ∈ Set.Ioo 0 Real.pi, |a θ| < 1)
    (hc : ∀ θ ∈ Set.Ioo 0 Real.pi, 1 < |c θ|)
    (hr : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < r θ)
    (hroot : ∀ θ ∈ Set.Ioo 0 Real.pi,
      Q.map Complex.ofRealHom - C (x θ : ℂ) * X ^ 2 =
        C (b₂ : ℂ) * ((X - C ((r θ : ℂ) * a θ)) * (X - C ((r θ : ℂ) * c θ)) *
          (X - C ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (X - C ((r θ : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I))))) :
    (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.roots.Nodup ∧
      ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots,
        x (((n : ℝ) + 1) * Real.pi / (n + 2)) < z ∧ z < x (Real.pi / (n + 2)) :=
  splits_of_schurParametrization_antitone (Matrix.charpoly_monic _).ne_zero
    ((Matrix.charpoly_natDegree_eq_dim _).trans_le (by simp)) x a c r ((-b₂) ^ n)
    (pow_ne_zero _ (neg_ne_zero.2 hb₂)) hx hccont ha hc hr fun θ hθ =>
      eval_charpoly_eq_of_schurParam Q b₂ n _ _ _ _ θ hθ
        (fun h => by linarith [ha θ hθ, hc θ hθ, h ▸ (ha θ hθ)]) (hroot θ hθ)

/-! ### Strict containment in the symmetrizable case -/

/-- The symmetric five-diagonal Laurent coefficients: `d` on the diagonal, `a` on the first
and `s` on the second off-diagonals. -/
@[expose] def fiveDiagonalCoeff {R : Type*} [Zero R] (d a s : R) (k : ℤ) : R :=
  if k = 0 then d else if k = 1 ∨ k = -1 then a else if k = 2 ∨ k = -2 then s else 0

/-- Zero extension of a finite vector to a two-sided sequence. -/
private def zext {n : ℕ} (v : Fin n → ℝ) (m : ℤ) : ℝ :=
  if h : 0 ≤ m ∧ m < n then v ⟨m.toNat, by lia⟩ else 0

private theorem zext_coe {n : ℕ} (v : Fin n → ℝ) (j : Fin n) : zext v (j : ℕ) = v j := by
  unfold zext
  split_ifs with h
  · congr 1
  · exact absurd ⟨by lia, by lia⟩ h

private theorem zext_eq_zero {n : ℕ} (v : Fin n → ℝ) {m : ℤ}
    (hm : m ∉ Set.range fun j : Fin n => ((j : ℕ) : ℤ)) : zext v m = 0 := by
  unfold zext
  split_ifs with h
  · exact (hm ⟨⟨m.toNat, by lia⟩, by simp only; lia⟩).elim
  · rfl

/-- A finite weighted sum of a vector is the two-sided sum of its zero extension. -/
private theorem hasSum_zext {n : ℕ} (v : Fin n → ℝ) (g : ℤ → ℝ) :
    HasSum (fun m => g m * zext v m) (∑ j : Fin n, g j * v j) := by
  have hinj : Function.Injective fun j : Fin n => ((j : ℕ) : ℤ) :=
    fun i j h => Fin.ext (by simpa using h)
  rw [← hinj.hasSum_iff (fun m hm => by rw [zext_eq_zero v hm, mul_zero])]
  simpa [Function.comp_def, zext_coe] using hasSum_fintype (fun j : Fin n => g j * v j)

private theorem hasSum_shift {n : ℕ} (v : Fin n → ℝ) (j k : ℤ) :
    HasSum (fun m => zext v (m + j) * zext v (m + j + k))
      (∑' m, zext v m * zext v (m + k)) :=
  (Equiv.addRight j).hasSum_iff.2 ((hasSum_zext v fun m => zext v (m + k)).summable.congr
    fun _ => mul_comm _ _).hasSum

private theorem exists_least_zext {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ k : ℤ, zext v k ≠ 0 ∧ ∀ m < k, zext v m = 0 := by
  have hex : ∃ j : ℕ, ∃ h : j < n, v ⟨j, h⟩ ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact ⟨j, j.2, hj⟩
  obtain ⟨hk, hvk⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, by rwa [zext_coe v ⟨_, hk⟩], fun m hm => ?_⟩
  unfold zext
  split_ifs with h
  · by_contra hne
    exact Nat.find_min hex (m := m.toNat) (by lia) ⟨by lia, hne⟩
  · rfl

/-- The quadratic form of a symmetric five-diagonal section, in terms of the two-sided
autocorrelations `P_k = ∑ v_m v_(m+k)` of the zero-extended vector. -/
private theorem dotProduct_fiveDiagonal {n : ℕ} (d a s : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (laurentSection (fiveDiagonalCoeff d a s) n *ᵥ v) =
      d * ∑' m, zext v m * zext v (m + 0) + 2 * a * ∑' m, zext v m * zext v (m + 1) +
        2 * s * ∑' m, zext v m * zext v (m + 2) := by
  set e := zext v
  let R : ℤ → ℝ := fun i => d * e i + a * (e (i - 1) + e (i + 1)) + s * (e (i - 2) + e (i + 2))
  have hrow (i : ℤ) : HasSum (fun m => fiveDiagonalCoeff d a s (i - m) * e m) (R i) := by
    have h := ((((hasSum_ite_eq i (d * e i)).add (hasSum_ite_eq (i - 1) (a * e (i - 1)))).add
      (hasSum_ite_eq (i + 1) (a * e (i + 1)))).add (hasSum_ite_eq (i - 2) (s * e (i - 2)))).add
      (hasSum_ite_eq (i + 2) (s * e (i + 2)))
    convert h using 1
    · ext m
      simp only [fiveDiagonalCoeff]
      split_ifs <;> first | ring1 | lia | (subst_vars; ring1)
    · ring
  have hmul : laurentSection (fiveDiagonalCoeff d a s) n *ᵥ v = fun i : Fin n => R (i : ℕ) := by
    ext i
    exact ((hasSum_zext v fun m => fiveDiagonalCoeff d a s (i - m)).unique (hrow i)).symm ▸ rfl
  have hP (j k : ℤ) := hasSum_shift v j k
  have h := ((((hP 0 0).mul_left d).add ((hP (-1) 1).mul_left a)).add
    ((hP 0 1).mul_left a)).add ((hP (-2) 2).mul_left s) |>.add ((hP 0 2).mul_left s)
  have hR : HasSum (fun m => R m * e m) (v ⬝ᵥ fun i : Fin n => R (i : ℕ)) := by
    simpa only [dotProduct, mul_comm (v _)] using hasSum_zext v R
  rw [hmul, hR.unique (h.congr_fun fun m => by simp only [R, e]; ring_nf)]
  ring

private theorem pos_of_hasSum {f : ℤ → ℝ} {A : ℝ} (h : HasSum f A) (hf : ∀ m, 0 ≤ f m)
    (i : ℤ) (hi : 0 < f i) : 0 < A :=
  hasSum_lt (f := 0) hf hi hasSum_zero h

/-- The strict autocorrelation inequalities of a nonzero finitely supported sequence:
`0 < P₀`, `P₂ < P₀` and `2 P₁² < P₀ (P₀ + P₂)`. They say that the spectral measure
`|V(e^(iθ))|² dθ` puts `(E cos θ, E cos² θ)` strictly inside the convex hull of the arc. -/
private theorem autocorrelation_ineq {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < ∑' m, zext v m * zext v (m + 0) ∧
      ∑' m, zext v m * zext v (m + 2) < ∑' m, zext v m * zext v (m + 0) ∧
      2 * (∑' m, zext v m * zext v (m + 1)) ^ 2 < (∑' m, zext v m * zext v (m + 0)) *
        (∑' m, zext v m * zext v (m + 0) + ∑' m, zext v m * zext v (m + 2)) := by
  set e := zext v
  set P0 := ∑' m, e m * e (m + 0)
  set P1 := ∑' m, e m * e (m + 1)
  set P2 := ∑' m, e m * e (m + 2)
  obtain ⟨k, hk, hlt⟩ := exists_least_zext v hv
  have hP (j k : ℤ) := hasSum_shift v j k
  have h1 : e (k - 2) = 0 := hlt _ (by lia)
  have h2 : e (k - 1) = 0 := hlt _ (by lia)
  have hk2 : k - 2 + 2 = k := by ring
  have hk1 : k - 2 + 1 = k - 1 := by ring
  have hsq0 : HasSum (fun m => e m * e m) P0 :=
    (hP 0 0).congr_fun fun m => by simp only [e, add_zero]
  have hP0 : 0 < P0 := pos_of_hasSum hsq0 (fun m => mul_self_nonneg (e m)) k
    (mul_self_pos.2 hk)
  have hsq1 : HasSum (fun m => (e m - e (m + 2)) ^ 2) (2 * P0 - 2 * P2) := by
    convert ((hP 0 0).add (hP 2 0)).sub ((hP 0 2).mul_left 2) using 1
    · ext m
      simp only [e]
      ring_nf
    · ring
  have hsq2 (l : ℝ) : HasSum (fun m => (l * e (m + 1) - e m - e (m + 2)) ^ 2)
      (l ^ 2 * P0 + 2 * P0 + 2 * P2 - 4 * l * P1) := by
    have h := (((((hP 1 0).mul_left (l ^ 2)).add (hP 0 0)).add (hP 2 0)).sub
      ((hP 0 1).mul_left (2 * l))).sub ((hP 1 1).mul_left (2 * l)) |>.add ((hP 0 2).mul_left 2)
    convert h using 1
    · ext m
      simp only [e]
      ring_nf
    · ring
  have hlt1 := pos_of_hasSum hsq1 (fun m => sq_nonneg _) (k - 2)
    (by rw [h1, hk2]; simpa using pow_pos (abs_pos.2 hk) 2)
  set l := 2 * P1 / P0
  have hlt2 := pos_of_hasSum (hsq2 l) (fun m => sq_nonneg _) (k - 2)
    (by rw [h1, hk2, hk1, h2]; simpa using pow_pos (abs_pos.2 hk) 2)
  have hl : l * P0 = 2 * P1 := div_mul_cancel₀ _ hP0.ne'
  refine ⟨hP0, by linarith, ?_⟩
  have key : P0 * (l ^ 2 * P0 + 2 * P0 + 2 * P2 - 4 * l * P1) =
      2 * (P0 * (P0 + P2) - 2 * P1 ^ 2) := by
    linear_combination (l * P0 - 2 * P1) * hl
  nlinarith [mul_pos hP0 hlt2]

/-- The scalar step of the Rayleigh bound: autocorrelations strictly inside the arc hull
give a Rayleigh quotient strictly above every lower bound of a nonconstant symbol. -/
private theorem lower_of_autocorrelation (d a s m P0 P1 P2 : ℝ) (hP0 : 0 < P0)
    (h2 : P2 < P0) (h1 : 2 * P1 ^ 2 < P0 * (P0 + P2)) (has : a ≠ 0 ∨ s ≠ 0)
    (hm : ∀ θ : ℝ, m ≤ d + 2 * a * Real.cos θ + 2 * s * Real.cos (2 * θ)) :
    m * P0 < d * P0 + 2 * a * P1 + 2 * s * P2 := by
  have hP1 : |P1| < P0 := by
    rw [abs_lt]
    constructor <;> nlinarith
  obtain ⟨hP1l, hP1u⟩ := abs_lt.1 hP1
  have m0 := hm 0
  have mπ := hm Real.pi
  simp only [Real.cos_zero, mul_zero, Real.cos_pi, Real.cos_two_pi] at m0 mπ
  have hX : |P1 / P0| ≤ 1 := by
    rw [abs_div, abs_of_pos hP0, div_le_one hP0]
    exact hP1.le
  have mX := hm (Real.arccos (P1 / P0))
  rw [Real.cos_two_mul, Real.cos_arccos (abs_le.1 hX).1 (abs_le.1 hX).2] at mX
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rcases le_total 0 a with ha | ha <;> nlinarith
  · rcases has with ha | ha
    · rcases lt_or_gt_of_ne ha with ha | ha <;> nlinarith
    · exact absurd rfl ha
  · have hq : m * P0 ≤ (d + 2 * a * (P1 / P0) + 2 * s * (2 * (P1 / P0) ^ 2 - 1)) * P0 :=
      mul_le_mul_of_nonneg_right mX hP0.le
    have he : (d + 2 * a * (P1 / P0) + 2 * s * (2 * (P1 / P0) ^ 2 - 1)) * P0 =
        d * P0 + 2 * a * P1 + 4 * s * P1 ^ 2 / P0 - 2 * s * P0 := by
      field_simp
      ring
    have hd : 4 * s * P1 ^ 2 / P0 < 2 * s * (P0 + P2) := by
      rw [div_lt_iff₀ hP0]
      nlinarith
    linarith

/-- **Strict Rayleigh containment for symmetric five-diagonal sections.** If the real symbol
`f(θ) = d + 2a cos θ + 2s cos 2θ` is nonconstant and satisfies `m ≤ f ≤ M`, then every
eigenvalue of every finite section lies in the open interval `(m, M)`. For the range of
`f` this is strict containment in the limiting interval of the Hermitian symbol. -/
theorem roots_charpoly_fiveDiagonalCoeff_mem_Ioo (d a s m M : ℝ) (has : a ≠ 0 ∨ s ≠ 0)
    (hm : ∀ θ : ℝ, m ≤ d + 2 * a * Real.cos θ + 2 * s * Real.cos (2 * θ))
    (hM : ∀ θ : ℝ, d + 2 * a * Real.cos θ + 2 * s * Real.cos (2 * θ) ≤ M) (n : ℕ) :
    ∀ x ∈ (laurentSection (fiveDiagonalCoeff d a s) n).charpoly.roots, m < x ∧ x < M := by
  intro x hx
  set T := laurentSection (fiveDiagonalCoeff d a s) n
  have hdet : (Matrix.scalar (Fin n) x - T).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (mem_roots (Matrix.charpoly_monic T).ne_zero).1 hx
  obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hTv' : T *ᵥ v = x • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hTv
    rw [← hTv]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  obtain ⟨hP0, h2, h1⟩ := autocorrelation_ineq v hv
  have hq := dotProduct_fiveDiagonal d a s v
  have hvv : v ⬝ᵥ v = ∑' m, zext v m * zext v (m + 0) :=
    ((hasSum_zext v (zext v)).unique ((hasSum_shift v 0 0).congr_fun fun m => by simp)).symm ▸
      by simp [dotProduct, zext_coe]
  rw [hTv', dotProduct_smul, smul_eq_mul, hvv] at hq
  have hlo := lower_of_autocorrelation d a s m _ _ _ hP0 h2 h1 has hm
  have hhi := lower_of_autocorrelation (-d) (-a) (-s) (-M) _ _ _ hP0 h2 h1
    (by simpa using has) fun θ => by linarith [hM θ]
  constructor <;> nlinarith

/-- **Strict containment in the symmetrizable case.** A balanced five-diagonal section, with
coefficients `r^(-k) c_k` for the symmetric coefficients `c` of `fiveDiagonalCoeff d a s`, has
all eigenvalues strictly between any bounds `m ≤ f ≤ M` of the nonconstant Hermitian symbol
`f(θ) = d + 2a cos θ + 2s cos 2θ`. This sharpens `splits_charpoly_fiveDiagonal`. -/
theorem roots_charpoly_balancedFiveDiagonal_mem_Ioo (d a s r m M : ℝ) (hr : r ≠ 0)
    (has : a ≠ 0 ∨ s ≠ 0)
    (hm : ∀ θ : ℝ, m ≤ d + 2 * a * Real.cos θ + 2 * s * Real.cos (2 * θ))
    (hM : ∀ θ : ℝ, d + 2 * a * Real.cos θ + 2 * s * Real.cos (2 * θ) ≤ M) (n : ℕ) :
    ∀ x ∈ (laurentSection (fun k : ℤ => r ^ (-k) * fiveDiagonalCoeff d a s k) n).charpoly.roots,
      m < x ∧ x < M := by
  have h : (fun k : ℤ => r ^ (-k) * fiveDiagonalCoeff d a s k) =
      fun k => r⁻¹ ^ k * fiveDiagonalCoeff d a s k := by
    ext k
    rw [zpow_neg, inv_zpow]
  rw [h, charpoly_laurentSection_geometric _ n _ (inv_ne_zero hr)]
  exact roots_charpoly_fiveDiagonalCoeff_mem_Ioo d a s m M has hm hM n

end RealRooted.Toeplitz
