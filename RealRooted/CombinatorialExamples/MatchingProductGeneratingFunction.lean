module

public import RealRooted.CombinatorialExamples.MatchingProduct
public import Mathlib.RingTheory.PowerSeries.Basic
import RealRooted.Mathlib.RingTheory.PowerSeries.LagrangeInversion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# The quadratic generating function of integral Narayana diagonals

We identify the coefficients of `G = (1 + v G) (1 + z v G)` by Lagrange inversion.
The diagonal extraction below is `[t^n] G(t, x t^r)`, with its finite support explicit.
Source: the unpublished short proof of A110319, Theorem 1.
-/

@[expose] public noncomputable section

namespace RealRooted
namespace MatchingProduct

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The Lagrange kernel `(1 + u) (1 + z u)` for the Narayana series. -/
def kernel : PowerSeries (Polynomial K) :=
  (1 + X) * (1 + C Polynomial.X * X)

/-- Lagrange inversion for any solution of the Narayana quadratic. -/
theorem coeff_mul_succ_of_quadratic {G : PowerSeries (Polynomial K)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (m : ℕ) :
    (m + 1 : Polynomial K) * coeff m G = coeff m (kernel ^ (m + 1)) := by
  let S := X * G
  have hS0 : constantCoeff S = 0 := by simp [S]
  have hS : HasSubst S := HasSubst.of_constantCoeff_zero' hS0
  let σ := substAlgHom (R := Polynomial K) hS
  have hσX : σ X = S := substAlgHom_X hS
  have hσc : σ (C Polynomial.X) = C Polynomial.X := by
    rw [coe_substAlgHom]
    exact subst_C _
  have hSX : S = X * σ kernel := by
    change X * G = X * σ ((1 + X) * (1 + C Polynomial.X * X))
    simp only [map_mul, map_add, map_one, hσX, hσc]
    dsimp only [S]
    conv_lhs => rw [hG]
    ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PowerSeries (Polynomial K), ρ * kernel = 1 := by
    have hu : IsUnit (kernel (K := K)) := by
      rw [isUnit_iff_constantCoeff]
      simp [kernel]
    obtain ⟨u, hu⟩ := hu
    exact ⟨↑u⁻¹, by rw [← hu]; simp⟩
  have hsubst : subst S (X * ρ) = X := by
    rw [← coe_substAlgHom hS, map_mul, hσX]
    change S * σ ρ = X
    calc S * σ ρ = X * (σ ρ * σ kernel) := by rw [hSX]; ring
    _ = X := by rw [← map_mul, hρ, map_one, mul_one]
  have h := succ_mul_coeff_succ_subst ρ kernel S X hρ hS0 hsubst m
  simpa only [subst_X hS, derivative_X, one_mul, S, coeff_succ_X_mul,
    Nat.cast_add, Nat.cast_one] using h

omit [CharZero K] in
private theorem kernel_pow (p : ℕ) :
    kernel ^ p = ∑ j ∈ Finset.range (p + 1),
      C (Polynomial.X ^ j * (p.choose j : Polynomial K)) * X ^ j * (1 + X) ^ p := by
  have he : (1 + C Polynomial.X * X : PowerSeries (Polynomial K)) ^ p =
      ∑ j ∈ Finset.range (p + 1),
        (C Polynomial.X * X) ^ j * 1 ^ (p - j) * (p.choose j : PowerSeries (Polynomial K)) := by
    rw [add_comm, add_pow]
  rw [kernel, mul_pow, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, map_natCast]
  ring

omit [CharZero K] in
private theorem coeff_one_add_X_pow (a r : ℕ) :
    coeff r ((1 + X : PowerSeries (Polynomial K)) ^ a) = (a.choose r : Polynomial K) := by
  have h : (1 + X : PowerSeries (Polynomial K)) ^ a =
      (((1 + Polynomial.X : Polynomial (Polynomial K)) ^ a :
        Polynomial (Polynomial K)) : PowerSeries (Polynomial K)) := by
    simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

omit [CharZero K] in
/-- The two coefficients in the Lagrange kernel are binomial coefficients. -/
theorem coeff_coeff_kernel_pow (p m k : ℕ) :
    (coeff m (kernel ^ p)).coeff k =
      if k ≤ m then (p.choose k : K) * (p.choose (m - k) : K) else 0 := by
  classical
  rw [kernel_pow, map_sum, Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      (coeff m (C (Polynomial.X ^ j * (p.choose j : Polynomial K)) *
        X ^ j * (1 + X) ^ p)).coeff k =
      if k = j then
        if k ≤ m then (p.choose k : K) * (p.choose (m - k) : K) else 0
      else 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj, coeff_one_add_X_pow]
      have he : Polynomial.X ^ j * (p.choose j : Polynomial K) *
          (p.choose (m - j) : Polynomial K) =
          Polynomial.C ((p.choose j : K) * (p.choose (m - j) : K)) * Polynomial.X ^ j := by
        simp only [map_mul, map_natCast]
        ring
      rw [he, Polynomial.coeff_C_mul_X_pow]
      by_cases hkj : k = j
      · subst k
        simp only [ite_true, ite_eq_left hj]
      · simp only [ite_eq_right hkj]
    · rw [ite_eq_right hj, mul_zero, Polynomial.coeff_zero]
      by_cases hkj : k = j
      · subst k
        simp only [ite_true, ite_eq_right hj]
      · simp only [ite_eq_right hkj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  split_ifs with hk hm hm
  · rfl
  · rfl
  · rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by lia : p < k)]
    simp
  · rfl

/-- The coefficient formula for the unique quadratic Narayana series. -/
theorem coeff_coeff_of_quadratic {G : PowerSeries (Polynomial K)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (m k : ℕ) :
    (coeff m G).coeff k =
      (m.choose k : K) * ((m + 1).choose k : K) / (k + 1) := by
  have h := congrArg (fun p : Polynomial K => p.coeff k)
    (coeff_mul_succ_of_quadratic hG m)
  rw [← Nat.cast_one, ← Nat.cast_add, Polynomial.coeff_natCast_mul,
    coeff_coeff_kernel_pow] at h
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk] at h
    have he : (m + 1).choose (m - k) = (m + 1).choose (k + 1) := by
      rw [← Nat.choose_symm (by lia : k + 1 ≤ m + 1)]
      congr 1
      lia
    rw [he] at h
    have hb : ((m : K) + 1) * (m.choose k : K) =
        ((m + 1).choose (k + 1) : K) * ((k : K) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have hm : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hk' : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast at h
    field_simp
    apply mul_left_cancel₀ hm
    linear_combination ((k : K) + 1) * h - ((m + 1).choose k : K) * hb
  · rw [ite_eq_right hk] at h
    rw [Nat.choose_eq_zero_of_lt (by lia : m < k)]
    simp only [Nat.cast_zero, zero_mul, zero_div]
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)

/-- The Narayana quadratic has exactly one formal-series solution. -/
theorem existsUnique_quadratic : ∃! G : PowerSeries (Polynomial K),
    G = (1 + X * G) * (1 + C Polynomial.X * X * G) := by
  let c : PowerSeries (Polynomial K) := C Polynomial.X
  let T : PowerSeries (Polynomial K) → PowerSeries (Polynomial K) :=
    fun S => X * (1 + S) * (1 + c * S)
  obtain ⟨S, hS0, hST⟩ := exists_constantCoeff_eq_zero_apply_eq_self T
    (by intro a _; simp [T])
    (by
      intro a b j _ _ hab
      have heq : T a - T b = (a - b) * X * (1 + c + c * (a + b)) := by
        simp only [T]
        ring
      rw [heq, pow_succ]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hab (dvd_refl X)) _)
  let G := mk fun m => coeff (m + 1) S
  have hSG : X * G = S := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_X, zero_mul] using hS0.symm
    | succ n => simp [G]
  have hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G) := by
    apply mul_left_cancel₀ (X_ne_zero (R := Polynomial K))
    calc X * G = S := hSG
    _ = X * (1 + S) * (1 + c * S) := hST.symm
    _ = X * ((1 + X * G) * (1 + C Polynomial.X * X * G)) := by
      rw [← hSG]
      dsimp only [c]
      ring
  refine ⟨G, hG, ?_⟩
  intro H hH
  apply PowerSeries.ext
  intro m
  ext k
  rw [coeff_coeff_of_quadratic hH, coeff_coeff_of_quadratic hG]

/-- Coefficient extraction `[t^n] G(t, x t^r)` for a bivariate Narayana series. -/
def diagonal (G : PowerSeries (Polynomial ℝ)) (r n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (if r * k ≤ n then (coeff (n - r * k) G).coeff k else 0) * Polynomial.X ^ k

/-- Diagonal extraction from the quadratic series is the normalized matching product. -/
theorem diagonal_eq_narayanaDiagonal {G : PowerSeries (Polynomial ℝ)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (r n : ℕ) :
    diagonal G r n = narayanaDiagonal r n := by
  classical
  ext k
  simp only [diagonal, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, coeff_narayanaDiagonal]
  split_ifs with hk hr
  · rw [coeff_coeff_of_quadratic hG]
    rw [show n - r * k + 1 = n + 1 - r * k by lia]
  · rw [Nat.sub_eq_zero_of_le (by lia : n ≤ r * k),
      Nat.choose_eq_zero_of_lt (by nlinarith : 0 < k)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (by lia : n - r * k < k)]
    simp

/-- **Integral Narayana diagonals.** Every coefficient row of `G(t, x t^r)` has
constant term one, degree `⌊n / (r + 1)⌋`, and only negative real roots. -/
theorem diagonal_roots {G : PowerSeries (Polynomial ℝ)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (r n : ℕ) :
    (diagonal G r n).Splits ∧ (diagonal G r n).coeff 0 = 1 ∧
      (diagonal G r n).natDegree = n / (r + 1) ∧
      ∀ x ∈ (diagonal G r n).roots, x < 0 := by
  rw [diagonal_eq_narayanaDiagonal hG]
  exact ⟨narayanaDiagonal_splits r n, coeff_zero_narayanaDiagonal r n,
    natDegree_narayanaDiagonal r n, fun _ hx => roots_narayanaDiagonal_neg r n hx⟩

/-- The report's formulation over `ℚ[z]`: map the quadratic series into `ℝ[z]`
and extract any integral diagonal. Its roots are real and strictly negative. -/
theorem diagonal_map_rat_roots {G : PowerSeries (Polynomial ℚ)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (r n : ℕ) :
    let F := G.map (Polynomial.mapRingHom (Rat.castHom ℝ))
    (diagonal F r n).Splits ∧ (diagonal F r n).coeff 0 = 1 ∧
      (diagonal F r n).natDegree = n / (r + 1) ∧
      ∀ x ∈ (diagonal F r n).roots, x < 0 := by
  let φ := Polynomial.mapRingHom (Rat.castHom ℝ)
  have heq : G.map φ = (1 + X * G.map φ) * (1 + C Polynomial.X * X * G.map φ) := by
    have h := congrArg (PowerSeries.map φ) hG
    have hφ : φ Polynomial.X = Polynomial.X := Polynomial.map_X _
    simpa only [map_mul, map_add, map_one, map_X, map_C, hφ] using h
  exact diagonal_roots heq r n

end MatchingProduct
end RealRooted
