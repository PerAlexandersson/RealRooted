module

public import RealRooted.CombinatorialExamples.MatchingProduct
public import Mathlib.RingTheory.PowerSeries.Basic
import RealRooted.PowerSeries.Narayana.GeneratingFunction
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

omit [CharZero K] in
/-- A solution of the Narayana quadratic is the Narayana Lagrange series divided by `X`. -/
private theorem X_mul_eq_series {G : PowerSeries (Polynomial K)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) : X * G = NarayanaSeries.series :=
  NarayanaSeries.eq_series_of_eq (by linear_combination X * hG)

/-- Lagrange inversion for any solution of the Narayana quadratic. -/
theorem coeff_mul_succ_of_quadratic {G : PowerSeries (Polynomial K)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (m : ℕ) :
    (m + 1 : Polynomial K) * coeff m G = coeff m (kernel ^ (m + 1)) := by
  have h := NarayanaSeries.succ_mul_coeff_series (A := K) m
  rwa [← X_mul_eq_series hG, coeff_succ_X_mul] at h

omit [CharZero K] in
/-- The two coefficients in the Lagrange kernel are binomial coefficients. -/
theorem coeff_coeff_kernel_pow (p m k : ℕ) :
    (coeff m (kernel ^ p)).coeff k =
      if k ≤ m then (p.choose k : K) * (p.choose (m - k) : K) else 0 :=
  NarayanaSeries.coeff_coeff_kernel_pow p m k

/-- The coefficient formula for the unique quadratic Narayana series. -/
theorem coeff_coeff_of_quadratic {G : PowerSeries (Polynomial K)}
    (hG : G = (1 + X * G) * (1 + C Polynomial.X * X * G)) (m k : ℕ) :
    (coeff m G).coeff k =
      (m.choose k : K) * ((m + 1).choose k : K) / (k + 1) := by
  have h := NarayanaSeries.succ_mul_coeff_coeff_series (A := K) m k
  rw [← X_mul_eq_series hG, coeff_succ_X_mul] at h
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk] at h
    have hb := congrArg (Nat.cast (R := K)) (Nat.add_one_mul_choose_eq m k)
    push_cast at hb
    rw [eq_div_iff (by exact_mod_cast k.succ_ne_zero)]
    refine mul_left_cancel₀ (by exact_mod_cast m.succ_ne_zero : (m : K) + 1 ≠ 0) ?_
    linear_combination ((k : K) + 1) * h - ((m + 1).choose k : K) * hb
  · rw [ite_eq_right hk] at h
    simpa [Nat.choose_eq_zero_of_lt (by lia : m < k), Nat.cast_add_one_ne_zero] using h

/-- The Narayana quadratic has exactly one formal-series solution. -/
theorem existsUnique_quadratic : ∃! G : PowerSeries (Polynomial K),
    G = (1 + X * G) * (1 + C Polynomial.X * X * G) := by
  obtain ⟨G, hG⟩ := X_dvd_iff.mpr (NarayanaSeries.constantCoeff_series (A := K))
  have h := NarayanaSeries.series_eq (A := K)
  rw [hG] at h
  have hG' : G = (1 + X * G) * (1 + C Polynomial.X * X * G) :=
    mul_left_cancel₀ (X_ne_zero (R := Polynomial K)) (by linear_combination h)
  refine ⟨G, hG', fun H hH => ?_⟩
  ext m k
  rw [coeff_coeff_of_quadratic hH, coeff_coeff_of_quadratic hG']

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
  · rw [coeff_coeff_of_quadratic hG, show n - r * k + 1 = n + 1 - r * k by lia]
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
