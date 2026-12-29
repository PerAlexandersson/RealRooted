module

public import RealRooted.BasisTransform.GeneratorClassificationRay
public import RealRooted.Hermite.Heat
public import Mathlib.Algebra.Polynomial.Taylor
import RealRooted.BasisTransform.GeneratorClassificationDegree
import RealRooted.BasisTransform.GeneratorClassificationTriangular
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic

/-!
# Monic triangular embeddings preserving real-rootedness on the line

Let `T` be an arbitrary linear map on `ℝ[X]` whose first `N + 1` monomial images are monic
of the expected degrees. We prove that every finite real power `Tᵗ`, `t ≥ 0`, preserves
standard real-rooted polynomials in the degree-`N` space if and only if the finite logarithm
of `T` is `a D - c D²` there, with `c ≥ 0`. In that case `Tᵗ` is the backward heat operator
`exp(-t c D²)` followed by the translation `X ↦ X + t a`.

Necessity reuses the repeated-root perturbation lemmas of the ray classification, now at
every real point: the differential coefficients of order at least three vanish, and the
second one is a polynomial of degree at most one that is nonpositive everywhere, hence a
nonpositive constant. For sufficiency we restrict the two commuting nilpotent generators
`a D` and `-c D²` to the finite degree space, split the exponential of their sum, and identify
the factors with a Taylor shift and with `gaussianHeat`.
Source: the line case of the monic corollary in RealRooted issue #2173, unpublished
manuscript.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.GeneratorClassification

private theorem natDegree_le_of_mem_degreeLT' {p : ℝ[X]} {n : ℕ}
    (h : p ∈ degreeLT ℝ (n + 1)) : p.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp h) m (by lia)

private theorem mem_degreeLT_of_natDegree_le {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    p ∈ degreeLT ℝ (n + 1) :=
  mem_degreeLT.mpr ((degree_le_of_natDegree_le h).trans_lt
    (by exact_mod_cast Nat.lt_succ_self n))

/-! ## Strictly degree-lowering generators on a finite degree space -/

/-- A map strictly lowering every degree filtration up to degree `N`. -/
private def IsLowering (N : ℕ) (L : Module.End ℝ ℝ[X]) : Prop :=
  ∀ n ≤ N, ∀ p ∈ degreeLT ℝ (n + 1), L p ∈ degreeLT ℝ n

private theorem IsLowering.mapsTo {N : ℕ} {L : Module.End ℝ ℝ[X]} (hL : IsLowering N L) :
    ∀ p ∈ degreeLT ℝ (N + 1), L p ∈ degreeLT ℝ (N + 1) :=
  fun p hp => degreeLT_mono N.le_succ (hL N le_rfl p hp)

private theorem IsLowering.pow_apply_eq_zero {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : IsLowering N L) {n : ℕ} (hn : n ≤ N) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    (L ^ (n + 1)) p = 0 := by
  induction n generalizing p with
  | zero =>
      rw [pow_one]
      exact degree_eq_bot.mp (by simpa using mem_degreeLT.mp (hL 0 hn p hp))
  | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (by lia) (hL (n + 1) hn p hp)

private theorem IsLowering.restriction_pow_eq_zero {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : IsLowering N L) : degreeRestriction N L hL.mapsTo ^ (N + 1) = 0 := by
  refine LinearMap.ext fun p => Subtype.ext ?_
  rw [degreeRestriction_pow_apply, hL.pow_apply_eq_zero le_rfl p.property]
  rfl

private theorem IsLowering.isNilpotent_smul {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : IsLowering N L) (t : ℝ) : IsNilpotent (t • degreeRestriction N L hL.mapsTo) :=
  ⟨N + 1, by rw [_root_.smul_pow, hL.restriction_pow_eq_zero, smul_zero]⟩

private theorem coe_exp_smul_degreeRestriction {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : IsLowering N L) (t : ℝ) (p : degreeLT ℝ (N + 1)) :
    (IsNilpotent.exp (t • degreeRestriction N L hL.mapsTo) p : ℝ[X]) =
      finiteEndomorphismExp N t L p := by
  have hpow : (t • degreeRestriction N L hL.mapsTo) ^ (N + 1) = 0 := by
    rw [_root_.smul_pow, hL.restriction_pow_eq_zero, smul_zero]
  rw [IsNilpotent.exp_eq_sum hpow, finiteEndomorphismExp_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, _root_.smul_pow,
    ← Rat.cast_smul_eq_qsmul ℝ, Submodule.coe_sum, Submodule.coe_smul,
    degreeRestriction_pow_apply, Rat.cast_inv, Rat.cast_natCast,
    smul_smul, smul_eq_C_mul, div_eq_mul_inv, mul_comm]

/-- The truncated exponential of a sum of commuting strictly lowering maps factors. -/
private theorem finiteEndomorphismExp_add_apply {N : ℕ} {A B : Module.End ℝ ℝ[X]}
    (hA : IsLowering N A) (hB : IsLowering N B) (hAB : Commute A B) (t : ℝ) {p : ℝ[X]}
    (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismExp N t (A + B) p =
      finiteEndomorphismExp N t A (finiteEndomorphismExp N t B p) := by
  have hS : IsLowering N (A + B) := fun n hn q hq =>
    Submodule.add_mem _ (hA n hn q hq) (hB n hn q hq)
  have hres : degreeRestriction N (A + B) hS.mapsTo =
      degreeRestriction N A hA.mapsTo + degreeRestriction N B hB.mapsTo :=
    LinearMap.ext fun q => Subtype.ext rfl
  have hc : Commute (degreeRestriction N A hA.mapsTo) (degreeRestriction N B hB.mapsTo) :=
    LinearMap.ext fun q => Subtype.ext (LinearMap.congr_fun hAB.eq q.1)
  have h := congrArg Subtype.val (LinearMap.congr_fun (IsNilpotent.exp_add_of_commute
    ((hc.smul_left t).smul_right t) (hA.isNilpotent_smul t) (hB.isNilpotent_smul t)) ⟨p, hp⟩)
  rw [← smul_add, ← hres, mul_apply_eq_comp] at h
  rw [← coe_exp_smul_degreeRestriction hS t ⟨p, hp⟩, h, coe_exp_smul_degreeRestriction hA t,
    coe_exp_smul_degreeRestriction hB t]

/-- Truncated exponentials only depend on the generator on the finite degree space. -/
private theorem finiteEndomorphismExp_congr {N : ℕ} {L L' : Module.End ℝ ℝ[X]}
    (hmaps : ∀ p ∈ degreeLT ℝ (N + 1), L' p ∈ degreeLT ℝ (N + 1))
    (h : ∀ p ∈ degreeLT ℝ (N + 1), L p = L' p) (t : ℝ) {p : ℝ[X]}
    (hp : p ∈ degreeLT ℝ (N + 1)) :
    finiteEndomorphismExp N t L p = finiteEndomorphismExp N t L' p := by
  have hpow (j : ℕ) : (L ^ j) p = (L' ^ j) p ∧ (L' ^ j) p ∈ degreeLT ℝ (N + 1) := by
    induction j with
    | zero => exact ⟨rfl, hp⟩
    | succ j ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih.1]
        exact ⟨h _ ih.2, hmaps _ ih.2⟩
  rw [finiteEndomorphismExp_apply, finiteEndomorphismExp_apply]
  exact sum_congr rfl fun j _ => by rw [(hpow j).1]

/-! ## The translation and heat factors -/

private theorem derivative_mem_degreeLT {n : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    derivative p ∈ degreeLT ℝ n := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_derivative, hp (m + 1) (by lia), zero_mul]

private theorem isLowering_smul_derivative (N : ℕ) (a : ℝ) :
    IsLowering N (a • derivative) := fun _ _ _ hp =>
  Submodule.smul_mem _ a (derivative_mem_degreeLT hp)

private theorem isLowering_smul_derivative_sq (N : ℕ) (c : ℝ) :
    IsLowering N (c • derivative ^ 2) := by
  intro n _ p hp
  refine Submodule.smul_mem _ c ?_
  rw [pow_two, mul_apply_eq_comp]
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_derivative, coeff_derivative, hp (m + 1 + 1) (by lia), zero_mul, zero_mul]

/-- The exponential of `a D` is the Taylor shift by `a` on the finite degree space. -/
private theorem finiteEndomorphismExp_smul_derivative (N : ℕ) (t a : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) :
    finiteEndomorphismExp N t (a • derivative) p = taylor (t * a) p := by
  ext n
  rw [taylor_coeff, eval_eq_sum_range' (n := N + 1)
    ((natDegree_hasseDeriv_le p n).trans_lt (by lia)), finiteEndomorphismExp_apply,
    finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [_root_.smul_pow, LinearMap.smul_apply, coeff_C_mul, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, pow_apply_eq_iterate, coeff_iterate_derivative, hasseDeriv_coeff, nsmul_eq_mul,
    Nat.descFactorial_eq_factorial_mul_choose,
    show (n + j).choose j = (j + n).choose n by rw [add_comm, Nat.choose_symm_add],
    add_comm n j]
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- The exponential of `-c D²` is the heat operator `gaussianHeat (-t c)` on the finite
degree space. -/
private theorem finiteEndomorphismExp_smul_derivative_sq (N : ℕ) (t c : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) :
    finiteEndomorphismExp N t ((-c) • derivative ^ 2) p = gaussianHeat (-(t * c)) p := by
  have hterm (j : ℕ) : C (t ^ j / (j.factorial : ℝ)) * (((-c) • derivative ^ 2) ^ j) p =
      C ((-(t * c)) ^ j / (j.factorial : ℝ)) * derivative^[2 * j] p := by
    rw [_root_.smul_pow, ← pow_mul, LinearMap.smul_apply, pow_apply_eq_iterate, smul_eq_C_mul,
      ← mul_assoc, ← C_mul]
    congr 2
    ring
  rw [gaussianHeat_eq_sum_even, finiteEndomorphismExp_apply]
  simp_rw [hterm]
  refine (sum_subset (range_mono (by lia)) fun j _ hj => ?_).symm
  rw [iterate_derivative_eq_zero (by simp only [Finset.mem_range] at hj; lia), mul_zero]

/-- If the finite logarithm is `a D - c D²` on the degree-`N` space, each finite power is
the heat operator `exp(-t c D²)` followed by the Taylor shift by `t a`. No sign or
monicity assumption is needed. -/
theorem finiteEndomorphismPower_eq_taylor_gaussianHeat (T : Module.End ℝ ℝ[X]) (N : ℕ)
    {a c : ℝ}
    (hlog : ∀ p : ℝ[X], p.natDegree ≤ N →
      finiteEndomorphismLog N T p = C a * derivative p - C c * derivative (derivative p))
    (t : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    finiteEndomorphismPower N t T p = taylor (t * a) (gaussianHeat (-(t * c)) p) := by
  have hA := isLowering_smul_derivative N a
  have hB := isLowering_smul_derivative_sq N (-c)
  have hAB : Commute (a • derivative) ((-c) • derivative ^ 2 : Module.End ℝ ℝ[X]) :=
    ((Commute.self_pow derivative 2).smul_left a).smul_right (-c)
  have hS : IsLowering N (a • derivative + (-c) • derivative ^ 2) := fun n hn q hq =>
    Submodule.add_mem _ (hA n hn q hq) (hB n hn q hq)
  have hpmem := mem_degreeLT_of_natDegree_le hp
  have hagree : ∀ q ∈ degreeLT ℝ (N + 1),
      finiteEndomorphismLog N T q =
        (a • derivative + (-c) • derivative ^ 2 : Module.End ℝ ℝ[X]) q := by
    intro q hq
    rw [hlog q (natDegree_le_of_mem_degreeLT' hq), LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, pow_two, mul_apply_eq_comp, smul_eq_C_mul, smul_eq_C_mul, C_neg]
    ring
  have hdeg : (finiteEndomorphismExp N t ((-c) • derivative ^ 2) p).natDegree ≤ N := by
    refine natDegree_le_of_mem_degreeLT' ?_
    rw [← coe_exp_smul_degreeRestriction hB t ⟨p, hpmem⟩]
    exact Subtype.property _
  rw [finiteEndomorphismPower_apply_eq_exp, finiteEndomorphismExp_congr hS.mapsTo hagree t hpmem,
    finiteEndomorphismExp_add_apply hA hB hAB t hpmem,
    finiteEndomorphismExp_smul_derivative N t a hdeg,
    finiteEndomorphismExp_smul_derivative_sq N t c hp]

/-! ## The line classification -/

private theorem preserves_line_of_generator (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) {a c : ℝ} (hc : 0 ≤ c)
    (hlog : ∀ p : ℝ[X], p.natDegree ≤ N →
      finiteEndomorphismLog N T p = C a * derivative p - C c * derivative (derivative p)) :
    ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (finiteEndomorphismPower N t T p) := by
  intro t ht p hpN _ hp
  have hne := finiteEndomorphismPower_ne_zero T N hT t hp.ne_zero hpN
  rw [finiteEndomorphismPower_eq_taylor_gaussianHeat T N hlog t hpN] at hne ⊢
  refine ⟨hne, ?_, fun _ _ => Set.mem_univ _⟩
  rw [taylor_apply]
  exact (gaussianHeat_splits (neg_nonpos.mpr (mul_nonneg ht hc)) hp.splits).comp_X_add_C _

private theorem line_generator_of_preserves (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 2 ≤ N)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (finiteEndomorphismPower N t T p)) :
    ∃ a c : ℝ, 0 ≤ c ∧ ∀ p : ℝ[X], p.natDegree ≤ N →
      finiteEndomorphismLog N T p = C a * derivative p - C c * derivative (derivative p) := by
  obtain ⟨β, γ, hβγ⟩ : ∃ β γ : ℝ,
      differentialCoefficient (finiteEndomorphismLog N T) 2 = C β * X + C γ :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one
      (natDegree_differentialCoefficient_log_two_le T N hT hN)⟩
  have hneg (r : ℝ) : β * r + γ ≤ 0 := by
    have h := eval_differentialCoefficient_two_nonpos T N hT hpres (Set.mem_univ r) hN
    rw [hβγ] at h
    simpa only [eval_add, eval_mul, eval_C, eval_X] using h
  have hβ : β = 0 := by
    by_contra hβ
    have h := hneg ((|γ| + 1) / β)
    rw [mul_div_cancel₀ _ hβ] at h
    linarith [neg_abs_le γ]
  have hγ : γ ≤ 0 := by simpa using hneg 0
  refine ⟨(finiteEndomorphismLog N T X).coeff 0, -γ, neg_nonneg.mpr hγ, fun p hp => ?_⟩
  rw [apply_eq_of_differentialCoefficient _ hN (differentialCoefficient_log_zero T N hT)
    (fun m hm hmN => differentialCoefficient_eq_zero_of_infinite T N hT Set.infinite_univ
      hpres hm hmN) hp, differentialCoefficient_log_one T N hT (by lia), hβγ, hβ, C_0,
    zero_mul, zero_add, C_neg]
  ring

/-- **Line classification of monic triangular embeddings.** For `N ≥ 2`, every finite power
`Tᵗ`, `t ≥ 0`, of a monic triangular map preserves standard real-rooted polynomials in the
degree-`N` space iff its finite logarithm is `a D - c D²` there with `c ≥ 0`. -/
theorem finiteEndomorphismPower_preserves_line_iff (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 2 ≤ N) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (finiteEndomorphismPower N t T p)) ↔
      ∃ a c : ℝ, 0 ≤ c ∧ ∀ p : ℝ[X], p.natDegree ≤ N →
        finiteEndomorphismLog N T p =
          C a * derivative p - C c * derivative (derivative p) := by
  constructor
  · exact line_generator_of_preserves T N hT hN
  · rintro ⟨a, c, hc, hlog⟩
    exact preserves_line_of_generator T N hT hc hlog

end RealRooted.GeneratorClassification
