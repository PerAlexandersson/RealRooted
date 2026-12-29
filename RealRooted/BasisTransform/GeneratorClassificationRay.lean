module

public import RealRooted.BasisTransform.SemigroupClassification
public import RealRooted.BasisTransform.GeneratorClassificationExpansion
public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import RealRooted.BasisTransform.GeneratorClassificationDegree
import RealRooted.BasisTransform.GeneratorClassificationPerturbation
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

/-!
# Monic triangular embeddings preserving the nonpositive ray

Let `T` be an arbitrary linear map on `ℝ[X]` whose first `N + 1` monomial images are monic
of the expected degrees, and let `Tᵗ` be its finite real powers. We prove that every `Tᵗ`,
`t ≥ 0`, preserves standard polynomials with nonpositive roots in the degree-`N` space if
and only if the finite logarithm of `T` is `a D + b X D²` there, with `a, b ≥ 0`;
equivalently `(log T) Xⁿ = n (a + b (n - 1)) Xⁿ⁻¹`.

Necessity follows the repeated-root perturbation argument: the first variation of
`(X - r)ᵐ` at `r` is `m! qₘ(r)`, where `qₘ` is the differential coefficient of the
logarithm, so `qₘ = 0` for `m ≥ 3` and `q₂ ≤ 0` on the root set. At the endpoint, the
coefficients of the image of `X²` are nonnegative, which forces `q₂(0) = 0`. The
perturbation lemmas in this file are stated for an arbitrary root set and are reused for
the real line. Sufficiency identifies the finite powers with the explicit ray semigroup.
Source: the finite logarithm criterion and monic corollary in RealRooted issue #2173,
unpublished manuscript.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology

namespace RealRooted.GeneratorClassification

/-- The finite power is the truncated exponential of the finite logarithm. -/
theorem finiteEndomorphismPower_apply_eq_exp (N : ℕ) (t : ℝ) (T : Module.End ℝ ℝ[X])
    (p : ℝ[X]) :
    finiteEndomorphismPower N t T p = finiteEndomorphismExp N t (finiteEndomorphismLog N T) p := by
  rw [finiteEndomorphismPower_apply, finiteEndomorphismExp_apply]

/-- Two linear maps agreeing on the monomials of degree at most `N` agree on the whole
degree-`N` space. -/
theorem linearMap_eq_of_X_pow {N : ℕ} {f g : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (h : ∀ n ≤ N, f (X ^ n) = g (X ^ n)) {p : ℝ[X]} (hp : p.natDegree ≤ N) : f p = g p := by
  rw [p.as_sum_range' (N + 1) (by lia)]
  simp only [map_sum, ← smul_X_eq_monomial, map_smul]
  exact sum_congr rfl fun n hn => by rw [h n (by simp only [Finset.mem_range] at hn; lia)]

private theorem natDegree_le_of_mem_degreeLT {p : ℝ[X]} {n : ℕ}
    (h : p ∈ degreeLT ℝ (n + 1)) : p.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp h) m (by lia)

private theorem X_pow_mem_degreeLT (n : ℕ) : (X ^ n : ℝ[X]) ∈ degreeLT ℝ (n + 1) :=
  mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self n)

/-- A finite power of a monic triangular map does not annihilate any nonzero input of the
finite degree space. -/
theorem finiteEndomorphismPower_ne_zero (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n)
    (t : ℝ) {p : ℝ[X]} (hp0 : p ≠ 0) (hpN : p.natDegree ≤ N) :
    finiteEndomorphismPower N t T p ≠ 0 := by
  intro h
  have hd := mem_degreeLT.mp (finiteEndomorphismPower_sub_mem_degreeLT T N hT t hpN
    (mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))))
  rw [h, zero_sub, degree_neg, degree_eq_natDegree hp0] at hd
  exact lt_irrefl _ hd

/-! ## First variations and repeated-root perturbations -/

/-- The first variation of a truncated exponential, read through any linear functional. -/
theorem tendsto_sub_div_finiteEndomorphismExp (N : ℕ) (hN : 1 ≤ N) (L : Module.End ℝ ℝ[X])
    (φ : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n => (φ (finiteEndomorphismExp N (s n) L p) - φ p) / s n) atTop
      (𝓝 (φ (L p))) := by
  let g : ℝ → ℝ := fun u => ∑ j ∈ range (N + 1),
    if j = 0 then 0 else u ^ (j - 1) / (j.factorial : ℝ) * φ ((L ^ j) p)
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_const
    · exact ((continuous_pow _).div_const _).mul continuous_const
  have hg0 : g 0 = φ (L p) := by
    simp only [g]
    rw [sum_eq_single 1]
    · simp
    · intro j _ hj
      split_ifs with h0
      · rfl
      · rw [zero_pow (by lia), zero_div, zero_mul]
    · intro h
      simp only [Finset.mem_range] at h
      lia
  have heq (n : ℕ) : (φ (finiteEndomorphismExp N (s n) L p) - φ p) / s n = g (s n) := by
    rw [div_eq_iff (hs0 n)]
    simp only [g, finiteEndomorphismExp_apply, map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [sum_range_succ', sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, one_apply_eq_self,
      add_sub_cancel_right, Nat.add_one_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [← hg0]
  exact ((hg.tendsto 0).comp hs).congr fun n => (heq n).symm

/-- At a point of the root set, the repeated-root perturbation of `(X - r)ᵐ` under
root-preserving finite powers produces a split binomial whose constant term is the first
variation at `r`. -/
theorem splits_X_pow_add_C_eval_finiteEndomorphismLog (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) {S : Set ℝ}
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (finiteEndomorphismPower N t T p))
    {r : ℝ} (hr : r ∈ S) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (X ^ m + C ((finiteEndomorphismLog N T ((X - C r) ^ m)).eval r) : ℝ[X]).Splits := by
  set p : ℝ[X] := (X - C r) ^ m with hpdef
  have hpm : p.Monic := (monic_X_sub_C r).pow m
  have hpd : p.natDegree = m := by simp [p]
  have hpN : p.natDegree ≤ N := hpd ▸ hmN
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 (n : ℕ) : 0 < ε n := by positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P : ℕ → ℝ[X] := fun n => taylor r (finiteEndomorphismPower N (ε n ^ m) T p)
  have hout (n : ℕ) := hpres (ε n ^ m) (by positivity) p hpN
    (by rw [hpm.leadingCoeff]; norm_num) ((IsRealRootedIn.X_sub_C hr).pow m)
  have h := splits_X_pow_add_C_of_scaled_coeff_tendsto (m := m) (by lia) P ε
    (fun k => (taylor r (finiteEndomorphismLog N T p)).coeff k)
    (fun n => by
      simpa only [P, taylor_apply] using
        (finiteEndomorphismPower_monic T N hT _ hpm hpN).comp_X_add_C r)
    (fun n => by
      simp only [P]
      rw [natDegree_taylor, finiteEndomorphismPower_natDegree T N hT _ hpm hpN, hpd])
    (fun n => by simpa only [P, taylor_apply] using (hout n).splits.comp_X_add_C r)
    (fun n => (hε0 n).ne') hε ?_
  · simpa only [taylor_coeff_zero] using h
  intro k hk
  have hφ : ((lcoeff ℝ k).comp (taylor r)) p = 0 := by
    simp [p, taylor_pow, taylor_X_sub_C, coeff_X_pow, hk.ne]
  have hs : Tendsto (fun n => ε n ^ m) atTop (𝓝 0) := by
    simpa only [zero_pow (by lia : m ≠ 0)] using hε.pow m
  have hlim := tendsto_sub_div_finiteEndomorphismExp N (by lia) (finiteEndomorphismLog N T)
    ((lcoeff ℝ k).comp (taylor r)) p hs (fun n => pow_ne_zero _ (hε0 n).ne')
  rw [hφ] at hlim
  simpa only [P, sub_zero, LinearMap.comp_apply, lcoeff_apply,
    finiteEndomorphismPower_apply_eq_exp] using hlim

/-- Evaluating the image of `(X - r)ᵐ` at `r` isolates the `m`-th differential coefficient. -/
theorem eval_apply_X_sub_C_pow (L : Module.End ℝ ℝ[X]) {N m : ℕ} (hm : m ≤ N) (r : ℝ) :
    (L ((X - C r) ^ m)).eval r = m.factorial * (differentialCoefficient L m).eval r := by
  rw [← differentialOperator_differentialCoefficient_apply L N (p := (X - C r) ^ m)
    (by simpa using hm)]
  change (∑ k ∈ range (N + 1),
    differentialCoefficient L k * derivative^[k] ((X - C r) ^ m)).eval r = _
  rw [eval_finsetSum, sum_eq_single m]
  · simp [iterate_derivative_X_sub_pow_self, mul_comm]
  · intro k _ hk
    rw [iterate_derivative_X_sub_pow, eval_mul]
    rcases lt_or_gt_of_ne hk with h | h
    · simp [Nat.sub_ne_zero_of_lt h]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  · intro h
    simp only [Finset.mem_range] at h
    lia

/-- On the root set, the differential coefficients of order at least three vanish. -/
theorem eval_differentialCoefficient_eq_zero (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) {S : Set ℝ}
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (finiteEndomorphismPower N t T p))
    {r : ℝ} (hr : r ∈ S) {m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    (differentialCoefficient (finiteEndomorphismLog N T) m).eval r = 0 := by
  have h := (splits_X_pow_add_C_iff hm _).mp
    (splits_X_pow_add_C_eval_finiteEndomorphismLog T N hT hpres hr (by lia) hmN)
  rw [eval_apply_X_sub_C_pow _ hmN] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

/-- On the root set, the second differential coefficient is nonpositive. -/
theorem eval_differentialCoefficient_two_nonpos (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) {S : Set ℝ}
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (finiteEndomorphismPower N t T p))
    {r : ℝ} (hr : r ∈ S) (hN : 2 ≤ N) :
    (differentialCoefficient (finiteEndomorphismLog N T) 2).eval r ≤ 0 := by
  have h := constant_nonpos_of_splits_X_sq_add_C
    (splits_X_pow_add_C_eval_finiteEndomorphismLog T N hT hpres hr (by lia) hN)
  rw [eval_apply_X_sub_C_pow _ hN] at h
  norm_num at h
  linarith

/-- A differential coefficient vanishing on an infinite root set is zero. -/
theorem differentialCoefficient_eq_zero_of_infinite (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) {S : Set ℝ}
    (hS : S.Infinite)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (finiteEndomorphismPower N t T p))
    {m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    differentialCoefficient (finiteEndomorphismLog N T) m = 0 :=
  eq_zero_of_infinite_isRoot _ (hS.mono fun _ hr =>
    eval_differentialCoefficient_eq_zero T N hT hpres hr hm hmN)

/-! ## The low-order differential coefficients of a triangular logarithm -/

/-- The finite logarithm of a monic triangular map annihilates constants. -/
theorem finiteEndomorphismLog_one_eq_zero (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) :
    finiteEndomorphismLog N T 1 = 0 := by
  have hz := finiteEndomorphismLog_mem_degreeLT T N hT (Nat.zero_le N) (X_pow_mem_degreeLT 0)
  rw [pow_zero] at hz
  exact degree_eq_bot.mp (by simpa using mem_degreeLT.mp hz)

/-- The zeroth differential coefficient of a monic triangular logarithm vanishes. -/
theorem differentialCoefficient_log_zero (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) :
    differentialCoefficient (finiteEndomorphismLog N T) 0 = 0 := by
  have h := sum_differentialCoefficient_X_pow (finiteEndomorphismLog N T) 0
  simpa [finiteEndomorphismLog_one_eq_zero T N hT] using h

/-- The first differential coefficient of a monic triangular logarithm is the constant
`(log T) X`. -/
theorem differentialCoefficient_log_one (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 1 ≤ N) :
    differentialCoefficient (finiteEndomorphismLog N T) 1 =
      C ((finiteEndomorphismLog N T X).coeff 0) := by
  have h := sum_differentialCoefficient_X_pow (finiteEndomorphismLog N T) 1
  have h' : differentialCoefficient (finiteEndomorphismLog N T) 1 =
      finiteEndomorphismLog N T X := by
    simpa [Fin.sum_univ_succ, differentialCoefficient_log_zero T N hT] using h
  have hd := natDegree_le_of_mem_degreeLT (finiteEndomorphismLog_mem_degreeLT T N hT hN
    (by simpa using X_pow_mem_degreeLT 1))
  rw [h']
  exact eq_C_of_natDegree_le_zero hd

/-- The second differential coefficient of a monic triangular logarithm has degree at
most one. -/
theorem natDegree_differentialCoefficient_log_two_le (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 2 ≤ N) :
    (differentialCoefficient (finiteEndomorphismLog N T) 2).natDegree ≤ 1 := by
  have h := sum_differentialCoefficient_X_pow (finiteEndomorphismLog N T) 2
  have h2 : 2 * differentialCoefficient (finiteEndomorphismLog N T) 2 =
      finiteEndomorphismLog N T (X ^ 2) -
        2 * X * C ((finiteEndomorphismLog N T X).coeff 0) := by
    rw [← h]
    simp [Fin.sum_univ_succ, differentialCoefficient_log_zero T N hT,
      differentialCoefficient_log_one T N hT (by lia)]
    ring
  have hd := natDegree_le_of_mem_degreeLT (finiteEndomorphismLog_mem_degreeLT T N hT hN
    (X_pow_mem_degreeLT 2))
  have hle : (C 2 * differentialCoefficient (finiteEndomorphismLog N T) 2).natDegree ≤ 1 := by
    rw [map_ofNat C 2, h2, mul_comm (2 * X), ← mul_assoc, ← map_ofNat C 2, ← C_mul]
    exact (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  rwa [natDegree_C_mul (by norm_num)] at hle

/-- If the zeroth and all differential coefficients of order at least three vanish, the map
is a second-order differential operator on the degree-`N` space. -/
theorem apply_eq_of_differentialCoefficient (L : Module.End ℝ ℝ[X]) {N : ℕ} (hN : 2 ≤ N)
    (h0 : differentialCoefficient L 0 = 0)
    (h3 : ∀ m, 3 ≤ m → m ≤ N → differentialCoefficient L m = 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    L p = differentialCoefficient L 1 * derivative p +
      differentialCoefficient L 2 * derivative (derivative p) := by
  rw [← differentialOperator_differentialCoefficient_apply L N hp]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by lia⟩
  change ∑ k ∈ range (M + 2 + 1), differentialCoefficient L k * derivative^[k] p = _
  rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_eq_zero]
  · simp only [h0, zero_mul, add_zero, zero_add, Nat.reduceAdd, Function.iterate_succ,
      Function.comp_apply, Function.iterate_zero, id_eq]
    exact add_comm _ _
  · intro k hk
    rw [h3 (k + 1 + 1 + 1) (by lia) (by simp only [Finset.mem_range] at hk; lia), zero_mul]

/-! ## The ray: necessity -/

private theorem coeff_finiteEndomorphismLog_nonneg (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 1 ≤ N)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (finiteEndomorphismPower N t T p))
    {p : ℝ[X]} (hp : p.Monic) (hpN : p.natDegree ≤ N)
    (hroot : IsRealRootedIn (Set.Iic 0) p) {k : ℕ} (hk : p.coeff k = 0) :
    0 ≤ (finiteEndomorphismLog N T p).coeff k := by
  have hlim := tendsto_sub_div_finiteEndomorphismExp N hN (finiteEndomorphismLog N T)
    (lcoeff ℝ k) p tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by positivity)
  refine ge_of_tendsto' hlim fun n => ?_
  have hs : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hout := hpres _ hs p hpN (by rw [hp.leadingCoeff]; norm_num) hroot
  have hmon := finiteEndomorphismPower_monic T N hT (1 / ((n : ℝ) + 1)) hp hpN
  have hnn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hout.splits).2
    ⟨by rw [HasPosLeadingCoeff, hmon.leadingCoeff]; norm_num,
      fun r hr => hout.mem_of_mem_roots hr⟩).1 k
  rw [finiteEndomorphismPower_apply_eq_exp] at hnn
  simp only [lcoeff_apply, hk, sub_zero]
  exact div_nonneg hnn hs

private theorem ray_generator_of_preserves (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 2 ≤ N)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (finiteEndomorphismPower N t T p)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ p : ℝ[X], p.natDegree ≤ N →
      finiteEndomorphismLog N T p = C a * derivative p + C b * X * derivative (derivative p) := by
  have ha : 0 ≤ (finiteEndomorphismLog N T X).coeff 0 := by
    simpa using coeff_finiteEndomorphismLog_nonneg T N hT (by lia) hpres monic_X
      (by simp; lia) (IsRealRootedIn.X (by simp)) (k := 0) (by simp)
  have he : 0 ≤ (differentialCoefficient (finiteEndomorphismLog N T) 2).eval 0 := by
    have h := coeff_finiteEndomorphismLog_nonneg T N hT (by lia) hpres (monic_X.pow 2)
      (by simp; lia) ((IsRealRootedIn.X (by simp)).pow 2) (k := 0) (by simp)
    rw [coeff_zero_eq_eval_zero, show (X : ℝ[X]) ^ 2 = (X - C 0) ^ 2 by simp,
      eval_apply_X_sub_C_pow _ hN] at h
    norm_num at h
    exact h
  have hc0 : (differentialCoefficient (finiteEndomorphismLog N T) 2).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact le_antisymm (eval_differentialCoefficient_two_nonpos T N hT hpres
      (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hN) he
  have hq2 : differentialCoefficient (finiteEndomorphismLog N T) 2 =
      C ((differentialCoefficient (finiteEndomorphismLog N T) 2).coeff 1) * X := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one
      (natDegree_differentialCoefficient_log_two_le T N hT hN)]
    rw [hc0, C_0, add_zero]
  have hb : 0 ≤ (differentialCoefficient (finiteEndomorphismLog N T) 2).coeff 1 := by
    have h := eval_differentialCoefficient_two_nonpos T N hT hpres
      (show (-1 : ℝ) ∈ Set.Iic 0 by norm_num) hN
    rw [hq2] at h
    simp only [eval_mul, eval_C, eval_X] at h
    linarith
  obtain ⟨b, hbq, hb0⟩ : ∃ b : ℝ,
      differentialCoefficient (finiteEndomorphismLog N T) 2 = C b * X ∧ 0 ≤ b := ⟨_, hq2, hb⟩
  refine ⟨_, b, ha, hb0, fun p hp => ?_⟩
  rw [apply_eq_of_differentialCoefficient _ hN (differentialCoefficient_log_zero T N hT)
    (fun m hm hmN => differentialCoefficient_eq_zero_of_infinite T N hT (Set.Iic_infinite 0)
      hpres hm hmN) hp, differentialCoefficient_log_one T N hT (by lia), hbq]

/-! ## The ray: sufficiency -/

/-- The descending products giving the weights of the powers of the ray generator. -/
private def rayWeight (a b : ℝ) (n j : ℕ) : ℝ :=
  ∏ i ∈ range j, (((n : ℝ) - i) * (a + b * ((n : ℝ) - 1 - i)))

private theorem rayWeight_eq_zero {a b : ℝ} {n j : ℕ} (h : n < j) : rayWeight a b n j = 0 :=
  prod_eq_zero (Finset.mem_range.mpr h) (by simp)

private theorem rayWeight_succ (a b : ℝ) (n j : ℕ) :
    rayWeight a b n (j + 1) =
      rayWeight a b n j * (((n : ℝ) - j) * (a + b * ((n : ℝ) - 1 - j))) :=
  prod_range_succ _ _

/-- The ray generator `a D + b X D²` on a monomial. -/
theorem ray_generator_X_pow (a b : ℝ) (m : ℕ) :
    C a * derivative (X ^ m) + C b * X * derivative (derivative (X ^ m)) =
      C ((m : ℝ) * (a + b * ((m : ℝ) - 1))) * X ^ (m - 1) := by
  rcases m with _ | _ | m
  · simp
  · simp
  · rw [derivative_X_pow, derivative_C_mul_X_pow]
    simp only [show m + 2 - 1 = m + 1 by lia, show m + 1 - 1 = m by lia]
    push_cast
    simp only [map_mul, map_add, map_sub, map_one, map_natCast]
    ring

private theorem pow_apply_X_pow_ray {Λ : Module.End ℝ ℝ[X]} {N : ℕ} {a b : ℝ}
    (hΛ : ∀ m ≤ N, Λ (X ^ m) = C ((m : ℝ) * (a + b * ((m : ℝ) - 1))) * X ^ (m - 1))
    {n : ℕ} (hn : n ≤ N) (j : ℕ) :
    (Λ ^ j) (X ^ n) = C (rayWeight a b n j) * X ^ (n - j) := by
  induction j with
  | zero => simp [rayWeight]
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, ← smul_eq_C_mul, map_smul, hΛ (n - j) (by lia),
        smul_eq_C_mul, ← mul_assoc, ← C_mul, rayWeight_succ]
      have hw : rayWeight a b n j * (((n - j : ℕ) : ℝ) * (a + b * (((n - j : ℕ) : ℝ) - 1))) =
          rayWeight a b n j * (((n : ℝ) - j) * (a + b * ((n : ℝ) - 1 - j))) := by
        rcases lt_trichotomy j n with h | rfl | h
        · rw [Nat.cast_sub h.le]
          ring
        · simp
        · simp [rayWeight_eq_zero h]
      rw [hw, Nat.sub_sub]

private theorem coeff_finiteEndomorphismExp_X_pow_ray {Λ : Module.End ℝ ℝ[X]} {N : ℕ}
    {a b : ℝ}
    (hΛ : ∀ m ≤ N, Λ (X ^ m) = C ((m : ℝ) * (a + b * ((m : ℝ) - 1))) * X ^ (m - 1))
    (t : ℝ) {n k : ℕ} (hn : n ≤ N) (hk : k ≤ n) :
    (finiteEndomorphismExp N t Λ (X ^ n)).coeff k =
      t ^ (n - k) / ((n - k).factorial : ℝ) * rayWeight a b n (n - k) := by
  rw [finiteEndomorphismExp_apply, finsetSum_coeff, sum_eq_single (n - k)]
  · rw [pow_apply_X_pow_ray hΛ hn, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · ring
    · exact absurd (by lia) h
  · intro j _ hj
    rw [pow_apply_X_pow_ray hΛ hn, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · rw [rayWeight_eq_zero (by lia)]
      ring
    · ring
  · intro h
    exact absurd (Finset.mem_range.mpr (by lia)) h

private theorem coeff_X_mul_derivative' (B : ℝ[X]) (k : ℕ) :
    (X * derivative B).coeff k = (k : ℝ) * B.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private theorem coeff_of_ode {B : ℝ[X]} {n : ℕ} {s u : ℝ}
    (h : C (n : ℝ) * B = (X + C s) * derivative B + C u * X * derivative (derivative B))
    (k : ℕ) :
    ((n : ℝ) - k) * B.coeff k = ((k : ℝ) + 1) * (s + u * k) * B.coeff (k + 1) := by
  have hk := congrArg (fun q => q.coeff k) h
  simp only [coeff_C_mul, add_mul, coeff_add, mul_assoc, coeff_X_mul_derivative',
    coeff_derivative] at hk
  linear_combination hk

private theorem coeff_raySemigroupBasis (a b t : ℝ) (n : ℕ) {d : ℕ} (hd : d ≤ n) :
    (raySemigroupBasis a b t n).coeff (n - d) =
      t ^ d / (d.factorial : ℝ) * rayWeight a b n d := by
  induction d with
  | zero =>
      have h := (raySemigroupBasis_monic a b t n).coeff_natDegree
      rw [raySemigroupBasis_natDegree] at h
      simp [rayWeight, h]
  | succ d ih =>
      have hrec := coeff_of_ode (raySemigroupBasis_differential a b t n) (n - (d + 1))
      rw [show n - (d + 1) + 1 = n - d by lia, ih (by lia)] at hrec
      have hcast : ((n - (d + 1) : ℕ) : ℝ) = n - (d + 1) := by
        rw [Nat.cast_sub hd]
        push_cast
        ring
      rw [hcast] at hrec
      have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
      have hf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
      apply mul_left_cancel₀ hd1
      rw [show ((d : ℝ) + 1) * (raySemigroupBasis a b t n).coeff (n - (d + 1)) =
        ((n : ℝ) - (n - (d + 1))) * (raySemigroupBasis a b t n).coeff (n - (d + 1)) by ring,
        hrec, rayWeight_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring

private theorem finiteEndomorphismExp_X_pow_ray {Λ : Module.End ℝ ℝ[X]} {N : ℕ} {a b : ℝ}
    (hΛ : ∀ m ≤ N, Λ (X ^ m) = C ((m : ℝ) * (a + b * ((m : ℝ) - 1))) * X ^ (m - 1))
    (t : ℝ) {n : ℕ} (hn : n ≤ N) :
    finiteEndomorphismExp N t Λ (X ^ n) = raySemigroupBasis a b t n := by
  ext k
  by_cases hk : k ≤ n
  · rw [coeff_finiteEndomorphismExp_X_pow_ray hΛ t hn hk]
    have h := coeff_raySemigroupBasis a b t n (d := n - k) (by lia)
    rw [Nat.sub_sub_self hk] at h
    exact h.symm
  · rw [coeff_eq_zero_of_natDegree_lt (p := raySemigroupBasis a b t n)
      (by rw [raySemigroupBasis_natDegree]; lia), finiteEndomorphismExp_apply, finsetSum_coeff]
    refine sum_eq_zero fun j _ => ?_
    rw [pow_apply_X_pow_ray hΛ hn, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · lia
    · ring

/-- If the finite logarithm is the ray generator `a D + b X D²` on the degree-`N` space, every
finite power is the explicit ray semigroup there. No sign or monicity assumption is needed. -/
theorem finiteEndomorphismPower_eq_raySemigroupTransform (T : Module.End ℝ ℝ[X]) (N : ℕ)
    {a b : ℝ}
    (hlog : ∀ p : ℝ[X], p.natDegree ≤ N →
      finiteEndomorphismLog N T p = C a * derivative p + C b * X * derivative (derivative p))
    (t : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    finiteEndomorphismPower N t T p = raySemigroupTransform a b t p := by
  have hΛ (m : ℕ) (hm : m ≤ N) : finiteEndomorphismLog N T (X ^ m) =
      C ((m : ℝ) * (a + b * ((m : ℝ) - 1))) * X ^ (m - 1) := by
    rw [hlog _ (by simpa using hm), ray_generator_X_pow]
  have h := linearMap_eq_of_X_pow (f := finiteEndomorphismExp N t (finiteEndomorphismLog N T))
    (g := raySemigroupEnd a b t) (fun n hn => by
      rw [raySemigroupEnd_apply, raySemigroupTransform_X_pow,
        finiteEndomorphismExp_X_pow_ray hΛ t hn]) hp
  rw [finiteEndomorphismPower_apply_eq_exp, h, raySemigroupEnd_apply]

private theorem preserves_ray_of_generator (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlog : ∀ p : ℝ[X], p.natDegree ≤ N →
      finiteEndomorphismLog N T p = C a * derivative p + C b * X * derivative (derivative p)) :
    ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (finiteEndomorphismPower N t T p) := by
  intro t ht p hpN hlc hp
  have hpf : IsPFPolynomial p := IsPFPolynomial.of_realRooted_nonneg
    ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hp.splits).2
      ⟨hlc, fun r hr => hp.mem_of_mem_roots hr⟩).1 hp.splits
  have hout := raySemigroupTransform_isPFPolynomial ha hb ht hpf
  have hne := finiteEndomorphismPower_ne_zero T N hT t hp.ne_zero hpN
  rw [finiteEndomorphismPower_eq_raySemigroupTransform T N hlog t hpN] at hne ⊢
  exact ⟨hne, hout.splits, fun r hr => hout.roots_nonpos r hr⟩

/-! ## The ray classification -/

/-- **Ray classification of monic triangular embeddings.** For `N ≥ 2`, every finite power
`Tᵗ`, `t ≥ 0`, of a monic triangular map preserves standard polynomials with nonpositive
roots in the degree-`N` space iff its finite logarithm is `a D + b X D²` there with
`a, b ≥ 0`. -/
theorem finiteEndomorphismPower_preserves_ray_iff (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 2 ≤ N) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (finiteEndomorphismPower N t T p)) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ p : ℝ[X], p.natDegree ≤ N →
        finiteEndomorphismLog N T p =
          C a * derivative p + C b * X * derivative (derivative p) := by
  constructor
  · exact ray_generator_of_preserves T N hT hN
  · rintro ⟨a, b, ha, hb, hlog⟩
    exact preserves_ray_of_generator T N hT ha hb hlog

/-- The ray generator as a linear endomorphism. -/
private def rayGenerator (a b : ℝ) : Module.End ℝ ℝ[X] :=
  a • derivative + b • (LinearMap.mulLeft ℝ X ∘ₗ derivative ∘ₗ derivative)

private theorem rayGenerator_apply (a b : ℝ) (p : ℝ[X]) :
    rayGenerator a b p = C a * derivative p + C b * X * derivative (derivative p) := by
  simp [rayGenerator, smul_eq_C_mul, mul_assoc]

/-- **Finite logarithm criterion** (issue #2173). For `N ≥ 2`, every finite power `Tᵗ`,
`t ≥ 0`, of a monic triangular map preserves standard polynomials with nonpositive roots in
the degree-`N` space iff `(log T) Xⁿ = n (a + b (n - 1)) Xⁿ⁻¹` for `1 ≤ n ≤ N`, with
`a, b ≥ 0`. -/
theorem finiteEndomorphismPower_preserves_ray_iff_X_pow (T : Module.End ℝ ℝ[X]) (N : ℕ)
    (hT : ∀ n ≤ N, (T (X ^ n)).Monic ∧ (T (X ^ n)).natDegree = n) (hN : 2 ≤ N) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (finiteEndomorphismPower N t T p)) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ n, 1 ≤ n → n ≤ N →
        finiteEndomorphismLog N T (X ^ n) =
          C ((n : ℝ) * (a + b * ((n : ℝ) - 1))) * X ^ (n - 1) := by
  rw [finiteEndomorphismPower_preserves_ray_iff T N hT hN]
  constructor
  · rintro ⟨a, b, ha, hb, hlog⟩
    exact ⟨a, b, ha, hb, fun n _ hn => by
      rw [hlog _ (by simpa using hn), ray_generator_X_pow]⟩
  · rintro ⟨a, b, ha, hb, hlog⟩
    refine ⟨a, b, ha, hb, fun p hp => ?_⟩
    rw [← rayGenerator_apply]
    refine linearMap_eq_of_X_pow (fun n hn => ?_) hp
    rw [rayGenerator_apply, ray_generator_X_pow]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [finiteEndomorphismLog_one_eq_zero T N hT]
    · exact hlog n hpos hn

end RealRooted.GeneratorClassification
