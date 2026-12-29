module

public import RealRooted.BasisTransform.GeneratorClassificationExpansion
public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.SpecificLimits.Basic
import RealRooted.BasisTransform.GeneratorClassificationPerturbation
import RealRooted.BasisTransform.GeneratorClassificationRay
import RealRooted.RootLocation.DerivativeSigns
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Exponentials of filtration-preserving generators and the necessity of their form

Let `L` be a real-linear map on `ℝ[X]` preserving the degree filtration up to degree `N`.
We realize `T_t = exp (t L)` on the degree-`N` space through the coefficient vectors in
`Fin (N + 1) → ℝ`, using Mathlib's exponential in the Banach algebra of continuous linear
endomorphisms. No nilpotency is assumed. We prove the semigroup law, the Euler limit
`exp (t L) p = lim (1 + (t / M) L) ^ M p`, compatibility between degree bounds, the exact
leading coefficient `exp (t λₙ)`, and the first variation `T_s = I + s L + o(s)`.

As in the monic case, the first variation turns root preservation into conditions on the
differential expansion `L = Σ qₖ Dᵏ`: repeated-root perturbations force `qₖ = 0` for `k ≥ 3`
and `q₂ ≤ 0` on the root set, and endpoint images give the boundary conditions. This proves
the necessity half of the classification of filtration-preserving generators for the
nonpositive ray, the real line and a bounded interval, with the canonical, degree-independent
coefficients `qₖ = differentialCoefficient L k`.
Source: the main theorem (necessity) in RealRooted issue #2173, unpublished manuscript.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace RealRooted.GeneratorClassification

/-! ## The Euler limit in a Banach algebra -/

section Euler

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private lemma norm_pow_le_of_one (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A : 𝔸) (n : ℕ) :
    ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  rcases n with _ | n
  · simpa using h1
  · exact norm_pow_le' A n.succ_pos

private lemma real_exp_eq_tsum (r : ℝ) : Real.exp r = ∑' n : ℕ, r ^ n / n.factorial := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

omit [CompleteSpace 𝔸] in
private lemma norm_exp_le' (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A : 𝔸) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, real_exp_eq_tsum]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' A)).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.norm_expSeries_summable' A)
    (Real.summable_pow_div_factorial _)
  rw [norm_smul, div_eq_inv_mul, norm_inv, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_of_one h1 A n) (by positivity)

private theorem norm_exp_sub_one_sub_le (A : 𝔸) :
    ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have key : NormedSpace.exp A - 1 - A =
      ∑' n : ℕ, ((n + 2).factorial⁻¹ : ℝ) • A ^ (n + 2) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    beta_reduce
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add]
    simp
  have hn : Summable fun n : ℕ => ‖((n + 2).factorial⁻¹ : ℝ) • A ^ (n + 2)‖ :=
    (summable_nat_add_iff 2).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A)
  rw [key, real_exp_eq_tsum, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum (fun n => ?_) hn
    ((Real.summable_pow_div_factorial _).mul_left _))
  rw [norm_smul, norm_inv, Real.norm_natCast,
    show ‖A‖ ^ 2 * (‖A‖ ^ n / n.factorial) = (n.factorial : ℝ)⁻¹ * ‖A‖ ^ (n + 2) by ring]
  gcongr
  · lia
  · exact norm_pow_le' A (by lia)

private lemma exp_pow_eq (A : 𝔸) (k : ℕ) :
    NormedSpace.exp A ^ k = NormedSpace.exp ((k : ℝ) • A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.refl A).smul_left _)
      ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)]
    congr 1; push_cast; rw [add_smul, one_smul]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem telescope (P Q : 𝔸) (M K : ℝ) (hP : ‖P‖ ≤ M) (hM : 1 ≤ M) :
    ∀ n : ℕ, (∀ k < n, ‖Q ^ k‖ ≤ K) →
      ‖P ^ n - Q ^ n‖ ≤ n * ‖P - Q‖ * K * M ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hQ
    have hK : 0 ≤ K := (norm_nonneg _).trans (hQ 0 (by lia))
    have ih' := ih (fun k hk => hQ k (by lia))
    have hMn : 1 ≤ M ^ n := one_le_pow₀ hM
    have hδ := mul_nonneg (norm_nonneg (P - Q)) hK
    have eq : P ^ (n + 1) - Q ^ (n + 1) = P * (P ^ n - Q ^ n) + (P - Q) * Q ^ n := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [eq]
    grw [norm_add_le, norm_mul_le, norm_mul_le, hP, ih', hQ n (by lia)]
    push_cast
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hMn hM) hδ]

/-- **Euler's limit** in a real Banach algebra: `(1 + (t / n) A) ^ n → exp (t A)`. -/
theorem tendsto_one_add_smul_pow_exp (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A : 𝔸) (t : ℝ) :
    Tendsto (fun n : ℕ => (1 + (t / (n + 1 : ℕ)) • A) ^ (n + 1)) atTop
      (𝓝 (NormedSpace.exp (t • A))) := by
  set K := Real.exp (|t| * ‖A‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (t ^ 2 * ‖A‖ ^ 2 * K ^ 3)).comp
      (tendsto_add_atTop_nat 1))
  simp only [Function.comp_apply]
  set N : ℕ := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set s : ℝ := t / N with hs
  have hsN : (N : ℝ) * |s| = |t| := by
    rw [hs, abs_div, Nat.abs_cast]
    field_simp
  set M := Real.exp (|s| * ‖A‖)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hMN : M ^ N = K := by rw [← Real.exp_nat_mul, ← mul_assoc, hsN]
  have hMK : M ≤ K := by
    rw [← hMN]
    exact le_self_pow₀ hM (by lia)
  have hQN : NormedSpace.exp (s • A) ^ N = NormedSpace.exp (t • A) := by
    rw [exp_pow_eq, smul_smul, hs, mul_div_cancel₀ _ hNpos.ne']
  have hQ : ‖NormedSpace.exp (s • A)‖ ≤ M := by
    simpa [norm_smul] using norm_exp_le' h1 (s • A)
  have hP : ‖1 + s • A‖ ≤ M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (|s| * ‖A‖)]
  have hQk : ∀ k < N, ‖NormedSpace.exp (s • A) ^ k‖ ≤ K := fun k hk =>
    (norm_pow_le_of_one h1 _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hQ k).trans
      (by rw [← hMN]; exact pow_le_pow_right₀ hM hk.le))
  have hPQ : ‖1 + s • A - NormedSpace.exp (s • A)‖ ≤ s ^ 2 * ‖A‖ ^ 2 * K := by
    rw [norm_sub_rev, show NormedSpace.exp (s • A) - (1 + s • A) =
      NormedSpace.exp (s • A) - 1 - s • A by abel]
    refine (norm_exp_sub_one_sub_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have : 0 ≤ s ^ 2 * ‖A‖ ^ 2 := by positivity
    nlinarith
  have htel := telescope _ _ M K hP hM N hQk
  rw [hQN, hMN] at htel
  refine htel.trans ?_
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  calc (N : ℝ) * ‖1 + s • A - NormedSpace.exp (s • A)‖ * K * K
      ≤ N * (s ^ 2 * ‖A‖ ^ 2 * K) * K * K := by gcongr
    _ = t ^ 2 * ‖A‖ ^ 2 * K ^ 3 / N := by
        rw [hs]
        field_simp

end Euler

/-! ## Coefficient vectors of the degree-`N` space -/

/-- The first `N + 1` coefficients of a polynomial. -/
def coeffVec (N : ℕ) : ℝ[X] →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun p i := p.coeff i
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

/-- The `i`-th entry of `coeffVec N p` is the `i`-th coefficient of `p`. -/
@[simp] theorem coeffVec_apply (N : ℕ) (p : ℝ[X]) (i : Fin (N + 1)) :
    coeffVec N p i = p.coeff i := rfl

/-- The polynomial of degree at most `N` with prescribed coefficients. -/
def ofCoeffVec (N : ℕ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun v := ∑ i, C (v i) * X ^ (i : ℕ)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]

/-- The coefficients of `ofCoeffVec N v` are the entries of `v`, and zero beyond `N`. -/
theorem coeff_ofCoeffVec (N : ℕ) (v : Fin (N + 1) → ℝ) (k : ℕ) :
    (ofCoeffVec N v).coeff k = if h : k < N + 1 then v ⟨k, h⟩ else 0 := by
  change (∑ i, C (v i) * X ^ (i : ℕ)).coeff k = _
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩ (fun i _ hi => by
      simp only [show k ≠ (i : ℕ) from fun hk => hi (Fin.ext hk.symm), ite_false, mul_zero])
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ => by
      simp only [show k ≠ (i : ℕ) by lia, ite_false, mul_zero]

/-- The polynomial `ofCoeffVec N v` has degree at most `N`. -/
theorem natDegree_ofCoeffVec_le (N : ℕ) (v : Fin (N + 1) → ℝ) :
    (ofCoeffVec N v).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    simp only [coeff_ofCoeffVec, show ¬ k < N + 1 by lia, dite_false]

/-- `coeffVec N` is a left inverse of `ofCoeffVec N`. -/
@[simp] theorem coeffVec_ofCoeffVec (N : ℕ) (v : Fin (N + 1) → ℝ) :
    coeffVec N (ofCoeffVec N v) = v := by
  ext i
  simp [coeff_ofCoeffVec, i.isLt]

/-- On polynomials of degree at most `N`, `ofCoeffVec N` is a left inverse of `coeffVec N`. -/
theorem ofCoeffVec_coeffVec {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    ofCoeffVec N (coeffVec N p) = p := by
  ext k
  rw [coeff_ofCoeffVec]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by lia)).symm

/-! ## The exponential of a filtration-preserving generator -/

/-- The generator `L` on the coefficient space of the degree-`N` polynomials. -/
def generatorCLM (N : ℕ) (L : Module.End ℝ ℝ[X]) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap (coeffVec N ∘ₗ L ∘ₗ ofCoeffVec N)

/-- The operator exponential `exp (t L)` on the degree-`N` space, transported to `ℝ[X]`.
Inputs are truncated to degree `N`; outputs have degree at most `N`. -/
def generatorSemigroup (N : ℕ) (L : Module.End ℝ ℝ[X]) (t : ℝ) : Module.End ℝ ℝ[X] :=
  ofCoeffVec N ∘ₗ (NormedSpace.exp (t • generatorCLM N L)).toLinearMap ∘ₗ coeffVec N

/-- Unfolding of `generatorSemigroup` through the coefficient vectors. -/
theorem generatorSemigroup_apply (N : ℕ) (L : Module.End ℝ ℝ[X]) (t : ℝ) (p : ℝ[X]) :
    generatorSemigroup N L t p =
      ofCoeffVec N (NormedSpace.exp (t • generatorCLM N L) (coeffVec N p)) := rfl

/-- Every `generatorSemigroup N L t p` has degree at most `N`. -/
theorem natDegree_generatorSemigroup_le (N : ℕ) (L : Module.End ℝ ℝ[X]) (t : ℝ)
    (p : ℝ[X]) : (generatorSemigroup N L t p).natDegree ≤ N :=
  natDegree_ofCoeffVec_le N _

/-- At time zero the exponential is the identity on the degree-`N` space. -/
theorem generatorSemigroup_zero (N : ℕ) (L : Module.End ℝ ℝ[X]) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) : generatorSemigroup N L 0 p = p := by
  rw [generatorSemigroup_apply, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, ofCoeffVec_coeffVec hp]

/-- The semigroup law `T_{s + t} = T_s T_t` on the degree-`N` space. -/
theorem generatorSemigroup_add (N : ℕ) (L : Module.End ℝ ℝ[X]) (s t : ℝ) (p : ℝ[X]) :
    generatorSemigroup N L (s + t) p = generatorSemigroup N L s (generatorSemigroup N L t p) := by
  simp only [generatorSemigroup_apply, coeffVec_ofCoeffVec, add_smul]
  rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl (generatorCLM N L)).smul_left s).smul_right t)
    ((NormedSpace.expSeries_radius_eq_top ℝ
      ((Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ
      ((Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))).symm ▸ edist_lt_top _ _)]
  rfl

/-! ## Euler approximations, compatibility and leading coefficients -/

private theorem natDegree_one_add_smul_pow_le {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (s : ℝ) (M : ℕ)
    {p : ℝ[X]} (hp : p.natDegree ≤ N) : (((1 + s • L) ^ M) p).natDegree ≤ p.natDegree := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]
      exact (natDegree_add_le _ _).trans (max_le ih ((natDegree_smul_le _ _).trans
        ((hL _ (ih.trans hp)).trans ih)))

private theorem generatorCLM_coeffVec {N : ℕ} {L : Module.End ℝ ℝ[X]} {p : ℝ[X]}
    (hp : p.natDegree ≤ N) : generatorCLM N L (coeffVec N p) = coeffVec N (L p) := by
  simp [generatorCLM, ofCoeffVec_coeffVec hp]

private theorem one_add_smul_pow_coeffVec {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (s : ℝ) (M : ℕ)
    {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    ((1 + s • generatorCLM N L) ^ M) (coeffVec N p) = coeffVec N (((1 + s • L) ^ M) p) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [add_apply, one_apply_eq_self,
        smul_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_smul, generatorCLM_coeffVec ((natDegree_one_add_smul_pow_le hL s M hp).trans hp)]

/-- **Euler limit.** Coefficientwise, `exp (t L) p = lim (1 + (t / M) L) ^ M p`. -/
theorem tendsto_coeff_euler_generatorSemigroup {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (t : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) (k : ℕ) :
    Tendsto (fun n : ℕ => (((1 + (t / (n + 1 : ℕ)) • L) ^ (n + 1)) p).coeff k) atTop
      (𝓝 ((generatorSemigroup N L t p).coeff k)) := by
  rw [generatorSemigroup_apply]
  have hlim := tendsto_one_add_smul_pow_exp ContinuousLinearMap.norm_id_le
    (generatorCLM N L) t
  have hc : Continuous fun w : Fin (N + 1) → ℝ => (ofCoeffVec N w).coeff k :=
    (lcoeff ℝ k ∘ₗ ofCoeffVec N).continuous_of_finiteDimensional
  have h := (hc.tendsto _).comp
    (((ContinuousLinearMap.apply ℝ _ (coeffVec N p)).continuous.tendsto _).comp hlim)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [one_add_smul_pow_coeffVec hL _ _ hp,
    ofCoeffVec_coeffVec ((natDegree_one_add_smul_pow_le hL _ _ hp).trans hp)]

/-- The exponentials for different degree bounds agree on their common domain. -/
theorem generatorSemigroup_eq_of_le {N N' : ℕ} (hNN : N ≤ N') {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N' → (L p).natDegree ≤ p.natDegree) (t : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) : generatorSemigroup N L t p = generatorSemigroup N' L t p := by
  ext k
  exact tendsto_nhds_unique
    (tendsto_coeff_euler_generatorSemigroup (fun q hq => hL q (hq.trans hNN)) t hp k)
    (tendsto_coeff_euler_generatorSemigroup hL t (hp.trans hNN) k)

/-- A filtration-preserving map acts on the top coefficient through its diagonal entry. -/
theorem coeff_apply_of_natDegree_le {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {q : ℝ[X]} {n : ℕ}
    (hq : q.natDegree ≤ n) (hn : n ≤ N) :
    (L q).coeff n = (L (X ^ n)).coeff n * q.coeff n := by
  set r := q - C (q.coeff n) * X ^ n with hrdef
  have hrq : q = r + C (q.coeff n) * X ^ n := by simp [r]
  have hr : (L r).coeff n = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    have hle : r.natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le hq (natDegree_C_mul_X_pow_le _ _))
    have hcoeff : r.coeff n = 0 := by simp [r]
    have hrn : r.natDegree < n := lt_of_le_of_ne hle fun h => hr0 (by
      rw [← leadingCoeff_eq_zero, leadingCoeff, h, hcoeff])
    exact coeff_eq_zero_of_natDegree_lt ((hL r (by lia)).trans_lt hrn)
  conv_lhs => rw [hrq]
  rw [map_add, ← smul_eq_C_mul, map_smul, coeff_add, AddMonoidAlgebra.coeff_smul_apply, hr,
    smul_eq_mul, zero_add, mul_comm]

private theorem coeff_one_add_smul_pow {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (s : ℝ) (M : ℕ)
    {q : ℝ[X]} {n : ℕ} (hq : q.natDegree ≤ n) (hn : n ≤ N) :
    (((1 + s • L) ^ M) q).coeff n = (1 + s * (L (X ^ n)).coeff n) ^ M * q.coeff n := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [coeff_apply_of_natDegree_le hL
        ((natDegree_one_add_smul_pow_le hL s M (hq.trans hn)).trans hq) hn, ih]
      ring

/-- The coefficients of `exp (t L) p` from the degree of `p` up to `N`: the diagonal entry
`λₙ = [Xⁿ] L Xⁿ` contributes the factor `exp (t λₙ)`. -/
theorem coeff_generatorSemigroup {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (t : ℝ) {p : ℝ[X]}
    {n : ℕ} (hp : p.natDegree ≤ n) (hn : n ≤ N) :
    (generatorSemigroup N L t p).coeff n = Real.exp (t * (L (X ^ n)).coeff n) * p.coeff n := by
  refine tendsto_nhds_unique (tendsto_coeff_euler_generatorSemigroup hL t (hp.trans hn) n) ?_
  simp_rw [coeff_one_add_smul_pow hL _ _ hp hn]
  refine Tendsto.mul_const _ ?_
  have h := (Real.tendsto_one_add_div_pow_exp (t * (L (X ^ n)).coeff n)).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun m => ?_
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

/-- The exponential of a filtration-preserving map does not raise degree. -/
theorem natDegree_generatorSemigroup_le_natDegree {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (t : ℝ) (p : ℝ[X]) :
    (generatorSemigroup N L t p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  by_cases hkN : k ≤ N
  · rw [coeff_generatorSemigroup hL t hk.le hkN, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  · exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_generatorSemigroup_le N L t p).trans_lt (by lia))

/-- The exponential of a filtration-preserving map preserves the degree of nonzero inputs. -/
theorem natDegree_generatorSemigroup {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (t : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) (hp0 : p ≠ 0) :
    (generatorSemigroup N L t p).natDegree = p.natDegree := by
  refine le_antisymm (natDegree_generatorSemigroup_le_natDegree hL t p)
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_generatorSemigroup hL t le_rfl hp]
  exact mul_ne_zero (Real.exp_pos _).ne' (leadingCoeff_ne_zero.mpr hp0)

/-- The leading coefficient of `exp (t L) p` is `exp (t λₙ)` times that of `p`. -/
theorem leadingCoeff_generatorSemigroup {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (t : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) :
    (generatorSemigroup N L t p).leadingCoeff =
      Real.exp (t * (L (X ^ p.natDegree)).coeff p.natDegree) * p.leadingCoeff := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
  rw [leadingCoeff, natDegree_generatorSemigroup hL t hp hp0,
    coeff_generatorSemigroup hL t le_rfl hp]
  rfl

/-- **First variation.** Along any linear functional, `(T_s p - p) / s → L p` as `s → 0`. -/
theorem tendsto_sub_div_generatorSemigroup {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree)
    (φ : ℝ[X] →ₗ[ℝ] ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ N) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n => (φ (generatorSemigroup N L (s n) p) - φ p) / s n) atTop
      (𝓝 (φ (L p))) := by
  set A := generatorCLM N L
  let Φ : ((Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (φ ∘ₗ ofCoeffVec N)).comp
      (ContinuousLinearMap.apply ℝ _ (coeffVec N p))
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have hF := Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs0⟩
  have h := hF.tendsto_slope_zero.comp hs'
  have hlimit : Φ A = φ (L p) := by
    simp [Φ, A, generatorCLM_coeffVec hp, ofCoeffVec_coeffVec ((hL p hp).trans hp)]
  rw [← hlimit]
  refine h.congr fun n => ?_
  simp only [zero_add, Function.comp_apply, zero_smul, NormedSpace.exp_zero, smul_eq_mul]
  have h1 : Φ 1 = φ p := by simp [Φ, ofCoeffVec_coeffVec hp]
  rw [h1, div_eq_inv_mul]
  rfl

/-! ## Necessity: repeated-root perturbations and endpoint images -/

/-- At a point of the root set, the repeated-root perturbation of `(X - r)ᵐ` under a
root-preserving exponential produces a split binomial whose constant term is the first
variation at `r`. The leading coefficients `exp (s λₘ)` are normalized away. -/
theorem splits_X_pow_add_C_eval_generator {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {S : Set ℝ}
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (generatorSemigroup N L t p))
    {r : ℝ} (hr : r ∈ S) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (X ^ m + C ((L ((X - C r) ^ m)).eval r) : ℝ[X]).Splits := by
  set p : ℝ[X] := (X - C r) ^ m with hpdef
  have hpm : p.Monic := (monic_X_sub_C r).pow m
  have hpd : p.natDegree = m := by simp [p]
  have hpN : p.natDegree ≤ N := hpd ▸ hmN
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 (n : ℕ) : 0 < ε n := by positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → ℝ := fun n => Real.exp (ε n ^ m * (L (X ^ m)).coeff m)
  let P : ℕ → ℝ[X] := fun n => C (c n)⁻¹ * taylor r (generatorSemigroup N L (ε n ^ m) p)
  have hlc (n : ℕ) : (generatorSemigroup N L (ε n ^ m) p).leadingCoeff = c n := by
    rw [leadingCoeff_generatorSemigroup hL _ hpN, hpm.leadingCoeff, mul_one, hpd]
  have hdeg (n : ℕ) : (generatorSemigroup N L (ε n ^ m) p).natDegree = m := by
    rw [natDegree_generatorSemigroup hL _ hpN hpm.ne_zero, hpd]
  have hout (n : ℕ) := hpres (ε n ^ m) (by positivity) p hpN
    (by rw [hpm.leadingCoeff]; norm_num) ((IsRealRootedIn.X_sub_C hr).pow m)
  have hs : Tendsto (fun n => ε n ^ m) atTop (𝓝 0) := by
    simpa only [zero_pow (by lia : m ≠ 0)] using hε.pow m
  have hc : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto _).comp (hs.mul_const ((L (X ^ m)).coeff m))
    rw [zero_mul, Real.exp_zero] at h
    simpa using h.inv₀ one_ne_zero
  have h := splits_X_pow_add_C_of_scaled_coeff_tendsto (m := m) (by lia) P ε
    (fun k => (taylor r (L p)).coeff k)
    (fun n => monic_C_mul_of_mul_leadingCoeff_eq_one (by
      rw [leadingCoeff_taylor, hlc]
      exact inv_mul_cancel₀ (Real.exp_pos _).ne'))
    (fun n => by
      simp only [P]
      rw [natDegree_C_mul (inv_ne_zero (Real.exp_pos _).ne'), natDegree_taylor, hdeg])
    (fun n => (Splits.C _).mul (by
      simpa only [taylor_apply] using (hout n).splits.comp_X_add_C r))
    (fun n => (hε0 n).ne') hε ?_
  · simpa only [taylor_coeff_zero] using h
  intro k hk
  have hφ : ((lcoeff ℝ k).comp (taylor r)) p = 0 := by
    simp [p, taylor_pow, taylor_X_sub_C, coeff_X_pow, hk.ne]
  have hlim := tendsto_sub_div_generatorSemigroup hL ((lcoeff ℝ k).comp (taylor r)) hpN hs
    (fun n => pow_ne_zero _ (hε0 n).ne')
  rw [hφ] at hlim
  have h2 := hc.mul hlim
  rw [one_mul] at h2
  refine h2.congr fun n => ?_
  simp only [P, sub_zero, LinearMap.comp_apply, lcoeff_apply, coeff_C_mul]
  ring

/-- On the root set, the differential coefficients of order at least three vanish. -/
theorem eval_differentialCoefficient_eq_zero_of_generator {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {S : Set ℝ}
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (generatorSemigroup N L t p))
    {r : ℝ} (hr : r ∈ S) {m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    (differentialCoefficient L m).eval r = 0 := by
  have h := (splits_X_pow_add_C_iff hm _).mp
    (splits_X_pow_add_C_eval_generator hL hpres hr (by lia) hmN)
  rw [eval_apply_X_sub_C_pow _ hmN] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

/-- On the root set, the second differential coefficient is nonpositive. -/
theorem eval_differentialCoefficient_two_nonpos_of_generator {N : ℕ}
    {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {S : Set ℝ}
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (generatorSemigroup N L t p))
    {r : ℝ} (hr : r ∈ S) (hN : 2 ≤ N) :
    (differentialCoefficient L 2).eval r ≤ 0 := by
  have h := constant_nonpos_of_splits_X_sq_add_C
    (splits_X_pow_add_C_eval_generator hL hpres hr (by lia) hN)
  rw [eval_apply_X_sub_C_pow _ hN] at h
  norm_num at h
  linarith

/-- On an infinite root set, a root-preserving exponential has a generator of order at most
two: `L = q₀ + q₁ D + q₂ D²` on the degree-`N` space, with `q₀` constant. -/
theorem apply_eq_of_preserves_infinite {N : ℕ} (hN : 2 ≤ N) {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {S : Set ℝ}
    (hS : S.Infinite)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn S p →
        IsRealRootedIn S (generatorSemigroup N L t p))
    {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    L p = C ((differentialCoefficient L 0).coeff 0) * p +
      differentialCoefficient L 1 * derivative p +
        differentialCoefficient L 2 * derivative (derivative p) := by
  have h3 (m : ℕ) (hm : 3 ≤ m) (hmN : m ≤ N) : differentialCoefficient L m = 0 :=
    eq_zero_of_infinite_isRoot _ (hS.mono fun _ hr =>
      eval_differentialCoefficient_eq_zero_of_generator hL hpres hr hm hmN)
  rw [← eq_C_of_natDegree_le_zero (natDegree_differentialCoefficient_le L N hL (Nat.zero_le N)),
    ← differentialOperator_differentialCoefficient_apply L N hp]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by lia⟩
  change ∑ k ∈ range (M + 2 + 1), differentialCoefficient L k * derivative^[k] p = _
  rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_eq_zero]
  · simp only [zero_add, Nat.reduceAdd, Function.iterate_succ, Function.comp_apply,
      Function.iterate_zero, id_eq]
    ring
  · intro k hk
    rw [h3 (k + 1 + 1 + 1) (by lia) (by simp only [Finset.mem_range] at hk; lia), zero_mul]

private theorem nonneg_of_first_variation {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree)
    (φ : ℝ[X] →ₗ[ℝ] ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ N) (hφp : φ p = 0)
    (hφ : ∀ t : ℝ, 0 < t → 0 ≤ φ (generatorSemigroup N L t p)) : 0 ≤ φ (L p) := by
  have hlim := tendsto_sub_div_generatorSemigroup hL φ hp
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by positivity)
  refine ge_of_tendsto' hlim fun n => ?_
  rw [hφp, sub_zero]
  exact div_nonneg (hφ _ (by positivity)) (by positivity)

private theorem eq_quadratic {q : ℝ[X]} (hq : q.natDegree ≤ 2) :
    q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [coeff_X_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by lia)]
    simp

/-! ## Necessity for the three root sets -/

/-- **Necessity on the real line.** If every `exp (t L)`, `t ≥ 0`, preserves real-rootedness
of standard polynomials of degree at most `N ≥ 2`, then `L = γ + q₁ D + q₂ D²` there with
`q₂ ≤ 0` on `ℝ`; the coefficients are the canonical differential coefficients of `L`. -/
theorem generator_form_of_preserves_line {N : ℕ} (hN : 2 ≤ N) {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (generatorSemigroup N L t p)) :
    (∀ r : ℝ, (differentialCoefficient L 2).eval r ≤ 0) ∧
      ∀ p : ℝ[X], p.natDegree ≤ N →
        L p = C ((differentialCoefficient L 0).coeff 0) * p +
          differentialCoefficient L 1 * derivative p +
            differentialCoefficient L 2 * derivative (derivative p) :=
  ⟨fun r => eval_differentialCoefficient_two_nonpos_of_generator hL hpres (Set.mem_univ r) hN,
    fun _ hp => apply_eq_of_preserves_infinite hN hL Set.infinite_univ hpres hp⟩

/-- **Necessity on the nonpositive ray.** If every `exp (t L)`, `t ≥ 0`, preserves standard
polynomials with nonpositive roots of degree at most `N ≥ 2`, then
`L = γ + (a + d X) D + (b X - c X²) D²` there with `a, b, c ≥ 0`. The parameters are the
coefficients of the canonical differential coefficients `q₁ = a + d X`, `q₂ = b X - c X²`. -/
theorem generator_form_of_preserves_ray {N : ℕ} (hN : 2 ≤ N) {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (generatorSemigroup N L t p)) :
    0 ≤ (differentialCoefficient L 1).coeff 0 ∧ 0 ≤ (differentialCoefficient L 2).coeff 1 ∧
      0 ≤ -(differentialCoefficient L 2).coeff 2 ∧
      ∀ p : ℝ[X], p.natDegree ≤ N →
        L p = C ((differentialCoefficient L 0).coeff 0) * p +
          (C ((differentialCoefficient L 1).coeff 0) +
            C ((differentialCoefficient L 1).coeff 1) * X) * derivative p +
          (C ((differentialCoefficient L 2).coeff 1) * X -
            C (-(differentialCoefficient L 2).coeff 2) * X ^ 2) * derivative (derivative p) := by
  set q₁ := differentialCoefficient L 1 with hq₁
  set q₂ := differentialCoefficient L 2 with hq₂
  have hcoeff0 {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
      0 ≤ (m.factorial : ℝ) * (differentialCoefficient L m).eval 0 := by
    rw [← eval_apply_X_sub_C_pow L hmN, ← coeff_zero_eq_eval_zero]
    refine nonneg_of_first_variation hL (lcoeff ℝ 0) (by simpa using hmN) (by simp; lia)
      fun t _ => ?_
    have hpN : ((X - C 0) ^ m : ℝ[X]).natDegree ≤ N := by simpa using hmN
    have hpm : ((X - C 0) ^ m : ℝ[X]).Monic := (monic_X_sub_C 0).pow m
    have hout := hpres t (by positivity) _ hpN (by rw [hpm.leadingCoeff]; norm_num)
      ((IsRealRootedIn.X_sub_C (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl)).pow m)
    have hlc : 0 < (generatorSemigroup N L t ((X - C 0) ^ m)).leadingCoeff := by
      rw [leadingCoeff_generatorSemigroup hL t hpN, hpm.leadingCoeff, mul_one]
      exact Real.exp_pos _
    exact ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hout.splits).2
      ⟨hlc, fun r hr => hout.mem_of_mem_roots hr⟩).1 0
  have ha : 0 ≤ q₁.coeff 0 := by
    simpa [coeff_zero_eq_eval_zero] using hcoeff0 (m := 1) le_rfl (by lia)
  have hq2nonneg : 0 ≤ q₂.eval 0 := by
    have h := hcoeff0 (m := 2) (by norm_num) hN
    norm_num at h
    exact h
  have hq2 (r : ℝ) (hr : r ≤ 0) : q₂.eval r ≤ 0 :=
    eval_differentialCoefficient_two_nonpos_of_generator hL hpres (show r ∈ Set.Iic 0 from hr) hN
  have hδ : q₂.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact le_antisymm (hq2 0 le_rfl) hq2nonneg
  have hquad : q₂ = C (q₂.coeff 2) * X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0) :=
    eq_quadratic (natDegree_differentialCoefficient_le L N hL hN)
  have heval (r : ℝ) : q₂.eval r = q₂.coeff 2 * r ^ 2 + q₂.coeff 1 * r := by
    conv_lhs => rw [hquad]
    simp [hδ]
  have hα : q₂.coeff 2 ≤ 0 := by
    by_contra hα
    push Not at hα
    set r := -(|q₂.coeff 1| + 1) / q₂.coeff 2
    have hr : r < 0 := div_neg_of_neg_of_pos (by linarith [abs_nonneg (q₂.coeff 1)]) hα
    have hαr : q₂.coeff 2 * r = -(|q₂.coeff 1| + 1) := by
      simp only [r]
      field_simp
    have h := hq2 r hr.le
    rw [heval] at h
    have : 0 < r * (q₂.coeff 2 * r + q₂.coeff 1) := by
      rw [hαr]
      exact mul_pos_of_neg_of_neg hr (by linarith [le_abs_self (q₂.coeff 1)])
    nlinarith
  have hβ : 0 ≤ q₂.coeff 1 := by
    by_contra hβ
    push Not at hβ
    have hden : 0 < 1 - q₂.coeff 2 := by linarith
    set r := q₂.coeff 1 / (1 - q₂.coeff 2)
    have hr : r < 0 := div_neg_of_neg_of_pos hβ hden
    have hαr : q₂.coeff 2 * r + q₂.coeff 1 = r := by
      simp only [r]
      field_simp
      ring
    have h := hq2 r hr.le
    rw [heval] at h
    nlinarith [mul_pos_of_neg_of_neg hr hr]
  refine ⟨ha, hβ, by linarith, fun p hp => ?_⟩
  rw [apply_eq_of_preserves_infinite hN hL (Set.Iic_infinite 0) hpres hp, ← hq₁, ← hq₂]
  congr 2
  · conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (show q₁.natDegree ≤ 1 from
      natDegree_differentialCoefficient_le L N hL (show 1 ≤ N by lia))]
    ring
  · conv_lhs => rw [hquad]
    rw [hδ]
    simp only [map_neg, map_zero]
    ring

private theorem eval_nonneg_of_rooted_Iic {q : ℝ[X]} {x : ℝ} (hq : IsRealRootedIn (Set.Iic x) q)
    (hlc : 0 < q.leadingCoeff) : 0 ≤ q.eval x := by
  have h := hq.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
  simp only [Function.iterate_zero, id_eq] at h
  exact (mul_nonneg_iff_of_pos_left hlc).mp h

private theorem negOnePow_mul_eval_nonneg_of_rooted_Ici {q : ℝ[X]} {x : ℝ}
    (hq : IsRealRootedIn (Set.Ici x) q) (hlc : 0 < q.leadingCoeff) :
    0 ≤ (-1) ^ q.natDegree * q.eval x := by
  have h := hq.negOnePow_mul_eval_iterate_derivative_nonneg 0
  simp only [Function.iterate_zero, id_eq, add_zero] at h
  rw [mul_comm _ q.leadingCoeff, mul_assoc] at h
  exact (mul_nonneg_iff_of_pos_left hlc).mp h

/-- **Necessity on a bounded interval.** If every `exp (t L)`, `t ≥ 0`, preserves standard
polynomials rooted in `[ℓ, h]`, `ℓ < h`, of degree at most `N ≥ 2`, then
`L = γ + q₁ D + c (X - ℓ)(X - h) D²` there with `c ≥ 0` and `q₁(ℓ) ≤ 0 ≤ q₁(h)`. Here
`q₁` is the canonical first differential coefficient and `c` the top coefficient of `q₂`. -/
theorem generator_form_of_preserves_interval {N : ℕ} (hN : 2 ≤ N) {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {ℓ h : ℝ} (hℓh : ℓ < h)
    (hpres : ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Icc ℓ h) p →
        IsRealRootedIn (Set.Icc ℓ h) (generatorSemigroup N L t p)) :
    0 ≤ (differentialCoefficient L 2).coeff 2 ∧ (differentialCoefficient L 1).eval ℓ ≤ 0 ∧
      0 ≤ (differentialCoefficient L 1).eval h ∧
      ∀ p : ℝ[X], p.natDegree ≤ N →
        L p = C ((differentialCoefficient L 0).coeff 0) * p +
          differentialCoefficient L 1 * derivative p +
          C ((differentialCoefficient L 2).coeff 2) * (X - C ℓ) * (X - C h) *
            derivative (derivative p) := by
  set q₁ := differentialCoefficient L 1 with hq₁
  set q₂ := differentialCoefficient L 2 with hq₂
  have hout {e : ℝ} (he : e ∈ Set.Icc ℓ h) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (t : ℝ)
      (ht : 0 < t) :
      IsRealRootedIn (Set.Icc ℓ h) (generatorSemigroup N L t ((X - C e) ^ m)) ∧
        0 < (generatorSemigroup N L t ((X - C e) ^ m)).leadingCoeff ∧
        (generatorSemigroup N L t ((X - C e) ^ m)).natDegree = m := by
    have hpN : ((X - C e) ^ m : ℝ[X]).natDegree ≤ N := by simpa using hmN
    have hpm : ((X - C e) ^ m : ℝ[X]).Monic := (monic_X_sub_C e).pow m
    refine ⟨hpres t ht.le _ hpN (by rw [hpm.leadingCoeff]; norm_num)
      ((IsRealRootedIn.X_sub_C he).pow m), ?_, ?_⟩
    · rw [leadingCoeff_generatorSemigroup hL t hpN, hpm.leadingCoeff, mul_one]
      exact Real.exp_pos _
    · rw [natDegree_generatorSemigroup hL t hpN hpm.ne_zero]
      simp
  have hℓ : ℓ ∈ Set.Icc ℓ h := ⟨le_rfl, hℓh.le⟩
  have hh : h ∈ Set.Icc ℓ h := ⟨hℓh.le, le_rfl⟩
  have hupper {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
      0 ≤ (m.factorial : ℝ) * (differentialCoefficient L m).eval h := by
    rw [← eval_apply_X_sub_C_pow L hmN]
    refine nonneg_of_first_variation hL (leval h) (by simpa using hmN)
      (by simp [leval, show m ≠ 0 by lia]) fun t ht => ?_
    obtain ⟨hr, hlc, -⟩ := hout hh hm hmN t ht
    exact eval_nonneg_of_rooted_Iic (hr.mono fun x hx => hx.2) hlc
  have hlower {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
      0 ≤ (-1) ^ m * ((m.factorial : ℝ) * (differentialCoefficient L m).eval ℓ) := by
    rw [← eval_apply_X_sub_C_pow L hmN]
    have key : 0 ≤ ((-1 : ℝ) ^ m • leval ℓ) (L ((X - C ℓ) ^ m)) :=
      nonneg_of_first_variation hL _ (by simpa using hmN)
        (by simp [show m ≠ 0 by lia]) fun t ht => by
          obtain ⟨hr, hlc, hd⟩ := hout hℓ hm hmN t ht
          have := negOnePow_mul_eval_nonneg_of_rooted_Ici (hr.mono fun x hx => hx.1) hlc
          rw [hd] at this
          simpa using this
    simpa using key
  have hq1h : 0 ≤ q₁.eval h := by simpa using hupper (m := 1) le_rfl (by lia)
  have hq1ℓ : q₁.eval ℓ ≤ 0 := by
    have := hlower (m := 1) le_rfl (by lia)
    simp at this
    linarith
  have hq2h : q₂.eval h = 0 := by
    have := hupper (m := 2) (by norm_num) hN
    norm_num at this
    exact le_antisymm
      (eval_differentialCoefficient_two_nonpos_of_generator hL hpres hh hN) this
  have hq2ℓ : q₂.eval ℓ = 0 := by
    have := hlower (m := 2) (by norm_num) hN
    norm_num at this
    exact le_antisymm
      (eval_differentialCoefficient_two_nonpos_of_generator hL hpres hℓ hN) this
  have hquad : q₂ = C (q₂.coeff 2) * X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0) :=
    eq_quadratic (natDegree_differentialCoefficient_le L N hL hN)
  set α := q₂.coeff 2
  set β := q₂.coeff 1
  set δ := q₂.coeff 0
  have heval (r : ℝ) : q₂.eval r = α * r ^ 2 + β * r + δ := by
    conv_lhs => rw [hquad]
    simp
  rw [heval] at hq2h hq2ℓ
  have hβ : β = -α * (ℓ + h) := by
    have hne : ℓ - h ≠ 0 := sub_ne_zero.mpr hℓh.ne
    apply mul_left_cancel₀ hne
    linear_combination hq2ℓ - hq2h
  have hδ : δ = α * ℓ * h := by
    rw [hβ] at hq2ℓ
    linear_combination hq2ℓ
  have hform : q₂ = C α * (X - C ℓ) * (X - C h) := by
    conv_lhs => rw [hquad]
    rw [hβ, hδ]
    simp only [map_mul, map_neg, map_add]
    ring
  have hα : 0 ≤ α := by
    have hm : q₂.eval ((ℓ + h) / 2) ≤ 0 :=
      eval_differentialCoefficient_two_nonpos_of_generator hL hpres
        (show (ℓ + h) / 2 ∈ Set.Icc ℓ h from ⟨by linarith, by linarith⟩) hN
    rw [hform] at hm
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hm
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg (show 0 < (ℓ + h) / 2 - ℓ by linarith)
      (show (ℓ + h) / 2 - h < 0 by linarith)]
  refine ⟨hα, hq1ℓ, hq1h, fun p hp => ?_⟩
  rw [apply_eq_of_preserves_infinite hN hL (Set.Icc_infinite hℓh) hpres hp, ← hq₁, ← hq₂,
    hform]

end RealRooted.GeneratorClassification
