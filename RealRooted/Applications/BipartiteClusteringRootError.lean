module

public import RealRooted.Applications.BipartiteClusteringLimit
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The `O(m^{-d-1})` root expansion for bipartite block models

This file sharpens the root expansion of RealRooted issue #2683. In
`Applications/BipartiteClusteringLimit`, `tendsto_sortedRoot_blockRow` shows that the scaled roots
`z_{m,k} = √m (1 + a m^d ρ_{m,n,k})` of the block rows tend to the roots `h_{n,k}` of `Hₙ(z; v)`,
that is, `ρ_{m,n,k} = -1/(a m^d) + h_{n,k}/(a m^{d+1/2}) + o(m^{-d-1/2})`. Here we prove the
error bound of the issue:

* `isBigO_scaled_sortedRoot_blockRow`: `z_{m,k} - h_{n,k} = O(m^{-1/2})`;
* `isBigO_sortedRoot_blockRow`: `ρ_{m,n,k} = -1/(a m^d) + h_{n,k}/(a m^{d+1/2}) + O(m^{-d-1})`.

The scaled row is a fixed polynomial `F(z, ε)` evaluated at `ε = 1/√m`
(`scaledBlockRow_eq_map_limitKernel`) with `F(z, 0) = Hₙ(z; v)`. Hence the value at the Hermite
root is `F(h, ε) = ε R(ε)` for a polynomial `R`, and the difference quotient between `z_{m,k}`
and `h_{n,k}` tends to `Hₙ'(h_{n,k}) ≠ 0` (`tendsto_eval_sub_mul`).
-/

public section
noncomputable section
open Polynomial Filter Topology Asymptotics

namespace RealRooted.BipartiteClustering

private theorem natDegree_scaledBlockRow_le_max {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (ha : (B.coeff 1).coeff d ≠ 0)
    (n m : ℕ) : (scaledBlockRow B d m n).natDegree ≤
      max (limitKernel B d n).natDegree (scaledBlockRow B d 0 n).natDegree := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact le_max_right _ _
  · rw [scaledBlockRow_eq_map_limitKernel hB0 hsupp ha hm]
    exact natDegree_map_le.trans (le_max_left _ _)

private theorem isRoot_sortedRoot {f : ℝ[X]} {n : ℕ} (hf : HasSimpleNegativeRoots f)
    (hfdeg : f.natDegree = n) (i : Fin n) : f.IsRoot (sortedRoot f i) := by
  subst hfdeg
  obtain ⟨-, rf, hrf, hroot⟩ := id hf
  rw [sortedRoot_eq hf.isRealRooted.1 rfl rf hrf (fun j => (hroot j).2) i]
  exact (hroot i).2

/-- **Sharp scaled root expansion** (RealRooted #2683). The scaled roots
`√m (1 + a m^d ρ_{m,n,k})` differ from the Hermite roots `h_{n,k}` by `O(m^{-1/2})`. -/
theorem isBigO_scaled_sortedRoot_blockRow {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (hd : d ≠ 0)
    (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) (i : Fin n) :
    (fun m : ℕ => √(m : ℝ) * (1 + (B.coeff 1).coeff d * (m : ℝ) ^ d *
        sortedRoot (blockRow B m n) i) -
      sortedRoot (hermiteHomogeneous X (C (-blockVariance B d / 2)) n) i) =O[atTop]
      fun m : ℕ => (√(m : ℝ))⁻¹ := by
  set a := (B.coeff 1).coeff d
  set H := hermiteHomogeneous X (C (-blockVariance B d / 2)) n
  set F := limitKernel B d n
  have hv := blockVariance_pos hd ha hb
  obtain ⟨h, hh, hroot⟩ := exists_hermiteHomogeneous_roots hv n
  have hHs := hermiteHomogeneous_isSimpleRealRooted hv n
  have hHm := hermiteHomogeneous_isMonicOfDegree (blockVariance B d) n
  have hhi : sortedRoot H i = h i := sortedRoot_eq hHs.1 hHm.natDegree_eq h hh hroot i
  have hder : H.derivative.eval (h i) ≠ 0 := hHs.2.2.eval_derivative_ne_zero (hroot i)
  rw [hhi]
  set z : ℕ → ℝ := fun m => √(m : ℝ) * (1 + a * (m : ℝ) ^ d * sortedRoot (blockRow B m n) i)
  have hz : Tendsto z atTop (𝓝 (h i)) := by
    have := tendsto_sortedRoot_blockRow hB0 hsupp hd ha hb n i
    rwa [hhi] at this
  -- the scaled rows vanish at the scaled roots
  have hzero : ∀ᶠ m : ℕ in atTop, (scaledBlockRow B d m n).eval (z m) = 0 := by
    filter_upwards [eventually_hasSimpleNegativeRoots_blockRow hB0 hsupp hd ha hb n,
      eventually_ne_atTop 0] with m ⟨hf, hfdeg⟩ hm
    have h0 := (isRoot_sortedRoot hf hfdeg i).eq_zero
    rw [eval_blockRow_eq_scaled B d hm ha.ne'] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero _
      (Real.sqrt_ne_zero'.mpr (by positivity))))
  -- the difference quotient at the Hermite root tends to `H'(h)`
  set l := atTop ⊓ 𝓟 {m : ℕ | z m ≠ h i}
  have hcoeff := tendsto_coeff_scaledBlockRow hB0 hsupp ha.ne' n
  have hc : Tendsto (fun m => (z m - h i) * (z m - h i)⁻¹) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with m hm
    exact (mul_inv_cancel₀ (sub_ne_zero.2 hm)).symm
  have hquot := tendsto_eval_sub_mul (Q := fun m => scaledBlockRow B d m n)
    (natDegree_scaledBlockRow_le_max hB0 hsupp ha.ne' n) (fun k => (hcoeff k).mono_left inf_le_left)
    (hz.mono_left inf_le_left) tendsto_const_nhds hc
  rw [one_mul] at hquot
  have hD : ∀ᶠ m : ℕ in atTop, z m ≠ h i → |H.derivative.eval (h i)| / 2 <
      |((scaledBlockRow B d m n).eval (z m) - (scaledBlockRow B d m n).eval (h i)) *
        (z m - h i)⁻¹| :=
    eventually_inf_principal.1 (hquot.abs.eventually (lt_mem_nhds
      (half_lt_self (abs_pos.2 hder))))
  -- the value at the Hermite root is `O(1/√m)`
  set R := F.eval (C (h i))
  have hR0 : R.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    change evalEval 0 (h i) F = 0
    rw [← map_evalRingHom_eval, limitKernel_map_zero hB0 hsupp n]
    exact (hroot i).eq_zero
  obtain ⟨R', hR'⟩ := X_dvd_iff.2 hR0
  have hε : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hR'b : ∀ᶠ m : ℕ in atTop, |R'.eval (√(m : ℝ))⁻¹| < |R'.eval 0| + 1 :=
    ((R'.continuous.tendsto 0).comp hε).abs.eventually (gt_mem_nhds (lt_add_one _))
  have hval (m : ℕ) (hm : m ≠ 0) : (scaledBlockRow B d m n).eval (h i) =
      (√(m : ℝ))⁻¹ * R'.eval (√(m : ℝ))⁻¹ := by
    rw [scaledBlockRow_eq_map_limitKernel hB0 hsupp ha.ne' hm, map_evalRingHom_eval]
    change R.eval _ = _
    rw [hR', eval_mul, eval_X]
  -- combine
  refine IsBigO.of_bound (2 * (|R'.eval 0| + 1) / |H.derivative.eval (h i)|) ?_
  filter_upwards [hzero, hD, hR'b, eventually_ne_atTop 0] with m hzm hDm hRm hm
  have hs : 0 ≤ (√(m : ℝ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  change ‖z m - h i‖ ≤ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
  have hHpos := abs_pos.2 hder
  by_cases hzh : z m = h i
  · rw [hzh, sub_self, abs_zero]
    positivity
  · have hq := hDm hzh
    have hzpos := abs_pos.2 (sub_ne_zero.2 hzh)
    rw [hzm, zero_sub, hval m hm, abs_mul, abs_neg, abs_mul, abs_inv, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv, lt_div_iff₀ hzpos] at hq
    rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
    have := mul_le_mul_of_nonneg_left hRm.le hs
    linarith

/-- **Root expansion with error `O(m^{-d-1})`** (RealRooted #2683). For fixed `n` and `k`,
`ρ_{m,n,k} = -1/(a m^d) + h_{n,k}/(a m^{d+1/2}) + O(m^{-d-1})`, where `a = b_{d,1}` and
`h_{n,k}` is the `k`-th root of `Hₙ(z; v)`. -/
theorem isBigO_sortedRoot_blockRow {B : ℝ[X][X]} {d : ℕ} (hB0 : B.coeff 0 = 0)
    (hsupp : ∀ i j, (B.coeff j).coeff i ≠ 0 → i + j ≤ d + 1) (hd : d ≠ 0)
    (ha : 0 < (B.coeff 1).coeff d) (hb : 0 ≤ (B.coeff 2).coeff (d - 1)) (n : ℕ) (i : Fin n) :
    (fun m : ℕ => sortedRoot (blockRow B m n) i - (-((B.coeff 1).coeff d * (m : ℝ) ^ d)⁻¹ +
        sortedRoot (hermiteHomogeneous X (C (-blockVariance B d / 2)) n) i /
          ((B.coeff 1).coeff d * (m : ℝ) ^ d * √(m : ℝ)))) =O[atTop]
      fun m : ℕ => ((m : ℝ) ^ (d + 1))⁻¹ := by
  set a := (B.coeff 1).coeff d
  have h1 := (isBigO_scaled_sortedRoot_blockRow hB0 hsupp hd ha hb n i).mul
    (isBigO_refl (fun m : ℕ => (a * (m : ℝ) ^ d * √(m : ℝ))⁻¹) atTop)
  refine (h1.congr' ?_ ?_).trans (isBigO_const_mul_self a⁻¹ _ atTop)
  · filter_upwards [eventually_ne_atTop 0] with m hm
    have hs : √(m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hmd : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
    field_simp
    ring
  · filter_upwards [eventually_ne_atTop 0] with m hm
    have hs : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
    rw [← mul_inv, ← mul_inv, mul_left_comm, mul_assoc, hs, mul_comm, ← pow_succ, mul_comm]

end RealRooted.BipartiteClustering
