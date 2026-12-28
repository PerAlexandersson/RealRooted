module

public import RealRooted.IntervalPreservers.RayReal
public import RealRooted.IntervalPreservers.ClosedProperTargets
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FunProp

/-!
# Padding negative-ray inputs to the top degree

We use `p (1 + ε X)^(N-deg p)` with positive `ε`, then pass to a
bounded-degree coefficient limit for closed targets (`thm:ray`).
-/

open Polynomial RealRooted Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Products retain actual-root admissibility, including zero factors
(`thm:ray`). -/
theorem Admissible.mul {J : Set ℝ} {p q : ℂ[X]} (hp : Admissible J p)
    (hq : Admissible J q) : Admissible J (p * q) := by
  rcases hp with rfl | hp
  · simp only [zero_mul]; exact admissible_zero J
  rcases hq with rfl | hq
  · simp only [mul_zero]; exact admissible_zero J
  refine Or.inr fun z hz => ?_
  have he : p.eval z = 0 ∨ q.eval z = 0 := by
    simpa only [IsRoot.def, eval_mul, mul_eq_zero] using hz
  exact he.elim (hp z) (hq z)

/-- Powers retain actual-root admissibility (`thm:ray`). -/
theorem Admissible.pow {J : Set ℝ} {p : ℂ[X]} (hp : Admissible J p) (m : ℕ) :
    Admissible J (p ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [IsRoot.def])
  | succ m ih => rw [pow_succ]; exact ih.mul hp

/-- The padding factor has only a strictly negative root when `ε>0`
(`thm:ray`). -/
theorem rayPadding_factor (ε : ℝ) (hε : 0 < ε) :
    Admissible (Iic (0 : ℝ)) (1 + C (ε : ℂ) * X) := by
  have hc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  refine Or.inr fun z hz => ⟨-1 / ε, div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hε.le, ?_⟩
  have he : 1 + (ε : ℂ) * z = 0 := by
    simpa only [IsRoot.def, eval_add, eval_one, eval_mul, eval_C, eval_X] using hz
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
  apply (div_eq_iff hc).mpr
  linear_combination -he

/-- Positive padding has exactly the missing degree (`thm:ray`). -/
theorem rayPadding_degree (N : ℕ) (p : ℂ[X]) (hp0 : p ≠ 0) (hpd : p.natDegree ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    (p * (1 + C (ε : ℂ) * X) ^ (N - p.natDegree)).natDegree = N := by
  have hc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hd : (1 + C (ε : ℂ) * X : ℂ[X]).natDegree = 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree)
    simpa only [coeff_add, coeff_one, coeff_C_mul, coeff_X, ite_eq_right
      (by norm_num : (1 : ℕ) ≠ 0), ite_true, zero_add, mul_one] using hc
  have hne : (1 + C (ε : ℂ) * X : ℂ[X]) ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℂ[X] => q.coeff 1) h
    simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_zero,
      ite_eq_right (by norm_num : (1 : ℕ) ≠ 0), ite_true, zero_add, mul_one] at he
    exact hc he
  rw [natDegree_mul hp0 (pow_ne_zero _ hne), natDegree_pow, hd, mul_one,
    Nat.add_sub_of_le hpd]

private theorem continuous_padding_coeff (p : ℂ[X]) (m j : ℕ) :
    Continuous (fun ε : ℝ => (p * (1 + C (ε : ℂ) * X) ^ m).coeff j) := by
  have hpow : ∀ m j, Continuous (fun ε : ℝ => ((1 + C (ε : ℂ) * X) ^ m).coeff j) := by
    intro m
    induction m with
    | zero => intro j; simpa only [pow_zero] using continuous_const
    | succ m ih =>
      intro j
      simp only [pow_succ, coeff_mul]
      apply continuous_finsetSum
      intro b _
      apply (ih b.1).mul
      simp only [coeff_add, coeff_C_mul, coeff_one, coeff_X]
      split_ifs <;> fun_prop
  simp only [coeff_mul]
  exact continuous_finsetSum _ (fun b _ => continuous_const.mul (hpow m b.2))

/-- Every output coefficient of a bounded padding path is continuous,
for an arbitrary complex-linear operator (`thm:ray`). -/
theorem continuous_rayPadding_output_coeff (N : ℕ) (p : ℂ[X]) (hpd : p.natDegree ≤ N)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (j : ℕ) :
    Continuous (fun ε : ℝ => (T (p * (1 + C (ε : ℂ) * X) ^ (N - p.natDegree))).coeff j) := by
  have hbound (ε : ℝ) :
      (p * (1 + C (ε : ℂ) * X) ^ (N - p.natDegree)).natDegree ≤ N := by
    have hd : (1 + C (ε : ℂ) * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    have hpw : ((1 + C (ε : ℂ) * X) ^ (N - p.natDegree)).natDegree ≤
        N - p.natDegree := by
      exact natDegree_pow_le.trans (by simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left (N - p.natDegree) hd))
    exact natDegree_mul_le.trans ((Nat.add_le_add_left hpw p.natDegree).trans
      (by rw [Nat.add_sub_of_le hpd]))
  have heq (ε : ℝ) :
      (T (p * (1 + C (ε : ℂ) * X) ^ (N - p.natDegree))).coeff j =
        ∑ k ∈ Finset.range (N + 1),
          (p * (1 + C (ε : ℂ) * X) ^ (N - p.natDegree)).coeff k * (T (X ^ k)).coeff j := by
    have hr := (p * (1 + C (ε : ℂ) * X) ^ (N - p.natDegree)).as_sum_range_C_mul_X_pow'
      (Nat.lt_succ_of_le (hbound ε))
    conv_lhs => rw [hr]
    simp only [← smul_eq_C_mul, map_sum, map_smul, finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  simp_rw [heq]
  exact continuous_finsetSum _ (fun k _ => (continuous_padding_coeff p _ k).mul continuous_const)

/-- For closed targets, preserving the entire exact top-degree ray
class is equivalent to preserving every smaller degree (`thm:ray`). -/
theorem complex_ray_through_iff_exact_closed (N : ℕ) (J : Set ℝ) (hJ : IsClosed J)
    (T : ℂ[X] →ₗ[ℂ] ℂ[X]) :
    (∀ p : ℂ[X], p.natDegree ≤ N → Admissible (Iic (0 : ℝ)) p → Admissible J (T p)) ↔
      (∀ p : ℂ[X], p.natDegree = N → Admissible (Iic (0 : ℝ)) p → Admissible J (T p)) := by
  constructor
  · intro h p hd hp
    exact h p hd.le hp
  · intro h p hpd hp
    by_cases hp0 : p = 0
    · simpa only [hp0, map_zero] using admissible_zero J
    let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
    have hlimε : Tendsto ε atTop (𝓝 0) := by
      have hb : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp
            (tendsto_add_atTop_nat 1)
      simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hb
    let P (k : ℕ) := p * (1 + C (ε k : ℂ) * X) ^ (N - p.natDegree)
    have hd (k : ℕ) : (P k).natDegree = N := rayPadding_degree N p hp0 hpd _ (hε k)
    have hadm (k : ℕ) : Admissible J (T (P k)) :=
      h _ (hd k) (hp.mul ((rayPadding_factor _ (hε k)).pow _))
    let U : degreeLT ℂ (N + 1) →ₗ[ℂ] ℂ[X] := T.comp (degreeLT ℂ (N + 1)).subtype
    let D := (Finset.univ : Finset (Fin (N + 1))).sup
      (fun j => (U (endpointBasis N j)).natDegree)
    have hbound (q : ℂ[X]) (hq : q.natDegree ≤ N) : (T q).natDegree ≤ D := by
      let qb : degreeLT ℂ (N + 1) := ⟨q, by
        rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
        exact hq⟩
      exact map_natDegree_le N U qb
    apply Admissible.of_tendsto_coeff_closed J hJ (fun k => T (P k)) (T p) D
      (fun k => hbound _ (hd k).le) (hbound p hpd) hadm
    intro j
    have hc := (continuous_rayPadding_output_coeff N p hpd T j).continuousAt.tendsto.comp hlimε
    simpa only [P, Function.comp_def, Complex.ofReal_zero, C_0, zero_mul, add_zero,
      one_pow, mul_one] using hc

end

end

end RealRooted.IntervalPreservers
