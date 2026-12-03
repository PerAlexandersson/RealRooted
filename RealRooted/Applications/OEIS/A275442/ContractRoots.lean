module

public import RealRooted.Applications.OEIS.A275442.ContractFamily
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
import RealRooted.Applications.OEIS.A275442.ContractParameters
import RealRooted.Applications.OEIS.A275442.ContractNodes
import RealRooted.Applications.OEIS.A275442.ContractEvaluation
import RealRooted.Basic.Coefficients
import RealRooted.EffectiveBKW.ZeroCount
import RealRooted.EffectiveBKW.Exterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# All roots of the A275442 numerator interval

For every `0 ≤ g ≤ 1`, rank `n` has exactly `n / 4` simple negative zeros.
Interior cosine nodes give the signs. At positive multiples of four the positive
leading coefficient supplies the last sign at the unbounded left endpoint.
This is Theorem 2 of the unpublished refereed A275442 short-proof manuscript.
-/

public section

namespace RealRooted.Applications.OEIS.A275442

open Polynomial

private theorem angle_bounds {n j : ℕ} (hj : 1 ≤ j) (hn : 4 * j < n) :
    0 < (j : ℝ) * Real.pi / n ∧ (j : ℝ) * Real.pi / n < Real.pi / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by lia)
  have h4j : (4 : ℝ) * j < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hn0 (by norm_num)]
  nlinarith [Real.pi_pos]

private theorem cosine_bounds {n j : ℕ} (hj : 1 ≤ j) (hn : 4 * j < n) :
    0 < Real.cos ((j : ℝ) * Real.pi / n) ∧
      Real.cos ((j : ℝ) * Real.pi / n) < 1 ∧
        1 / 2 < Real.cos ((j : ℝ) * Real.pi / n) ^ 2 := by
  have hθ := angle_bounds hj hn
  have hc : 0 < Real.cos ((j : ℝ) * Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hc1 : Real.cos ((j : ℝ) * Real.pi / n) < 1 := by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (le_refl (0 : ℝ)) (by linarith [Real.pi_pos]) hθ.1
  have hc2 : 0 < Real.cos (2 * ((j : ℝ) * Real.pi / n)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_two_mul] at hc2
  exact ⟨hc, hc1, by linarith⟩

private noncomputable def nodePoint (n j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ 4 * j < n then
    coordinate (exists_parameter (cosine_bounds h.1 h.2).1
      (cosine_bounds h.1 h.2).2.1 (cosine_bounds h.1 h.2).2.2).choose
  else 0

private theorem nodePoint_zero (n : ℕ) : nodePoint n 0 = 0 := by simp [nodePoint]

private theorem nodePoint_spec {n j : ℕ} (hj : 1 ≤ j) (hn : 4 * j < n) :
    ∃ k : ℝ, 1 < k ∧ parameterEquation (Real.cos ((j : ℝ) * Real.pi / n)) k = 0 ∧
      nodePoint n j = coordinate k := by
  rw [nodePoint, dite_eq_left ⟨hj, hn⟩]
  have h := exists_parameter (cosine_bounds hj hn).1
    (cosine_bounds hj hn).2.1 (cosine_bounds hj hn).2.2
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩

private theorem nodePoint_lt {n i j : ℕ} (hij : i < j) (hj : 4 * j < n) :
    nodePoint n j < nodePoint n i := by
  obtain ⟨k₂, hk₂, hrel₂, heq₂⟩ := nodePoint_spec (by lia) hj
  by_cases hi : i = 0
  · subst i
    rw [nodePoint_zero, heq₂]
    exact coordinate_neg hk₂
  · obtain ⟨k₁, hk₁, hrel₁, heq₁⟩ := nodePoint_spec (by lia : 1 ≤ i) (by lia : 4 * i < n)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
    have hijR : (i : ℝ) < j := by exact_mod_cast hij
    have hθ := angle_bounds (by lia : 1 ≤ j) hj
    have hcos : Real.cos ((j : ℝ) * Real.pi / n) < Real.cos ((i : ℝ) * Real.pi / n) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (show (j : ℝ) * Real.pi / n ≤ Real.pi by linarith [Real.pi_pos])
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hijR Real.pi_pos) hn0
    rw [heq₁, heq₂]
    exact coordinate_lt hk₁ (parameter_lt (cosine_bounds (by lia) hj).1
      hcos hk₁ hk₂ hrel₁ hrel₂)

private theorem signed_eval_nodePoint_pos {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (n j : ℕ) (hj : 4 * j < n) :
    0 < (-1 : ℝ) ^ j * (polynomial g n).eval (nodePoint n j) := by
  by_cases hj0 : j = 0
  · subst j
    simpa only [nodePoint_zero, pow_zero, one_mul, ← coeff_zero_eq_eval_zero] using
      polynomial_coeff_zero_pos hg1 n
  · obtain ⟨k, hk, hrel, heq⟩ := nodePoint_spec (by lia) hj
    have hθ := angle_bounds (by lia : 1 ≤ j) hj
    rw [heq]
    apply eval_sign_pos_of_parameter hg0 hg1 hk (cosine_bounds (by lia) hj).1 hrel
      hθ.1 (by linarith [Real.pi_pos]) (by lia : 4 ≤ n)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by lia)
    field_simp

private theorem polynomial_splits_nodup {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : ℕ) :
    (polynomial g n).Splits ∧ (polynomial g n).roots.Nodup := by
  let d := n / 4
  have hdg : (polynomial g n).natDegree = d := polynomial_natDegree hg1 n
  by_cases hd : d = 0
  · have hs : (polynomial g n).Splits := Splits.of_natDegree_le_one (by lia)
    have hcard : (polynomial g n).roots.card = 0 := by
      rw [← hs.natDegree_eq_card_roots, hdg, hd]
    have hr : (polynomial g n).roots = 0 := Multiset.card_eq_zero.mp hcard
    exact ⟨hs, by rw [hr]; exact Multiset.nodup_zero⟩
  · by_cases hn : n % 4 = 0
    · let K := d - 1
      let s : Fin (K + 1) → ℝ := fun i ↦ nodePoint n i
      have hindex (i : Fin (K + 1)) : 4 * (i : ℕ) < n := by
        have hi := i.isLt
        dsimp [K, d] at hi
        lia
      have hs : StrictAnti s := fun i j hij ↦ nodePoint_lt hij (hindex j)
      have hsign : ∀ i, 0 < (-1 : ℝ) ^ ((0 : ℤ) + (i.val : ℤ)) *
          (polynomial g n).eval (s i) := by
        intro i
        simpa only [zero_add, zpow_natCast] using signed_eval_nodePoint_pos hg0 hg1 n i (hindex i)
      have hlast : 0 < (-1 : ℝ) ^ K * (polynomial g n).eval (s (Fin.last K)) := by
        simpa only [s, Fin.val_last] using
          signed_eval_nodePoint_pos hg0 hg1 n K (hindex (Fin.last K))
      have hleft : (-1 : ℝ) ^ (K + 1) * (polynomial g n).eval (s (Fin.last K)) < 0 := by
        rw [pow_succ]
        nlinarith
      exact EffectiveBKW.splits_nodup_of_strictAnti_alternating_of_leftEscape
        (by rw [hdg]; dsimp [K]; lia) (polynomial_leadingCoeff_pos hg1 n) s hs hsign hleft
    · let s : Fin (d + 1) → ℝ := fun i ↦ nodePoint n i
      have hindex (i : Fin (d + 1)) : 4 * (i : ℕ) < n := by
        have hi := i.isLt
        dsimp [d] at hi
        lia
      have hs : StrictAnti s := fun i j hij ↦ nodePoint_lt hij (hindex j)
      have hsign : ∀ i, 0 < (-1 : ℝ) ^ ((0 : ℤ) + (i.val : ℤ)) *
          (polynomial g n).eval (s i) := by
        intro i
        simpa only [zero_add, zpow_natCast] using signed_eval_nodePoint_pos hg0 hg1 n i (hindex i)
      have h := EffectiveBKW.splits_nodup_of_strictAnti_alternating (J := Set.univ)
        inferInstance hdg.le s hs (fun _ ↦ Set.mem_univ _) hsign
      exact ⟨h.2.1, h.2.2.1⟩

/-- For every `0 ≤ g ≤ 1`, rank `n` has exactly `n / 4` distinct, strictly negative roots. -/
theorem polynomial_roots {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : ℕ) :
    (polynomial g n).Splits ∧ (polynomial g n).roots.Nodup ∧
      (polynomial g n).roots.card = n / 4 ∧ ∀ y ∈ (polynomial g n).roots, y < 0 := by
  obtain ⟨hs, hn⟩ := polynomial_splits_nodup hg0 hg1 n
  refine ⟨hs, hn, hs.natDegree_eq_card_roots.symm.trans (polynomial_natDegree hg1 n), ?_⟩
  exact roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne (polynomial_hasNonnegCoeffs hg1 n)
    (polynomial_coeff_zero_pos hg1 n).ne'

/-- Every row of the closed numerator interval splits over the reals. -/
theorem polynomial_splits {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : ℕ) :
    (polynomial g n).Splits := (polynomial_roots hg0 hg1 n).1

end RealRooted.Applications.OEIS.A275442
