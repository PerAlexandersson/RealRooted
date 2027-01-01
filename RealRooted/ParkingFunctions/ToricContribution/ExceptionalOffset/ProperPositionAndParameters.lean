module

public import RealRooted.DegreeDropReversal
import RealRooted.Mathlib.Algebra.Ring.Parity
public import RealRooted.ObreschkoffConverse
import RealRooted.ParkingFunctions.ToricContribution.ExceptionalOffset.PencilSplitting
public import RealRooted.ParkingFunctions.ToricContribution.ExceptionalOffset.BaseAndMoments
import RealRooted.ParkingFunctions.ToricContribution.FiniteOffsets
public import RealRooted.ParkingFunctions.ToricContribution.DiagonalCollapse
import RealRooted.ObreschkoffConverse.Converse
public import RealRooted.AllCombo
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real

/-!
# Exceptional-offset orientation and distinguished parameters

This layer orients the real-rooted exceptional pencil and identifies its two
distinguished parameters with the adjacent toric-contribution polynomials.
-/

public section

open Polynomial
open MeasureTheory Set

noncomputable section

namespace RealRooted
namespace ParkingFunctions
namespace ToricContribution

@[simp]
theorem exceptionalEulerInverse_eval_zero (m ε : ℕ) {γ : ℝ}
    (hγ : γ ≠ 0) :
    (exceptionalEulerInverse m ε γ).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_exceptionalEulerInverse]
  simp [hγ]

/-- The top coefficient of the exceptional Euler inverse has sign `(-1)^m`. -/
theorem negOnePow_mul_exceptionalEulerInverse_leadingCoeff_pos
    (m ε : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 < (-1 : ℝ) ^ m *
      (exceptionalEulerInverse m ε γ).leadingCoeff := by
  have hdegree := natDegree_exceptionalEulerInverse m ε hγ
  rw [Polynomial.leadingCoeff, hdegree,
    coeff_exceptionalEulerInverse, ite_eq_left le_rfl,
    exceptionalBaseCoeff,
    exceptional_realRisingFactorial_neg_nat_eq_factorial_div m m le_rfl]
  have hdenC := realRisingFactorial_pos (a := (ε : ℝ) + 1 / 2) m (by positivity)
  have hnumC := realRisingFactorial_pos (a := (ε : ℝ) + 1 / 2 + m) m (by positivity)
  have hγm : 0 < γ + (m : ℝ) := by positivity
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
  refine lt_of_lt_of_eq (b := realRisingFactorial ((ε : ℝ) + 1 / 2 + m) m * γ /
    (realRisingFactorial ((ε : ℝ) + 1 / 2) m * (γ + m))) (by positivity) ?_
  field_simp
  rw [Parity.neg_one_pow_sq m, mul_one]

/-- Every root of a positive-parameter exceptional Euler inverse is positive. -/
theorem exceptionalEulerInverse_roots_pos
    (m ε : ℕ) {γ : ℝ} (hm : 0 < m)
    (hγ : (ε : ℝ) + 1 / 2 + m - 1 < γ) :
    ∀ r ∈ (exceptionalEulerInverse m ε γ).roots, 0 < r := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hγpos : 0 < γ := by linarith [Nat.cast_nonneg (α := ℝ) ε]
  intro r hr
  by_contra! hle
  have hpos : 0 < (exceptionalEulerInverse m ε γ).eval r := by
    rw [exceptionalEulerInverse, eval_finsetSum]
    simp only [eval_monomial]
    refine Finset.sum_pos' (fun k hk => ?_) ⟨0, Finset.mem_range.mpr (by lia), ?_⟩
    · have hnum := realRisingFactorial_pos (a := (ε : ℝ) + 1 / 2 + m) k (by positivity)
      have hden := realRisingFactorial_pos (a := (ε : ℝ) + 1 / 2) k (by positivity)
      rw [exceptionalBaseCoeff, exceptional_realRisingFactorial_neg_nat_eq_factorial_div m k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      have hpow : 0 ≤ (-1 : ℝ) ^ k * r ^ k := by
        rw [← mul_pow, neg_one_mul]
        exact pow_nonneg (neg_nonneg.mpr hle) _
      simp only [div_mul_eq_mul_div, mul_right_comm _ _ (r ^ k)]
      positivity
    · simp [hγpos.ne']
  exact hpos.ne' (isRoot_of_mem_roots hr)

private theorem neg_coeff_one_eq_sum_roots_inv
    {p : ℝ[X]} (hp : p.Splits) (hzero : p.coeff 0 = 1)
    (hdegree : 0 < p.natDegree) :
    -p.coeff 1 = (p.roots.map fun r => r⁻¹).sum := by
  have hzeroNe : p.coeff 0 ≠ 0 := by rw [hzero]; norm_num
  have htrail : p.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr hzeroNe)
  have hrevDegree : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrevNext : p.reverse.nextCoeff = p.coeff 1 := by
    rw [nextCoeff, ite_eq_right (by rw [hrevDegree]; lia), hrevDegree,
      coeff_reverse, revAt_le (Nat.sub_le _ _)]
    congr 1
    lia
  have hnext := (Splits.reverse hp).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hrevNext, reverse_leadingCoeff, trailingCoeff, htrail, hzero,
    roots_reverse_eq_map_inv hp hzeroNe] at hnext
  linarith

private theorem neg_coeff_one_le_of_strictInterl_sameDegree_of_roots_pos
    {f g : ℝ[X]} (hstrictInterl : StrictInterl f g)
    (hdegree : f.natDegree = g.natDegree)
    (hfzero : f.coeff 0 = 1) (hgzero : g.coeff 0 = 1)
    (hfdegree : 0 < f.natDegree)
    (hfpos : ∀ r ∈ f.roots, 0 < r) :
    -g.coeff 1 ≤ -f.coeff 1 := by
  rcases hstrictInterl with
    ⟨hf, hg, ss, rs, _, _, hssRoots, hrsRoots, hshape⟩
  have hssLength : ss.length = f.natDegree := by
    rw [← Multiset.coe_card, hssRoots, Polynomial.splits_iff_card_roots.mp hf.2]
  have hrsLength : rs.length = g.natDegree := by
    rw [← Multiset.coe_card, hrsRoots, Polynomial.splits_iff_card_roots.mp hg.2]
  have hsumInv := sum_map_inv_le_sum_map_inv_of_forall₂_le
    (listAlternates_forall₂_le (hshape.resolve_left fun _ => by lia).2)
    (fun x hx => hfpos x (hssRoots ▸ Multiset.mem_coe.mpr hx))
  have hs : (f.roots.map fun x => x⁻¹).sum = (ss.map fun x => x⁻¹).sum := by
    rw [← hssRoots]; simp
  have hr : (g.roots.map fun x => x⁻¹).sum = (rs.map fun x => x⁻¹).sum := by
    rw [← hrsRoots]; simp
  linarith [neg_coeff_one_eq_sum_roots_inv hf.2 hfzero hfdegree,
    neg_coeff_one_eq_sum_roots_inv hg.2 hgzero (hdegree ▸ hfdegree)]

/-- The exceptional Euler-inverse family has a fully real-rooted real pencil. -/
theorem exceptionalEulerInverse_allComboRealRooted
    (m ε : ℕ) {γ₁ γ₂ : ℝ} (hm : 0 < m)
    (hγ₁ : (ε : ℝ) + 1 / 2 + m - 1 < γ₁)
    (hγ₂ : (ε : ℝ) + 1 / 2 + m - 1 < γ₂)
    (hγ : γ₁ < γ₂) :
    AllComboRealRooted
      (exceptionalEulerInverse m ε γ₁)
      (exceptionalEulerInverse m ε γ₂) :=
  fun _ _ => exceptionalEulerInverse_pencil_splits m ε hm hγ₁ hγ₂ hγ

/-- Larger exceptional Euler parameter gives the left-hand root set in proper
position.  The strict reciprocal-root sum selects this orientation from the
Obreschkoff dichotomy. -/
theorem exceptionalEulerInverse_strictInterl
    (m ε : ℕ) {γ₁ γ₂ : ℝ} (hm : 0 < m)
    (hγ₁ : (ε : ℝ) + 1 / 2 + m - 1 < γ₁)
    (hγ₂ : (ε : ℝ) + 1 / 2 + m - 1 < γ₂)
    (hγ : γ₁ < γ₂) :
    StrictInterl (exceptionalEulerInverse m ε γ₂)
      (exceptionalEulerInverse m ε γ₁) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε : (0 : ℝ) ≤ ε := Nat.cast_nonneg ε
  have h1 : 0 < γ₁ := by linarith
  have h2 : 0 < γ₂ := by linarith
  have hd1 := natDegree_exceptionalEulerInverse m ε h1
  have hd2 := natDegree_exceptionalEulerInverse m ε h2
  have hall := exceptionalEulerInverse_allComboRealRooted m ε hm hγ₁ hγ₂ hγ
  rcases strictInterl_of_allComboRealRooted
    (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by lia)) hall.left_splits
    (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by lia)) hall.right_splits hall
    (Or.inr (hd1.trans hd2.symm)) with hf | hr
  · have hle := neg_coeff_one_le_of_strictInterl_sameDegree_of_roots_pos
      hf (hd1.trans hd2.symm)
      ((coeff_zero_eq_eval_zero _).trans (exceptionalEulerInverse_eval_zero m ε h1.ne'))
      ((coeff_zero_eq_eval_zero _).trans (exceptionalEulerInverse_eval_zero m ε h2.ne'))
      (by lia) fun r hr => exceptionalEulerInverse_roots_pos m ε hm hγ₁ r hr
    linarith [neg_coeff_one_exceptionalEulerInverse_strictMono m ε hm h1 hγ]
  · exact hr

/-- The defining Euler equation `(X D + γ) R_γ = γ F`. -/
theorem eulerShiftOperator_exceptionalEulerInverse
    (m ε : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    eulerShiftOperator γ (exceptionalEulerInverse m ε γ) =
      C γ * exceptionalBasePolynomial m ε := by
  ext k
  rw [coeff_eulerShiftOperator, coeff_C_mul,
    coeff_exceptionalEulerInverse, coeff_exceptionalBasePolynomial]
  split_ifs <;> field_simp <;> ring

private theorem realRisingFactorial_mul_shift
    (a : ℝ) (k : ℕ) :
    a * realRisingFactorial (a + 1) k =
      (a + k) * realRisingFactorial a k := by
  rw [← realRisingFactorial_succ_left,
    realRisingFactorial_succ]
  ring

/-- The lower distinguished Euler parameter gives the last
nonexceptional toric-contribution polynomial. -/
theorem exceptionalEulerInverse_lower_eq_rPolynomial
    (m ε : ℕ) (hm : 0 < m) :
    exceptionalEulerInverse m ε
        ((ε : ℝ) + 1 / 2 + m - 1) =
      rPolynomial m ε (m - 1) := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; norm_num
  have hA : 0 < (ε : ℝ) + 1 / 2 + m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  ext k
  rw [coeff_exceptionalEulerInverse, coeff_rPolynomial]
  split_ifs with hk
  · simp only [exceptionalBaseCoeff, rCoeff, hm1]
    have hratio := realRisingFactorial_mul_shift ((ε : ℝ) + 1 / 2 + m - 1) k
    rw [show (ε : ℝ) + 1 / 2 + m - 1 + 1 = ε + 1 / 2 + m by ring] at hratio
    rw [show (m : ℝ) + 1 + ε = ε + 1 / 2 + m + 1 / 2 by ring,
      show (ε : ℝ) + 1 / 2 + (m - 1) = ε + 1 / 2 + m - 1 by ring,
      show (ε : ℝ) + 1 / 2 + m - 1 + 3 / 2 = ε + 1 / 2 + m + 1 / 2 by ring]
    have hC := realRisingFactorial_pos k (by positivity : (0 : ℝ) < ε + 1 / 2)
    have hD := realRisingFactorial_pos k (by positivity : (0 : ℝ) < ε + 1 / 2 + m + 1 / 2)
    have hF : (k.factorial : ℝ) ≠ 0 := by positivity
    have hAk : (ε : ℝ) + 1 / 2 + m - 1 + k ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (realRisingFactorial (-(m : ℝ)) k *
      realRisingFactorial (ε + 1 / 2 + m + 1 / 2) k *
        realRisingFactorial (ε + 1 / 2) k * k.factorial) * hratio
  · rfl

/-- The upper distinguished Euler parameter is exactly the exceptional
toric-contribution polynomial `R_m`. -/
theorem exceptionalEulerInverse_upper_eq_rPolynomial
    (m ε : ℕ) :
    exceptionalEulerInverse m ε
        ((ε : ℝ) + 1 / 2 + m + 1 / 2) =
      rPolynomial m ε m := by
  have hc : 0 < (ε : ℝ) + 1 / 2 := by positivity
  set B : ℝ := (ε : ℝ) + 1 / 2 + m + 1 / 2 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  ext k
  rw [coeff_exceptionalEulerInverse, coeff_rPolynomial]
  split_ifs
  · have hC := (realRisingFactorial_pos k hc).ne'
    have hD := (realRisingFactorial_pos (a := B + 1) k (by positivity)).ne'
    have hF : (k.factorial : ℝ) ≠ 0 := by positivity
    have hBk : B + (k : ℝ) ≠ 0 := by positivity
    have hratio := realRisingFactorial_mul_shift B k
    simp only [exceptionalBaseCoeff, rCoeff,
      show (m : ℝ) + 1 + ε = B by rw [hB]; ring,
      show (ε : ℝ) + 1 / 2 + m + 3 / 2 = B + 1 by rw [hB]; ring]
    generalize realRisingFactorial (-(m : ℝ)) k = R₀
    generalize realRisingFactorial ((ε : ℝ) + 1 / 2 + m) k = R₂
    generalize realRisingFactorial ((ε : ℝ) + 1 / 2) k = R₁ at hC ⊢
    field_simp
    linear_combination R₀ * R₂ * hratio
  · rfl

/-- There are parameters strictly between two endpoints that converge to the lower endpoint. -/
private theorem exists_strictly_between_tendsto_lower {A γ : ℝ} (hAγ : A < γ) :
    ∃ γn : ℕ → ℝ, (∀ n, A < γn n) ∧ (∀ n, γn n < γ) ∧
      Filter.Tendsto γn Filter.atTop (nhds A) := by
  obtain ⟨γn, -, hγn, hlim⟩ := exists_seq_strictAnti_tendsto' hAγ
  exact ⟨γn, fun n => (hγn n).1, fun n => (hγn n).2, hlim⟩

/-- Exceptional Euler inverse coefficients vary continuously with the parameter. -/
private theorem tendsto_exceptionalEulerInverse_coeff (m ε : ℕ) {A : ℝ}
    {γn : ℕ → ℝ} (hγn : Filter.Tendsto γn Filter.atTop (nhds A))
    (hA : 0 < A) (k : ℕ) :
    Filter.Tendsto (fun n => (exceptionalEulerInverse m ε (γn n)).coeff k)
      Filter.atTop (nhds ((exceptionalEulerInverse m ε A).coeff k)) := by
  simp only [coeff_exceptionalEulerInverse]
  split_ifs
  · exact (tendsto_const_nhds.mul hγn).div (hγn.add tendsto_const_nhds) (by positivity)
  · exact tendsto_const_nhds

/-- The pencil between the lower distinguished parameter and any larger
parameter is real-rooted: it is the coefficientwise limit of the pencils at
parameters decreasing to the lower endpoint, all of degree at most `m`. -/
private theorem exceptionalEulerInverse_lower_allComboRealRooted
    (m ε : ℕ) (hm : 0 < m) {γ : ℝ}
    (hγ : (ε : ℝ) + 1 / 2 + m - 1 < γ) :
    AllComboRealRooted
      (exceptionalEulerInverse m ε
        ((ε : ℝ) + 1 / 2 + m - 1))
      (exceptionalEulerInverse m ε γ) := by
  obtain ⟨γn, hlo, hhi, ht⟩ := exists_strictly_between_tendsto_lower hγ
  have hA : 0 < (ε : ℝ) + 1 / 2 + m - 1 := by
    linarith [(Nat.one_le_cast (α := ℝ)).2 hm, (ε.cast_nonneg : (0 : ℝ) ≤ ε)]
  intro a b
  refine splits_of_tendsto_coeff (l := Filter.atTop) (N := m)
    (p := fun n => C a * exceptionalEulerInverse m ε (γn n) + C b * exceptionalEulerInverse m ε γ)
    (fun n => (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le a _).trans (natDegree_exceptionalEulerInverse_le m ε _))
      ((natDegree_C_mul_le b _).trans (natDegree_exceptionalEulerInverse_le m ε γ))))
    (fun k => ?_) (.of_forall fun n => exceptionalEulerInverse_pencil_splits m ε hm (hlo n) hγ
      (hhi n))
  simpa only [coeff_add, coeff_C_mul] using
    ((tendsto_exceptionalEulerInverse_coeff m ε ht hA k).const_mul a).add_const _

/-- The upper distinguished exceptional polynomial is in an interlacing relation
before the lower endpoint polynomial. -/
theorem exceptionalEulerInverse_upper_strictInterl_lower
    (m ε : ℕ) (hm : 0 < m) :
    StrictInterl
      (exceptionalEulerInverse m ε
        ((ε : ℝ) + 1 / 2 + m + 1 / 2))
      (exceptionalEulerInverse m ε
        ((ε : ℝ) + 1 / 2 + m - 1)) := by
  let A : ℝ := (ε : ℝ) + 1 / 2 + m - 1
  let B : ℝ := (ε : ℝ) + 1 / 2 + m + 1 / 2
  let L := exceptionalEulerInverse m ε A
  let U := exceptionalEulerInverse m ε B
  have hmCast : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε : (0 : ℝ) ≤ ε := ε.cast_nonneg
  have hA : 0 < A := by dsimp only [A]; linarith
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hB : 0 < B := hA.trans hAB
  have hLdegree : L.natDegree = m := natDegree_exceptionalEulerInverse m ε hA
  have hUdegree : U.natDegree = m := natDegree_exceptionalEulerInverse m ε hB
  have hL : L ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [hLdegree])
  have hU : U ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rwa [hUdegree])
  have hall : AllComboRealRooted L U :=
    exceptionalEulerInverse_lower_allComboRealRooted m ε hm (γ := B) hAB
  rcases strictInterl_of_allComboRealRooted hL hall.left_splits hU hall.right_splits
      hall (Or.inr (hLdegree.trans hUdegree.symm)) with hwrong | hright
  · refine absurd (neg_coeff_one_le_of_strictInterl_sameDegree_of_roots_pos
      hwrong (hLdegree.trans hUdegree.symm)
      ((coeff_zero_eq_eval_zero _).trans (exceptionalEulerInverse_eval_zero m ε hA.ne'))
      ((coeff_zero_eq_eval_zero _).trans (exceptionalEulerInverse_eval_zero m ε hB.ne'))
      (by rwa [hLdegree]) fun r hr => ?_)
      (not_le.mpr (neg_coeff_one_exceptionalEulerInverse_strictMono m ε hm hA hAB))
    rw [show L = rPolynomial m ε (m - 1) from
      exceptionalEulerInverse_lower_eq_rPolynomial m ε hm] at hr
    exact (rPolynomial_rightClosedIntervalRootData m ε (m - 1) hm (by lia)).roots_mem_Ioc r hr |>.1
  · exact hright

/-- The two exceptional toric-contribution polynomials have the required
weak interlacing orientation. -/
theorem rPolynomial_exceptional_strictInterl (m ε : ℕ) (hm : 0 < m) :
    StrictInterl (rPolynomial m ε m) (rPolynomial m ε (m - 1)) := by
  rw [← exceptionalEulerInverse_upper_eq_rPolynomial m ε,
    ← exceptionalEulerInverse_lower_eq_rPolynomial m ε hm]
  exact exceptionalEulerInverse_upper_strictInterl_lower m ε hm

end ToricContribution
end ParkingFunctions
end RealRooted
