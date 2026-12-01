module

public import RealRooted.MultiplierSequence.BinomialPower.Basic
public import RealRooted.MultiplierSequence.BinomialPower.FractionalEuler
public import RealRooted.SimpleRoots
public import RealRooted.MultiplierSequence.Infinite
import RealRooted.MultiplierSequence.BinomialPower.FractionalEulerInequality
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.MultiplierSequence.PolyaSchur
import RealRooted.Laguerre.Roots
import RealRooted.CriticalValueContinuation
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
import RealRooted.Hadamard.SchurSzegoStrict
import RealRooted.Hadamard.SchurSzegoSigns
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Zeros of modified Laguerre polynomials

We prove Kabluchko–Marynych (2026), arXiv:2611.40129, Propositions 3.1,
3.2 and 4.2. The fractional Euler inequality excludes collisions of positive
zeros. Starting from the classical Laguerre polynomial, an open/closed argument
gives `[1,2]`; repeated Schur–Szegő composition with the Laguerre polynomial
then gives all `s ≥ 1`. The Pólya–Schur criterion supplies the multiplier sequence.
-/

public section

open Polynomial MeasureTheory Filter Topology Set

noncomputable section

namespace RealRooted.BinomialPower

/-- The differential identity (9) in Kabluchko–Marynych (2026),
arXiv:2611.40129, Proposition 3.1, for arbitrary real exponents. -/
theorem fractionalEuler_theta_modifiedLaguerre (n : ℕ) (s : ℝ) :
    fractionalEuler s (theta (modifiedLaguerre n s)) =
      X * (theta (modifiedLaguerre n s) - C (n : ℝ) * modifiedLaguerre n s) := by
  ext k
  cases k with
  | zero =>
    simp only [coeff_fractionalEuler, coeff_theta, Nat.cast_zero, zero_mul, mul_zero,
      coeff_X_mul_zero]
  | succ k =>
    rw [coeff_fractionalEuler, coeff_theta, coeff_X_mul, coeff_sub, coeff_theta, coeff_C_mul]
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, sub_mul] using
      coeff_modifiedLaguerre_succ n k s

private theorem integral_eval_sq_add_mul_derivative {q : ℝ[X]} {r : ℝ}
    (hr : q.eval r = 0) :
    (∫ x in 0..r, q.eval x ^ 2 / 2 + x * q.eval x * q.derivative.eval x) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun t => t * q.eval t ^ 2 / 2)
      (q.eval x ^ 2 / 2 + x * q.eval x * q.derivative.eval x) x := by
    convert ((hasDerivAt_id x).mul ((q.hasDerivAt x).pow 2)).div_const 2 using 1
    · rfl
    · dsimp
      ring
  have hint : IntervalIntegrable
      (fun x => q.eval x ^ 2 / 2 + x * q.eval x * q.derivative.eval x) volume 0 r := by
    exact ((q.continuous.pow 2).div_const 2 |>.add
      ((continuous_id.mul q.continuous).mul q.derivative.continuous)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hint, hr]
  ring

/-- The positive-square identity (10) in Kabluchko–Marynych (2026),
arXiv:2611.40129, Proposition 3.1. -/
theorem integral_theta_modifiedLaguerre_eq {n : ℕ} {s r : ℝ}
    (hr : (modifiedLaguerre n s).eval r = 0) :
    (∫ x in 0..r, (theta (modifiedLaguerre n s)).eval x *
        (fractionalEuler s (theta (modifiedLaguerre n s))).eval x / x) =
      (∫ x in 0..r, (theta (modifiedLaguerre n s)).eval x ^ 2) +
        (n : ℝ) / 2 * (∫ x in 0..r, (modifiedLaguerre n s).eval x ^ 2) := by
  let q := modifiedLaguerre n s
  have heq : (∫ x in 0..r, (theta q).eval x *
      (fractionalEuler s (theta q)).eval x / x) =
      ∫ x in 0..r, (theta q).eval x ^ 2 -
        (n : ℝ) * (x * q.eval x * q.derivative.eval x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne _ (0 : ℝ)] with x hx
    intro _
    rw [show fractionalEuler s (theta q) = X * (theta q - C (n : ℝ) * q) from
      fractionalEuler_theta_modifiedLaguerre n s]
    simp only [theta, eval_mul, eval_X, eval_sub, eval_C]
    field_simp [hx]
  have hqint : IntervalIntegrable (fun x => q.eval x ^ 2) volume 0 r :=
    (q.continuous.pow 2).intervalIntegrable 0 r
  have hthetaint : IntervalIntegrable (fun x => (theta q).eval x ^ 2) volume 0 r :=
    ((theta q).continuous.pow 2).intervalIntegrable 0 r
  have hmixint : IntervalIntegrable (fun x => x * q.eval x * q.derivative.eval x) volume 0 r :=
    ((continuous_id.mul q.continuous).mul q.derivative.continuous).intervalIntegrable 0 r
  have hboundary := integral_eval_sq_add_mul_derivative (q := q) hr
  rw [intervalIntegral.integral_add (hqint.div_const 2) hmixint,
    intervalIntegral.integral_div] at hboundary
  change (∫ x in 0..r, (theta q).eval x *
      (fractionalEuler s (theta q)).eval x / x) = _
  rw [heq, intervalIntegral.integral_sub hthetaint (hmixint.const_mul n),
    intervalIntegral.integral_const_mul]
  change _ = (∫ x in 0..r, (theta q).eval x ^ 2) +
    (n : ℝ) / 2 * (∫ x in 0..r, q.eval x ^ 2)
  linear_combination -(n : ℝ) * hboundary

/-- No positive zero of `Q_{n,s}` can be multiple when `1 ≤ s ≤ 2`.
This is the collision-exclusion step of Kabluchko–Marynych (2026),
arXiv:2611.40129, Proposition 3.1. -/
theorem eval_derivative_modifiedLaguerre_ne_zero {n : ℕ} (hn : 1 ≤ n) {s r : ℝ}
    (hs : 1 ≤ s) (hs2 : s ≤ 2) (hr : 0 < r)
    (hroot : (modifiedLaguerre n s).eval r = 0) :
    (modifiedLaguerre n s).derivative.eval r ≠ 0 := by
  intro hderiv
  have htheta0 : (theta (modifiedLaguerre n s)).eval 0 = 0 := by
    simp only [theta, eval_mul, eval_X, zero_mul]
  have hthetar : (theta (modifiedLaguerre n s)).eval r = 0 := by
    simp only [theta, eval_mul, eval_X, hderiv, mul_zero]
  have hnonpos := integral_eval_mul_fractionalEuler_nonpos hr htheta0 hthetar hs hs2
  rw [integral_theta_modifiedLaguerre_eq hroot] at hnonpos
  have htheta : 0 ≤ ∫ x in 0..r, (theta (modifiedLaguerre n s)).eval x ^ 2 :=
    intervalIntegral.integral_nonneg hr.le fun _ _ => sq_nonneg _
  have hpos : 0 < ∫ x in 0..r, (modifiedLaguerre n s).eval x ^ 2 := by
    apply intervalIntegral.integral_pos hr
      ((modifiedLaguerre n s).continuous.pow 2).continuousOn
      (fun _ _ => sq_nonneg _)
    refine ⟨0, ⟨le_rfl, hr.le⟩, ?_⟩
    change 0 < (modifiedLaguerre n s).eval 0 ^ 2
    rw [modifiedLaguerre_eval_zero]
    norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  nlinarith

/-- The Laguerre case used to start the continuation in Kabluchko–Marynych
(2026), arXiv:2611.40129, Proposition 3.1. -/
private theorem isSimpleRealRooted_factorialJensenPolynomial_one (n : ℕ) :
    IsSimpleRealRooted (factorialJensenPolynomial n 1) := by
  have hw : reciprocalFactorialPower 1 =
      (fun k => ((ascPochhammer ℝ k).eval 1)⁻¹) := by
    funext k
    simp only [reciprocalFactorialPower, Real.rpow_one, ascPochhammer_eval_one]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hscaled : C (n.factorial : ℝ) * factorialJensenPolynomial n 1 =
      generalizedLaguerre n 0 := by
    simpa only [factorialJensenPolynomial, hw, ascPochhammer_eval_one, sub_self] using
      C_mul_jensenPolynomial_inv_ascPochhammer (α := 1) one_pos n
  have heq : factorialJensenPolynomial n 1 =
      C (n.factorial : ℝ)⁻¹ * generalizedLaguerre n 0 := by
    rw [← hscaled, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hf, C_1, one_mul]
  rw [heq]
  have hsimple := (generalizedLaguerre_hasSimpleRoots n (by norm_num : -1 ≤ (0 : ℝ))).C_mul
    (inv_ne_zero hf)
  exact ⟨hsimple.ne_zero, (generalizedLaguerre_splits n (by norm_num)).C_mul _, hsimple⟩


/-- All real zeros are simple on `[1,2]`, by the collision exclusion in
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.1. -/
theorem hasSimpleRoots_modifiedLaguerre_of_mem_Icc (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc 1 2) : HasSimpleRoots (modifiedLaguerre n s) := by
  have hne : modifiedLaguerre n s ≠ 0 := by
    intro hz
    have hc := modifiedLaguerre_eval_zero n s
    rw [hz, eval_zero] at hc
    exact zero_ne_one hc
  intro r hr
  have hmem := (mem_roots hne).mpr hr
  have hrpos := roots_modifiedLaguerre_pos n s r hmem
  have hn : 1 ≤ n := by
    have hd := Polynomial.natDegree_pos_of_eval₂_root hne (RingHom.id ℝ) hr (fun _ hx => hx)
    rw [natDegree_modifiedLaguerre] at hd
    lia
  have hderiv := eval_derivative_modifiedLaguerre_ne_zero hn hs.1 hs.2 hrpos hr
  have hpos := (rootMultiplicity_pos hne).mpr hr
  by_contra hmult
  have htwo : 1 < (modifiedLaguerre n s).rootMultiplicity r := by lia
  exact hderiv ((one_lt_rootMultiplicity_iff_isRoot hne).mp htwo).2.eq_zero

private theorem continuous_eval_map_modifiedLaguerre (n : ℕ) (z : ℂ) :
    Continuous (fun s : ℝ => ((modifiedLaguerre n s).map Complex.ofRealHom).eval z) := by
  have heq (s : ℝ) : ((modifiedLaguerre n s).map Complex.ofRealHom).eval z =
      ∑ k ∈ Finset.range (n + 1),
        ((modifiedLaguerre n s).coeff k : ℂ) * z ^ k := by
    rw [eval_map, eval₂_eq_sum_range' Complex.ofRealHom
      (p := modifiedLaguerre n s) (n := n + 1)
      (by rw [natDegree_modifiedLaguerre]; lia)]
    rfl
  simp_rw [heq]
  apply continuous_finsetSum
  intro k _
  exact (Complex.continuous_ofReal.comp (continuous_coeff_modifiedLaguerre n k)).mul
    continuous_const

private theorem isClosed_setOf_splits_modifiedLaguerre (n : ℕ) :
    IsClosed {s : ℝ | (modifiedLaguerre n s).Splits} := by
  apply IsSeqClosed.isClosed
  intro u s hu hlim
  have hclosed := Polynomial.eq_zero_or_splits_of_tendsto_eval_of_natDegree_le
    (fun j => (natDegree_modifiedLaguerre n (u j)).le)
    (fun j => Or.inr (hu j))
    (fun z => ((continuous_eval_map_modifiedLaguerre n z).tendsto s).comp hlim)
  rcases hclosed with hz | hsplit
  · have hc := modifiedLaguerre_eval_zero n s
    rw [hz, eval_zero] at hc
    exact (zero_ne_one hc).elim
  · exact hsplit

private theorem contDiff_eval_modifiedLaguerre (n : ℕ) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => (modifiedLaguerre n z.1).eval z.2) := by
  simp only [modifiedLaguerre, eval_comp, eval_neg, eval_X,
    factorialJensenPolynomial, jensenPolynomial, eval_finsetSum, eval_monomial,
    reciprocalFactorialPower]
  apply ContDiff.sum
  intro k _
  have hf : (0 : ℝ) < k.factorial := by positivity
  have hp : ContDiff ℝ 1 (fun z : ℝ × ℝ => (k.factorial : ℝ) ^ z.1) :=
    contDiff_const.rpow contDiff_fst (fun _ => hf.ne')
  have hi := hp.inv (fun z => (Real.rpow_pos_of_pos hf z.1).ne')
  exact (contDiff_const.mul hi).mul (contDiff_snd.neg.pow k)

/-- The polynomial `Q_{n,s}` splits for every real `1 ≤ s ≤ 2`;
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.1. -/
theorem splits_modifiedLaguerre_of_mem_Icc (n : ℕ) {s : ℝ} (hs : s ∈ Icc 1 2) :
    (modifiedLaguerre n s).Splits := by
  by_cases hn : n = 0
  · subst n
    have heq : modifiedLaguerre 0 s = 1 := by
      rw [modifiedLaguerre, factorialJensenPolynomial, jensenPolynomial_zero]
      simp only [reciprocalFactorialPower, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
        inv_one, C_1, one_comp]
    rw [heq]
    exact Splits.one
  let A : Set (Icc (1 : ℝ) 2) := {t | (modifiedLaguerre n t).Splits}
  have hclosed : IsClosed A :=
    (isClosed_setOf_splits_modifiedLaguerre n).preimage continuous_subtype_val
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hdegree : ∀ᶠ u in 𝓝 (t : ℝ), (modifiedLaguerre n u).natDegree = n :=
      Filter.Eventually.of_forall (natDegree_modifiedLaguerre n)
    obtain ⟨ξ, _, hlocal⟩ := exists_eventually_polynomial_root_branches
      (modifiedLaguerre n) hn hdegree ht
      (hasSimpleRoots_modifiedLaguerre_of_mem_Icc n t.property)
      (fun x _ => (contDiff_eval_modifiedLaguerre n).contDiffAt)
    have hevent : ∀ᶠ u in 𝓝 (t : ℝ), (modifiedLaguerre n u).Splits :=
      hlocal.mono fun _ h => h.1
    exact (continuous_subtype_val.tendsto t) hevent
  let : PreconnectedSpace (Icc (1 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Icc
  have hbase : (⟨1, by norm_num⟩ : Icc (1 : ℝ) 2) ∈ A := by
    change (modifiedLaguerre n 1).Splits
    exact (isSimpleRealRooted_factorialJensenPolynomial_one n).2.1.comp_neg_X
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, hbase⟩
  have hmem : (⟨s, hs⟩ : Icc (1 : ℝ) 2) ∈ A := by rw [hall]; trivial
  exact hmem

/-- `Q_{n,s}` has exactly `n` simple positive zeros for every `1 ≤ s ≤ 2`;
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.1. -/
theorem modifiedLaguerre_roots_of_mem_Icc (n : ℕ) {s : ℝ} (hs : s ∈ Icc 1 2) :
    (modifiedLaguerre n s).natDegree = n ∧
      IsSimpleRealRooted (modifiedLaguerre n s) ∧
      (modifiedLaguerre n s).roots.card = n ∧
      ∀ r ∈ (modifiedLaguerre n s).roots, 0 < r := by
  have hsimple := hasSimpleRoots_modifiedLaguerre_of_mem_Icc n hs
  have hsplit := splits_modifiedLaguerre_of_mem_Icc n hs
  exact ⟨natDegree_modifiedLaguerre n s, ⟨hsimple.ne_zero, hsplit, hsimple⟩,
    hsplit.natDegree_eq_card_roots.symm.trans (natDegree_modifiedLaguerre n s),
    roots_modifiedLaguerre_pos n s⟩

private theorem isSimpleRealRooted_factorialJensenPolynomial_of_mem_Icc
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 1 2) :
    IsSimpleRealRooted (factorialJensenPolynomial n s) := by
  have hq := (modifiedLaguerre_roots_of_mem_Icc n hs).2.1
  have hsplit : (factorialJensenPolynomial n s).Splits := by
    simpa only [modifiedLaguerre, comp_neg_X_comp_neg_X] using hq.2.1.comp_neg_X
  have hsimple : HasSimpleRoots (factorialJensenPolynomial n s) := by
    have h := hq.2.2.comp_C_mul_X_add_C (a := -1) (b := 0) (by norm_num)
    simpa only [C_neg, C_1, neg_one_mul, C_0, add_zero,
      modifiedLaguerre, comp_neg_X_comp_neg_X] using h
  exact ⟨hsimple.ne_zero, hsplit, hsimple⟩



private theorem isSimpleRealRooted_factorialJensenPolynomial_add_natCast
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 1 2) (m : ℕ) :
    IsSimpleRealRooted (factorialJensenPolynomial n (t + m)) := by
  induction m with
  | zero =>
    simpa only [Nat.cast_zero, add_zero] using
      isSimpleRealRooted_factorialJensenPolynomial_of_mem_Icc n ht
  | succ m ih =>
    have hq := isSimpleRealRooted_factorialJensenPolynomial_one n
    have heq : schurSzegoComp n (factorialJensenPolynomial n (t + m))
        (factorialJensenPolynomial n 1) = factorialJensenPolynomial n (t + (m + 1 : ℕ)) := by
      rw [schurSzegoComp_factorialJensenPolynomial]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    have hsplit := splits_schurSzegoComp_of_roots_neg
      (natDegree_factorialJensenPolynomial n (t + m)).le ih.2.1
      (natDegree_factorialJensenPolynomial n 1).le hq.2.1
      (roots_factorialJensenPolynomial_neg n 1)
    have hsimple := hasSimpleRoots_schurSzegoComp_of_roots_neg
      (natDegree_factorialJensenPolynomial n (t + m)).le ih.2.1 ih.2.2
      (natDegree_factorialJensenPolynomial n 1) hq.2.1
      (hasPosLeadingCoeff_factorialJensenPolynomial n 1)
      (roots_factorialJensenPolynomial_neg n 1)
    rw [heq] at hsplit hsimple
    exact ⟨hsimple.ne_zero, hsplit, hsimple⟩

/-- The reflected modified Laguerre polynomial has simple negative zeros for
`s ≥ 1`; Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.2. -/
theorem isSimpleRealRooted_factorialJensenPolynomial (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    IsSimpleRealRooted (factorialJensenPolynomial n s) := by
  let m := ⌊s - 1⌋₊
  have hm : (m : ℝ) ≤ s - 1 := Nat.floor_le (by linarith)
  have hm' : s - 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one (s - 1)
  have ht : s - (m : ℝ) ∈ Set.Icc 1 2 := by constructor <;> linarith
  simpa only [sub_add_cancel] using
    isSimpleRealRooted_factorialJensenPolynomial_add_natCast n ht m


/-- `Q_{n,s}` has exactly `n` simple positive zeros for every real `s ≥ 1`;
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 3.2. -/
theorem modifiedLaguerre_roots (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    (modifiedLaguerre n s).natDegree = n ∧
      IsSimpleRealRooted (modifiedLaguerre n s) ∧
      (modifiedLaguerre n s).roots.card = n ∧
      ∀ r ∈ (modifiedLaguerre n s).roots, 0 < r := by
  have hj := isSimpleRealRooted_factorialJensenPolynomial n hs
  have hsplit := hj.2.1.comp_neg_X
  have hsimple : HasSimpleRoots (modifiedLaguerre n s) := by
    simpa only [modifiedLaguerre, C_neg, C_1, neg_one_mul, C_0, add_zero] using
      hj.2.2.comp_C_mul_X_add_C (a := -1) (b := 0) (by norm_num)
  exact ⟨natDegree_modifiedLaguerre n s, ⟨hsimple.ne_zero, hsplit, hsimple⟩,
    hsplit.natDegree_eq_card_roots.symm.trans (natDegree_modifiedLaguerre n s),
    roots_modifiedLaguerre_pos n s⟩

/-- The real weights `1 / (k!)^s` are PF multiplier sequences for `s ≥ 1`;
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 4.2. -/
theorem isPFMultiplierSequence_reciprocalFactorialPower {s : ℝ} (hs : 1 ≤ s) :
    IsPFMultiplierSequence (reciprocalFactorialPower s) := by
  rw [isPFMultiplierSequence_iff_jensenPolynomial_isPF]
  intro n
  exact IsPFPolynomial.of_realRooted_nonneg
    (hasNonnegCoeffs_factorialJensenPolynomial n s)
    (isSimpleRealRooted_factorialJensenPolynomial n hs).2.1

/-- The real weights `1 / (k!)^s` are multiplier sequences for `s ≥ 1`;
Kabluchko–Marynych (2026), arXiv:2611.40129, Proposition 4.2. -/
theorem isMultiplierSequence_reciprocalFactorialPower {s : ℝ} (hs : 1 ≤ s) :
    IsMultiplierSequence (reciprocalFactorialPower s) :=
  (isPFMultiplierSequence_iff_multiplierSequence_and_nonneg.mp
    (isPFMultiplierSequence_reciprocalFactorialPower hs)).1

end RealRooted.BinomialPower
