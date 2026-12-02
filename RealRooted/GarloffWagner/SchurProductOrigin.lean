module

public import RealRooted.GarloffWagner.Algebra
public import RealRooted.PFPolynomial
public import RealRooted.SimpleRoots
import RealRooted.MultiplierSequence.PolyaSchur.SchurSimple
import RealRooted.MultiplierSequence.PolyaSchur.Schur
import RealRooted.MultiplierSequence.ProperPosition
import RealRooted.SimpleRoots.ExceptTransforms
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Lemmas
import RealRooted.MultiplierSequence.ProperPositionPF
import RealRooted.PFPolynomial.CoefficientShape
import RealRooted.DegreeDropReversal
import Mathlib.Tactic

/-!
# Origin multiplicities of Schur's factorial product

The support of a nonzero PF kernel is an interval. Intersecting that interval
with the support of an arbitrary left input gives the exact output support,
including coefficient holes. For a split left input all nonzero output roots
are simple, even when either input vanishes at the origin.

Source: unpublished manuscript, RealRooted issue #2685, origin classification:
https://github.com/PerAlexandersson/RealRooted/issues/2685.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Moving a power of the variable out of the left input differentiates the
right input the same number of times, without an extra scalar factor. -/
theorem factorialHadamardProduct_X_pow_mul_left (f p : ℝ[X]) (m : ℕ) :
    factorialHadamardProduct (X ^ m * f) p =
      X ^ m * factorialHadamardProduct f (derivative^[m] p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, factorialHadamardProduct_comm (X * (X ^ m * f)) p,
      factorialHadamardProduct_X_mul_right, factorialHadamardProduct_comm,
      ih, Function.iterate_succ_apply, ← mul_assoc, ← pow_succ']

/-- The symmetric power-shift identity for Schur's factorial product. -/
theorem factorialHadamardProduct_X_pow_mul_right (f p : ℝ[X]) (m : ℕ) :
    factorialHadamardProduct f (X ^ m * p) =
      X ^ m * factorialHadamardProduct (derivative^[m] f) p := by
  rw [factorialHadamardProduct_comm, factorialHadamardProduct_X_pow_mul_left,
    factorialHadamardProduct_comm]

/-- If the kernel degree is at most the extracted origin power, the
quotient of the factorial product is constant. This includes the boundary
where the positive-linear-coefficient strict-product theorem does not apply. -/
theorem factorialHadamardProduct_div_X_pow_eq_C {f p : ℝ[X]} {m : ℕ}
    (hf : X ^ m ∣ f) (hp : p.natDegree ≤ m) :
    factorialHadamardProduct f p /ₘ X ^ m =
      C ((m.factorial : ℝ) * f.coeff m * p.coeff m) := by
  have heq : factorialHadamardProduct f p =
      monomial m ((m.factorial : ℝ) * f.coeff m * p.coeff m) := by
    ext k
    rw [coeff_factorialHadamardProduct, coeff_monomial]
    by_cases hkm : k = m
    · subst k
      simp only [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hkm]
      rcases lt_or_gt_of_ne hkm with hk | hk
      · rw [X_pow_dvd_iff.mp hf k hk, mul_zero, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk), mul_zero]
  rw [heq, ← C_mul_X_pow_eq_monomial, mul_comm (C _) (X ^ m),
    mul_divByMonic_cancel_left _ (monic_X.pow m)]

/-- A nonzero PF polynomial has no gaps between its first and last nonzero
coefficients. The first coefficient need not be the constant coefficient. -/
theorem IsPFPolynomial.coeff_ne_zero_iff {p : ℝ[X]} (hp : IsPFPolynomial p)
    (hpne : p ≠ 0) (k : ℕ) :
    p.coeff k ≠ 0 ↔ p.natTrailingDegree ≤ k ∧ k ≤ p.natDegree := by
  constructor
  · intro hk
    exact ⟨natTrailingDegree_le_of_ne_zero hk, le_natDegree_of_ne_zero hk⟩
  · rintro ⟨ha, hb⟩
    have hlo := coeff_natTrailingDegree_ne_zero.mpr hpne
    have hhi := leadingCoeff_ne_zero.mpr hpne
    by_cases hka : k = p.natTrailingDegree
    · simpa only [hka] using hlo
    by_cases hkb : k = p.natDegree
    · simpa only [hkb, coeff_natDegree] using hhi
    exact hp.hasNoInternalCoeffZeros p.natTrailingDegree k p.natDegree
      (lt_of_le_of_ne ha (Ne.symm hka)) (lt_of_le_of_ne hb hkb) le_rfl hlo hhi

/-- The exact support of a factorial product with a nonzero PF kernel. -/
theorem IsPFPolynomial.support_factorialHadamardProduct {f p : ℝ[X]}
    (hp : IsPFPolynomial p) (hpne : p ≠ 0) :
    (factorialHadamardProduct f p).support =
      (Finset.Icc p.natTrailingDegree p.natDegree).filter (fun k => f.coeff k ≠ 0) := by
  classical
  ext k
  simp only [mem_support_iff, coeff_factorialHadamardProduct, ne_eq, mul_eq_zero,
    Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or, not_or, hp.coeff_ne_zero_iff hpne,
    Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- The factorial product vanishes exactly when the kernel's degree interval
contains no nonzero coefficient of the left input. -/
theorem IsPFPolynomial.factorialHadamardProduct_eq_zero_iff {f p : ℝ[X]}
    (hp : IsPFPolynomial p) (hpne : p ≠ 0) :
    factorialHadamardProduct f p = 0 ↔
      ∀ k, p.natTrailingDegree ≤ k → k ≤ p.natDegree → f.coeff k = 0 := by
  rw [← support_eq_empty, hp.support_factorialHadamardProduct hpne]
  classical
  simp only [Finset.filter_eq_empty_iff, Finset.mem_Icc, not_not]
  exact ⟨fun h k ha hb => h ⟨ha, hb⟩, fun h k hk => h k hk.1 hk.2⟩

/-- In the nonzero case the exact origin multiplicity is the first surviving
coefficient, rather than the maximum of the two input origin multiplicities. -/
theorem IsPFPolynomial.rootMultiplicity_factorialHadamardProduct_zero {f p : ℝ[X]}
    (hp : IsPFPolynomial p) (hpne : p ≠ 0)
    (hne : factorialHadamardProduct f p ≠ 0) :
    (factorialHadamardProduct f p).rootMultiplicity 0 =
      ((Finset.Icc p.natTrailingDegree p.natDegree).filter
        (fun k => f.coeff k ≠ 0)).min'
          (by rw [← hp.support_factorialHadamardProduct hpne]; exact support_nonempty.mpr hne) := by
  rw [rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_eq_support_min' hne]
  congr 1
  exact hp.support_factorialHadamardProduct hpne

/-- In the nonzero case the degree is the last surviving coefficient. -/
theorem IsPFPolynomial.natDegree_factorialHadamardProduct {f p : ℝ[X]}
    (hp : IsPFPolynomial p) (hpne : p ≠ 0)
    (hne : factorialHadamardProduct f p ≠ 0) :
    (factorialHadamardProduct f p).natDegree =
      ((Finset.Icc p.natTrailingDegree p.natDegree).filter
        (fun k => f.coeff k ≠ 0)).max'
          (by rw [← hp.support_factorialHadamardProduct hpne]; exact support_nonempty.mpr hne) := by
  classical
  apply le_antisymm
  · apply Finset.le_max'
    rw [← hp.support_factorialHadamardProduct hpne, mem_support_iff, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  · apply Finset.max'_le
    intro k hk
    exact le_natDegree_of_ne_zero (mem_support_iff.mp
      (by rwa [hp.support_factorialHadamardProduct hpne]))

/-- With a positive constant kernel, the product vanishes exactly when the
left input starts beyond the kernel degree. No splitting assumption is needed. -/
theorem IsPFPolynomial.factorialHadamardProduct_eq_zero_iff_of_coeff_zero_pos
    {f p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hf : f ≠ 0) :
    factorialHadamardProduct f p = 0 ↔ p.natDegree < f.natTrailingDegree := by
  have hpne : p ≠ 0 := fun h => hp0.ne' (by simp only [h, coeff_zero])
  rw [hp.factorialHadamardProduct_eq_zero_iff hpne]
  constructor
  · intro h
    by_contra hn
    exact (coeff_natTrailingDegree_ne_zero.mpr hf)
      (h _ (by rw [natTrailingDegree_eq_zero.mpr (Or.inr hp0.ne')]; exact Nat.zero_le _)
        (Nat.le_of_not_gt hn))
  · intro h k _ hk
    exact coeff_eq_zero_of_lt_natTrailingDegree (hk.trans_lt h)

/-- A positive constant kernel preserves the exact origin multiplicity
whenever the factorial product is nonzero. -/
theorem IsPFPolynomial.rootMultiplicity_factorialHadamardProduct_zero_of_pos
    {f p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0)
    (hne : factorialHadamardProduct f p ≠ 0) :
    (factorialHadamardProduct f p).rootMultiplicity 0 = f.rootMultiplicity 0 := by
  have hf : f ≠ 0 := fun h => hne (by simp only [h, factorialHadamardProduct_zero_left])
  have hdeg : f.natTrailingDegree ≤ p.natDegree := by
    exact Nat.le_of_not_gt ((hp.factorialHadamardProduct_eq_zero_iff_of_coeff_zero_pos
      hp0 hf).not.mp hne)
  rw [rootMultiplicity_eq_natTrailingDegree', rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_factorialHadamardProduct]
    exact mul_ne_zero (mul_ne_zero (by positivity) (coeff_natTrailingDegree_ne_zero.mpr hf))
      (hp.coeff_pos_of_coeff_zero_pos hp0 hdeg).ne'
  · apply le_natTrailingDegree hne
    intro k hk
    rw [coeff_factorialHadamardProduct, coeff_eq_zero_of_lt_natTrailingDegree hk, mul_zero,
      zero_mul]

/-- A power of `X` does not alter root multiplicities away from zero. -/
private theorem hasSimpleRootsExcept_X_mul {p : ℝ[X]}
    (hp : HasSimpleRootsExcept p 0) : HasSimpleRootsExcept (X * p) 0 := by
  intro r hr hroot
  rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hp.ne_zero), rootMultiplicity_eq_zero
      (by simpa only [IsRoot.def, eval_X] using hr),
    zero_add]
  apply hp r hr
  simpa only [IsRoot.def, eval_mul, eval_X, mul_eq_zero, hr, false_or] using hroot

/-- Schur's distinctness theorem away from the origin. Neither input needs
simple roots, and the left input may have signed coefficients and holes. -/
theorem IsPFPolynomial.hasSimpleRootsExcept_factorialHadamardProduct {f p : ℝ[X]}
    (hp : IsPFPolynomial p) (hf : f.Splits)
    (hne : factorialHadamardProduct f p ≠ 0) :
    HasSimpleRootsExcept (factorialHadamardProduct f p) 0 := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f p with
  | ind d ih =>
    have hfne : f ≠ 0 := by
      intro h
      simp only [h, factorialHadamardProduct_zero_left, ne_self_iff_false] at hne
    by_cases hf0 : f.coeff 0 = 0
    · have hfactor := DegreeDropReversal.eq_X_mul_divX_of_coeff_zero hf0
      have hdiv : f.divX ≠ 0 := by
        intro h
        simp only [h, mul_zero] at hfactor
        exact hfne hfactor
      have hdeg : f.divX.natDegree < d := by
        have heq : f.natDegree = 1 + f.divX.natDegree := by
          conv_lhs => rw [hfactor]
          rw [natDegree_mul X_ne_zero hdiv, natDegree_X]
        lia
      have hsplit := hf.of_dvd hfne (show f.divX ∣ f from ⟨X, hfactor.trans (mul_comm X f.divX)⟩)
      have heq : RealRooted.factorialHadamardProduct f p =
          X * RealRooted.factorialHadamardProduct f.divX p.derivative := by
        conv_lhs => rw [hfactor]
        simpa only [pow_one, Function.iterate_one] using
          factorialHadamardProduct_X_pow_mul_left f.divX p 1
      rw [heq] at hne ⊢
      exact hasSimpleRootsExcept_X_mul
        (ih _ hdeg hp.derivative hsplit (right_ne_zero_of_mul hne) rfl)
    · by_cases hp0 : p.coeff 0 = 0
      · have hfactor := DegreeDropReversal.eq_X_mul_divX_of_coeff_zero hp0
        have hpf : IsPFPolynomial p.divX :=
          hp.of_X_sub_C_mul_factor (u := 0) (by simpa only [map_zero, sub_zero] using hfactor)
        have heq : RealRooted.factorialHadamardProduct f p =
            X * RealRooted.factorialHadamardProduct f.derivative p.divX := by
          conv_lhs => rw [hfactor]
          simpa only [pow_one, Function.iterate_one] using
            factorialHadamardProduct_X_pow_mul_right f p.divX 1
        rw [heq] at hne ⊢
        have hder : f.derivative ≠ 0 := by
          intro h
          simp only [h, factorialHadamardProduct_zero_left, mul_zero,
            ne_self_iff_false] at hne
        have hdpos : f.natDegree ≠ 0 := derivative_ne_zero.mp hder
        have hdeg : f.derivative.natDegree < d := by
          rw [natDegree_derivative]
          lia
        exact hasSimpleRootsExcept_X_mul
          (ih _ hdeg hpf hf.derivative (right_ne_zero_of_mul hne) rfl)
      · exact (hp.hasSimpleRoots_factorialHadamardProduct hf hf0 hp0).hasSimpleRootsExcept 0

/-- Every surviving factorial product with a PF kernel is real-rooted and
has simple roots away from the origin. -/
theorem IsPFPolynomial.splits_hasSimpleRootsExcept_factorialHadamardProduct
    {f p : ℝ[X]} (hp : IsPFPolynomial p) (hf : f.Splits)
    (hne : factorialHadamardProduct f p ≠ 0) :
    (factorialHadamardProduct f p).Splits ∧
      HasSimpleRootsExcept (factorialHadamardProduct f p) 0 := by
  exact ⟨(factorialHadamardProduct_eq_zero_or_splits_of_isPFPolynomial hf hp).resolve_left hne,
    hp.hasSimpleRootsExcept_factorialHadamardProduct hf hne⟩

/-- Simplicity away from zero holds for every nonzero factorial product
with a split same-sign kernel, including kernels with an origin factor. -/
theorem hasSimpleRootsExcept_factorialHadamardProduct {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits)
    (hsign : (∀ r ∈ g.roots, r ≤ 0) ∨ ∀ r ∈ g.roots, 0 ≤ r)
    (hne : factorialHadamardProduct f g ≠ 0) :
    HasSimpleRootsExcept (factorialHadamardProduct f g) 0 := by
  have hnonpos : ∀ {g : ℝ[X]}, g.Splits → (∀ r ∈ g.roots, r ≤ 0) →
      factorialHadamardProduct f g ≠ 0 →
      HasSimpleRootsExcept (factorialHadamardProduct f g) 0 := by
    intro g hg hroots hne
    rcases le_total 0 g.leadingCoeff with hlc | hlc
    · have hpf := isPFPolynomial_of_splits_of_roots_nonpos hg hroots hlc
      exact hpf.hasSimpleRootsExcept_factorialHadamardProduct hf hne
    · have hpf : IsPFPolynomial (-g) :=
        isPFPolynomial_of_splits_of_roots_nonpos hg.neg
          (by simpa only [roots_neg] using hroots)
          (by simpa only [leadingCoeff_neg, neg_nonneg] using hlc)
      have hs := hpf.hasSimpleRootsExcept_factorialHadamardProduct hf
        (by rwa [factorialHadamardProduct_neg_right, neg_ne_zero])
      rw [factorialHadamardProduct_neg_right] at hs
      simpa only [neg_neg] using hs.neg
  rcases hsign with hroots | hroots
  · exact hnonpos hg hroots hne
  · have hs := hnonpos hg.comp_neg_X (by
        simpa only [roots_comp_neg_X, Multiset.forall_mem_map_iff, neg_nonpos] using hroots)
      (by
        rw [factorialHadamardProduct_comp_neg_X_right]
        exact comp_neg_X_eq_zero_iff.not.mpr hne)
    rw [factorialHadamardProduct_comp_neg_X_right] at hs
    simpa only [comp_neg_X_comp_neg_X] using hs.comp_neg_X

/-- A nonzero split polynomial whose roots have one sign has no zero
coefficients between its first and last nonzero coefficients. -/
theorem coeff_ne_zero_iff_of_roots_one_sign {p : ℝ[X]} (hp : p.Splits)
    (hsign : (∀ r ∈ p.roots, r ≤ 0) ∨ ∀ r ∈ p.roots, 0 ≤ r)
    (hpne : p ≠ 0) (k : ℕ) :
    p.coeff k ≠ 0 ↔ p.natTrailingDegree ≤ k ∧ k ≤ p.natDegree := by
  have hnonpos : ∀ {p : ℝ[X]}, p.Splits → (∀ r ∈ p.roots, r ≤ 0) → p ≠ 0 →
      (p.coeff k ≠ 0 ↔ p.natTrailingDegree ≤ k ∧ k ≤ p.natDegree) := by
    intro p hp hroots hpne
    rcases le_total 0 p.leadingCoeff with hlc | hlc
    · exact (isPFPolynomial_of_splits_of_roots_nonpos hp hroots hlc).coeff_ne_zero_iff hpne k
    · have hpf : IsPFPolynomial (-p) :=
        isPFPolynomial_of_splits_of_roots_nonpos hp.neg
          (by simpa only [roots_neg] using hroots)
          (by simpa only [leadingCoeff_neg, neg_nonneg] using hlc)
      simpa only [coeff_neg, neg_ne_zero, natTrailingDegree_neg, natDegree_neg] using
        hpf.coeff_ne_zero_iff (neg_ne_zero.mpr hpne) k
  rcases hsign with hroots | hroots
  · exact hnonpos hp hroots hpne
  · have htrail : (p.comp (-X)).natTrailingDegree = p.natTrailingDegree := by
      rw [← rootMultiplicity_eq_natTrailingDegree', ← rootMultiplicity_eq_natTrailingDegree']
      have heq : (-X : ℝ[X]) = C (-1) * X + C 0 := by simp
      rw [heq, rootMultiplicity_comp_C_mul_X_add_C _ _ _ _
        (isUnit_iff_ne_zero.mpr (by norm_num)), mul_zero, add_zero]
    have h := hnonpos hp.comp_neg_X (by
        simpa only [roots_comp_neg_X, Multiset.forall_mem_map_iff, neg_nonpos] using hroots)
      (comp_neg_X_eq_zero_iff.not.mpr hpne)
    have hk : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [coeff_comp_neg_X, natDegree_comp_neg_X, htrail] at h
    exact ⟨fun hpk => h.mp (mul_ne_zero hpk hk),
      fun hbounds => left_ne_zero_of_mul (h.mpr hbounds)⟩

/-- The complete zero, origin-multiplicity and degree classification for a
nonzero same-sign split kernel. Internal holes of the left input are retained.
No splitting hypothesis on the left input is needed for these coefficient facts. -/
theorem factorialHadamardProduct_support_classification {f p : ℝ[X]}
    (hp : p.Splits) (hsign : (∀ r ∈ p.roots, r ≤ 0) ∨ ∀ r ∈ p.roots, 0 ≤ r)
    (hpne : p ≠ 0) :
    let S := (Finset.Icc p.natTrailingDegree p.natDegree).filter (fun k => f.coeff k ≠ 0)
    (factorialHadamardProduct f p = 0 ↔ S = ∅) ∧
      ∀ hS : S.Nonempty,
        (factorialHadamardProduct f p).rootMultiplicity 0 = S.min' hS ∧
        (factorialHadamardProduct f p).natDegree = S.max' hS := by
  classical
  dsimp only
  have hs : (factorialHadamardProduct f p).support =
      (Finset.Icc p.natTrailingDegree p.natDegree).filter (fun k => f.coeff k ≠ 0) := by
    ext k
    simp only [mem_support_iff, coeff_factorialHadamardProduct, ne_eq, mul_eq_zero,
      Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or, not_or,
      coeff_ne_zero_iff_of_roots_one_sign hp hsign hpne, Finset.mem_filter, Finset.mem_Icc]
    tauto
  refine ⟨?_, ?_⟩
  · rw [← support_eq_empty, hs]
  · intro hS
    have hne : factorialHadamardProduct f p ≠ 0 :=
      support_nonempty.mp (by rwa [hs])
    constructor
    · rw [rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_eq_support_min' hne]
      congr 1
    · rw [natDegree_eq_support_max' hne]
      congr 1

end RealRooted
