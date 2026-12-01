module

public import RealRooted.ArrayPolynomialSchur
public import RealRooted.Hadamard.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import RealRooted.Hadamard.Grace
import RealRooted.MultiplierSequence.InvPochhammerSimple
import RealRooted.MultiplierSequence.PolyaSchur.Schur
import RealRooted.MultiplierSequence.ProperPosition
import RealRooted.SimpleRoots.Transforms

/-!
# Distinct roots of Schur's factorial product

Schur's factorial product has simple real roots when both inputs split, the
right input has roots of one sign, and both constant coefficients are nonzero.
The left input may have coefficients of either sign and repeated roots.

The proof factors the product into finite Schur--Szegő composition followed by
falling-factorial coefficient multiplication.  Below the degree bound, the
latter is a reversed reciprocal-Pochhammer transform, so the existing
root-separation theorem applies.  The resulting Schur theorem then gives
simple roots for every falling-factorial cap, including caps below the input
degree.  This is the reusable distinctness step in
https://github.com/PerAlexandersson/RealRooted/issues/2685.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The scalar identity for the reversed reciprocal-Pochhammer transform. -/
private theorem descFactorial_eq_mul_inv_ascPochhammer {n d k : ℕ}
    (hkd : k ≤ d) (hdn : d ≤ n) :
    (n.descFactorial k : ℝ) = (n.descFactorial d : ℝ) *
      ((ascPochhammer ℝ (d - k)).eval ((n - d + 1 : ℕ) : ℝ))⁻¹ := by
  rw [ascPochhammer_nat_eq_natCast_descFactorial,
    show n - d + 1 + (d - k) - 1 = n - k by lia]
  have hne : ((n - k).descFactorial (d - k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by lia : d - k ≤ n - k)).ne'
  have hmul : ((n - k).descFactorial (d - k) : ℝ) * n.descFactorial k =
      n.descFactorial d := by
    exact_mod_cast Nat.descFactorial_mul_descFactorial (n := n) (k := k) (m := d) hkd
  rw [← div_eq_mul_inv]
  apply (eq_div_iff hne).mpr
  simpa only [mul_comm] using hmul

/-- Above the input degree, falling-factorial multiplication is a nonzero
scalar times a reversal-conjugated reciprocal-Pochhammer transform. -/
theorem fallingSchur_eq_C_mul_reverse_inv_ascPochhammer {p : ℝ[X]} {n : ℕ}
    (hp0 : p.coeff 0 ≠ 0) (hn : p.natDegree ≤ n) :
    fallingSchur n p = C (n.descFactorial p.natDegree : ℝ) *
      (diagonalOperator
        (fun k => ((ascPochhammer ℝ k).eval ((n - p.natDegree + 1 : ℕ) : ℝ))⁻¹)
        p.reverse).reverse := by
  have hα : 0 < ((n - p.natDegree + 1 : ℕ) : ℝ) := by positivity
  have hδ : ((ascPochhammer ℝ p.natDegree).eval
      ((n - p.natDegree + 1 : ℕ) : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (ascPochhammer_pos _ _ hα).ne'
  rw [← diagonalOperator_const_sequence,
    diagonalOperator_reverse_diagonalOperator_reverse
      (fun _ => (n.descFactorial p.natDegree : ℝ))
      (fun k => ((ascPochhammer ℝ k).eval ((n - p.natDegree + 1 : ℕ) : ℝ))⁻¹)
      hp0 hδ]
  ext k
  rw [coeff_fallingSchur_eq_descFactorial, coeff_diagonalOperator]
  by_cases hk : k ≤ p.natDegree
  · rw [descFactorial_eq_mul_inv_ascPochhammer hk hn]
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)]
    ring

/-- Root separation for falling-factorial multiplication before truncation. -/
private theorem hasSimpleRoots_fallingSchur_of_natDegree_le {p : ℝ[X]} {n : ℕ}
    (hp : p.Splits) (hp0 : p.coeff 0 ≠ 0) (hn : p.natDegree ≤ n) :
    HasSimpleRoots (fallingSchur n p) := by
  have hne : p ≠ 0 := fun h => hp0 (by simp [h])
  have hrev0 : p.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hne
  have hα : 0 < ((n - p.natDegree + 1 : ℕ) : ℝ) := by positivity
  have hsimple := hasSimpleRoots_diagonalOperator_inv_ascPochhammer hα hp.reverse hrev0
  have hsplit := splits_diagonalOperator_inv_ascPochhammer hα hp.reverse hrev0
  rw [fallingSchur_eq_C_mul_reverse_inv_ascPochhammer hp0 hn]
  exact (hsimple.reverse hsplit).C_mul
    (by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne')

/-- Falling-factorial multiplication cancels the binomial normalization of
finite Schur--Szegő composition.  Only the left degree bound is needed. -/
theorem fallingSchur_schurSzegoComp {n : ℕ} {f g : ℝ[X]}
    (hf : f.natDegree ≤ n) :
    fallingSchur n (schurSzegoComp n f g) = factorialHadamardProduct f g := by
  ext k
  rw [coeff_fallingSchur, coeff_factorialHadamardProduct]
  by_cases hk : k ≤ n
  · rw [mul_assoc, choose_mul_coeff_schurSzegoComp_of_le hk, mul_assoc]
  · rw [coeff_schurSzegoComp_eq_zero_of_lt (Nat.lt_of_not_ge hk),
      coeff_eq_zero_of_natDegree_lt (hf.trans_lt (Nat.lt_of_not_ge hk))]
    ring

/-- Schur's factorial product separates roots when the right factor is PF and
both inputs have nonzero constant coefficient. -/
theorem IsPFPolynomial.hasSimpleRoots_factorialHadamardProduct {f g : ℝ[X]}
    (hg : IsPFPolynomial g) (hf : f.Splits)
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    HasSimpleRoots (factorialHadamardProduct f g) := by
  let n := max f.natDegree g.natDegree
  have hcomp : (RealRooted.schurSzegoComp n g f).Splits :=
    splits_schurSzegoComp_of_isPF n g f hg
      (fun h => hg0 (by simp [h])) (le_max_right _ _)
      (fun h => hf0 (by simp [h])) (le_max_left _ _) hf
  have hconst : (RealRooted.schurSzegoComp n g f).coeff 0 ≠ 0 := by
    rw [coeff_schurSzegoComp_of_le (Nat.zero_le n), Nat.choose_zero_right,
      Nat.cast_one, div_one]
    exact mul_ne_zero hg0 hf0
  have h := hasSimpleRoots_fallingSchur_of_natDegree_le hcomp hconst
    (natDegree_schurSzegoComp_le n g f)
  rw [fallingSchur_schurSzegoComp (show g.natDegree ≤ n from le_max_right _ _),
    factorialHadamardProduct_comm] at h
  exact h

/-- The distinctness refinement of Schur's factorial product theorem.  The
left input may have arbitrary real roots; only the right roots have one sign. -/
theorem hasSimpleRoots_factorialHadamardProduct {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits)
    (hsign : (∀ r ∈ g.roots, r ≤ 0) ∨ ∀ r ∈ g.roots, 0 ≤ r)
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    HasSimpleRoots (factorialHadamardProduct f g) := by
  have hnonpos : ∀ {g : ℝ[X]}, g.Splits → (∀ r ∈ g.roots, r ≤ 0) →
      g.coeff 0 ≠ 0 → HasSimpleRoots (factorialHadamardProduct f g) := by
    intro g hg hroots hg0
    rcases le_total 0 g.leadingCoeff with hlc | hlc
    · have hpf : IsPFPolynomial g :=
        isPFPolynomial_of_splits_of_roots_nonpos hg hroots hlc
      exact hpf.hasSimpleRoots_factorialHadamardProduct hf hf0 hg0
    · have hpf : IsPFPolynomial (-g) :=
        isPFPolynomial_of_splits_of_roots_nonpos hg.neg
          (by simpa using hroots) (by simpa using hlc)
      have h : HasSimpleRoots (factorialHadamardProduct f (-g)) :=
        hpf.hasSimpleRoots_factorialHadamardProduct hf hf0 (by simpa using hg0)
      rw [factorialHadamardProduct_neg_right] at h
      simpa only [neg_neg] using h.neg
  rcases hsign with hroots | hroots
  · exact hnonpos hg hroots hg0
  · have hgcomp0 : (g.comp (-X)).coeff 0 ≠ 0 := by
      simpa only [coeff_zero_eq_eval_zero, eval_comp, eval_neg, eval_X, neg_zero] using hg0
    have h := hnonpos hg.comp_neg_X (by
        simpa only [roots_comp_neg_X, Multiset.forall_mem_map_iff, neg_nonpos] using hroots)
      hgcomp0
    rw [factorialHadamardProduct_comp_neg_X_right] at h
    simpa only [comp_neg_X_comp_neg_X] using h.comp_neg_X

/-- Nonzero constant coefficients give a nonzero, split factorial Schur
product with simple roots. -/
theorem isSimpleRealRooted_factorialHadamardProduct {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits)
    (hsign : (∀ r ∈ g.roots, r ≤ 0) ∨ ∀ r ∈ g.roots, 0 ≤ r)
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    IsSimpleRealRooted (factorialHadamardProduct f g) := by
  have h := hasSimpleRoots_factorialHadamardProduct hf hg hsign hf0 hg0
  exact ⟨h.ne_zero,
    (factorialHadamardProduct_eq_zero_or_splits hf hg hsign).resolve_left h.ne_zero, h⟩

/-- Every falling-factorial cap produces simple real roots from a split input
with nonzero constant coefficient, even when the cap is below its degree. -/
theorem isSimpleRealRooted_fallingSchur {p : ℝ[X]} (hp : p.Splits)
    (hp0 : p.coeff 0 ≠ 0) (n : ℕ) : IsSimpleRealRooted (fallingSchur n p) := by
  have hg := isPFPolynomial_X_add_one_pow n
  have hg0 : ((X + 1 : ℝ[X]) ^ n).coeff 0 ≠ 0 := by
    simp [coeff_X_add_one_pow]
  have h : HasSimpleRoots (fallingSchur n p) :=
    hg.hasSimpleRoots_factorialHadamardProduct hp hp0 hg0
  have hsplit : (fallingSchur n p).Splits :=
    (factorialHadamardProduct_eq_zero_or_splits_of_isPFPolynomial hp hg).resolve_left h.ne_zero
  exact ⟨h.ne_zero, hsplit, h⟩

end RealRooted
