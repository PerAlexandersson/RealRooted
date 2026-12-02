module

public import RealRooted.PositiveInverseAverage.Interlacing
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-!
# Open grid intervals and the sharp point-mass degeneration

The basis rows of a finite nonconcentrated inverse average have exactly one simple root in
each open grid interval. A point mass gives translated rising factorials, and consecutive
positive-degree rows share a root. These give the sharp criterion in issue #2681.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*} [Fintype ι]

/-- The basis row of a point-mass average is the translated rising factorial. This statement
allows arbitrary zero weights and repeated shifts in its finite presentation. -/
theorem transform_X_pow_of_support {w s : ι → ℝ} (hsum : ∑ i, w i = 1) {c : ℝ}
    (hs : ∀ i, w i ≠ 0 → s i = c) (h : ℝ) (n : ℕ) :
    transform w s hsum h (X ^ n) = ∏ j ∈ range n, (X + C (c + (j : ℝ) * h)) := by
  change inverse w s hsum (basisTransform (risingFactorialPolynomial h) (X ^ n)) = _
  rw [basisTransform_X_pow, inverse_eq_taylor hsum hs, taylor_apply,
    risingFactorialPolynomial, Polynomial.prod_comp]
  apply prod_congr rfl
  intro j _
  simp only [add_comp, X_comp, C_comp, add_assoc, ← C_add]

/-- Positive-degree consecutive rows share a root for every point mass. -/
theorem exists_common_root_of_support {w s : ι → ℝ} (hsum : ∑ i, w i = 1) {c : ℝ}
    (hs : ∀ i, w i ≠ 0 → s i = c) (h : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∃ x : ℝ, (transform w s hsum h (X ^ n)).IsRoot x ∧
      (transform w s hsum h (X ^ (n + 1))).IsRoot x := by
  have hroot (m : ℕ) (hm : 0 < m) : (transform w s hsum h (X ^ m)).IsRoot (-c) := by
    rw [transform_X_pow_of_support hsum hs h m, Polynomial.IsRoot.def, eval_prod]
    apply Finset.prod_eq_zero (mem_range.mpr hm)
    simp
  exact ⟨-c, hroot n (Nat.pos_of_ne_zero hn), hroot (n + 1) (by lia)⟩

/-- For a normalized finite positive measure, failure of nonconcentration means that every
active shift equals a single real number. -/
theorem exists_support_eq_of_not_nonconcentrated {w s : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hnot : ¬ Nonconcentrated w s) :
    ∃ c : ℝ, ∀ i, w i ≠ 0 → s i = c := by
  have hpos : ∃ k, 0 < w k := by
    by_contra! h
    have : ∑ i, w i ≤ 0 := sum_nonpos (fun i _ => h i)
    linarith
  obtain ⟨k, hk⟩ := hpos
  refine ⟨s k, fun i hi => ?_⟩
  by_contra hik
  exact hnot ⟨i, k, lt_of_le_of_ne (hw i) (Ne.symm hi), hk, hik⟩

/-- Nonconcentration is necessary and sufficient for consecutive positive-degree basis rows
to have no common real root. Together with `strictInterl_transform_X_pow`, this is the sharp
genuine strict-interlacing criterion. -/
theorem nonconcentrated_iff_no_common_root {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {n : ℕ} (hn : n ≠ 0) :
    Nonconcentrated w s ↔ ∀ x : ℝ,
      ¬ ((transform w s hsum h (X ^ n)).IsRoot x ∧
        (transform w s hsum h (X ^ (n + 1))).IsRoot x) := by
  refine ⟨fun hnot => no_common_root_transform_X_pow hw hsum hs hh hnot n, ?_⟩
  intro hno
  by_contra hnot
  obtain ⟨c, hc⟩ := exists_support_eq_of_not_nonconcentrated hw hsum hnot
  obtain ⟨x, hx⟩ := exists_common_root_of_support hsum hc h hn
  exact hno x hx

end RealRooted.PositiveInverseAverage
