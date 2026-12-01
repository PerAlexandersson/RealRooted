module

public import RealRooted.TetradiagonalFactorization
public import RealRooted.SimpleRoots
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import RealRooted.TetradiagonalProducts
import RealRooted.Basic.AffineInterlacing
import RealRooted.OscillatoryInterlacing
import Mathlib.Tactic

/-!
# Spectral transfer from tetradiagonal reconstruction

The factorization criterion of the unpublished manuscript
`four-term-factorization-criterion.md`, Section 4 (RealRooted issue #2102),
implies total nonnegativity. Positive adjacent bands then give simple positive
roots and strict consecutive interlacing through the existing oscillation API.
-/

public section

noncomputable section

namespace RealRooted

/-- A nonnegative split of the reconstructed lower factor makes every section
totally nonnegative, allowing zero lower-factor weights. -/
theorem IsPositivePivotReconstruction.isTotallyNonneg {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u)
    (hm : ∀ i, 0 ≤ m i) (hcanon : CanonicalLowerSplitSucceeds ell m) (n : ℕ) :
    (tetradiagonalMatrix d s t n).IsTotallyNonneg := by
  obtain ⟨a, b, hab⟩ := (canonicalLowerSplitSucceeds_iff hm).mp hcanon
  rw [h.matrix_eq_threeBidiagonalProduction hab]
  apply Matrix.isTotallyNonneg_threeBidiagonalProduction
  intro i
  exact ⟨zero_le_one, hab.1 i, zero_le_one, hab.2.1 i, (h.1 i).le, zero_le_one⟩

/-- Reconstruction, the exact lower-split criterion and positive first lower
bands imply strict adjacent interlacing, simple roots and root-disjointness.
The last conclusion locates every root of the larger row strictly above zero. -/
theorem IsPositivePivotReconstruction.polynomial_strictInterlaces
    {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u)
    (hm : ∀ i, 0 ≤ m i) (hcanon : CanonicalLowerSplitSucceeds ell m)
    (hs : ∀ i, 0 < s (i + 1)) (n : ℕ) :
    Interlaces (tetradiagonalPolynomial d s t n) (tetradiagonalPolynomial d s t (n + 1)) ∧
      (∀ x : ℝ, (tetradiagonalPolynomial d s t (n + 1)).IsRoot x →
        (tetradiagonalPolynomial d s t (n + 1)).rootMultiplicity x = 1) ∧
      (∀ x : ℝ, (tetradiagonalPolynomial d s t n).IsRoot x →
        (tetradiagonalPolynomial d s t n).rootMultiplicity x = 1) ∧
      (∀ x : ℝ, ¬ ((tetradiagonalPolynomial d s t (n + 1)).IsRoot x ∧
        (tetradiagonalPolynomial d s t n).IsRoot x)) ∧
      ∀ x ∈ (tetradiagonalPolynomial d s t (n + 1)).roots, 0 < x := by
  have hlead : (tetradiagonalMatrix d s t (n + 1)).submatrix
      Fin.castSucc Fin.castSucc = tetradiagonalMatrix d s t n := by
    ext i j
    rfl
  have hsuper (i : Fin n) :
      0 < tetradiagonalMatrix d s t (n + 1) i.castSucc i.succ := by
    simp [tetradiagonalMatrix]
  have hsub (i : Fin n) :
      0 < tetradiagonalMatrix d s t (n + 1) i.succ i.castSucc := by
    simpa [tetradiagonalMatrix, show i.val ≠ i.val + 1 + 1 by lia] using hs i.val
  have hout := (h.isTotallyNonneg hm hcanon (n + 1)).leading_charpoly_strictInterlaces
    (h.det_pos (n + 1)).ne' hsuper hsub
  simpa only [hlead, ← tetradiagonalPolynomial_eq_charpoly] using hout

/-- Every reconstructed polynomial splits over the reals under the lower-split
criterion and positivity of the adjacent lower band. -/
theorem IsPositivePivotReconstruction.polynomial_splits {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u)
    (hm : ∀ i, 0 ≤ m i) (hcanon : CanonicalLowerSplitSucceeds ell m)
    (hs : ∀ i, 0 < s (i + 1)) (n : ℕ) :
    (tetradiagonalPolynomial d s t n).Splits :=
  (h.polynomial_strictInterlaces hm hcanon hs n).1.2.1.2

/-- Reflection gives consecutive interlacing rows with simple negative roots and
no common real root. Multiplication by a nonzero normalizing sign is optional. -/
theorem IsPositivePivotReconstruction.polynomial_reflected_roots
    {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u)
    (hm : ∀ i, 0 ≤ m i) (hcanon : CanonicalLowerSplitSucceeds ell m)
    (hs : ∀ i, 0 < s (i + 1)) (n : ℕ) :
    Interlaces ((tetradiagonalPolynomial d s t n).comp (-Polynomial.X))
        ((tetradiagonalPolynomial d s t (n + 1)).comp (-Polynomial.X)) ∧
      HasSimpleRoots ((tetradiagonalPolynomial d s t (n + 1)).comp (-Polynomial.X)) ∧
      HasSimpleRoots ((tetradiagonalPolynomial d s t n).comp (-Polynomial.X)) ∧
      (∀ x : ℝ, ¬ (((tetradiagonalPolynomial d s t (n + 1)).comp
        (-Polynomial.X)).IsRoot x ∧ ((tetradiagonalPolynomial d s t n).comp
          (-Polynomial.X)).IsRoot x)) ∧
      ∀ x ∈ ((tetradiagonalPolynomial d s t (n + 1)).comp (-Polynomial.X)).roots, x < 0 := by
  obtain ⟨hi, hfull, hsmall, hno, hpos⟩ := h.polynomial_strictInterlaces hm hcanon hs n
  have hf : HasSimpleRoots (tetradiagonalPolynomial d s t (n + 1)) := hfull
  have hp : HasSimpleRoots (tetradiagonalPolynomial d s t n) := hsmall
  refine ⟨interlaces_comp_neg_X hi, ?_, ?_, ?_, ?_⟩
  · simpa using hf.comp_C_mul_X_add_C (a := -1) (b := 0) (by norm_num)
  · simpa using hp.comp_C_mul_X_add_C (a := -1) (b := 0) (by norm_num)
  · intro x hx
    apply hno (-x)
    simpa [Polynomial.IsRoot.def] using hx
  · intro x hx
    rw [Polynomial.roots_comp_neg_X, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact neg_neg_of_pos (hpos y hy)

end RealRooted
