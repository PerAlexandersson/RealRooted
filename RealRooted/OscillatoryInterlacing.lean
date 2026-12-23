module

import RealRooted.CauchyInterlacing.Polynomial
import RealRooted.Mathlib.LinearAlgebra.Matrix.OscillatoryInterlacing.Core
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Charpoly
public import RealRooted.Basic.ProperPosition
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-!
# Strict principal-section interlacing for oscillatory matrices

This module is the RealRooted endpoint of the Whitney-reduction and
oscillatory-matrix core. It combines that matrix theory with polynomial Cauchy
interlacing to obtain strict interlacing, simple roots, root-disjointness, and
positive spectrum for consecutive principal sections.
-/

public section

namespace Matrix

/-- Strict trailing-principal interlacing for the classical oscillatory
criterion. The `Interlaces` component supplies weak interlacing and splitness;
the two root-multiplicity conclusions together with root-disjointness make
every interlacing inequality strict. All roots of the ambient characteristic
polynomial are positive. -/
theorem IsTotallyNonneg.trailing_charpoly_strictInterlaces {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0)
    (hsuper : ∀ i : Fin N, 0 < A i.castSucc i.succ)
    (hsub : ∀ i : Fin N, 0 < A i.succ i.castSucc) :
    RealRooted.Interlaces
        (A.submatrix Fin.succ Fin.succ).charpoly A.charpoly ∧
      (∀ x : ℝ, A.charpoly.IsRoot x →
        A.charpoly.rootMultiplicity x = 1) ∧
      (∀ x : ℝ, (A.submatrix Fin.succ Fin.succ).charpoly.IsRoot x →
        (A.submatrix Fin.succ Fin.succ).charpoly.rootMultiplicity x = 1) ∧
      (∀ x : ℝ, ¬(A.charpoly.IsRoot x ∧
        (A.submatrix Fin.succ Fin.succ).charpoly.IsRoot x)) ∧
      ∀ x ∈ A.charpoly.roots, 0 < x := by
  obtain ⟨T, hT, hTdet, hTchar, hTtrailing, hTlower, hTupper,
      hTsuper, hTsub⟩ :=
    exists_whitneyTridiagonal_adjacent_pos A hA hdet hsuper hsub
  obtain ⟨S, hS, hSchar, hStrailing, hNoCommonT⟩ :=
    exists_hermitianModel_of_tridiagonal T hTlower hTupper hTsuper hTsub
  have hInter : RealRooted.Interlaces
      (A.submatrix Fin.succ Fin.succ).charpoly A.charpoly := by
    rw [← hTchar, ← hTtrailing, ← hSchar, ← hStrailing]
    simpa only [Fin.succAbove_zero] using
      RealRooted.principalSubmatrix_charpoly_interlaces S hS 0
  have hNoCommon : ∀ x : ℝ, ¬(A.charpoly.IsRoot x ∧
      (A.submatrix Fin.succ Fin.succ).charpoly.IsRoot x) := by
    intro x hroots
    rw [← hTchar, ← hTtrailing] at hroots
    exact hNoCommonT x hroots
  have hbounds := fun x => hInter.toStrictInterl.rootMultiplicity_bounds x
  refine ⟨hInter, fun x hx => ?_, fun x hx => ?_, hNoCommon, fun x hx => ?_⟩
  · have h0 := Polynomial.rootMultiplicity_eq_zero fun h => hNoCommon x ⟨hx, h⟩
    have hpos := (Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).2 hx
    have := (hbounds x).2
    lia
  · have h0 := Polynomial.rootMultiplicity_eq_zero fun h => hNoCommon x ⟨h, hx⟩
    have hpos := (Polynomial.rootMultiplicity_pos
      (A.submatrix Fin.succ Fin.succ).charpoly_monic.ne_zero).2 hx
    have := (hbounds x).1
    lia
  · exact hA.pos_of_isRoot_charpoly_of_det_ne_zero hdet
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hx)

/-- Strict leading-principal interlacing for the classical oscillatory
criterion. This is the leading-section orientation of
`IsTotallyNonneg.trailing_charpoly_strictInterlaces`. -/
theorem IsTotallyNonneg.leading_charpoly_strictInterlaces {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0)
    (hsuper : ∀ i : Fin N, 0 < A i.castSucc i.succ)
    (hsub : ∀ i : Fin N, 0 < A i.succ i.castSucc) :
    RealRooted.Interlaces
        (A.submatrix Fin.castSucc Fin.castSucc).charpoly A.charpoly ∧
      (∀ x : ℝ, A.charpoly.IsRoot x →
        A.charpoly.rootMultiplicity x = 1) ∧
      (∀ x : ℝ, (A.submatrix Fin.castSucc Fin.castSucc).charpoly.IsRoot x →
        (A.submatrix Fin.castSucc Fin.castSucc).charpoly.rootMultiplicity x = 1) ∧
      (∀ x : ℝ, ¬(A.charpoly.IsRoot x ∧
        (A.submatrix Fin.castSucc Fin.castSucc).charpoly.IsRoot x)) ∧
      ∀ x ∈ A.charpoly.roots, 0 < x := by
  have hstrict := (hA.finRev : (Matrix.reindex Fin.revPerm Fin.revPerm A).IsTotallyNonneg
    ).trailing_charpoly_strictInterlaces (by simpa using hdet)
    (fun i => by simpa [Matrix.submatrix, Fin.rev_castSucc, Fin.rev_succ] using hsub i.rev)
    (fun i => by simpa [Matrix.submatrix, Fin.rev_castSucc, Fin.rev_succ] using hsuper i.rev)
  simpa only [Matrix.charpoly_reindex Fin.revPerm A,
    Matrix.charpoly_reindex_finRev_submatrix_succ A] using hstrict

end Matrix
