module

public import RealRooted.DerivativeProduct.Basic
public import RealRooted.RootLocation.Basic
import RealRooted.AllCombo
import RealRooted.Interlacing.OuterDifference
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Necessity in the fixed-factor criterion for derivative products

Let `w` be a quadratic weight with nonnegative `X ^ 2`-coefficient and let `c` be a coefficient
sequence with `c 0 = 1`, `c k ≥ 0` and `c 1 > 0`.  If a nonzero polynomial `g` satisfies that
`g ⋆ (α + β X)` is real-rooted for all real `α, β`, then `g` is real-rooted and `w r ≤ 0` at every
root `r` of `g`.

The inputs `1` and `X` give the pencil `g, F = X g + c 1 * w * g'`, whose combinations are
real-rooted; the degree of `F` is `deg g + 1` and its leading coefficient is
`(1 + c 1 * A * deg g) * lc g`, so the pencil is in directed proper position.  Deleting all but one
copy of a root `r` of `g` keeps this structure, and the sign condition for proper position at a
root of the left polynomial gives `c 1 * m * w r * h r ^ 2 ≤ 0`.  This is the residue argument of
issue #2369 (Theorem 2) and issue #2363, following the Poisson case
`RealRooted.Poisson.isAdmissible_of_preservesAffineRealRooted`.
-/

public section

open Polynomial Set

namespace RealRooted

noncomputable section

variable {w : ℝ[X]} {c : ℕ → ℝ}

/-- The affine inputs of a derivative product with `c 0 = 1` give the pencil spanned by `g` and
`X * g + c 1 * w * g'`. -/
theorem derivProduct_affine_right (hc : c 0 = 1) (g : ℝ[X]) (α β : ℝ) :
    derivProduct w c g (C α + C β * X) =
      C α * g + C β * (X * g + C (c 1) * w * derivative g) := by
  rw [derivProduct_add_right, derivProduct_C_mul_right, derivProduct_X_right hc,
    derivProduct_comm, derivProduct_C_left, hc, one_mul]

/-- The pencil partner `X * g + c 1 * w * g'` of a derivative product with `X`, with all but one
copy of the root `r` of `g` deleted. -/
private lemma pencil_eq_mul_reduced {g h : ℝ[X]} {r : ℝ} {m : ℕ} (hm : 0 < m)
    (hg : g = (X - C r) ^ m * h) (c1 : ℝ) :
    X * g + C c1 * w * derivative g = (X - C r) ^ (m - 1) *
      (X * ((X - C r) * h) +
        C c1 * w * (C (m : ℝ) * h + (X - C r) * derivative h)) := by
  have hm1 : m - 1 + 1 = m := by lia
  have hpow : (X - C r) ^ m = (X - C r) ^ (m - 1) * (X - C r) := by rw [← pow_succ, hm1]
  have hderiv : derivative ((X - C r) ^ m) =
      C (m : ℝ) * (X - C r) ^ (m - 1) := by
    rw [derivative_pow]
    simp
  rw [hg, derivative_mul, hderiv, hpow]
  ring

/-- The sign argument: the reduced pencil is in proper position, which forces `w r ≤ 0`. -/
private lemma weight_nonpos_of_reduced_pencil {W : ℝ[X]} {c1 : ℝ} (hc1 : 0 < c1) {r : ℝ}
    {h : ℝ[X]} {m : ℕ} (hm : 0 < m) (hh : h.eval r ≠ 0) {a b : ℝ} (hab : 0 < a * b)
    {F G : ℝ[X]} (hF : F = (X - C r) * h)
    (hG : G = X * ((X - C r) * h) +
      C c1 * W * (C (m : ℝ) * h + (X - C r) * derivative h))
    (hinter : StrictInterl (C a * F) (C b * G))
    (hFpos : HasPosLeadingCoeff (C a * F)) (hGpos : HasPosLeadingCoeff (C b * G)) :
    W.eval r ≤ 0 := by
  have hFroot : (C a * F).IsRoot r := by
    rw [IsRoot.def, hF]
    simp
  have hsign := hinter.eval_mul_derivative_nonpos_of_left_root hFpos hGpos hFroot
  rw [hF, hG] at hsign
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, eval_mul,
    eval_add, eval_sub, eval_X, eval_C, sub_self, zero_mul, one_mul, mul_zero,
    zero_add, add_zero] at hsign
  have hpos : 0 < a * b * (c1 * (m : ℝ) * h.eval r ^ 2) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have := sq_pos_of_ne_zero hh
    positivity
  by_contra hW
  push Not at hW
  nlinarith [mul_pos hpos hW]

/-- **Fixed-factor necessity for derivative products.**  Let `w` be a quadratic weight with
nonnegative `X ^ 2`-coefficient and `c` a coefficient sequence with `c 0 = 1`, `c k ≥ 0` and
`c 1 > 0`.  If a nonzero `g` has `g ⋆ (α + β X)` real-rooted for all real `α, β`, then `g` is
real-rooted and `w r ≤ 0` at each root `r` of `g`. -/
theorem isRealRootedIn_of_splits_derivProduct_affine (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k) (hc1 : 0 < c 1) {g : ℝ[X]}
    (hg0 : g ≠ 0) (hpres : ∀ α β : ℝ, (derivProduct w c g (C α + C β * X)).Splits) :
    IsRealRootedIn {r | w.eval r ≤ 0} g := by
  have hgs : g.Splits := by
    have h := hpres 1 0
    rw [derivProduct_affine_right hc0] at h
    simpa using h
  refine ⟨hg0, hgs, fun r hr ↦ ?_⟩
  obtain ⟨h, hfactor, hnotdvd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg0 r
  set m := g.rootMultiplicity r
  have hm : 0 < m := (rootMultiplicity_pos hg0).mpr (isRoot_of_mem_roots hr)
  have hheval : h.eval r ≠ 0 := fun heval ↦ hnotdvd (dvd_iff_isRoot.mpr heval)
  let q : ℝ[X] := X - C r
  set D : ℝ[X] := q ^ (m - 1) with hD
  set F : ℝ[X] := q * h with hF
  set G : ℝ[X] := X * (q * h) + C (c 1) * w * (C (m : ℝ) * h + q * derivative h) with hG
  set E : ℝ[X] := X * g + C (c 1) * w * derivative g with hEdef
  have hEDG : E = D * G := pencil_eq_mul_reduced hm hfactor (c 1)
  have hgDF : g = D * F := by rw [hfactor, hD, hF, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  have hE : E = derivProduct w c X g := by rw [derivProduct_X_left hc0]
  have hEne : E ≠ 0 := hE.symm ▸ derivProduct_ne_zero hw hA hc0 hc X_ne_zero hg0
  have hEdeg : E.natDegree = 1 + g.natDegree := by
    rw [hE, natDegree_derivProduct hw hA hc0 hc X_ne_zero hg0, natDegree_X]
  have hDmonic : D.Monic := (monic_X_sub_C r).pow (m - 1)
  have hF0 : F ≠ 0 := right_ne_zero_of_mul (hgDF ▸ hg0 : D * F ≠ 0)
  have hG0 : G ≠ 0 := right_ne_zero_of_mul (hEDG ▸ hEne : D * G ≠ 0)
  have hsucc : G.natDegree = F.natDegree + 1 := by
    rw [hEDG, hgDF, natDegree_mul hDmonic.ne_zero hG0,
      natDegree_mul hDmonic.ne_zero hF0] at hEdeg
    lia
  have hall : AllComboRealRooted F G := by
    intro α β
    have hs := hpres α β
    rw [derivProduct_affine_right hc0, ← hEdef, hEDG, hgDF] at hs
    apply (splits_mul_iff_right hDmonic.ne_zero ((Splits.X_sub_C r).pow (m - 1))).mp
    convert hs using 1
    ring
  have hinter := StrictInterl.forward_of_orientation_of_succDegree hsucc
    (strictInterl_of_allComboRealRooted hF0 hall.left_splits hG0 hall.right_splits
      hall (Or.inl hsucc.symm))
  have hlc := leadingCoeff_ne_zero.mpr hg0
  have hpos := mul_self_pos.mpr hlc
  refine weight_nonpos_of_reduced_pencil hc1 hm hheval hpos hF hG
    ((hinter.C_mul_left hlc).C_mul_right hlc) ?_ ?_
  · have hf := congrArg leadingCoeff hgDF
    rw [leadingCoeff_mul, hDmonic.leadingCoeff, one_mul] at hf
    rwa [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_C, ← hf]
  · have he := congrArg leadingCoeff hEDG
    rw [leadingCoeff_mul, hDmonic.leadingCoeff, one_mul] at he
    rw [HasPosLeadingCoeff, leadingCoeff_mul, leadingCoeff_C, ← he, hE,
      leadingCoeff_derivProduct hw hA hc0 hc X_ne_zero hg0, leadingCoeff_X, natDegree_X,
      derivProductLeadingFactor_one_left _ _ hc0, one_mul, ← mul_assoc]
    exact mul_pos hpos (by positivity)

end

end RealRooted
