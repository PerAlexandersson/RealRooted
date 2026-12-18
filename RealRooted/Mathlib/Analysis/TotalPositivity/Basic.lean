/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.Basic.Real.Basic

public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.OfOrder

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

import RealRooted.Mathlib.LinearAlgebra.Matrix.Fekete
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.CauchyBinet
public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Mul

/-!
# Higher Lorentzian binary forms: Basic

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/TotalPositivity/Basic.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section Predicates

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- IsTotallyPositive; adapted from `PaperLib.Analysis.TotalPositivity.Basic`. -/
def IsTotallyPositive (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det

theorem isTotallyPositive_def (A : Matrix ι κ R) :
    A.IsTotallyPositive ↔ ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
      StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det := Iff.rfl

/-- IsTotallyPositiveOfOrder; adapted from `PaperLib.Analysis.TotalPositivity.Basic`. -/
def IsTotallyPositiveOfOrder (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det

theorem isTotallyNonnegRect_def (A : Matrix ι κ R) :
    A.IsTotallyNonnegRect ↔ ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
      StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det := Iff.rfl

theorem IsTotallyPositive.ofOrder {A : Matrix ι κ R} (hA : A.IsTotallyPositive) (r : ℕ) :
    A.IsTotallyPositiveOfOrder r := fun _ _ _ _ hr hc ↦ hA hr hc

theorem IsTotallyPositive.isTotallyNonnegRect {A : Matrix ι κ R} (hA : A.IsTotallyPositive) :
    A.IsTotallyNonnegRect := fun _ _ _ hr hc ↦ (hA hr hc).le

protected theorem IsTotallyPositive.submatrix {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    {A : Matrix ι κ R} (hA : A.IsTotallyPositive) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsTotallyPositive :=
  fun _ _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA (hf.comp hr) (hg.comp hc)

protected theorem IsTotallyPositiveOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {r : ℕ} {A : Matrix ι κ R} (hA : A.IsTotallyPositiveOfOrder r)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsTotallyPositiveOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [submatrix_submatrix] using hA hk (hf.comp hr) (hg.comp hc)

theorem IsTotallyPositiveOfOrder.entry_pos {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : 0 < A i j := by
  simpa [det_fin_one] using hA (k := 1) hr (rows := fun _ ↦ i) (cols := fun _ ↦ j)
    (fun a b hab ↦ absurd hab (by lia)) (fun a b hab ↦ absurd hab (by lia))

theorem IsTotallyPositive.entry_pos {A : Matrix ι κ R} (hA : A.IsTotallyPositive) (i : ι)
    (j : κ) : 0 < A i j := (hA.ofOrder 1).entry_pos le_rfl i j

private lemma card_le_min_of_strictMono {m n k : ℕ} {r : Fin k → Fin m} {c : Fin k → Fin n}
    (hr : StrictMono r) (hc : StrictMono c) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective r hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.injective)

theorem isTotallyPositive_iff_ofOrder {m n r : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hr : min m n ≤ r) : A.IsTotallyPositive ↔ A.IsTotallyPositiveOfOrder r :=
  ⟨fun h ↦ h.ofOrder r, fun h _ _ _ hr' hc' ↦
    h ((card_le_min_of_strictMono hr' hc').trans hr) hr' hc'⟩

end Predicates

section Symmetries

section Transpose

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

protected theorem IsTotallyPositive.transpose {A : Matrix ι κ R} (hA : A.IsTotallyPositive) :
    Aᵀ.IsTotallyPositive :=
  fun _ _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hc hr

protected theorem IsTotallyPositiveOfOrder.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder r) : Aᵀ.IsTotallyPositiveOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

protected theorem IsTotallyNonnegOfOrder.transpose {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder r) : Aᵀ.IsTotallyNonnegOfOrder r :=
  fun _ hk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hk hc hr

end Transpose

section DiagonalScaling

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

variable [LinearOrder R] [IsStrictOrderedRing R]

variable [PartialOrder ι] [PartialOrder κ]

end DiagonalScaling

section OrderReversal

variable {m n : ℕ} {R : Type*}

variable [CommRing R]

variable [PartialOrder R]

end OrderReversal

section HadamardPowOrderTwo

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

end HadamardPowOrderTwo

end Symmetries

section CauchyBinet

theorem det_submatrix_mul_eq_sum_finset {ι κ R : Type*} [CommRing R] {p k : ℕ}
    (A : Matrix ι (Fin p) R) (B : Matrix (Fin p) κ R)
    (rows : Fin k → ι) (cols : Fin k → κ) :
    ((A * B).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin p) // s.card = k},
        (A.submatrix rows (s.1.orderEmbOfFin s.2)).det *
          (B.submatrix (s.1.orderEmbOfFin s.2) cols).det := by
  let L : Matrix (Fin k) (Fin p) R := A.submatrix rows id
  let M : Matrix (Fin p) (Fin k) R := B.submatrix id cols
  have hmul : (A * B).submatrix rows cols = L * M := by
    ext i j
    simp [L, M, Matrix.mul_apply]
  rw [hmul]
  have hcb := det_submatrix_mul_eq_sum_powersetCard L M id id
  simp only [submatrix_id_id] at hcb
  rw [hcb]
  let e : Set.powersetCard (Fin p) k ≃ {s : Finset (Fin p) // s.card = k} :=
    ⟨fun s ↦ ⟨s.1, Set.powersetCard.card_eq s⟩, fun s ↦ ⟨s.1, by simp [Set.powersetCard]⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  have hemb : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin k → Fin p) =
      (e s).1.orderEmbOfFin (e s).2 := by
    refine (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_of_range_eq
      ((e s).1.orderEmbOfFin (e s).2).strictMono ?_
    ext r
    rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    simp [e, Finset.range_orderEmbOfFin]
  simp only [L, M, submatrix_submatrix, Function.comp_id, Function.id_comp, hemb]

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R]
  [LinearOrder R] [IsStrictOrderedRing R]

theorem IsTotallyNonnegOfOrder.mul {p r : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyNonnegOfOrder r) (hB : B.IsTotallyNonnegOfOrder r) :
    (A * B).IsTotallyNonnegOfOrder r := by
  intro k hk rows cols hrows hcols; rw [det_submatrix_mul_eq_sum_finset]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hA hk hrows (s.1.orderEmbOfFin s.2).strictMono)
      (hB hk (s.1.orderEmbOfFin s.2).strictMono hcols)

theorem IsTotallyPositiveOfOrder.mul {p r : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hrp : r ≤ p) (hA : A.IsTotallyPositiveOfOrder r) (hB : B.IsTotallyPositiveOfOrder r) :
    (A * B).IsTotallyPositiveOfOrder r := by
  intro k hk rows cols hrows hcols; rw [det_submatrix_mul_eq_sum_finset]
  have hkp : k ≤ p := hk.trans hrp
  let s₀ : Finset (Fin p) := (Finset.univ : Finset (Fin k)).map
    ⟨Fin.castLE hkp, Fin.castLE_injective hkp⟩
  exact Finset.sum_pos (fun s _ ↦
    mul_pos (hA hk hrows (s.1.orderEmbOfFin s.2).strictMono)
      (hB hk (s.1.orderEmbOfFin s.2).strictMono hcols)) ⟨⟨s₀, by simp [s₀]⟩, Finset.mem_univ _⟩

theorem IsTotallyPositive.mul {m p n : ℕ} {A : Matrix (Fin m) (Fin p) R}
    {B : Matrix (Fin p) (Fin n) R} (hmn : min m n ≤ p)
    (hA : A.IsTotallyPositive) (hB : B.IsTotallyPositive) : (A * B).IsTotallyPositive :=
  (isTotallyPositive_iff_ofOrder (A * B) le_rfl).mpr
    ((hA.ofOrder (min m n)).mul hmn (hB.ofOrder (min m n)))

end CauchyBinet

section Fekete

section ContiguousDefs

variable {m n : ℕ} {R : Type*}

/-- contiguousSubmatrix; adapted from `PaperLib.Analysis.TotalPositivity.Basic`. -/
def contiguousSubmatrix (A : Matrix (Fin m) (Fin n) R) (k : ℕ) {i₀ j₀ : ℕ}
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) : Matrix (Fin k) (Fin k) R :=
  A.submatrix (fun a ↦ ⟨i₀ + a.1, by lia⟩) (fun b ↦ ⟨j₀ + b.1, by lia⟩)

theorem contiguousSubmatrix_def (A : Matrix (Fin m) (Fin n) R) (k : ℕ) {i₀ j₀ : ℕ}
    (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) :
    A.contiguousSubmatrix k hi hj =
      A.submatrix (fun a ↦ ⟨i₀ + a.1, by lia⟩) (fun b ↦ ⟨j₀ + b.1, by lia⟩) := rfl

@[simp, grind =] theorem contiguousSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (k : ℕ)
    {i₀ j₀ : ℕ} (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n) (a b : Fin k) :
    A.contiguousSubmatrix k hi hj a b = A ⟨i₀ + a.1, by lia⟩ ⟨j₀ + b.1, by lia⟩ := rfl

/-- HasPosContiguousMinors; adapted from `PaperLib.Analysis.TotalPositivity.Basic`. -/
def HasPosContiguousMinors [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n), 0 < (A.contiguousSubmatrix k hi hj).det

theorem hasPosContiguousMinors_def [CommRing R] [PartialOrder R] (A : Matrix (Fin m) (Fin n) R) :
    A.HasPosContiguousMinors ↔
      ∀ ⦃k i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        0 < (A.contiguousSubmatrix k hi hj).det := Iff.rfl

/-- HasPosContiguousMinorsOfOrder; adapted from `PaperLib.Analysis.TotalPositivity.Basic`. -/
def HasPosContiguousMinorsOfOrder [CommRing R] [PartialOrder R] (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
    0 < (A.contiguousSubmatrix k hi hj).det

end ContiguousDefs

section FeketeCriterion

private lemma fekete_rows_step {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hsmall : ∀ ⦃rows : Fin (s + 1) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 1) ≤ n),
      StrictMono rows → 0 < (A.submatrix rows (fun b : Fin (s + 1) ↦ ⟨j₀ + b.1, by lia⟩)).det)
    (hcontig : ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 2) ≤ m) (hj : j₀ + (s + 2) ≤ n),
      0 < (A.contiguousSubmatrix (s + 2) hi hj).det) :
    ∀ ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows →
        0 < (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.1, by lia⟩)).det := by
  intro rows j₀ hj hrows
  let M : Matrix (Fin m) (Fin (s + 2)) ℝ :=
    A.submatrix id (fun b ↦ ⟨j₀ + b.1, by lia⟩)
  change 0 < (M.submatrix rows id).det
  apply det_submatrix_pos_of_fekete (M := M) _ _ hrows
  · intro rows' hrows'
    exact hsmall (j₀ := j₀) (by lia) hrows'
  · intro i₀ hi
    exact hcontig hi hj

theorem isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder {m n : ℕ} (r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositiveOfOrder r ↔ A.HasPosContiguousMinorsOfOrder r := by
  constructor
  · intro hA k hk i₀ j₀ hi hj; rw [contiguousSubmatrix_def]
    exact hA hk (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; lia)
      (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; lia)
  · intro hcontig
    induction r with
    | zero =>
      intro k hk _ _ _ _
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; simp [det_isEmpty]
    | succ r ih =>
      have hprev : A.IsTotallyPositiveOfOrder r := ih fun k hk ↦ hcontig (hk.trans (Nat.le_succ r))
      intro k hk rows cols hrows hcols
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact hprev (Nat.lt_succ_iff.mp hlt) hrows hcols
      · match r with
        | 0 =>
          have hi : (rows 0).1 + 1 ≤ m := by lia
          have hj : (cols 0).1 + 1 ≤ n := by lia
          have hmat : A.submatrix rows cols = A.contiguousSubmatrix 1 hi hj := by
            ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
          rw [hmat]; exact hcontig le_rfl hi hj
        | s + 1 =>
          have hstep1 := fekete_rows_step
            (fun _ j₀ _ hr' ↦ hprev le_rfl hr' (fun a b hab ↦ by
              change j₀ + a.1 < j₀ + b.1; lia))
            (fun _ _ hi hj ↦ hcontig le_rfl hi hj)
          let B : Matrix (Fin n) (Fin (s + 2)) ℝ := (A.submatrix rows id)ᵀ
          have hB_small : ∀ ⦃c' : Fin (s + 1) → Fin n⦄ ⦃i₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ s + 2),
              StrictMono c' →
              0 < (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.1, by lia⟩)).det := by
            intro c' i₀ hi hc'; rw [← det_transpose]
            have hsub : (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.1, by lia⟩))ᵀ =
                A.submatrix (fun b : Fin (s + 1) ↦ rows ⟨i₀ + b.1, by lia⟩) c' := by
              ext a b; simp [B]
            rw [hsub]
            exact hprev le_rfl (hrows.comp fun a b hab ↦ by
              change i₀ + a.1 < i₀ + b.1; lia) hc'
          have hB_contig : ∀ ⦃j₀ i₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n) (hi : i₀ + (s + 2) ≤ s + 2),
              0 < (B.contiguousSubmatrix (s + 2) hj hi).det := by
            intro j₀ i₀ hj hi; have hi0 : i₀ = 0 := by lia
            subst hi0; rw [← det_transpose]
            have hsub : (B.contiguousSubmatrix (s + 2) hj hi)ᵀ =
                A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.1, by lia⟩) := by
              ext a b; simp [B, contiguousSubmatrix_apply]
            rw [hsub]; exact hstep1 hj hrows
          have hres := fekete_rows_step hB_small hB_contig (rows := cols) (j₀ := 0)
            (by lia) hcols
          rw [← det_transpose] at hres
          have hsub : (B.submatrix cols (fun b : Fin (s + 2) ↦ ⟨0 + b.1, by lia⟩))ᵀ =
              A.submatrix rows cols := by ext a b; simp [B]
          rwa [hsub] at hres

theorem isTotallyPositive_iff_hasPosContiguousMinors {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositive ↔ A.HasPosContiguousMinors := by
  rw [isTotallyPositive_iff_ofOrder A le_rfl,
    isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
  exact ⟨fun h k i₀ j₀ hi hj ↦ h (by lia) hi hj, fun h k _ i₀ j₀ hi hj ↦ h hi hj⟩

end FeketeCriterion

end Fekete

section Witnesses

end Witnesses
end Matrix
