/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.Combinatorics.Enumerative.PermStatistics
public import Mathlib.Data.List.NodupEquivFin

/-!
# Inverse permutation statistics

This file records the inverse-descent API and the symmetry of permutation
pattern containment under inversion.
-/

@[expose] public section

namespace Equiv.Perm

variable {n k : ℕ}

/-- The number of descents of the inverse permutation. -/
def inverseDescentCount (σ : Perm (Fin n)) : ℕ := σ.inverseDescentSet.card

/-- Membership in the inverse descent set means that `i + 1` occurs before `i`.

The displayed witnesses also record the bounds needed to form the two `Fin n`
values. -/
@[simp] theorem mem_inverseDescentSet (σ : Perm (Fin n)) {i : ℕ} :
    i ∈ σ.inverseDescentSet ↔
      ∃ h : i + 1 < n,
        σ⁻¹ ⟨i + 1, h⟩ < σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ := by
  rw [inverseDescentSet, descentSet, List.mem_descentSet]
  simp only [List.length_ofFn, List.getElem_ofFn]

/-- Inverting twice recovers the original descent set. -/
theorem inverseDescentSet_inv (σ : Perm (Fin n)) :
    (σ⁻¹).inverseDescentSet = σ.descentSet := by
  change (σ⁻¹)⁻¹.descentSet = σ.descentSet
  have hinv : σ⁻¹⁻¹ = σ := by
    ext i
    rfl
  rw [hinv]

/-- Inverting twice recovers the original descent count. -/
theorem inverseDescentCount_inv (σ : Perm (Fin n)) :
    (σ⁻¹).inverseDescentCount = σ.descentCount := by
  simp only [inverseDescentCount, inverseDescentSet_inv, descentCount]

/-- Pattern containment passes to the inverse permutation and inverse pattern. -/
private theorem containsPattern_inv_of (σ : Perm (Fin n)) (τ : Perm (Fin k))
    (h : σ.ContainsPattern τ) : (σ⁻¹).ContainsPattern (τ⁻¹) := by
  rw [containsPattern_iff_exists_orderEmbedding] at h ⊢
  obtain ⟨e, he⟩ := h
  exact ⟨OrderEmbedding.ofStrictMono (fun i => σ (e (τ⁻¹ i)))
    fun i j hij => (he (τ⁻¹ i) (τ⁻¹ j)).mpr (by simpa using hij),
    fun i j => by simp⟩

/-- A permutation contains a pattern exactly when its inverse contains the inverse pattern. -/
theorem containsPattern_inv_iff (σ : Perm (Fin n)) (τ : Perm (Fin k)) :
    σ.ContainsPattern τ ↔ (σ⁻¹).ContainsPattern (τ⁻¹) :=
  ⟨containsPattern_inv_of σ τ, fun h => by simpa using containsPattern_inv_of _ _ h⟩

example : ∀ a b : Fin 4,
    (Finset.univ.filter fun σ : Perm (Fin 4) =>
      σ.descentCount = a ∧ σ.inverseDescentCount = b).card =
    (Finset.univ.filter fun σ : Perm (Fin 4) =>
      σ.descentCount = b ∧ σ.inverseDescentCount = a).card := by
  decide

end Equiv.Perm
