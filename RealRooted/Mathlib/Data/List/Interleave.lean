/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Data.List.Interleave

/-!
# Interleaving lists: additions

`List.Interleaves` and its basic API are in Mathlib (`Mathlib.Data.List.Interleave`,
mathlib4#39870).  This file keeps the lemmas that are not upstream yet, and a deprecated alias.
-/

public section

namespace List

variable {α : Type*} {r : α → α → Prop}

section UpstreamCandidates

/-- Mapping two interleaving lists along a relation-preserving function preserves their
interleaving. -/
lemma Interleaves.map
    {β : Type*} {s : β → β → Prop} {l₁ l₂ : List α}
    (h : Interleaves r l₁ l₂) (φ : α → β)
    (hφ : ∀ ⦃a b⦄, r a b → s (φ a) (φ b)) :
    Interleaves s (l₁.map φ) (l₂.map φ) := by
  induction h with
  | nil_nil => exact .nil_nil
  | nil_singleton a => exact .nil_singleton (φ a)
  | cons_symm hab h ih => exact .cons_symm (hφ hab) ih

/-- Mapping two interleaving lists along a relation-preserving function on their entries preserves
their interleaving. -/
lemma Interleaves.map_of_mem
    {β : Type*} {s : β → β → Prop} {l₁ l₂ : List α}
    (h : Interleaves r l₁ l₂) (φ : α → β)
    (hφ : ∀ ⦃a b⦄, (a ∈ l₁ ∨ a ∈ l₂) → (b ∈ l₁ ∨ b ∈ l₂) →
      r a b → s (φ a) (φ b)) :
    Interleaves s (l₁.map φ) (l₂.map φ) := by
  induction h with
  | nil_nil | nil_singleton => simp
  | cons_symm hab h ih =>
      exact .cons_symm (hφ (by simp) (by simp) hab)
        (ih fun x y hx hy hxy => hφ (hx.symm.imp_right (mem_cons_of_mem _))
          (hy.symm.imp_right (mem_cons_of_mem _)) hxy)

end UpstreamCandidates

end List
