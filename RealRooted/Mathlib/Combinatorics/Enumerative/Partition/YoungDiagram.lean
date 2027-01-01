/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Further facts about conjugate partitions

This file supplies small connections between Mathlib's partition and Young
diagram APIs.
-/

public section

namespace Nat.Partition

/-- Every part of the conjugate partition is at most the number of parts of
the original partition. -/
theorem le_card_parts_of_mem_conjugate_parts {N : ℕ} (mu : N.Partition)
    {k : ℕ} (hk : k ∈ mu.conjugate.parts) : k ≤ mu.parts.card := by
  let Y := YoungDiagram.ofPartition mu
  have hk' : k ∈ (Y.transpose.rowLens : Multiset ℕ) := by
    simpa only [conjugate, YoungDiagram.toPartition, Y] using hk
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hk')
  rw [YoungDiagram.rowLen_transpose]
  refine (Y.colLen_anti 0 i (Nat.zero_le i)).trans_eq ?_
  simp [← YoungDiagram.length_rowLens, Y, YoungDiagram.rowLens_ofPartition_eq_sort_parts]

end Nat.Partition
