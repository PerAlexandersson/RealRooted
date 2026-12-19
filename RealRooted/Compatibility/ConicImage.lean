module

public import RealRooted.Compatibility.Basic

public section

open Polynomial

noncomputable section

namespace RealRooted

namespace FamilyCompatible

/-- A finite family of nonnegative conic recombinations of one compatible
family is itself compatible. Empty blocks and zero weights are allowed. -/
theorem map_weightedSum {fs : List ℝ[X]} (hfs : FamilyCompatible fs)
    (blocks : List (List (ℝ × ℝ[X])))
    (hmem : ∀ block ∈ blocks, ∀ ap ∈ block, ap.2 ∈ fs)
    (hnonneg : ∀ block ∈ blocks, ∀ ap ∈ block, 0 ≤ ap.1) :
    FamilyCompatible (blocks.map weightedSum) := by
  intro l hl houter
  have flatten : ∀ l : List (ℝ × ℝ[X]), (∀ ap ∈ l, ap.2 ∈ blocks.map weightedSum) →
      (∀ ap ∈ l, 0 ≤ ap.1) → ∃ flat : List (ℝ × ℝ[X]), weightedSum flat = weightedSum l ∧
        (∀ ap ∈ flat, ap.2 ∈ fs) ∧ ∀ ap ∈ flat, 0 ≤ ap.1 := by
    intro outer
    induction outer with
    | nil => exact fun _ _ => ⟨[], rfl, by simp, by simp⟩
    | cons head tail ih =>
        rcases head with ⟨a, p⟩
        intro hblocks hweights
        obtain ⟨block, hblock, rfl⟩ := List.mem_map.mp (hblocks (a, p) (by simp))
        obtain ⟨flat, hflat, hflatMem, hflatNonneg⟩ :=
          ih (fun ap hap => hblocks ap (by simp [hap])) (fun ap hap => hweights ap (by simp [hap]))
        refine ⟨block.map (fun ap => (a * ap.1, ap.2)) ++ flat,
          by simp [weightedSum_map_mul_left, hflat],
          List.forall_mem_append.2 ⟨?_, hflatMem⟩, List.forall_mem_append.2 ⟨?_, hflatNonneg⟩⟩
        · intro ap hap
          obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hap
          exact hmem block hblock bp hbp
        · intro ap hap
          obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hap
          exact mul_nonneg (hweights (a, weightedSum block) (by simp)) (hnonneg block hblock bp hbp)
  obtain ⟨flat, hflat, hflatMem, hflatNonneg⟩ := flatten l hl houter
  simpa [hflat] using hfs flat hflatMem hflatNonneg

end FamilyCompatible

end RealRooted
