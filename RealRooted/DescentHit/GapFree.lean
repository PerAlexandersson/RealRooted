module

public import RealRooted.DescentHit.Defs
import RealRooted.DescentHit.Insert
import RealRooted.DescentHit.InsertRoots
import RealRooted.DescentHit.RootCount
import RealRooted.DescentHit.Series
import RealRooted.DescentHit.Shifts

/-!
# Graphical descent `q`-hit polynomials: gap-free lists of shifts

A list of shifts `D` is gap-free if its distinct values are exactly `1, …, M`.  For `q ≥ 1` we
show by induction (inserting the maximum last) that the numerator of a gap-free list satisfies
the root invariant `RootInv q` and has degree `|D| - M` (`rootInv_numerator`), and that lowering
an inserted shift by one moves the roots strictly to the left (`strictRootShift_numerator_cons`),
including the case where a common zero shift is present (`strictRootShift_numerator_cons_zero`).
-/

public section

open Polynomial

namespace RealRooted.DescentHit

variable {q : ℝ}

private theorem rootInv_numerator_aux (hq : 1 ≤ q) (n : ℕ) :
    ∀ {D : List ℕ} {M : ℕ}, D.toFinset = Finset.Icc 1 M → D.length = n →
      RootInv q (numerator q D) ∧ (numerator q D).natDegree + M = D.length := by
  induction n with
  | zero =>
    intro D M hD hn
    rw [List.length_eq_zero_iff] at hn
    subst hn
    have hM := congrArg Finset.card hD
    simp only [List.toFinset_nil, Finset.card_empty, Nat.card_Icc] at hM
    rw [numerator_nil]
    exact ⟨rootInv_one q, by simp only [natDegree_one, List.length_nil]; lia⟩
  | succ m ih =>
    intro D M hD hn
    by_cases hM : M = 0
    · rw [hM, Finset.Icc_eq_empty (by lia), List.toFinset_eq_empty_iff] at hD
      simp [hD] at hn
    obtain ⟨hMD, M', hE, hM'⟩ := erase_max_gapFree hD hM
    have hlen : (D.erase M).length = m := by
      rw [List.length_erase_of_mem hMD, hn]
      rfl
    obtain ⟨hP, hdeg⟩ := ih hE hlen
    rw [numerator_perm q (List.perm_cons_erase hMD), numerator_cons]
    have hN : (D.erase M).length + 1 = (numerator q (D.erase M)).natDegree + 1 + M' := by lia
    have hh : M ≤ M' + 1 := by lia
    refine ⟨rootInv_insertPoly hq hP hN hh (by lia), ?_⟩
    rw [(natDegree_insertPoly hq hP.1 hN hh).1]
    split_ifs <;> lia

/-- **K2.**  For `q ≥ 1`, a list of shifts whose distinct values are `1, …, M` has a numerator
satisfying the root invariant `RootInv q`, of degree `|D| - M`. -/
theorem rootInv_numerator (hq : 1 ≤ q) {D : List ℕ} {M : ℕ}
    (hD : D.toFinset = Finset.Icc 1 M) :
    RootInv q (numerator q D) ∧ (numerator q D).natDegree + M = D.length :=
  rootInv_numerator_aux hq D.length hD rfl

/-- Inserting a shift `1 ≤ h ≤ M + 1` into a gap-free list keeps the root invariant. -/
theorem rootInv_numerator_cons (hq : 1 ≤ q) {E : List ℕ} {M h : ℕ}
    (hE : E.toFinset = Finset.Icc 1 M) (h1 : 1 ≤ h) (hh : h ≤ M + 1) :
    RootInv q (numerator q (h :: E)) := by
  obtain ⟨hP, hdeg⟩ := rootInv_numerator hq hE
  rw [numerator_cons]
  exact rootInv_insertPoly hq hP (by lia) hh h1

/-- **K3.**  For `q ≥ 1`, lowering an inserted shift `1 ≤ h ≤ M + 1` by one moves the roots of
the numerator strictly to the left. -/
theorem strictRootShift_numerator_cons (hq : 1 ≤ q) {E : List ℕ} {M h : ℕ}
    (hE : E.toFinset = Finset.Icc 1 M) (h1 : 1 ≤ h) (hh : h ≤ M + 1) :
    StrictRootShift (numerator q (h :: E)) (numerator q ((h - 1) :: E)) := by
  obtain ⟨hP, hdeg⟩ := rootInv_numerator hq hE
  rw [numerator_cons, numerator_cons]
  exact strictRootShift_insertPoly hq hP (by lia) hh h1

/-- **K4.**  The zero case: if `0 ∈ E` and `E + 1` is gap-free, then lowering a shift `1` to `0`
moves the roots strictly to the left (both numerators share the root `0`). -/
theorem strictRootShift_numerator_cons_zero (hq : 1 ≤ q) {E : List ℕ} {M : ℕ} (h0 : 0 ∈ E)
    (hE : (E.map (· + 1)).toFinset = Finset.Icc 1 M) :
    StrictRootShift (numerator q (1 :: E)) (numerator q (0 :: E)) := by
  have hM : 1 ≤ M := by
    have : 1 ∈ (E.map (· + 1)).toFinset := List.mem_toFinset.2 (List.mem_map.2 ⟨0, h0, rfl⟩)
    rw [hE, Finset.mem_Icc] at this
    lia
  rw [numerator_eq_X_mul q (List.mem_cons_of_mem 1 h0),
    numerator_eq_X_mul q (List.mem_cons_of_mem 0 h0)]
  exact StrictRootShift.X_mul (rootInv_numerator_cons hq hE (h := 2) (by lia) (by lia)).1.1
    (rootInv_numerator_cons hq hE (h := 1) le_rfl (by lia)).1.1
    (strictRootShift_numerator_cons hq hE (h := 2) (by lia) (by lia))

end RealRooted.DescentHit
