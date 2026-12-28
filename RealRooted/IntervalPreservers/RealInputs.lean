module

public import RealRooted.IntervalPreservers.Weights
public import RealRooted.RootLocation.Basic

/-!
# Real-rooted input products

We connect the finite products in `e:bern` to the external `IsRealRootedIn` API.
This supplies the scalar-removal step needed for the real specialization of
`t:main` (Alexandersson–Brändén–Shapiro Problem 1.1).
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Finite input products rooted in a set are rooted there (`e:bern`). -/
theorem input_rooted (S : Set ℝ) (u : List ℝ) (hu : ∀ a ∈ u, a ∈ S) :
    IsRealRootedIn S (input u) := by
  induction u with
  | nil => simpa using IsRealRootedIn.one (S := S)
  | cons a u ih =>
    rw [input_cons]
    exact (IsRealRootedIn.X_sub_C (hu a (by simp))).mul
      (ih fun b hb => hu b (by simp [hb]))

/-- The input product is monic (`e:bern`). -/
theorem input_monic {K : Type*} [Field K] (u : List K) : (input u).Monic := by
  induction u with
  | nil => simp
  | cons a u ih => simpa only [input_cons] using (monic_X_sub_C a).mul ih

/-- The input product has exact degree equal to the number of roots (`e:bern`). -/
@[simp] theorem input_natDegree {K : Type*} [Field K] (u : List K) :
    (input u).natDegree = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [input_cons, natDegree_mul (X_sub_C_ne_zero a) (input_monic u).ne_zero,
      natDegree_X_sub_C, ih, List.length_cons, Nat.add_comm]

/-- Every real-rooted input is a nonzero scalar times a product with the same
roots, counted with multiplicity (`e:bern`, real specialization of `t:main`). -/
theorem exists_input_scaled (S : Set ℝ) (p : ℝ[X]) (hp : IsRealRootedIn S p) :
    ∃ u : List ℝ, u.length = p.natDegree ∧ (∀ a ∈ u, a ∈ S) ∧
      p = p.leadingCoeff • input u := by
  refine ⟨p.roots.toList, ?_, ?_, ?_⟩
  · simpa using hp.splits.natDegree_eq_card_roots.symm
  · intro a ha
    exact hp.mem_of_mem_roots (by simpa using ha)
  · simpa [input, smul_eq_C_mul] using hp.splits.eq_prod_roots

/-- Monic inputs have exactly the finite-product form used in `e:bern`. -/
theorem exists_input_of_monic (S : Set ℝ) (p : ℝ[X]) (hp : IsRealRootedIn S p)
    (hm : p.Monic) :
    ∃ u : List ℝ, u.length = p.natDegree ∧ (∀ a ∈ u, a ∈ S) ∧ p = input u := by
  obtain ⟨u, hlen, hu, heq⟩ := exists_input_scaled S p hp
  exact ⟨u, hlen, hu, by simpa [hm.leadingCoeff] using heq⟩

end

end

end RealRooted.IntervalPreservers
