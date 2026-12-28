module

public import RealRooted.IntervalPreservers.HigherDegreeExtension
import Mathlib.Algebra.Polynomial.Basis

/-!
# One quadratic-valued operator in every degree

We iterate the extension step of `t:sharp`, §4 of the interval-preserver manuscript,
then take the stable monomial columns. This gives one operator, rather
than an unrelated separator for each degree.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- A quadratic-valued real operator extends above any specified input
cutoff so that every higher interval degree passes (`t:sharp`). -/
theorem exists_all_degree_extension (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ 2) (Q : ℝ[X]) (hQm : Q.Monic)
    (hQd : Q.natDegree = 2) (hQr : IsRealRootedIn (Ioo (0 : ℝ) 1) Q)
    (hQs : HasSimpleRoots Q) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (∀ p : ℝ[X], p.natDegree ≤ n → S p = T p) ∧
      ∀ p : ℝ[X], p.Monic → n < p.natDegree → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        IsRealRootedIn (Ioo (0 : ℝ) 1) (S p) := by
  classical
  let E := {A : ℝ[X] →ₗ[ℝ] ℝ[X] // ∀ p : ℝ[X], (A p).natDegree ≤ 2}
  have hstep (k : ℕ) (A : E) : ∃ B : E,
      (∀ p : ℝ[X], p.natDegree < n + k + 1 → B.val p = A.val p) ∧
      ∀ p : ℝ[X], p.Monic → p.natDegree = n + k + 1 →
        IsRealRootedIn (Icc (0 : ℝ) 1) p → IsRealRootedIn (Ioo (0 : ℝ) 1) (B.val p) := by
    obtain ⟨B, hB, heq, hpass⟩ :=
      exists_next_degree_extension (n + k + 1) A.val A.property Q hQm hQd hQr hQs
    exact ⟨⟨B, hB⟩, heq, hpass⟩
  choose next hnext using hstep
  let seq : ℕ → E := Nat.rec ⟨T, hT⟩ (fun k A => next k A)
  have hseq (k : ℕ) : seq (k + 1) = next k (seq k) := rfl
  have hstable (k l : ℕ) (hkl : k ≤ l) (p : ℝ[X]) (hp : p.natDegree ≤ n + k) :
      (seq l).val p = (seq k).val p := by
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | @succ l hkl ih =>
      rw [hseq, (hnext l (seq l)).1 p (by lia), ih]
  have hagree (k l : ℕ) (p : ℝ[X]) (hk : p.natDegree ≤ n + k)
      (hl : p.natDegree ≤ n + l) : (seq k).val p = (seq l).val p := by
    rcases le_total k l with hkl | hlk
    · exact (hstable k l hkl p hk).symm
    · exact hstable l k hlk p hl
  let columns : ℕ → ℝ[X] := fun j => (seq (j + 1)).val (X ^ j)
  let S : ℝ[X] →ₗ[ℝ] ℝ[X] := (basisMonomials ℝ).constr ℝ columns
  have hScolumn (j : ℕ) : S (X ^ j) = columns j := by
    have hb : (basisMonomials ℝ) j = X ^ j := by
      change monomial j (1 : ℝ) = X ^ j
      rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
    rw [← hb]
    exact Module.Basis.constr_basis _ _ _ _
  have hSp (p : ℝ[X]) : S p = ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j • columns j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    simp only [← smul_eq_C_mul, map_sum, map_smul, hScolumn]
  have hfinal (k : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n + k) : S p = (seq k).val p := by
    have hcols (j : ℕ) (hj : j ∈ Finset.range (p.natDegree + 1)) :
        columns j = (seq k).val (X ^ j) := by
      apply hagree (j + 1) k (X ^ j)
      · simp only [natDegree_X_pow]
        lia
      · have := Finset.mem_range.mp hj
        simp only [natDegree_X_pow]
        lia
    rw [hSp]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    simp only [← smul_eq_C_mul, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcols j hj]
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p
    rw [hSp]
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_smul_le _ _).trans ((seq (j + 1)).property _)
  · intro p hp
    exact hfinal 0 p (by simpa using hp)
  · intro p hpm hnp hpr
    let k := p.natDegree - n - 1
    have hpd : p.natDegree = n + k + 1 := by dsimp [k]; lia
    have hpass := (hnext k (seq k)).2 p hpm hpd hpr
    rw [← hseq k] at hpass
    rw [hfinal (k + 1) p (by lia)]
    exact hpass

/-- The extension remains rank at most three because all columns remain
quadratic (`t:sharp`). -/
theorem rank_le_three_of_degree_le_two (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hT : ∀ p : ℝ[X], (T p).natDegree ≤ 2) : Module.rank ℝ T.range ≤ 3 := by
  have hsub : T.range ≤ degreeLT ℝ 3 := by
    rintro q ⟨p, rfl⟩
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hT p))
  calc
    Module.rank ℝ T.range ≤ Module.rank ℝ (degreeLT ℝ 3) := Submodule.rank_mono hsub
    _ = 3 := by
      rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis (degreeLT.basis ℝ 3)]
      simp

end

end

end RealRooted.IntervalPreservers
