module

public import RealRooted.Favard.Recurrence
import RealRooted.Mathlib.Algebra.Polynomial.Basic
public import RealRooted.MaWang
import RealRooted.MaWang.Weak.Endpoint
import RealRooted.Linear
public import RealRooted.Basic.ProperPosition

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Favard's theorem in the form used in this project: strictly positive
recurrence coefficients force a Sturm/interlacing sequence, and hence
real-rootedness of every `P n`. -/
theorem favardInterlacing :
    ∀ {P : Nat → ℝ[X]} {α β : Nat → ℝ},
      SatisfiesFavardRecurrence P α β →
      (∀ n : Nat, 0 < β (n + 1)) →
      ∀ n : Nat, StrictInterl (P n) (P (n + 1)) :=
  fun {P α β} hrec hβ => by
  have hpos : ∀ n, HasPosLeadingCoeff (P n) := fun n => hasPosLeadingCoeff_of_monic (hrec.monic n)
  have hdeg := hrec.natDegree_eq
  have hQ : ∀ n : Nat, Interlaces (P n) (P (n + 1)) := by
    intro n
    induction n with
    | zero => simp [Interlaces, ListInterlaces, sub_eq_zero, hrec.1, hrec.2.1]
    | succ n ih =>
        have hF : P (n + 2) = (X - C (α (n + 1))) * P (n + 1) + C (-β (n + 1)) * P n := by
          rw [hrec.2.2 n, C_neg]; ring
        have hstep := strictInterl_of_interlaces_evalCoeff_nonpos ih (hpos n)
          (by rw [← hF]; exact hpos (n + 2)) (by rw [← hF, hdeg, hdeg]; lia)
          (by rw [← hF, hdeg, hdeg])
          (fun _ _ => by simpa using (hβ n).le)
        rw [← hF] at hstep
        exact hstep.toInterlaces (by simp [hdeg])
  exact fun n ↦ (hQ n).toStrictInterl

theorem isRealRooted_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1)) :
    ∀ n : Nat, ((P n) ≠ 0 ∧ (P n).Splits) :=
  fun n => (favardInterlacing hrec hβ n).1

theorem nonzero_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1)) :
    ∀ n : Nat, P n ≠ 0 :=
  fun n => (favardInterlacing hrec hβ n).1.1

/-- Consecutive members of a Favard family with positive subdiagonal
coefficients have no common real root. -/
theorem noCommonRoot_succ_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1)) :
    ∀ n r, (P n).IsRoot r → ¬ (P (n + 1)).IsRoot r := by
  intro n
  induction n with
  | zero =>
      intro r hr
      rw [Polynomial.IsRoot.def, hrec.1] at hr
      simp at hr
  | succ n ih =>
      intro r hn hn_succ
      have hstep := congrArg (fun p : ℝ[X] => p.eval r) (hrec.2.2 n)
      rw [Polynomial.IsRoot.def] at hn hn_succ
      simp only [eval_sub, eval_mul, eval_C, eval_X] at hstep
      rw [hn, hn_succ] at hstep
      have hprev : (P n).IsRoot r := by
        rw [Polynomial.IsRoot.def]
        have hβ_pos := hβ n
        nlinarith
      exact ih r hprev hn

/-- Every real root of a member of a positive Favard family has multiplicity
one. -/
theorem rootMultiplicity_eq_one_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1))
    (n : Nat) {r : ℝ} (hr : (P n).IsRoot r) :
    (P n).rootMultiplicity r = 1 := by
  have hstrictInterl := favardInterlacing hrec hβ n
  have hnext_not_root := noCommonRoot_succ_of_favard hrec hβ n r hr
  have hnext_mult : (P (n + 1)).rootMultiplicity r = 0 := by simp_all
  have hbound := (hstrictInterl.rootMultiplicity_bounds r).1
  have hpos : 0 < (P n).rootMultiplicity r :=
    (rootMultiplicity_pos hstrictInterl.1.1).mpr hr
  lia

/-- The real-root multiset of every member of a positive Favard family has no
duplicates. -/
theorem roots_nodup_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1)) :
    ∀ n, (P n).roots.Nodup := by
  intro n
  refine Multiset.nodup_iff_count_le_one.mpr ?_
  intro r
  rw [count_roots]
  by_cases hr : (P n).IsRoot r
  · rw [rootMultiplicity_eq_one_of_favard hrec hβ n hr]
  · have hmult : (P n).rootMultiplicity r = 0 := by simp_all
    lia

/-- Reversed finite prefixes of a positive Favard family are Sturm
sequences. -/
theorem isSturmSeq_reverse_range_map_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1)) :
    ∀ n : Nat, IsSturmSeq ((List.range (n + 1)).reverse.map P) :=
  fun n ↦ by
  induction n with
  | zero => simp [IsSturmSeq]
  | succ n ih =>
      have hdeg : (P n).natDegree + 1 = (P (n + 1)).natDegree := by simp only [hrec.natDegree_eq]
      have hinter := (favardInterlacing hrec hβ n).toInterlaces hdeg
      simpa [IsSturmSeq, List.range_succ] using And.intro hinter ih

/-- Reversed finite prefixes of a positive Favard family are generalized
Sturm sequences. -/
theorem isGeneralizedSturmSeq_reverse_range_map_of_favard
    {P : Nat → ℝ[X]} {α β : Nat → ℝ}
    (hrec : SatisfiesFavardRecurrence P α β)
    (hβ : ∀ n : Nat, 0 < β (n + 1)) :
    ∀ n : Nat, IsGeneralizedSturmSeq ((List.range (n + 1)).reverse.map P) :=
  fun n ↦ (isSturmSeq_reverse_range_map_of_favard hrec hβ n).toGeneralizedSturmSeq

end RealRooted
