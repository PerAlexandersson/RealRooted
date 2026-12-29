module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Projective changes of variable along recurrences

Write `P = (γ X + δ) ^ d · Q ((α X + β) / (γ X + δ))` pointwise off the pole.

* `splits_of_projective`: if `Q` splits, so does `P`.  No bound on the degree of `Q` is needed
  (compare `Polynomial.Splits.mobiusTransform`, which assumes `natDegree Q ≤ d`);
* `eval_of_projective_transport`: two complete recurrences whose operators agree in projective
  coordinates, with matching initial rows, define rows related by
  `P n = (γ X + δ) ^ (n + s) · Q n ((α X + β) / (γ X + δ))` for every `n`.

If the coefficient of the row at distance `d` has degree at most `d`, the recurrence is
homogeneous and such a transport has the same length.  Moving the common zeros of the
coefficients to zero and infinity often leaves monomials.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowProjective.lean`; the tactic layer
`changeTo`/`plan` is not ported).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.RecurrenceTransport

/-- A projective change of variable preserves splitting. No bound on the degree of `Q` is
needed: if it exceeds `d`, then `P` divides a product of linear factors. -/
theorem splits_of_projective {P Q : ℝ[X]} {α β γ δ : ℝ} (d : ℕ) (hL : γ ≠ 0 ∨ δ ≠ 0)
    (h : ∀ x, γ * x + δ ≠ 0 →
      P.eval x = (γ * x + δ) ^ d * Q.eval ((α * x + β) / (γ * x + δ)))
    (hQ : Q.Splits) : P.Splits := by
  set L : ℝ[X] := C γ * X + C δ with hLdef
  set K : ℝ[X] := C α * X + C β
  have hL0 : L ≠ 0 := by
    intro h0
    have h1 : L.coeff 1 = γ := by simp [hLdef]
    have h2 : L.coeff 0 = δ := by simp [hLdef]
    rw [h0, coeff_zero] at h1 h2
    exact hL.elim (· h1.symm) (· h2.symm)
  have linear (a b : ℝ) : (C a * X + C b : ℝ[X]).Splits :=
    Splits.of_natDegree_le_one (by compute_degree)
  set R : ℝ[X] := C Q.leadingCoeff * (Q.roots.map fun a => K - C a * L).prod
  have hR : R.Splits := by
    refine (Splits.C _).mul (Splits.multisetProd fun p hp => ?_)
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
    have : K - C a * L = C (α - a * γ) * X + C (β - a * δ) := by
      simp only [K, L, C_sub, C_mul]; ring
    rw [this]; exact linear _ _
  have key : P * L ^ Q.roots.card = L ^ d * R := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {x | ¬ L.IsRoot x}) ?_ ?_)
    · intro x hx
      have hx' : γ * x + δ ≠ 0 := by simpa [L, IsRoot] using hx
      have hprod : (γ * x + δ) ^ Q.roots.card * Q.eval ((α * x + β) / (γ * x + δ)) = R.eval x := by
        have hvalue := congrArg (eval ((α * x + β) / (γ * x + δ))) hQ.eq_prod_roots
        simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def]
          at hvalue
        rw [hvalue]
        simp only [R, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def]
        rw [mul_left_comm]
        congr 1
        generalize Q.roots = s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
          rw [← ih]
          simp only [K, L, eval_sub, eval_add, eval_mul, eval_C, eval_X]
          rw [show α * x + β - a * (γ * x + δ) =
            (γ * x + δ) * ((α * x + β) / (γ * x + δ) - a) by
              rw [mul_sub, mul_div_cancel₀ _ hx']; ring]
          ring
      simp only [Set.mem_ofPred_eq, eval_mul, eval_pow]
      rw [h x hx', ← hprod]
      simp only [L, eval_add, eval_mul, eval_C, eval_X]
      ring
    · exact (Polynomial.finite_setOfPred_isRoot hL0).infinite_compl
  by_cases hP : P = 0
  · simp [hP]
  have hne : P * L ^ Q.roots.card ≠ 0 := mul_ne_zero hP (pow_ne_zero _ hL0)
  have hsplits : (P * L ^ Q.roots.card).Splits := by
    rw [key]
    exact ((linear γ δ).pow d).mul hR
  exact hsplits.of_dvd hne (dvd_mul_right _ _)

/-- Two recurrences whose operators agree in projective coordinates define corresponding rows. -/
theorem eval_of_projective_transport {P Q : ℕ → ℝ[X]} {order : ℕ} (s : ℕ) {α β γ δ : ℝ}
    (F G : ℕ → (Fin order → ℝ[X]) → ℝ[X])
    (hP : ∀ n, P (n + order) = F n fun i => P (n + i))
    (hQ : ∀ n, Q (n + order) = G n fun i => Q (n + i))
    (hcommute : ∀ n x, γ * x + δ ≠ 0 → ∀ rows images : Fin order → ℝ[X],
      (∀ i, (rows i).eval x =
        (γ * x + δ) ^ (n + i + s) * (images i).eval ((α * x + β) / (γ * x + δ))) →
      (F n rows).eval x = (γ * x + δ) ^ (n + order + s) *
        (G n images).eval ((α * x + β) / (γ * x + δ)))
    (hseed : ∀ n < order, ∀ x, γ * x + δ ≠ 0 →
      (P n).eval x = (γ * x + δ) ^ (n + s) * (Q n).eval ((α * x + β) / (γ * x + δ)))
    (n : ℕ) (x : ℝ) (hx : γ * x + δ ≠ 0) :
    (P n).eval x = (γ * x + δ) ^ (n + s) * (Q n).eval ((α * x + β) / (γ * x + δ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < order
    · exact hseed n hn x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hn)
    rw [hP, hQ]
    exact hcommute m x hx _ _ fun i => ih _ (by lia)

end RealRooted.RecurrenceTransport
