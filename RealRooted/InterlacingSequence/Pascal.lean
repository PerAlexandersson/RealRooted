module

public import RealRooted.PFPolynomial
import RealRooted.CommonInterleaver.RootDesc
import Mathlib.Tactic

/-!
# Prefix-local Pascal endpoint collapse

The endpoint hypothesis through rank `m` controls every Pascal state based at rank at most
`m`. The proof uses fixed-side cone addition and the existing descending-root chain squeeze.
This exposes the finite dependency needed in the delayed induction of
[issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990).

The underlying rows are explicitly nonzero PF polynomials. Zero-aware `Interl` hypotheses
are used throughout; nonvanishing of the Pascal states is derived from their nonnegative
summands and their nonzero rank-zero state.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Prefix-local Pascal collapse: row `k` uses adjacency and terminal endpoints only through
rank `k`, even when the supplied bound `m` is larger. -/
theorem interl_pascalState_of_prefix
    (p : ℕ → ℝ[X]) (C : ℕ → ℕ → ℝ[X]) (m : ℕ)
    (hp : ∀ k, k ≤ m + 1 → p k ≠ 0 ∧ IsPFPolynomial (p k))
    (hadj : ∀ k, k ≤ m → Interl (p k) (p (k + 1)))
    (hzero : ∀ k, k ≤ m → C k 0 = p k)
    (hsucc : ∀ k, k ≤ m → ∀ i, i < k → C k (i + 1) = C k i + C (k - 1) i)
    (hnn : ∀ k, k ≤ m → ∀ i, i ≤ k → HasNonnegCoeffs (C k i))
    (hend : ∀ k, k ≤ m → Interl (C k k) (p (k + 1))) :
    ∀ k, k ≤ m → ∀ i, i ≤ k → Interl (C k i) (p (k + 1)) := by
  have hrows : ∀ k, k ≤ m →
      (∀ i, i ≤ k → C k i ≠ 0 ∧ IsPFPolynomial (C k i) ∧ Interl (C k i) (p k)) ∧
      (∀ i l, l ≤ i → i ≤ k → Interl (C k i) (C k l)) ∧
      ∀ i, i ≤ k → Interl (C k i) (p (k + 1)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have he : ∀ i, i ≤ 0 → C 0 i = p 0 := by
          intro i hi
          have : i = 0 := by lia
          subst i
          exact hzero 0 hk
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          rw [he i hi]
          exact ⟨(hp 0 (by lia)).1, (hp 0 (by lia)).2,
            (hp 0 (by lia)).2.interl_self⟩
        · intro i l hli hi
          rw [he i hi, he l (by lia)]
          exact (hp 0 (by lia)).2.interl_self
        · intro i hi
          rw [he i hi]
          exact hadj 0 hk
    | succ k ih =>
        intro hk
        have hprev := ih (by lia)
        have hcurr : ∀ i, i ≤ k + 1 →
            C (k + 1) i ≠ 0 ∧ IsPFPolynomial (C (k + 1) i) ∧
              Interl (C (k + 1) i) (p (k + 1)) := by
          intro i
          induction i with
          | zero =>
              intro _
              rw [hzero (k + 1) hk]
              exact ⟨(hp (k + 1) (by lia)).1, (hp (k + 1) (by lia)).2,
                (hp (k + 1) (by lia)).2.interl_self⟩
          | succ i ihi =>
              intro hi
              have hci := ihi (by lia)
              have hpi := hprev.1 i (by lia)
              have hrec : C (k + 1) (i + 1) = C (k + 1) i + C k i := by
                simpa only [Nat.add_sub_cancel] using hsucc (k + 1) hk i (by lia)
              have hne : C (k + 1) (i + 1) ≠ 0 := by
                rw [hrec]
                exact add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
                  (hnn (k + 1) hk i (by lia)) (hnn k (by lia) i (by lia)) hpi.1
              have hint : Interl (C (k + 1) (i + 1)) (p (k + 1)) := by
                rw [hrec]
                exact interl_add_left_of_common_right_of_nonneg hci.2.2
                  (hprev.2.2 i (by lia))
                  (hnn (k + 1) hk i (by lia)) (hnn k (by lia) i (by lia))
              refine ⟨hne, ?_, hint⟩
              apply IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
                (hnn (k + 1) hk (i + 1) hi)
              exact Or.inr (hint.toStrictInterl_of_ne hne (hp (k + 1) (by lia)).1).1.2
        have hlow : ∀ i, i ≤ k → Interl (C k i) (C (k + 1) i) := by
          intro i hi
          have hprefix : ∀ t, t ≤ i → Interl (C k i) (C (k + 1) t) := by
            intro t
            induction t with
            | zero =>
                intro _
                rw [hzero (k + 1) hk]
                exact hprev.2.2 i hi
            | succ t iht =>
                intro ht
                rw [hsucc (k + 1) hk t (by lia), Nat.add_sub_cancel]
                exact interl_add_right_of_common_left_of_nonneg (iht (by lia))
                  (hprev.2.1 i t (by lia) hi)
                  (hnn (k + 1) hk t (by lia)) (hnn k (by lia) t (by lia))
          exact hprefix i le_rfl
        have hrowadj : ∀ i, i < k + 1 →
            Interl (C (k + 1) (i + 1)) (C (k + 1) i) := by
          intro i hi
          rw [hsucc (k + 1) hk i hi, Nat.add_sub_cancel]
          exact interl_add_left_of_common_right_of_nonneg (hcurr i (by lia)).2.1.interl_self
            (hlow i (by lia)) (hnn (k + 1) hk i (by lia)) (hnn k (by lia) i (by lia))
        let F : ℕ → ℝ[X] := fun t =>
          if t ≤ k + 1 then C (k + 1) (k + 1 - t) else p (k + 2)
        have hF (t : ℕ) (ht : t ≤ k + 1) : F t = C (k + 1) (k + 1 - t) := ite_eq_left ht
        have hFtop : F (k + 2) = p (k + 2) := ite_eq_right (by lia)
        have hcons : ∀ t, 0 ≤ t → t < k + 2 → StrictInterl (F t) (F (t + 1)) := by
          intro t _ ht
          by_cases htk : t < k + 1
          · rw [hF t (by lia), hF (t + 1) (by lia)]
            have heq : k + 1 - t = (k + 1 - (t + 1)) + 1 := by lia
            rw [heq]
            exact (hrowadj _ (by lia)).toStrictInterl_of_ne
              (hcurr _ (by lia)).1 (hcurr _ (by lia)).1
          · have : t = k + 1 := by lia
            subst t
            rw [hF (k + 1) le_rfl, Nat.sub_self, hzero (k + 1) hk,
              show k + 1 + 1 = k + 2 by lia, hFtop]
            exact (hadj (k + 1) hk).toStrictInterl_of_ne
              (hp (k + 1) (by lia)).1 (hp (k + 2) (by lia)).1
        have hext : StrictInterl (F 0) (F (k + 2)) := by
          rw [hF 0 (by lia), Nat.sub_zero, hFtop]
          exact (hend (k + 1) hk).toStrictInterl_of_ne
            (hcurr (k + 1) le_rfl).1 (hp (k + 2) (by lia)).1
        have hchain := strictInterl_chain_of_consecutive_of_endpoint F 0 (k + 2) hcons hext
        refine ⟨hcurr, ?_, ?_⟩
        · intro i l hli hi
          have hr := hchain (k + 1 - i) (k + 1 - l) (by lia) (by lia) (by lia)
          rw [hF _ (by lia), hF _ (by lia),
            Nat.sub_sub_self hi, Nat.sub_sub_self (show l ≤ k + 1 by lia)] at hr
          exact hr.toInterl
        · intro i hi
          have hr := hchain (k + 1 - i) (k + 2) (by lia) (by lia) le_rfl
          rw [hF _ (by lia), hFtop, Nat.sub_sub_self hi] at hr
          exact hr.toInterl
  exact fun k hk => (hrows k hk).2.2

end RealRooted
