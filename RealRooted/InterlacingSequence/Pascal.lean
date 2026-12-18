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
        have h0 := (hp 0 (by lia)).2
        have he (i : ℕ) (hi : i ≤ 0) : C 0 i = p 0 := Nat.le_zero.1 hi ▸ hzero 0 hk
        refine ⟨fun i hi => ?_, fun i l _ hi => ?_, fun i hi => ?_⟩ <;> rw [he i hi]
        exacts [⟨(hp 0 (by lia)).1, h0, h0.interl_self⟩, he l (by lia) ▸ h0.interl_self,
          hadj 0 hk]
    | succ k ih =>
        intro hk
        have hprev := ih (by lia)
        have hp1 := hp (k + 1) (by lia)
        have hn (i : ℕ) (hi : i ≤ k) :=
          And.intro (hnn (k + 1) hk i (by lia)) (hnn k (by lia) i hi)
        have hs (i : ℕ) (hi : i < k + 1) : C (k + 1) (i + 1) = C (k + 1) i + C k i := by
          simpa only [Nat.add_sub_cancel] using hsucc (k + 1) hk i hi
        have hcurr : ∀ i, i ≤ k + 1 → C (k + 1) i ≠ 0 ∧ IsPFPolynomial (C (k + 1) i) ∧
            Interl (C (k + 1) i) (p (k + 1)) := by
          intro i
          induction i with
          | zero => intro _; rw [hzero (k + 1) hk]; exact ⟨hp1.1, hp1.2, hp1.2.interl_self⟩
          | succ i ihi =>
              intro hi
              obtain ⟨hA, hB⟩ := hn i (by lia)
              have hne := add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero hA hB
                (hprev.1 i (by lia)).1
              have hint := interl_add_left_of_common_right_of_nonneg (ihi (by lia)).2.2
                (hprev.2.2 i (by lia)) hA hB
              rw [hs i (by lia)]
              exact ⟨hne, .of_nonnegCoeffs_eq_zero_or_splits (hA.add hB)
                (.inr (hint.toStrictInterl_of_ne hne hp1.1).1.2), hint⟩
        have hrowadj (i : ℕ) (hi : i < k + 1) :
            StrictInterl (C (k + 1) (i + 1)) (C (k + 1) i) := by
          refine Interl.toStrictInterl_of_ne ?_ (hcurr _ hi).1 (hcurr i (by lia)).1
          rw [hs i hi]
          refine interl_add_left_of_common_right_of_nonneg (hcurr i (by lia)).2.1.interl_self
            ?_ (hn i (by lia)).1 (hn i (by lia)).2
          suffices ∀ t, t ≤ i → Interl (C k i) (C (k + 1) t) from this i le_rfl
          intro t
          induction t with
          | zero => intro _; rw [hzero (k + 1) hk]; exact hprev.2.2 i (by lia)
          | succ t iht =>
              intro ht
              rw [hs t (by lia)]
              exact interl_add_right_of_common_left_of_nonneg (iht (by lia))
                (hprev.2.1 i t (by lia) (by lia)) (hn t (by lia)).1 (hn t (by lia)).2
        let F : ℕ → ℝ[X] := fun t =>
          if t ≤ k + 1 then C (k + 1) (k + 1 - t) else p (k + 1 + 1)
        have hF (t : ℕ) (ht : t ≤ k + 1) : F t = C (k + 1) (k + 1 - t) := ite_eq_left ht
        have hFtop : F (k + 1 + 1) = p (k + 1 + 1) := ite_eq_right (by lia)
        have hp2 := (hp (k + 1 + 1) (by lia)).1
        have hchain := strictInterl_chain_of_consecutive_of_endpoint F 0 (k + 1 + 1)
          (fun t _ ht => by
            rcases Nat.lt_or_ge t (k + 1) with htk | htk
            · rw [hF t (by lia), hF (t + 1) htk, show k + 1 - t = k + 1 - (t + 1) + 1 by lia]
              exact hrowadj _ (by lia)
            · obtain rfl : t = k + 1 := by lia
              rw [hF _ le_rfl, Nat.sub_self, hzero (k + 1) hk, hFtop]
              exact (hadj (k + 1) hk).toStrictInterl_of_ne hp1.1 hp2)
          (by
            rw [hF 0 (by lia), Nat.sub_zero, hFtop]
            exact (hend (k + 1) hk).toStrictInterl_of_ne (hcurr (k + 1) le_rfl).1 hp2)
        refine ⟨hcurr, fun i l hli hi => ?_, fun i hi => ?_⟩
        · simpa [hF, Nat.sub_sub_self, hi, hli.trans hi] using
            (hchain (k + 1 - i) (k + 1 - l) (by lia) (by lia) (by lia)).toInterl
        · simpa [hF, hFtop, Nat.sub_sub_self, hi] using
            (hchain (k + 1 - i) (k + 1 + 1) (by lia) (by lia) le_rfl).toInterl
  exact fun k hk => (hrows k hk).2.2

end RealRooted
