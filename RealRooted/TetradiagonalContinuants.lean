module

public import RealRooted.TetradiagonalFactorization
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# All-interval continuants and nonnegative lower splits

We prove the zero-aware continuant criterion in Section 5 of the unpublished
manuscript `four-term-factorization-criterion.md` (RealRooted issue #2102).
An interval is specified by its first zero-based lower-band index and its length.
In particular the empty interval has continuant one.
-/

@[expose] public section

noncomputable section

namespace RealRooted

/-- The continuant on the interval of length `k` starting at lower-band index `r`. -/
def lowerContinuant (ell m : ℕ → ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => ell r
  | k + 2 => ell (r + k + 1) * lowerContinuant ell m r (k + 1) -
      m (r + k + 1) * lowerContinuant ell m r k

/-- The empty-interval continuant is one. -/
@[simp] theorem lowerContinuant_zero (ell m : ℕ → ℝ) (r : ℕ) :
    lowerContinuant ell m r 0 = 1 := rfl

/-- A one-entry continuant is the first lower band. -/
@[simp] theorem lowerContinuant_one (ell m : ℕ → ℝ) (r : ℕ) :
    lowerContinuant ell m r 1 = ell r := rfl

/-- The right-end continuant recurrence. -/
theorem lowerContinuant_add_two (ell m : ℕ → ℝ) (r k : ℕ) :
    lowerContinuant ell m r (k + 2) =
      ell (r + k + 1) * lowerContinuant ell m r (k + 1) -
        m (r + k + 1) * lowerContinuant ell m r k := rfl

/-- A nonnegative split on the first `N` lower-band entries. Such entries occur
in a matrix section of dimension `N + 1`; no conditions are imposed beyond them. -/
def IsNonnegativeLowerSplitOn (ell m a b : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ i, i < N → 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i = ell i) ∧
    ∀ i, i + 1 < N → a (i + 1) * b i = m (i + 1)

private theorem lowerContinuant_succ_of_split (ell m a b : ℕ → ℝ) (r k : ℕ)
    (hsum : ∀ i, i ≤ k → a (r + i) + b (r + i) = ell (r + i))
    (hprod : ∀ i, i < k → a (r + i + 1) * b (r + i) = m (r + i + 1)) :
    lowerContinuant ell m r (k + 1) =
      (∏ i ∈ Finset.range (k + 1), a (r + i)) +
        b (r + k) * lowerContinuant ell m r k := by
  revert hsum hprod
  induction k with
  | zero =>
      intro hsum _
      simpa using (hsum 0 (by lia)).symm
  | succ k ih =>
      intro hsum hprod
      have he := ih (fun i hi => hsum i (by lia)) (fun i hi => hprod i (by lia))
      have hsum' := hsum (k + 1) (by lia)
      simp only [← Nat.add_assoc] at hsum'
      rw [lowerContinuant_add_two, Finset.prod_range_succ]
      simp only [← Nat.add_assoc]
      rw [← hsum', ← hprod k (by lia), he]
      ring

/-- Under a lower split, the continuant has a subtraction-free right-end recurrence. -/
theorem IsNonnegativeLowerSplit.lowerContinuant_succ {ell m a b : ℕ → ℝ}
    (h : IsNonnegativeLowerSplit ell m a b) (r k : ℕ) :
    lowerContinuant ell m r (k + 1) =
      (∏ i ∈ Finset.range (k + 1), a (r + i)) +
        b (r + k) * lowerContinuant ell m r k :=
  lowerContinuant_succ_of_split ell m a b r k (fun i _ => h.2.2.1 (r + i))
    (fun i _ => h.2.2.2 (r + i))

/-- A split on a finite prefix makes every contained interval continuant nonnegative. -/
theorem IsNonnegativeLowerSplitOn.lowerContinuant_nonneg {ell m a b : ℕ → ℝ} {N : ℕ}
    (h : IsNonnegativeLowerSplitOn ell m a b N) (r k : ℕ) (hk : r + k ≤ N) :
    0 ≤ lowerContinuant ell m r k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
      rw [lowerContinuant_succ_of_split ell m a b r k
        (fun i hi => (h.1 (r + i) (by lia)).2.2)
        (fun i hi => h.2 (r + i) (by lia))]
      exact add_nonneg (Finset.prod_nonneg fun i hi =>
        (h.1 (r + i) (by have := Finset.mem_range.mp hi; lia)).1)
        (mul_nonneg (h.1 (r + k) (by lia)).2.1 (ih (by lia)))

/-- The subtraction-free formula sums over the unique transition from first-factor
weights to second-factor weights; the two empty products include both endpoints. -/
theorem IsNonnegativeLowerSplit.lowerContinuant_eq_sum {ell m a b : ℕ → ℝ}
    (h : IsNonnegativeLowerSplit ell m a b) (r k : ℕ) :
    lowerContinuant ell m r k =
      ∑ j ∈ Finset.range (k + 1),
        (∏ i ∈ Finset.range j, a (r + i)) *
          ∏ i ∈ Finset.Ico j k, b (r + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [h.lowerContinuant_succ, ih, Finset.sum_range_succ _ (k + 1)]
      simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
      rw [add_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_Ico_succ_top (by simpa only [Finset.mem_range,
        Nat.lt_succ_iff] using hj)]
      ring

/-- Every interval continuant of a nonnegative split is nonnegative, including
intervals that cross zero entries. -/
theorem IsNonnegativeLowerSplit.lowerContinuant_nonneg {ell m a b : ℕ → ℝ}
    (h : IsNonnegativeLowerSplit ell m a b) (r k : ℕ) :
    0 ≤ lowerContinuant ell m r k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
      rw [h.lowerContinuant_succ]
      exact add_nonneg (Finset.prod_nonneg fun i _ => h.1 (r + i))
        (mul_nonneg (h.2.1 (r + k)) ih)

/-- Before the next restart, the canonical pivot is the ratio of two interval
continuants, with a strictly positive denominator. -/
private theorem canonicalSecondFactor_continuant {ell m : ℕ → ℝ}
    {N : ℕ} (hm : ∀ n, n < N → 0 ≤ m n)
    (hK : ∀ r k, r + k ≤ N → 0 ≤ lowerContinuant ell m r k)
    (n : ℕ) (hn : n < N) :
    ∃ r k, r + k = n ∧ 0 < lowerContinuant ell m r k ∧
      canonicalSecondFactor ell m n * lowerContinuant ell m r k =
        lowerContinuant ell m r (k + 1) := by
  induction n with
  | zero => exact ⟨0, 0, rfl, zero_lt_one, by simp⟩
  | succ n ih =>
      obtain ⟨r, k, hrk, hpos, heq⟩ := ih (by lia)
      have hb : 0 ≤ canonicalSecondFactor ell m n := by
        nlinarith [hK r (k + 1) (by lia)]
      by_cases hz : canonicalSecondFactor ell m n = 0
      · have hcur : lowerContinuant ell m r (k + 1) = 0 := by
          rw [hz, zero_mul] at heq
          exact heq.symm
        have hmzero : m (n + 1) = 0 := by
          have hnext := hK r (k + 2) (by lia)
          rw [lowerContinuant_add_two, hcur, mul_zero, zero_sub, hrk] at hnext
          nlinarith [hm (n + 1) (by lia)]
        refine ⟨n + 1, 0, by lia, zero_lt_one, ?_⟩
        simp only [canonicalSecondFactor_succ, hz, ↓reduceIte, lowerContinuant_zero,
          mul_one, Nat.zero_add, lowerContinuant_one]
      · have hbpos : 0 < canonicalSecondFactor ell m n := lt_of_le_of_ne hb (Ne.symm hz)
        have hcurpos : 0 < lowerContinuant ell m r (k + 1) := by
          rw [← heq]
          exact mul_pos hbpos hpos
        refine ⟨r, k + 1, by lia, hcurpos, ?_⟩
        rw [canonicalSecondFactor_succ, ite_eq_right hz, lowerContinuant_add_two, hrk, ← heq]
        field_simp [hz]

/-- On a finite prefix, all interval inequalities control both pivot signs and
the compatibility condition at every zero pivot that has a following entry. -/
theorem canonicalSecondFactor_nonneg_on_of_continuants {ell m : ℕ → ℝ} {N : ℕ}
    (hm : ∀ n, n < N → 0 ≤ m n)
    (hK : ∀ r k, r + k ≤ N → 0 ≤ lowerContinuant ell m r k) :
    ∀ n, n < N → 0 ≤ canonicalSecondFactor ell m n ∧
      (n + 1 < N → canonicalSecondFactor ell m n = 0 → m (n + 1) = 0) := by
  intro n hn
  obtain ⟨r, k, hrk, hpos, heq⟩ := canonicalSecondFactor_continuant hm hK n hn
  refine ⟨?_, ?_⟩
  · nlinarith [hK r (k + 1) (by lia)]
  · intro hn' hz
    have hcur : lowerContinuant ell m r (k + 1) = 0 := by
      rw [hz, zero_mul] at heq
      exact heq.symm
    have hnext := hK r (k + 2) (by lia)
    rw [lowerContinuant_add_two, hcur, mul_zero, zero_sub, hrk] at hnext
    nlinarith [hm (n + 1) (by lia)]

/-- The finite all-interval criterion, including all zero-pivot restart cases. -/
theorem exists_nonnegativeLowerSplitOn_iff_continuants {ell m : ℕ → ℝ} (N : ℕ)
    (hm : ∀ n, n < N → 0 ≤ m n) :
    (∃ a b, IsNonnegativeLowerSplitOn ell m a b N) ↔
      ∀ r k, r + k ≤ N → 0 ≤ lowerContinuant ell m r k := by
  constructor
  · rintro ⟨a, b, hab⟩ r k hk
    exact hab.lowerContinuant_nonneg r k hk
  · intro hK
    have hb := canonicalSecondFactor_nonneg_on_of_continuants hm hK
    refine ⟨canonicalFirstFactor ell m, canonicalSecondFactor ell m, ?_, ?_⟩
    · intro i hi
      refine ⟨?_, (hb i hi).1, ?_⟩
      · cases i with
        | zero => exact le_refl 0
        | succ i =>
            rw [canonicalFirstFactor_succ]
            split_ifs with hz
            · exact le_refl 0
            · exact div_nonneg (hm (i + 1) hi) (hb i (by lia)).1
      · cases i with
        | zero => simp
        | succ i =>
            rw [canonicalFirstFactor_succ, canonicalSecondFactor_succ]
            split_ifs <;> ring
    · intro i hi
      rw [canonicalFirstFactor_succ]
      by_cases hz : canonicalSecondFactor ell m i = 0
      · simp only [hz, ↓reduceIte, zero_mul, (hb i (by lia)).2 hi hz]
      · simp only [hz, ↓reduceIte, div_mul_cancel₀ _ hz]

/-- Nonnegative interval continuants force the zero-aware canonical construction
to succeed: a zero numerator forces the following second-band entry to vanish. -/
theorem canonicalLowerSplitSucceeds_of_continuants {ell m : ℕ → ℝ}
    (hm : ∀ n, 0 ≤ m n)
    (hK : ∀ r k, 0 ≤ lowerContinuant ell m r k) :
    CanonicalLowerSplitSucceeds ell m := by
  intro n
  have hfinite := canonicalSecondFactor_nonneg_on_of_continuants
    (N := n + 2) (fun i _ => hm i) (fun r k _ => hK r k) n (by lia)
  exact ⟨hfinite.1, hfinite.2 (by lia)⟩

/-- A nonnegative lower split exists exactly when every interval continuant is
nonnegative. No strictly positive lower entries are required. -/
theorem exists_nonnegativeLowerSplit_iff_continuants {ell m : ℕ → ℝ}
    (hm : ∀ n, 0 ≤ m n) :
    (∃ a b, IsNonnegativeLowerSplit ell m a b) ↔
      ∀ r k, 0 ≤ lowerContinuant ell m r k := by
  constructor
  · rintro ⟨a, b, hab⟩ r k
    exact hab.lowerContinuant_nonneg r k
  · intro hK
    exact (canonicalLowerSplitSucceeds_iff hm).mp
      (canonicalLowerSplitSucceeds_of_continuants hm hK)

/-- All leading continuants can vanish while an interior interval is negative.
This is the zero-boundary trap from issue #2102. -/
theorem lowerContinuant_leading_zero_trap :
    let ell : ℕ → ℝ := fun _ => 0
    let m : ℕ → ℝ := fun n => if n = 2 then 1 else 0
    (∀ k, 1 ≤ k → lowerContinuant ell m 0 k = 0) ∧
      lowerContinuant ell m 1 2 = -1 ∧ ¬ CanonicalLowerSplitSucceeds ell m := by
  dsimp only
  refine ⟨?_, by norm_num [lowerContinuant], ?_⟩
  · intro k hk
    induction k using Nat.twoStepInduction with
    | zero => lia
    | one => rfl
    | more k ih ih' =>
        rw [lowerContinuant_add_two]
        cases k with
        | zero => norm_num [lowerContinuant]
        | succ k => rw [ih (by lia)]; ring
  · intro h
    have hK := ((exists_nonnegativeLowerSplit_iff_continuants
      (ell := fun _ => 0) (m := fun n => if n = 2 then 1 else 0)
      (by intro n; split_ifs <;> norm_num)).mp
        ((canonicalLowerSplitSucceeds_iff
          (by intro n; split_ifs <;> norm_num)).mp h)) 1 2
    norm_num [lowerContinuant] at hK

end RealRooted
