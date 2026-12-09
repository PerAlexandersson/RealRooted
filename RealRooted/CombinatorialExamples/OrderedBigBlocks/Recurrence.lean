/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import RealRooted.Wronskian.CauchyBinet
import RealRooted.Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Ordered big-block recurrence and Wronskian identity

The last-letter recurrence and its universal Wronskian cancellation, adapted
from Khaled Abdelli's MIT-licensed `OrderedBigBlockJ2.lean`, commit
`e0d06ccdb45de4c48173829b2ef56ec60764741e`:
https://github.com/1khvled/ordered-big-blocks.
The argument follows Sections 2--3 of `docs/proof_j2_full.md`, version 1.1.0,
DOI 10.5281/zenodo.24835198. Root-location arguments are in `RootProperties`.
-/

@[expose] public section

open scoped BigOperators
open Finset Polynomial

namespace RealRooted.OrderedBigBlocks

/-- Polynomial Wronskian `W(g, f) = g' * f - g * f'`. -/
private noncomputable def W (g f : Polynomial ℝ) : Polynomial ℝ := wronskian f g

@[simp] private lemma W_self (f : Polynomial ℝ) : W f f = 0 :=
  Polynomial.wronskian_self_eq_zero f
private lemma W_skew (f g : ℝ[X]) : W f g = -W g f :=
  (Polynomial.wronskian_neg_eq f g).symm
private lemma W_add_left (f₁ f₂ g : ℝ[X]) : W (f₁ + f₂) g = W f₁ g + W f₂ g :=
  Polynomial.wronskian_add_right g f₁ f₂
private lemma W_add_right (f g₁ g₂ : ℝ[X]) : W f (g₁ + g₂) = W f g₁ + W f g₂ :=
  Polynomial.wronskian_add_left g₁ g₂ f
private lemma W_C_mul_left (c : ℝ) (f g : ℝ[X]) : W (C c * f) g = C c * W f g :=
  Polynomial.wronskian_C_mul_right c g f
private lemma W_C_mul_right (c : ℝ) (f g : ℝ[X]) : W f (C c * g) = C c * W f g :=
  Polynomial.wronskian_C_mul_left c g f
private lemma W_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (g : ℝ[X]) :
    W (∑ i ∈ s, f i) g = ∑ i ∈ s, W (f i) g :=
  Polynomial.wronskian_sum_right s g f
private lemma W_sum_right {ι : Type*} (s : Finset ι) (f : ℝ[X]) (g : ι → ℝ[X]) :
    W f (∑ i ∈ s, g i) = ∑ i ∈ s, W f (g i) :=
  Polynomial.wronskian_sum_left s g f
private lemma W_X_mul_self (f : ℝ[X]) : W (X * f) f = f ^ 2 :=
  Polynomial.wronskian_X_mul_right f
/-- Antisymmetrization of a bilinear Wronskian double sum over `s × s`. -/
private lemma double_sum_W_antisym (s : Finset ℕ) (c : ℕ → ℕ → ℝ) (f : ℕ → Polynomial ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, C (c a b) * W (f a) (f b) =
      ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2),
        C (c p.1 p.2 - c p.2 p.1) * W (f p.1) (f p.2) := by
  rw [← Finset.sum_product']
  set S : Finset (ℕ × ℕ) := s ×ˢ s
  set g : ℕ × ℕ → Polynomial ℝ := fun p => C (c p.1 p.2) * W (f p.1) (f p.2)
  have hsplit1 : ∑ p ∈ S, g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), g p +
        ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2), g p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2) g).symm
  rw [hsplit1]
  have hsplit2 : ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2), g p =
      ∑ p ∈ S.filter (fun p => p.2 < p.1), g p +
        ∑ p ∈ S.filter (fun p => p.1 = p.2), g p := by
    rw [← Finset.sum_union]
    · congr 1; ext p; simp only [mem_filter, mem_union]; constructor
      · intro ⟨hp, hnot⟩
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact absurd hlt hnot
        · exact Or.inr ⟨hp, heq⟩
        · exact Or.inl ⟨hp, hgt⟩
      · rintro (⟨hp, hgt⟩ | ⟨hp, heq⟩) <;> exact ⟨hp, by lia⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_filter] at h1 h2; lia
  have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), g p = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [mem_filter] at hp; simp [g, hp.2]
  have hswap : ∑ p ∈ S.filter (fun p => p.2 < p.1), g p =
      ∑ p ∈ S.filter (fun p => p.1 < p.2), -(C (c p.2 p.1) * W (f p.1) (f p.2)) := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [S, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro p _; dsimp only [g]; rw [W_skew (f p.1) (f p.2), mul_neg]
  rw [hsplit2, hdiag, add_zero, hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  dsimp only [g]; rw [map_sub, sub_mul]; ring

/-- Mutually defined `(O_n, fun k => qTilde_{n, k})` for `j = 2` (Proposition 2.1). -/
noncomputable def refinementState : ℕ → Polynomial ℝ × (ℕ → Polynomial ℝ)
  | 0 => (1, fun _ => 0)
  | 1 => (1, fun k => if k = 1 then 1 else 0)
  | n + 2 =>
      let prev := refinementState (n + 1)
      let qt : ℕ → Polynomial ℝ := fun k =>
        if 1 ≤ k ∧ k ≤ n + 2 then prev.1 + ∑ j ∈ Ico 1 k, prev.2 j else 0
      let O_next : Polynomial ℝ :=
        C ((n + 2 : ℕ) : ℝ) * prev.1 + X * ∑ j ∈ Ico 1 (n + 2), C ((n + 2 - j : ℕ) : ℝ) * prev.2 j
      (O_next, qt)

/-- The `j = 2` ordered big-block polynomial `O_n(t) = O_{n,2}(1, t)`. -/
noncomputable def polynomial (n : ℕ) : Polynomial ℝ := (refinementState n).1

/-- The refined polynomial `qTilde_{n, k}(t)` for `1 ≤ k ≤ n`. -/
noncomputable def refined (n k : ℕ) : Polynomial ℝ := (refinementState n).2 k

/-- `q_{n, k}(t) = t * qTilde_{n, k}(t)`. -/
noncomputable def markedRefined (n k : ℕ) : Polynomial ℝ := X * refined n k

/-- The rank-one row is constant. -/
lemma polynomial_one : polynomial 1 = 1 := rfl
/-- The rank-one last-letter entry is constant. -/
lemma refined_one_one : refined 1 1 = 1 := by simp [refined, refinementState]

/-- The normalized last-letter recurrence. -/
lemma refined_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    refined (n + 1) k = polynomial n + ∑ j ∈ Ico 1 k, refined n j := by
  cases n with
  | zero => lia
  | succ m =>
    simp only [refined, polynomial, refinementState]
    simp only [hk1, hkn, and_self, ↓reduceIte]

/-- The marked last-letter recurrence. -/
lemma markedRefined_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    markedRefined (n + 1) k = X * polynomial n + ∑ j ∈ Ico 1 k, markedRefined n j := by
  unfold markedRefined; rw [refined_succ n k hn hk1 hkn, mul_add, Finset.mul_sum]

/-- The row recurrence in terms of marked refinements. -/
lemma polynomial_succ (n : ℕ) (hn : 1 ≤ n) :
    polynomial (n + 1) = C ((n + 1 : ℕ) : ℝ) * polynomial n +
      ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * markedRefined n j := by
  cases n with
  | zero => lia
  | succ m =>
    simp only [polynomial, markedRefined, refined, refinementState]
    rw [Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro j _; ring

/-- The first refinement of a successor row is the preceding row. -/
lemma refined_succ_one (n : ℕ) (hn : 1 ≤ n) : refined (n + 1) 1 = polynomial n := by
  rw [refined_succ n 1 hn le_rfl (by lia)]; simp

/-- Consecutive last-letter entries differ by the previous refinement. -/
lemma refined_succ_succ (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    refined (n + 1) (k + 1) = refined (n + 1) k + refined n k := by
  rw [refined_succ n (k + 1) hn (by lia) (by lia), refined_succ n k hn hk1 (by lia),
    Finset.sum_Ico_succ_top hk1, add_assoc]

/-- The initial row is the empty ordered partition. -/
@[simp] theorem polynomial_zero : polynomial 0 = 1 := rfl

/-- The arithmetic progression on an interval, including an empty tail. -/
private lemma sum_Ico_one_id_tail (n a : ℕ) (ha : a ≤ n) :
    ∑ j ∈ Ico (a + 1) (n + 1), (j : ℝ) = ((n : ℝ) - a) * ((n : ℝ) + a + 1) / 2 := by
  induction n with
  | zero => rw [show a = 0 by lia]; simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ico_succ_top (by lia : a + 1 ≤ m + 1), ih ham]; push_cast; ring
    · rw [show a = m + 1 by lia]; simp

private lemma sum_Ico_one_id (n : ℕ) :
    ∑ j ∈ Ico 1 (n + 1), (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  simpa only [Nat.zero_add, Nat.cast_zero, sub_zero, add_zero] using
    sum_Ico_one_id_tail n 0 (Nat.zero_le n)

/-- The reversed arithmetic progression follows from the same interval sum. -/
private lemma sum_Ico_one_rev_tail (n a : ℕ) (ha : a ≤ n) :
    ∑ k ∈ Ico (a + 1) (n + 1), ((n + 2 - k : ℕ) : ℝ) =
      ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
  have hterm : ∀ k ∈ Ico (a + 1) (n + 1),
      ((n + 2 - k : ℕ) : ℝ) = (n : ℝ) + 2 - k := by
    intro k hk
    rw [Nat.cast_sub (by have := (mem_Ico.mp hk).2; lia)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
    Nat.card_Ico, Nat.add_sub_add_right, nsmul_eq_mul, Nat.cast_sub ha,
    sum_Ico_one_id_tail n a ha]
  ring

private lemma sum_Ico_one_rev (n : ℕ) :
    ∑ k ∈ Ico 1 (n + 1), ((n + 2 - k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 3) / 2 := by
  simpa only [Nat.zero_add, Nat.cast_zero, sub_zero] using
    sum_Ico_one_rev_tail n 0 (Nat.zero_le n)

/-- Weighted triangular exchange is Mathlib's interval-sum commutation. -/
private lemma sum_Ico_one_weighted {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (c : ℕ → ℝ) (f : ℕ → M) :
    ∑ i ∈ Ico 1 k, c i • ∑ a ∈ Ico 1 i, f a =
      ∑ a ∈ Ico 1 (k - 1), (∑ i ∈ Ico (a + 1) k, c i) • f a := by
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_Ico_Ico_comm']
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [Finset.sum_Ico_succ_top (by lia : 1 ≤ k + 1)]
    simp only [Nat.add_sub_cancel, Ico_self, sum_empty, add_zero, Finset.sum_smul]

/-- wronskian expand next. -/
private lemma wronskian_expand_next (n : ℕ) (hn : 2 ≤ n) :
    W (markedRefined (n + 1) (n + 1)) (polynomial (n + 1)) =
          C ((n + 1 : ℕ) : ℝ) * (polynomial n) ^ 2
          + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j)
          + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)
          + (∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)
            - ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
                C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2)) := by
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  rw [markedRefined_succ n (n + 1) (by lia) (by lia) le_rfl, polynomial_succ n (by lia)]
  simp only [W_add_left, W_add_right, W_C_mul_right, W_sum_left, W_sum_right, W_X_mul_self]
  have hsplit_n1 :
      C ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Ico 1 (n + 1), W (markedRefined n k) (polynomial n) =
      (∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n))
        + ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k) (polynomial
            n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; lia
    rw [← add_mul, ← map_add]
    congr 2
    rw [Nat.cast_sub hk1, Nat.cast_sub (by lia : k ≤ n + 2)]
    push_cast; ring
  have hqq :
      ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) *
          (W (X * polynomial n) (markedRefined n j) + ∑ i ∈ Ico 1 (n + 1), W (markedRefined
              n i) (markedRefined n j)) =
      (∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j))
        - ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
            C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2) := by
    simp only [mul_add, Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    have h1 :
        ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * ∑ i ∈ Ico 1 (n + 1), W (markedRefined
            n i) (markedRefined n j) =
        ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
          C (((n + 1 - p.2 : ℕ) : ℝ) - ((n + 1 - p.1 : ℕ) : ℝ)) * W (markedRefined n p.1)
              (markedRefined n p.2) := by
      rw [← double_sum_W_antisym (Ico 1 (n + 1)) (fun _ j => ((n + 1 - j : ℕ) : ℝ))
          (markedRefined n),
        Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    rw [h1]
    apply Finset.sum_congr rfl; intro p hp
    simp only [mem_filter, mem_product, mem_Ico] at hp
    rw [Nat.cast_sub (by lia : p.2 ≤ n + 1), Nat.cast_sub (by lia : p.1 ≤ n + 1)]
    rw [← neg_mul, ← map_neg]; congr 2; push_cast; ring
  linear_combination hsplit_n1 + hqq

/-- marked weighted sum. -/
private lemma marked_weighted_sum (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let α := fun a : ℕ => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
    ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * markedRefined n k =
          C ((n : ℝ) * ((n : ℝ) + 3) / 2) * tO1 + ∑ a ∈ Ico 1 n, C (α a) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hterm : ∀ k ∈ Ico 1 (n + 1),
      C ((n + 2 - k : ℕ) : ℝ) * markedRefined n k =
        C ((n + 2 - k : ℕ) : ℝ) * tO1 + ((n + 2 - k : ℕ) : ℝ) • ∑ a ∈ Ico 1 k, q a := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := by have := (Finset.mem_Ico.mp hk).2; lia
    have hqk := markedRefined_succ (n - 1) k (by lia) hk1 (by lia)
    rw [show n - 1 + 1 = n by lia] at hqk
    rw [hqk, mul_add, Polynomial.smul_eq_C_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
    sum_Ico_one_rev n,
    sum_Ico_one_weighted (n + 1) (fun k => ((n + 2 - k : ℕ) : ℝ)) q]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [sum_Ico_one_rev_tail n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]

/-- row expand previous. -/
private lemma row_expand_previous (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let q := markedRefined (n - 1)
    let β := fun a : ℕ => (n : ℝ) - a
    polynomial n = C (n : ℝ) * O1 + ∑ a ∈ Ico 1 n, C (β a) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have h := polynomial_succ (n - 1) (by lia)
  rw [show n - 1 + 1 = n by lia] at h
  rw [h]; congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]

/-- marked sum. -/
private lemma marked_sum (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let β := fun a : ℕ => (n : ℝ) - a
    ∑ i ∈ Ico 1 (n + 1), markedRefined n i =
        C (n : ℝ) * tO1 + ∑ a ∈ Ico 1 n, C (β a) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hterm : ∀ i ∈ Ico 1 (n + 1), markedRefined n i = tO1 + (1 : ℝ) • ∑ a ∈ Ico 1 i, q a := by
    intro i hi
    have hqi := markedRefined_succ (n - 1) i (by lia) (Finset.mem_Ico.mp hi).1
      (by have := (Finset.mem_Ico.mp hi).2; lia)
    rw [show n - 1 + 1 = n by lia] at hqi; rw [hqi, one_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    show n + 1 - 1 = n by lia, nsmul_eq_mul,
    sum_Ico_one_weighted (n + 1) (fun _ => (1 : ℝ)) q]
  simp only [Nat.add_sub_cancel, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Polynomial.C_eq_natCast]
  congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [show n + 1 - (a + 1) = n - a by lia, Polynomial.smul_eq_C_mul,
    Nat.cast_sub (Finset.mem_Ico.mp ha).2.le]

/-- marked indexed sum. -/
private lemma marked_indexed_sum (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    ∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * markedRefined n j =
        C ((n : ℝ) * ((n : ℝ) + 1) / 2) * tO1
          + ∑ a ∈ Ico 1 n, C (((n : ℝ) - a) * ((n : ℝ) + a + 1) / 2) * q a := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hterm : ∀ j ∈ Ico 1 (n + 1),
      C (j : ℝ) * markedRefined n j = C (j : ℝ) * tO1 + (j : ℝ) • ∑ a ∈ Ico 1 j, q a := by
    intro j hj
    have hqj := markedRefined_succ (n - 1) j (by lia) (Finset.mem_Ico.mp hj).1
      (by have := (Finset.mem_Ico.mp hj).2; lia)
    rw [show n - 1 + 1 = n by lia] at hqj; rw [hqj, mul_add, Polynomial.smul_eq_C_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
    sum_Ico_one_id n, sum_Ico_one_weighted (n + 1) (fun j => (j : ℝ)) q]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl; intro a ha
  rw [sum_Ico_one_id_tail n a (Finset.mem_Ico.mp ha).2.le, Polynomial.smul_eq_C_mul]

/-- wronskian expand weighted. -/
private lemma wronskian_expand_weighted (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let α := fun a : ℕ => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
    let β := fun a : ℕ => (n : ℝ) - a
    ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k) (polynomial n) =
          C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * O1 ^ 2
          + ∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1
          + ∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a)
          + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
              C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  have hQ1 := marked_weighted_sum n hn
  have hOn := row_expand_previous n hn
  have hcomb : ∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * W (markedRefined n k)
      (polynomial n) =
      W (∑ k ∈ Ico 1 (n + 1), C ((n + 2 - k : ℕ) : ℝ) * markedRefined n k) (polynomial n) := by
    rw [W_sum_left]; apply Finset.sum_congr rfl; intro k _; rw [W_C_mul_left]
  rw [hcomb, hQ1, hOn]
  simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right]
  have htO1_self : W tO1 O1 = O1 ^ 2 := W_X_mul_self O1
  rw [htO1_self]
  have h1 : C (n : ℝ) * (C ((n : ℝ) * ((n : ℝ) + 3) / 2) * O1 ^ 2) =
      C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * O1 ^ 2 := by
    rw [← mul_assoc, ← map_mul]; congr 2; ring
  have h2 : C (n : ℝ) * ∑ a ∈ Ico 1 n, C (α a) * W (q a) O1 =
      ∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [← mul_assoc, ← map_mul]
  have h3 : ∑ b ∈ Ico 1 n, C (β b) * (C ((n : ℝ) * ((n : ℝ) + 3) / 2) * W tO1 (q b) +
        ∑ a ∈ Ico 1 n, C (α a) * W (q a) (q b)) =
      (∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a))
        + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
            C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro a _; rw [← mul_assoc, ← map_mul]; congr 2; ring
    · rw [← double_sum_W_antisym (Ico 1 n) (fun a b => α a * β b) q, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
  linear_combination h1 + h2 + h3

/-- wronskian expand pairs. -/
private lemma wronskian_expand_pairs (n : ℕ) (hn : 2 ≤ n) :
    let O1 := polynomial (n - 1)
    let tO1 := X * O1
    let q := markedRefined (n - 1)
    let α := fun a : ℕ => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
    let β := fun a : ℕ => (n : ℝ) - a
    ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
          C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2) =
        ∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a)
        + ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
            C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
  dsimp only
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  -- Rewrite using `W(q_{n, i}, q_{n, j}) = W(tO1 + ∑_{a<i} q a, tO1 + ∑_{b<j} q b)`
  have htrick :
      ∑ p ∈ (Ico 1 (n + 1) ×ˢ Ico 1 (n + 1)).filter (fun p => p.1 < p.2),
        C ((p.2 : ℝ) - p.1) * W (markedRefined n p.1) (markedRefined n p.2) =
      W (∑ i ∈ Ico 1 (n + 1), markedRefined n i) (∑ j ∈ Ico 1 (n + 1), C (j : ℝ) *
          markedRefined n j) := by
    rw [W_sum_left]
    have h1 : ∑ i ∈ Ico 1 (n + 1), W (markedRefined n i) (∑ j ∈ Ico 1 (n + 1), C (j : ℝ) *
        markedRefined n j) =
        ∑ i ∈ Ico 1 (n + 1), ∑ j ∈ Ico 1 (n + 1), C (j : ℝ) * W (markedRefined n i)
            (markedRefined n j) := by
      apply Finset.sum_congr rfl; intro i _
      rw [W_sum_right]; apply Finset.sum_congr rfl; intro j _; rw [W_C_mul_right]
    rw [h1, double_sum_W_antisym (Ico 1 (n + 1)) (fun _ j => (j : ℝ)) (markedRefined n)]
  rw [htrick]
  -- Expand `∑_{i=1}^n q_{n, i}` and `∑_{j=1}^n j * q_{n, j}` to level `n - 1`!
  have hS0 := marked_sum n hn
  have hS1 := marked_indexed_sum n hn
  rw [hS0, hS1]
  simp only [W_add_left, W_add_right, W_C_mul_left, W_C_mul_right, W_sum_left, W_sum_right,
    W_self, mul_zero, zero_add]
  have htO1_q :
      (∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) * (C (n : ℝ) * W tO1 (q b)))
        + C ((n : ℝ) * ((n : ℝ) + 1) / 2) * (∑ a ∈ Ico 1 n, C (β a) * W (q a) tO1) =
      ∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [W_skew (q a) tO1]
    simp only [mul_neg, ← mul_assoc, ← map_mul, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    dsimp only [β]; congr 2; ring
  have hqq2 :
      ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
        (∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b)) =
      ∑ p ∈ (Ico 1 n ×ˢ Ico 1 n).filter (fun p => p.1 < p.2),
        C (α p.1 * β p.2 - α p.2 * β p.1) * W (q p.1) (q p.2) := by
    have hcomm :
        ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
          ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b) =
        ∑ b ∈ Ico 1 n, ∑ a ∈ Ico 1 n,
          C (β a * (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2)) * W (q a) (q b) := by
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    rw [hcomm, Finset.sum_comm, double_sum_W_antisym]
    apply Finset.sum_congr rfl; intro p _
    dsimp only [α, β]; congr 2; ring
  have hdist :
      ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
        (C (n : ℝ) * W tO1 (q b) + ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b)) =
      (∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) * (C (n : ℝ) * W tO1 (q b)))
        + ∑ b ∈ Ico 1 n, C (((n : ℝ) - b) * ((n : ℝ) + b + 1) / 2) *
            ∑ a ∈ Ico 1 n, C (β a) * W (q a) (q b) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hdist]
  linear_combination htO1_q + hqq2

private theorem lemma_3_1_universal_wronskian (n : ℕ) (hn : 2 ≤ n) :
    W (markedRefined (n + 1) (n + 1)) (polynomial (n + 1)) =
      C ((n + 1 : ℕ) : ℝ) * (polynomial n) ^ 2
      + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * W (X * polynomial n) (markedRefined n j)
      + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * W (markedRefined n k) (polynomial n)
      + C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (polynomial (n - 1)) ^ 2
      + ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
          (W (markedRefined (n - 1) a) (polynomial (n - 1)) + W (X * polynomial (n - 1))
              (markedRefined (n - 1) a)) := by
  set O1 := polynomial (n - 1)
  set tO1 := X * O1
  set q : ℕ → Polynomial ℝ := markedRefined (n - 1)
  set α : ℕ → ℝ := fun a => ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2
  set β : ℕ → ℝ := fun a => (n : ℝ) - a
  -- Step A: Expand `W(q_{n+1, n+1}, O_{n+1})` to level `n`
  have hstepA := wronskian_expand_next n hn
  -- Step B: Expand the two sums in `Δ_n` to level `n - 1`
  have hFirst := wronskian_expand_weighted n hn
  -- Expand the second sum `∑_{1 ≤ i < j ≤ n} (j - i) W(q_{n, i}, q_{n, j})` to level `n - 1`
  have hSecond := wronskian_expand_pairs n hn
  rw [hstepA, hFirst, hSecond]
  have hcombine :
      (∑ a ∈ Ico 1 n, C ((n : ℝ) * α a) * W (q a) O1)
        + (∑ a ∈ Ico 1 n, C (((n : ℝ) * ((n : ℝ) + 3) / 2) * β a) * W tO1 (q a))
        - (∑ a ∈ Ico 1 n, C ((a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2) * W tO1 (q a)) =
      ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
        (W (q a) O1 + W tO1 (q a)) := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← sub_mul, ← map_sub]
    have hc1 : (n : ℝ) * α a = (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      dsimp only [α]; ring
    have hc2 : ((n : ℝ) * ((n : ℝ) + 3) / 2) * β a - (a : ℝ) * (n : ℝ) * ((n : ℝ) - a) / 2 =
        (n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2 := by
      dsimp only [β]; ring
    rw [hc1, hc2, ← mul_add]
  linear_combination hcombine

/-- The universal Wronskian cancellation in the standard polynomial convention.
This identity is purely algebraic and does not assume any root properties. -/
theorem wronskian_polynomial_markedRefined_last (n : ℕ) (hn : 2 ≤ n) :
    wronskian (polynomial (n + 1)) (markedRefined (n + 1) (n + 1)) =
      C ((n + 1 : ℕ) : ℝ) * (polynomial n) ^ 2
      + ∑ j ∈ Ico 1 (n + 1), C ((n + 1 - j : ℕ) : ℝ) * wronskian (markedRefined n j) (X *
        polynomial n)
      + ∑ k ∈ Ico 1 (n + 1), C ((k - 1 : ℕ) : ℝ) * wronskian (polynomial n) (markedRefined n k)
      + C ((n : ℝ) ^ 2 * ((n : ℝ) + 3) / 2) * (polynomial (n - 1)) ^ 2
      + ∑ a ∈ Ico 1 n, C ((n : ℝ) * ((n : ℝ) - a) * ((n : ℝ) - a + 3) / 2) *
          (wronskian (polynomial (n - 1)) (markedRefined (n - 1) a) + wronskian (markedRefined (n
            - 1) a) (X * polynomial (n - 1))) := by
  simpa only [W] using lemma_3_1_universal_wronskian n hn

end RealRooted.OrderedBigBlocks
