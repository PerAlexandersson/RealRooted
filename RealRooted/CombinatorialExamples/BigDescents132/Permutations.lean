/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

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

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Pattern avoidance and big-descents enumerators

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Finset _root_.Polynomial

/-! ### 1. Big Descents, Pattern Avoidance & Reverse-Complement Involution (`[ERZ26]` §1) -/

/-- Number of big descents `bdes(π) = |{ k ∈ [n-1] : π(k) > π(k+1) + 1 }|` of a permutation
    `π ∈ 𝔖_n` (`[ERZ26]` §1, 0-indexed on `Fin n`). -/
def bdes : ∀ {n : ℕ}, Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | _ + 1, π =>
    (Finset.univ.filter fun k : Fin _ => (π k.succ).val + 1 < (π k.castSucc).val).card

/-- `π ∈ 𝔖_n` contains an occurrence of pattern `σ ∈ 𝔖_m` iff there exists a strictly increasing
    subsequence of indices `f : Fin m → Fin n` whose values under `π` have the exact same relative
    order as `σ` (`[ERZ26]` §1). -/
def ContainsPat {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j : Fin m, (σ i < σ j ↔ π (f i) < π (f j))

/-- `π ∈ 𝔖_n` avoids pattern `σ ∈ 𝔖_m` iff it contains no occurrence of `σ`. -/
def AvoidsPat {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsPat σ π

/-- `π ∈ 𝔖_n` avoids a finite pattern set `pats ⊆ 𝔖_m` iff it avoids every `σ ∈ pats`. -/
def AvoidsSet {m n : ℕ} (pats : Finset (Equiv.Perm (Fin m))) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ ∈ pats, AvoidsPat σ π

/-- The set `𝔖_n(pats)` of all permutations in `𝔖_n` avoiding every pattern in `pats`. -/
noncomputable def avoidingPerms {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (AvoidsSet pats) (Classical.decPred _) Finset.univ

/-- Big-descent distribution polynomial `B_n(t; pats) = ∑_{π ∈ 𝔖_n(pats)} t^{bdes(π)}` (`[ERZ26]`
§1). -/
noncomputable def bigDescentPoly {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    Polynomial ℝ :=
  ∑ π ∈ avoidingPerms n pats, Polynomial.X ^ (bdes π)

/-- Reverse-complement involution `rc(π)_k = n + 1 - π_{n+1-k}` on `𝔖_n` (`[ERZ26]` §1). -/
def revComp {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * π * Fin.revPerm

/-! ### 2. The Six Length-3 Patterns in `𝔖_3` (`[ERZ26]` Table 1) -/

/-- Pattern `123` (`[0, 1, 2]` on `Fin 3`). -/
def pat123 : Equiv.Perm (Fin 3) := 1

/-- Pattern `132` (`[0, 2, 1]` on `Fin 3`). -/
def pat132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Pattern `213` (`[1, 0, 2]` on `Fin 3`, reverse-complement of `132`). -/
def pat213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Pattern `231` (`[1, 2, 0]` on `Fin 3`). -/
def pat231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Pattern `312` (`[2, 0, 1]` on `Fin 3`, reverse-complement of `231`). -/
def pat312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- Pattern `321` (`[2, 1, 0]` on `Fin 3`). -/
def pat321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-! ### 3. Explicit Formulas for Companion Classes & Degree Function -/

/-- Exact degree `d_n = ⌊(2n - 2)/3⌋` of `B_n(t; 132)` for `n ≥ 1` (`0` for `n = 0`). -/
def deg132 (n : ℕ) : ℕ :=
  (2 * n - 2) / 3

end RealRooted.BigDescents132.Lee
