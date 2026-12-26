module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import RealRooted.Interlacing.PencilPreserver
public import RealRooted.BalancedArrays.CountInterl

/-!
# Graphical descent `q`-hit polynomials: definitions

For a finite list `D` of shifts and `q : ℝ` put
`P_D(t) = (t; q)_{N+1} ∑_{m ≥ 0} t^m ∏_{a ∈ D} [m + a]_q` with `N = |D|`.
For `S ⊆ {2, …, n}` the shifts are `a_i = i - |S ∩ [1, i]|`, and `A_S = P_{(a_1, …, a_n)}` is the
numerator of the graphical descent `q`-hit series of Li and Zheng (arXiv:2612.10295).
Conjecture 5.1(ii) there asks that `A_S` interlaces `A_{S ∪ {r}}` for every `q > 0`
(RealRooted issue #2969).

We define the numerator as the truncation of the product of power series at degree `N + 1`;
`coe_numerator` shows that nothing is lost, and `numerator_cons` gives the insertion recurrence.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.DescentHit

/-- The `q`-Pochhammer polynomial `(t; q)_k = ∏_{j < k} (1 - q^j t)`. -/
def qPochhammer (q : ℝ) (k : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range k, (1 - C (q ^ j) * X)

/-- The hit series `∑_{m ≥ 0} t^m ∏_{a ∈ D} [m + a]_q`, with `[k]_q = ∑_{i < k} q^i`. -/
def hitSeries (q : ℝ) (D : List ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (D.map fun a => ∑ i ∈ Finset.range (m + a), q ^ i).prod

/-- The numerator `P_D = (t; q)_{|D|+1} · hitSeries q D`, truncated below degree `|D| + 1`. -/
def numerator (q : ℝ) (D : List ℕ) : ℝ[X] :=
  PowerSeries.trunc (D.length + 1) ((qPochhammer q (D.length + 1) : PowerSeries ℝ) * hitSeries q D)

/-- The shifts `a_i = i - |S ∩ [1, i]|` for `i = 1, …, n`. -/
def shifts (n : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range n).map fun i => i + 1 - (S.filter (· ≤ i + 1)).card

/-- The graphical descent `q`-hit numerator `A_S` of Li and Zheng. -/
def descentNumerator (n : ℕ) (S : Finset ℕ) (q : ℝ) : ℝ[X] :=
  numerator q (shifts n S)

/-- Inserting a shift `h` into a list of new length `N` acts on numerators by this operator. -/
def insertPoly (q : ℝ) (N h : ℕ) (P : ℝ[X]) : ℝ[X] :=
  if q = 1 then (C (h : ℝ) * (1 - X) + C (N : ℝ) * X) * P + X * (1 - X) * derivative P
  else C (q - 1)⁻¹ * (C (q ^ h) * (1 - X) * P.comp (C q * X) - (1 - C (q ^ N) * X) * P)

/-- Lower every shift from position `k` on by one. -/
def lowerFrom (k : ℕ) (a : List ℕ) : List ℕ :=
  a.take k ++ (a.drop k).map (· - 1)

/-- The induction invariant: simple negative roots and, for `q > 1`, roots separated by the
factor `q` (strict interlacing of `P` with `P(q t)` and no common root). -/
def RootInv (q : ℝ) (P : ℝ[X]) : Prop :=
  IsNegativeSimple P ∧ (1 < q →
    StrictInterl P (P.comp (C q * X)) ∧ ∀ x, P.IsRoot x → ¬ (P.comp (C q * X)).IsRoot x)

/-- The number of roots of `f`, with multiplicity, at or above `x`. -/
def rootCountGe (f : ℝ[X]) (x : ℝ) : ℕ :=
  (f.roots.filter (x ≤ ·)).card

/-- The roots of `g` lie strictly to the left of those of `f` in the counting sense on the
negative axis: at every threshold `x < 0`, `g` has at least as many roots strictly above `x`
as `f` has at or above `x`. -/
def StrictRootShift (f g : ℝ[X]) : Prop :=
  ∀ x < 0, rootCountGe f x ≤ BalancedArrays.rootCount g x

end RealRooted.DescentHit
