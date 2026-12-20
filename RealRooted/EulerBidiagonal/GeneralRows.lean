module

import RealRooted.EulerBidiagonal.PairTheorem
import RealRooted.EulerBidiagonal.PairStep
public import RealRooted.EulerBidiagonal.QuadraticEulerStep

/-!
# Rows of the general Euler recurrence

`generalRows κ a b u v n` is `P n` for `P 0 = 1`, `P (n + 1) = generalStep κ a b u v (P n)`.
If `κ, a, b > 0`, `u + v k > 0` for all `k`, and the comparison defect is negative on `(-∞, 0]`
(for instance `2 u ≥ (a + b + 1) v`), then every row is negative-simple of degree `n` and
consecutive rows strictly interlace without common roots.  This covers A156289
(`κ = a = b = 1`, `u = 3`, `v = 2`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.EulerBidiagonal

/-- The rows `P 0 = 1`, `P (n + 1) = generalStep κ a b u v (P n)`. -/
def generalRows (κ a b u v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => generalStep κ a b u v (generalRows κ a b u v n)

/-- `1 ≪ p` strictly for a polynomial `p` that splits and has degree one. -/
theorem strictInterl_one_of_natDegree_eq_one {p : ℝ[X]} (hp : p ≠ 0) (hps : p.Splits)
    (hdeg : p.natDegree = 1) : StrictInterl (1 : ℝ[X]) p :=
  StrictInterl.of_degree_zero_right_of_degree_one one_ne_zero Splits.one hp hps (by simp) hdeg

/-- Every row is negative-simple of degree `n`, and consecutive rows strictly interlace with no
common root. -/
theorem generalRows_spec (κ a b u v : ℝ) (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b)
    (hell : ∀ k : ℕ, 0 < u + v * k) (hQ : ∀ t ≤ 0, comparisonDefect κ a b u v t < 0) :
    ∀ n : ℕ, IsNegativeSimple (generalRows κ a b u v n) ∧
      (generalRows κ a b u v n).natDegree = n ∧
      StrictInterl (generalRows κ a b u v n) (generalRows κ a b u v (n + 1)) ∧
      ∀ r, ¬ ((generalRows κ a b u v n).IsRoot r ∧ (generalRows κ a b u v (n + 1)).IsRoot r) := by
  have hrow : ∀ n, IsNegativeSimple (generalRows κ a b u v n) ∧
      (generalRows κ a b u v n).natDegree = n := fun n => by
    induction n with
    | zero => exact ⟨isNegativeSimple_one, by simp [generalRows]⟩
    | succ n ih =>
      exact isNegativeSimple_generalStep_of_natDegree κ a b u v _ n ih.1 ih.2 hκ ha hb
        (fun k _ => hell k) hQ
  refine fun n => ⟨(hrow n).1, (hrow n).2, ?_⟩
  induction n with
  | zero =>
    exact ⟨strictInterl_one_of_natDegree_eq_one (hrow 1).1.1 (hrow 1).1.2.1 (hrow 1).2,
      fun r hr => by simpa [generalRows] using hr.1⟩
  | succ n ih =>
    have h := strictInterl_generalStep_of_strictInterl κ a b u v _ _ n (hrow n).1
      (hrow (n + 1)).1 (hrow n).2 (hrow (n + 1)).2 ih.1 (fun s hs hs' => ih.2 s ⟨hs, hs'⟩)
      hκ ha hb (fun k _ => hell k) hQ
    exact ⟨h.1, fun r hr => h.2 r hr.1 hr.2⟩

/-- Consecutive rows strictly interlace and have no common root. -/
theorem strictInterl_generalRows (κ a b u v : ℝ) (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b)
    (hell : ∀ k : ℕ, 0 < u + v * k) (hQ : ∀ t ≤ 0, comparisonDefect κ a b u v t < 0) (n : ℕ) :
    StrictInterl (generalRows κ a b u v n) (generalRows κ a b u v (n + 1)) ∧
      ∀ r, ¬ ((generalRows κ a b u v n).IsRoot r ∧ (generalRows κ a b u v (n + 1)).IsRoot r) :=
  ⟨(generalRows_spec κ a b u v hκ ha hb hell hQ n).2.2.1,
    (generalRows_spec κ a b u v hκ ha hb hell hQ n).2.2.2⟩

/-- Every row is negative-simple of degree `n`. -/
theorem isNegativeSimple_generalRows (κ a b u v : ℝ) (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b)
    (hell : ∀ k : ℕ, 0 < u + v * k) (hQ : ∀ t ≤ 0, comparisonDefect κ a b u v t < 0) (n : ℕ) :
    IsNegativeSimple (generalRows κ a b u v n) ∧ (generalRows κ a b u v n).natDegree = n :=
  ⟨(generalRows_spec κ a b u v hκ ha hb hell hQ n).1,
    (generalRows_spec κ a b u v hκ ha hb hell hQ n).2.1⟩

end RealRooted.EulerBidiagonal
