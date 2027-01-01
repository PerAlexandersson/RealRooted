/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import RealRooted.AllCombo
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.Multiplicity
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.Wronskian.Converse
import RealRooted.Wronskian.WeakForward

/-!
# Interlacing is closed under coefficientwise limits

Let `p q : ι → ℝ[X]` be families of uniformly bounded degree converging coefficientwise along a
nontrivial filter `l` to `f` and `g`.

* `splits_of_tendsto_coeff`: if `p i` eventually splits, then `f` splits.
* `allComboRealRooted_of_tendsto_coeff`: `AllComboRealRooted` passes to the limit.
* `strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff`: if eventually `p i ≪ q i` with
  positive leading coefficients, `f` and `g` have positive leading coefficients and
  `deg g - deg f ∈ {0, 1}`, then `f ≪ g`.
* `strictInterl_of_tendsto_coeff`: the same with eventually nonnegative coefficients of `p i`
  and `q i` and nonzero limits instead of the leading-coefficient hypotheses.

The splitting half is `Polynomial.splits_of_tendsto_coeff` from
`RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real`.  For the interlacing half,
`AllComboRealRooted f g` and the converse of Hermite–Kakeya–Obreschkoff give one of the two orders,
hence the multiplicity bound; the Wronskian `W(f, g)` is a limit of nonnegative Wronskians, so the
Wronskian converse fixes the order `f ≪ g`.
-/

public section

open Filter Topology Polynomial

noncomputable section

namespace RealRooted.BalancedArrays

variable {ι : Type*} {l : Filter ι}

/-! ### Coefficientwise convergence in bounded degree

The general statements live in `RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots` and
its `Real` submodule; the names below are kept as aliases. -/

alias natDegree_le_of_tendsto_coeff := Polynomial.natDegree_le_of_tendsto_coeff
alias tendsto_eval_of_tendsto_coeff := Polynomial.tendsto_eval_of_tendsto_coeff
alias tendsto_eval_map_ofReal_of_tendsto_coeff :=
  Polynomial.tendsto_eval_map_ofReal_of_tendsto_coeff

/-- Coefficientwise convergence passes to derivatives. -/
theorem tendsto_coeff_derivative {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {p : ι → R[X]} {f : R[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (k : ℕ) :
    Tendsto (fun i => (derivative (p i)).coeff k) l (𝓝 ((derivative f).coeff k)) := by
  simpa only [coeff_derivative] using (hp (k + 1)).mul_const ((k : R) + 1)

/-- In bounded degree, coefficientwise convergence gives convergence of the evaluations of the
Wronskians. -/
theorem tendsto_eval_wronskian_of_tendsto_coeff [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]}
    {N : ℕ} (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k))) (x : ℝ) :
    Tendsto (fun i => (wronskian (p i) (q i)).eval x) l (𝓝 ((wronskian f g).eval x)) := by
  have hfdeg := natDegree_le_of_tendsto_coeff hpdeg hp
  have hgdeg := natDegree_le_of_tendsto_coeff hqdeg hq
  have hd {r : ℝ[X]} (hr : r.natDegree ≤ N) : (derivative r).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by lia)
  simp only [wronskian, eval_sub, eval_mul]
  exact ((tendsto_eval_of_tendsto_coeff hpdeg hfdeg hp x).mul
    (tendsto_eval_of_tendsto_coeff (fun i => hd (hqdeg i)) (hd hgdeg)
      (tendsto_coeff_derivative hq) x)).sub
    ((tendsto_eval_of_tendsto_coeff (fun i => hd (hpdeg i)) (hd hfdeg)
      (tendsto_coeff_derivative hp) x).mul (tendsto_eval_of_tendsto_coeff hqdeg hgdeg hq x))

/-! ### Splitting of limits -/

alias roots_mem_of_eventually_of_tendsto_eval :=
  Polynomial.roots_mem_of_eventually_of_tendsto_eval
alias splits_of_tendsto_coeff := Polynomial.splits_of_tendsto_coeff

/-- `AllComboRealRooted` is closed under coefficientwise limits in bounded degree. -/
theorem allComboRealRooted_of_tendsto_coeff [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hall : ∀ᶠ i in l, AllComboRealRooted (p i) (q i)) :
    AllComboRealRooted f g := fun α β =>
  splits_of_tendsto_coeff (p := fun i => C α * p i + C β * q i) (N := N)
    (fun i => (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hpdeg i))
      ((natDegree_C_mul_le _ _).trans (hqdeg i))))
    (fun k => by
      simpa only [coeff_add, coeff_C_mul] using ((hp k).const_mul α).add ((hq k).const_mul β))
    (hall.mono fun _ h => h α β)

/-! ### Interlacing of limits -/

/-- **Interlacing is closed under coefficientwise limits.** If eventually `p i ≪ q i` with
positive leading coefficients, the families have uniformly bounded degree and converge
coefficientwise to `f` and `g` with positive leading coefficients and
`deg g - deg f ∈ {0, 1}`, then `f ≪ g`. -/
theorem strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff [l.NeBot] {p q : ι → ℝ[X]}
    {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hpq : ∀ᶠ i in l, StrictInterl (p i) (q i))
    (hppos : ∀ᶠ i in l, HasPosLeadingCoeff (p i))
    (hqpos : ∀ᶠ i in l, HasPosLeadingCoeff (q i))
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1) :
    StrictInterl f g := by
  have hall := allComboRealRooted_of_tendsto_coeff hpdeg hqdeg hp hq
    (hpq.mono fun _ h => allComboRealRooted_of_strictInterl h)
  have hfs := hall.left_splits
  have hgs := hall.right_splits
  have hmult : ∀ r, g.rootMultiplicity r ≤ f.rootMultiplicity r + 1 := fun r =>
    (strictInterl_of_allComboRealRooted hf.ne_zero hfs hg.ne_zero hgs hall (by lia)).elim
      (fun h => (h.rootMultiplicity_le_add_one r).1)
      (fun h => (h.rootMultiplicity_le_add_one r).2)
  have hW : ∀ t, 0 ≤ (wronskian f g).eval t := fun t =>
    ge_of_tendsto (tendsto_eval_wronskian_of_tendsto_coeff hpdeg hqdeg hp hq t)
      ((hpq.and (hppos.and hqpos)).mono fun _ h =>
        wronskian_eval_nonneg_of_strictInterl h.2.2 h.2.1 h.1 t)
  exact strictInterl_of_wronskian_eval_nonneg hg hf hgs hfs (by lia) (by lia) hmult hW

/-- Nonnegative coefficients pass to coefficientwise limits. -/
theorem hasNonnegCoeffs_of_tendsto_coeff [l.NeBot] {p : ι → ℝ[X]} {f : ℝ[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hpnn : ∀ᶠ i in l, HasNonnegCoeffs (p i)) :
    HasNonnegCoeffs f := fun k =>
  ge_of_tendsto (hp k) (hpnn.mono fun _ h => h k)

/-- **Interlacing is closed under coefficientwise limits** (nonnegative coefficients).  If
eventually `p i ≪ q i` with nonnegative coefficients, the families have uniformly bounded
degree and converge coefficientwise to nonzero `f` and `g` with `deg g - deg f ∈ {0, 1}`, then
`f ≪ g`. -/
theorem strictInterl_of_tendsto_coeff [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hpq : ∀ᶠ i in l, StrictInterl (p i) (q i))
    (hpnn : ∀ᶠ i in l, HasNonnegCoeffs (p i)) (hqnn : ∀ᶠ i in l, HasNonnegCoeffs (q i))
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hdeg : g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1) :
    StrictInterl f g :=
  strictInterl_of_tendsto_coeff_of_hasPosLeadingCoeff hpdeg hqdeg hp hq hpq
    ((hpq.and hpnn).mono fun _ h => h.2.pos_leadingCoeff h.1.1.1)
    ((hpq.and hqnn).mono fun _ h => h.2.pos_leadingCoeff h.1.2.1.1)
    ((hasNonnegCoeffs_of_tendsto_coeff hp hpnn).pos_leadingCoeff hf)
    ((hasNonnegCoeffs_of_tendsto_coeff hq hqnn).pos_leadingCoeff hg) hdeg

end RealRooted.BalancedArrays
