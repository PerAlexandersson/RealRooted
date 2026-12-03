module

public import RealRooted.RootDistance
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import Mathlib.Tactic

/-!
# Empirical root measures and ordered root transport

A positive-degree split polynomial defines the uniform probability measure on its
roots, counted with multiplicity. The ordered matching gives the root-distance
transport estimate needed in RealRooted issue #2367.
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal

namespace RealRooted

/-- The counting measure on the real roots of a polynomial, with multiplicities. -/
def rootCountingMeasure (p : ℝ[X]) : Measure ℝ :=
  (p.roots.map Measure.dirac).sum

/-- The empirical measure of the roots of a polynomial. For a split polynomial of
positive degree this is a probability measure; constants give the zero measure. -/
def empiricalRootMeasure (p : ℝ[X]) : Measure ℝ :=
  (p.natDegree : ℝ≥0∞)⁻¹ • rootCountingMeasure p

/-- Counting roots gives total mass equal to the number of real roots. -/
theorem rootCountingMeasure_univ (p : ℝ[X]) :
    rootCountingMeasure p Set.univ = p.roots.card := by
  unfold rootCountingMeasure
  induction p.roots using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih, add_comm]

/-- The empirical roots of a positive-degree split polynomial have total mass one. -/
theorem isProbabilityMeasure_empiricalRootMeasure {p : ℝ[X]} (hp : p.Splits)
    (hd : p.natDegree ≠ 0) : IsProbabilityMeasure (empiricalRootMeasure p) := by
  constructor
  simp only [empiricalRootMeasure, smul_apply, rootCountingMeasure_univ,
    ← hp.natDegree_eq_card_roots, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hd) (by simp)

private theorem sum_abs_zipWith_nonneg (xs ys : List ℝ) :
    0 ≤ (xs.zipWith (fun x y => |x - y|) ys).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      exact add_nonneg (abs_nonneg _) (ih ys)

/-- Ordered root distance is nonnegative, including for constant polynomials. -/
theorem rootDistance_nonneg (f g : ℝ[X]) : 0 ≤ rootDistance f g :=
  sum_abs_zipWith_nonneg _ _

private theorem wassersteinEDist_sum_dirac_le {xs ys : List ℝ}
    (hlen : xs.length = ys.length) :
    TauCeti.wassersteinEDist 1 (xs.map Measure.dirac).sum (ys.map Measure.dirac).sum ≤
      ENNReal.ofReal (xs.zipWith (fun x y => |x - y|) ys).sum := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    simp [TauCeti.wassersteinEDist_self]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have ht := ih (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)
      have h := TauCeti.wassersteinEDist_add_rpow_le (p := 1)
        (Measure.dirac x) (xs.map Measure.dirac).sum
        (Measure.dirac y) (ys.map Measure.dirac).sum
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h
      simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
      calc
        _ ≤ TauCeti.wassersteinEDist 1 (Measure.dirac x) (Measure.dirac y) +
            TauCeti.wassersteinEDist 1 (xs.map Measure.dirac).sum
              (ys.map Measure.dirac).sum := h
        _ ≤ ENNReal.ofReal |x - y| +
            ENNReal.ofReal (xs.zipWith (fun x y => |x - y|) ys).sum := by
          rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_dist, Real.dist_eq]
          exact add_le_add le_rfl ht
        _ = _ := (ENNReal.ofReal_add (abs_nonneg _) (sum_abs_zipWith_nonneg xs ys)).symm

/-- The ordered root matching bounds the Wasserstein distance between empirical root
measures. Equal positive degrees give the normalization in issue #2367. -/
theorem wassersteinEDist_empiricalRootMeasure_le {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits) (hd : f.natDegree = g.natDegree)
    (hpos : f.natDegree ≠ 0) :
    TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g) ≤
      ENNReal.ofReal (rootDistance f g / f.natDegree) := by
  have h := wassersteinEDist_sum_dirac_le (xs := f.roots.sort (· ≤ ·))
    (ys := g.roots.sort (· ≤ ·)) (by
      simp only [Multiset.length_sort, ← hf.natDegree_eq_card_roots,
        ← hg.natDegree_eq_card_roots, hd])
  have he (p : ℝ[X]) : ((p.roots.sort (· ≤ ·)).map Measure.dirac).sum =
      rootCountingMeasure p := by
    change (↑((p.roots.sort (· ≤ ·)).map Measure.dirac) : Multiset (Measure ℝ)).sum = _
    rw [← Multiset.map_coe, Multiset.sort_eq]
    rfl
  rw [he, he] at h
  rw [empiricalRootMeasure, empiricalRootMeasure, ← hd,
    TauCeti.wassersteinEDist_smul (by simp) (by simpa using hpos)]
  simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one]
  calc
    _ ≤ (f.natDegree : ℝ≥0∞)⁻¹ * ENNReal.ofReal (rootDistance f g) :=
      mul_le_mul le_rfl h zero_le zero_le
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hpos),
        ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

end RealRooted
