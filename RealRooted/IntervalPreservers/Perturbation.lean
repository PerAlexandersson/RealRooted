module

public import RealRooted.IntervalPreservers.KernelCompactness
public import RealRooted.RootContinuity.SimplePerturbation
import RealRooted.Hadamard.SchurSzegoSigns
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

/-!
# Perturbing a simple factor inside the interval

We prove the perturbation lemma used in the proof of `t:main` in §3 of
the interval-preserver manuscript. Strictly positive coefficients after the two
affine substitutions keep all real roots inside `(0,1)`.
-/

open Polynomial Set Filter RealRooted
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

private theorem comp_coeff_eq_sum (p f : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (p.comp f).coeff k = ∑ j ∈ Finset.range (r + 1),
      p.coeff j * ((X ^ j).comp f).coeff k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  simp only [sum_comp, mul_comp, C_comp, finsetSum_coeff, coeff_C_mul]

/-- Coefficientwise convergence with bounded degree survives any fixed
polynomial substitution (§3, perturbation in `t:main`). -/
theorem tendsto_comp_coeff_of_degree_le {α : Type*} {l : Filter α}
    (P : α → ℝ[X]) (q f : ℝ[X]) (r : ℕ) (hq : q.natDegree ≤ r)
    (hdeg : ∀ᶠ u in l, (P u).natDegree ≤ r)
    (hcoeff : ∀ k, Tendsto (fun u => (P u).coeff k) l (𝓝 (q.coeff k))) (k : ℕ) :
    Tendsto (fun u => ((P u).comp f).coeff k) l (𝓝 ((q.comp f).coeff k)) := by
  rw [comp_coeff_eq_sum q f r k hq]
  have h := tendsto_finsetSum (Finset.range (r + 1))
    (fun j _ => (hcoeff j).mul_const (((X ^ j).comp f).coeff k))
  apply h.congr'
  filter_upwards [hdeg] with u hu
  exact (comp_coeff_eq_sum (P u) f r k hu).symm

private theorem eval_pos_of_nonneg_and_constant_pos (p : ℝ[X])
    (hp : HasNonnegCoeffs p) (h0 : 0 < p.coeff 0) (x : ℝ) (hx : 0 ≤ x) :
    0 < p.eval x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero, ← coeff_zero_eq_eval_zero]
    exact h0
  · exact eval_pos_of_hasNonnegCoeffs hp (fun h => by simp [h] at h0) hpos

/-- A bounded-degree continuous perturbation of a simple monic polynomial
rooted in `(0,1)` remains nonzero, split and rooted in `(0,1)` near the base.
This is the simple-factor perturbation in `t:main` requested by
AlexanderssonFormalizations issue 284. -/
theorem eventually_rooted_interior_of_continuous_coeff
    {α : Type*} [TopologicalSpace α] (P : α → ℝ[X]) (t : α) (r : ℕ)
    (hdeg : ∀ᶠ u in 𝓝 t, (P u).natDegree ≤ r)
    (hbase : (P t).natDegree = r) (hmonic : (P t).Monic)
    (hrooted : IsRealRootedIn (Ioo (0 : ℝ) 1) (P t))
    (hsimple : HasSimpleRoots (P t))
    (hcoeff : ∀ k, ContinuousAt (fun u => (P u).coeff k) t) :
    ∀ᶠ u in 𝓝 t, IsRealRootedIn (Ioo (0 : ℝ) 1) (P u) := by
  let c := ((P t).comp (-X)).leadingCoeff
  let left : α → ℝ[X] := fun u => C c * (P u).comp (-X)
  let right : α → ℝ[X] := fun u => (P u).comp (X + 1)
  have hneg := hrooted.comp_neg_X
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hneg.ne_zero
  have hnegroots : ∀ x ∈ ((P t).comp (-X)).roots, x < 0 := by
    intro x hx
    have h := hneg.mem_of_mem_roots hx
    change 0 < -x ∧ -x < 1 at h
    linarith [h.1]
  have hnegdegree : ((P t).comp (-X)).natDegree = r := by
    rw [natDegree_comp]
    simp [hbase]
  have hshift := hrooted.comp_C_mul_X_add_C (a := 1) 1 one_ne_zero
  have hshiftroots : ∀ x ∈ ((P t).comp (X + 1)).roots, x < 0 := by
    intro x hx
    have h' : IsRealRootedIn (Ioo (-1 : ℝ) 0)
        ((P t).comp (X + 1)) := by simpa using hshift
    exact (h'.mem_of_mem_roots hx).2
  have hshiftdegree : ((P t).comp (X + 1)).natDegree = r := by
    rw [natDegree_comp]
    simp [hbase]
  have hshiftlc : ((P t).comp (X + 1)).leadingCoeff = 1 := by
    have h := leadingCoeff_taylor (r := (1 : ℝ)) (f := P t)
    simpa [taylor_apply, hmonic.leadingCoeff] using h
  have hleftpos (k : ℕ) (hk : k ≤ r) : 0 < (left t).coeff k := by
    dsimp only [left]
    rw [coeff_C_mul]
    exact leadingCoeff_mul_coeff_pos_of_roots_neg hneg.splits hneg.ne_zero hnegroots
      (by simpa only [hnegdegree] using hk)
  have hrightpos (k : ℕ) (hk : k ≤ r) : 0 < (right t).coeff k := by
    have hp := leadingCoeff_mul_coeff_pos_of_roots_neg
      (by simpa using hshift.splits) (by simpa using hshift.ne_zero) hshiftroots
      (by simpa only [hshiftdegree] using hk)
    simpa only [hshiftlc, one_mul] using hp
  have hleftlim (k : ℕ) : Tendsto (fun u => (left u).coeff k) (𝓝 t)
      (𝓝 ((left t).coeff k)) := by
    simp only [left, coeff_C_mul]
    exact (tendsto_comp_coeff_of_degree_le P (P t) (-X) r hbase.le hdeg
      (fun j => hcoeff j) k).const_mul c
  have hrightlim (k : ℕ) : Tendsto (fun u => (right u).coeff k) (𝓝 t)
      (𝓝 ((right t).coeff k)) :=
    tendsto_comp_coeff_of_degree_le P (P t) (X + 1) r hbase.le hdeg (fun j => hcoeff j) k
  have hleftnear : ∀ᶠ u in 𝓝 t, ∀ k : Fin (r + 1), 0 < (left u).coeff k := by
    rw [Filter.eventually_all]
    intro k
    exact (tendsto_order.mp (hleftlim k)).1 0 (hleftpos k (by lia))
  have hrightnear : ∀ᶠ u in 𝓝 t, ∀ k : Fin (r + 1), 0 < (right u).coeff k := by
    rw [Filter.eventually_all]
    intro k
    exact (tendsto_order.mp (hrightlim k)).1 0 (hrightpos k (by lia))
  have hsplits := eventually_splits_of_continuous_coeff P hdeg hbase hrooted.splits
    hsimple hcoeff
  filter_upwards [hdeg, hleftnear, hrightnear, hsplits] with u hudeg huleft huright husplits
  have hleftdeg : (left u).natDegree ≤ r := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_comp_le.trans (by simpa using hudeg)
  have hrightdeg : (right u).natDegree ≤ r :=
    natDegree_comp_le.trans (by simpa using hudeg)
  have hleftnn : HasNonnegCoeffs (left u) := by
    intro k
    rcases le_or_gt k r with hk | hk
    · exact (huleft ⟨k, by lia⟩).le
    · rw [coeff_eq_zero_of_natDegree_lt (hleftdeg.trans_lt hk)]
  have hrightnn : HasNonnegCoeffs (right u) := by
    intro k
    rcases le_or_gt k r with hk | hk
    · exact (huright ⟨k, by lia⟩).le
    · rw [coeff_eq_zero_of_natDegree_lt (hrightdeg.trans_lt hk)]
  have hpu0 : P u ≠ 0 := by
    intro h
    have hp := huleft ⟨0, by lia⟩
    simp [left, h] at hp
  apply IsRealRootedIn.of_rootsIn hpu0 husplits
  intro x hx
  have hx0 : (P u).eval x = 0 := hx
  constructor
  · by_contra h
    have hpos := eval_pos_of_nonneg_and_constant_pos (left u) hleftnn
      (huleft ⟨0, by lia⟩) (-x) (by linarith)
    have hzero : (left u).eval (-x) = 0 := by simp [left, eval_comp, hx0]
    linarith
  · by_contra h
    have hpos := eval_pos_of_nonneg_and_constant_pos (right u) hrightnn
      (huright ⟨0, by lia⟩) (x - 1) (by linarith)
    have hzero : (right u).eval (x - 1) = 0 := by
      simpa [right, eval_comp] using hx0
    linarith

end

end

end RealRooted.IntervalPreservers
