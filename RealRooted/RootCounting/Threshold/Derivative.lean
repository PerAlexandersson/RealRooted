module

import RealRooted.RootAmplitude.Polynomial
import RealRooted.RootCounting.Threshold.Sorted
public import RealRooted.SortedRoots
import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.FieldSimp

/-!
# Derivative signs at ordered negative roots

The thresholded count controls the sign of the normalized derivative at each
simple negative root.
-/

public section

namespace RealRooted.RootCounting

open Polynomial
open SortedRoots

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The normalized root-amplitude product has the sign of its thresholded count. -/
theorem prod_amp_sign {m : Multiset K} {ξ : K} (hm : ∀ r ∈ m, r < 0)
    (hne : ∀ r ∈ m, r ≠ ξ) :
    0 < (-1 : K) ^ (Multiset.card (m.filter (fun r => ξ < r)))
      * (m.map (fun r => 1 - ξ / r)).prod := by
  classical
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
      have hta : ∀ r ∈ t, r < 0 := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
      have hnet : ∀ r ∈ t, r ≠ ξ := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      have haneg : a < 0 := hm a (Multiset.mem_cons_self a t)
      have hane : a ≠ ξ := hne a (Multiset.mem_cons_self a t)
      have hIH := ih hta hnet
      have hane0 : a ≠ 0 := ne_of_lt haneg
      have hid : ξ / a - 1 = (ξ - a) / a := by field_simp
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
      by_cases hlt : ξ < a
      · rw [ite_eq_left hlt, Multiset.card_add, Multiset.card_singleton]
        have hq : (0 : K) < (ξ - a) / a := div_pos_of_neg_of_neg (by linarith) haneg
        have hfac : 1 - ξ / a < 0 := by linarith [hid, hq]
        have hpow : (-1 : K) ^ (1 + Multiset.card (t.filter (fun r => ξ < r)))
            = -((-1 : K) ^ (Multiset.card (t.filter (fun r => ξ < r)))) := by
          rw [pow_add, pow_one]
          ring
        rw [hpow]
        nlinarith [hIH, hfac]
      · rw [ite_eq_right hlt]
        simp only [zero_add]
        have halt : a < ξ := lt_of_le_of_ne (not_lt.mp hlt) hane
        have hq : (ξ - a) / a < 0 := div_neg_of_pos_of_neg (by linarith) haneg
        have hfac : (0 : K) < 1 - ξ / a := by linarith [hid, hq]
        nlinarith [hIH, hfac]

/-- Filtering after erasing an element that fails the predicate changes nothing. -/
theorem filter_erase_eq {α : Type*} {m : Multiset α} {a : α} {P : α → Prop}
    [DecidableEq α] [DecidablePred P] (hPa : ¬ P a) :
    (m.erase a).filter P = m.filter P := by
  classical
  refine Multiset.ext.mpr (fun x => ?_)
  rw [Multiset.count_filter, Multiset.count_filter]
  by_cases hx : P x
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hxa : x ≠ a := fun h => hPa (h ▸ hx)
    exact Multiset.count_erase_of_ne hxa m
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- The derivative at the `k`-th smallest negative root has sign `(-1)^k`. -/
theorem deriv_sign_at_root {p : ℝ[X]} (hp : p.Splits) (hnd : p.roots.Nodup)
    (h0 : 0 < p.eval 0) (hneg : ∀ ξ ∈ p.roots, ξ < 0)
    (hlt : ∀ i j, i < j → j < (rootMags p).length → rootSeq p i < rootSeq p j)
    {k : ℕ} (hk : k < (rootMags p).length) :
    0 < (-1 : ℝ) ^ k * p.derivative.eval (-(rootSeq p k)) := by
  classical
  have hmem : -(rootSeq p k) ∈ p.roots := rootSeq_mem p hk
  have hsneg := hneg _ hmem
  have hval := RootAmplitude.eval_deriv_root_div_eval_zero hp hmem
    (Multiset.count_eq_one_of_mem hnd hmem) h0.ne'
  have hsgn := prod_amp_sign (m := p.roots.erase (-(rootSeq p k)))
    (fun r hr => hneg r (Multiset.mem_of_mem_erase hr))
    (fun r hr heq => hnd.notMem_erase (heq ▸ hr))
  rw [filter_erase_eq (lt_irrefl _)] at hsgn
  have hcard := card_at_rootSeq (p := p) hlt hk
  rw [rootsAbove] at hcard
  rw [hcard] at hsgn
  have hkey := (div_eq_iff h0.ne').mp hval
  have hlt0 : (-1 : ℝ) ^ k * ((-(rootSeq p k)) * p.derivative.eval (-(rootSeq p k))) < 0 := by
    rw [hkey]
    nlinarith
  nlinarith

end RealRooted.RootCounting
