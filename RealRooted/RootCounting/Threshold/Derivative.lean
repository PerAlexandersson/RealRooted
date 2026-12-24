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
    have haneg := hm a (Multiset.mem_cons_self a t)
    have hane := hne a (Multiset.mem_cons_self a t)
    have hIH := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
      (fun r hr => hne r (Multiset.mem_cons_of_mem hr))
    have hid : 1 - ξ / a = (a - ξ) / a := by field_simp [haneg.ne]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
    by_cases hlt : ξ < a
    · have hfac : 1 - ξ / a < 0 := hid ▸ div_neg_of_pos_of_neg (by linarith) haneg
      rw [ite_eq_left hlt, Multiset.card_add, Multiset.card_singleton, pow_add, pow_one]
      nlinarith
    · have hfac : 0 < 1 - ξ / a := hid ▸ div_pos_of_neg_of_neg
        (by linarith [lt_of_le_of_ne (not_lt.mp hlt) hane]) haneg
      rw [ite_eq_right hlt, zero_add]
      nlinarith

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
