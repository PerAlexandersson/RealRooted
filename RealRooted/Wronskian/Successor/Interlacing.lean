module

import RealRooted.Wronskian.Successor.Gap
import RealRooted.Bezoutian.WronskianConverse
import RealRooted.Bezoutian.RootEvaluation
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

/-!
# Successor-degree Wronskian interlacing

Strict Wronskian signs at the roots of the higher-degree polynomial force
strict interlacing across a one-degree increase.
-/

public section

open Polynomial

namespace RealRooted

/-- Fin-indexed successor-degree root gaps give the legacy list-interlacing
shape. -/
lemma listInterlaces_ofFn_succ :
    ∀ {n : ℕ} (s : Fin n → ℝ) (r : Fin (n + 1) → ℝ),
    StrictMono r →
    (∀ k : Fin n, r k.castSucc < s k ∧ s k < r k.succ) →
    ListInterlaces (List.ofFn s) (List.ofFn r)
  | 0, s, r, _, _ => by
      rw [show List.ofFn s = [] from by simp,
          show List.ofFn r = [r 0] from by simp]
      trivial
  | (n + 1), s, r, hr, hgap => by
      have ih := listInterlaces_ofFn_succ (fun i : Fin n => s i.succ)
        (fun i : Fin (n + 1) => r i.succ) (fun a b h => hr (by grind))
        (fun k => by grind)
      rw [List.ofFn_succ]
      rw [show (List.ofFn r) = r 0 :: r (Fin.succ 0) ::
            List.ofFn (fun i : Fin n => r i.succ.succ) by simp]
      refine ⟨?_, ?_, ?_⟩
      · have hzero := (hgap 0).1
        simpa using hzero.le
      · grind
      · simp_all

/-- A strict Wronskian sign at every root of the higher-degree polynomial
forces strict interlacing across a one-degree increase. -/
theorem interlaces_of_wronskian_neg_succ_atRoots {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hf_deg : f.natDegree = n) (hg_deg : g.natDegree = n + 1)
    (hf_splits : f.Splits) (hg_splits : g.Splits)
    (hW_roots : ∀ r : ℝ, g.IsRoot r →
      f.derivative.eval r * g.eval r - f.eval r * g.derivative.eval r < 0) :
    Interlaces f g := by
  have hf_ne : f ≠ 0 := leadingCoeff_ne_zero.mp hf_pos.ne'
  have hg_ne : g ≠ 0 := leadingCoeff_ne_zero.mp hg_pos.ne'
  have hW_roots' : ∀ r : ℝ, g.IsRoot r →
      0 < g.derivative.eval r * f.eval r - g.eval r * f.derivative.eval r := by
    grind
  have hg_nodup : g.roots.Nodup := by
    apply Polynomial.roots_nodup_of_splits_and_simple
    intro r hr hd
    have hsign := hW_roots' r hr
    simp_all
  obtain ⟨r, hr_mono, hr_roots⟩ :
      ∃ r : Fin (n + 1) → ℝ, StrictMono r ∧ ∀ k, g.IsRoot (r k) :=
    Polynomial.exists_strictMono_roots hg_splits hg_deg hg_nodup
  have h_gap := has_gap_root_of_wronskian_pos_succ_atRoots (p := f) hg_pos hg_deg
    r hr_mono hr_roots (fun k => by simp_all)
  choose x hx_root hx_lo hx_hi using h_gap
  have hx_mono : StrictMono x := by
    intro a b hab
    calc x a < r a.succ := hx_hi a
      _ ≤ r b.castSucc := hr_mono.monotone (by simp_all)
      _ < x b := hx_lo b
  refine ⟨⟨hg_ne, hg_splits⟩, ⟨hf_ne, hf_splits⟩, by simp_all, ?_⟩
  refine ⟨List.ofFn r, List.ofFn x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hr_mono.monotone hij.le
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hx_mono.monotone hij.le
  · rw [List.ofFn_eq_map,
      ← Polynomial.roots_sort_eq_of_isRoot hg_ne hg_deg r hr_roots hr_mono]
    simp
  · rw [List.ofFn_eq_map,
      ← Polynomial.roots_sort_eq_of_isRoot hf_ne hf_deg x hx_root hx_mono]
    simp
  · exact listInterlaces_ofFn_succ x r hr_mono fun k => ⟨hx_lo k, hx_hi k⟩

/-- A global strict Wronskian sign implies the root-local hypothesis of
`interlaces_of_wronskian_neg_succ_atRoots`. -/
theorem interlaces_of_wronskian_neg_succ {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hf_deg : f.natDegree = n) (hg_deg : g.natDegree = n + 1)
    (hf_splits : f.Splits) (hg_splits : g.Splits)
    (hW : ∀ t : ℝ, f.derivative.eval t * g.eval t - f.eval t * g.derivative.eval t < 0) :
    Interlaces f g :=
  interlaces_of_wronskian_neg_succ_atRoots hf_pos hg_pos hf_deg hg_deg hf_splits hg_splits
    fun r _ ↦ hW r

end RealRooted
