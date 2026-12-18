module

public import RealRooted.Bezoutian.WronskianConverse
import RealRooted.Bezoutian.RootEvaluation
public import RealRooted.Basic.Coefficients

/-!
# Successor-degree Wronskian root gaps

The sign of the reversed Wronskian at the roots of a degree-`n + 1` polynomial
forces a root of its lower-degree companion in every consecutive root gap.
-/

public section

open Polynomial

namespace RealRooted

/-- A positive reversed Wronskian at the roots of `q` places a root of `p` in
every consecutive root gap of `q`. -/
lemma has_gap_root_of_wronskian_pos_succ_atRoots {n : ℕ}
    {p q : ℝ[X]} (hq_pos : HasPosLeadingCoeff q)
    (hq_deg : q.natDegree = n + 1)
    (r : Fin (n + 1) → ℝ) (hr_mono : StrictMono r)
    (hr_roots : ∀ k, q.IsRoot (r k))
    (hW : ∀ k : Fin (n + 1), 0 < q.derivative.eval (r k) * p.eval (r k) -
      q.eval (r k) * p.derivative.eval (r k)) :
    ∀ k : Fin n, ∃ x, p.IsRoot x ∧ r k.castSucc < x ∧ x < r k.succ := by
  have hpos : ∀ t : ℝ, q.IsRoot t → 0 < q.derivative.eval t * p.eval t := by
    intro t ht
    have hq := leadingCoeff_ne_zero.mp hq_pos.ne'
    obtain ⟨i, rfl⟩ := exists_index_eq_of_mem_roots r hr_mono hr_roots hq hq_deg.le t
      ((mem_roots hq).mpr ht)
    simpa [ht.eq_zero] using hW i
  have hsign := sign_p_at_root_of_derivative_mul_pos hq_pos hq_deg hpos r hr_mono hr_roots
  intro k
  have hleft := hsign k.castSucc
  rw [show n - k.castSucc.val = n - k.succ.val + 1 by
    simp only [Fin.val_castSucc, Fin.val_succ]
    lia] at hleft
  have hle := (hr_mono k.castSucc_lt_succ).le
  rcases mul_neg_iff.mp (mul_neg_of_pos_mul_neg_one_pow_succ (hsign k.succ) hleft) with h | h
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hle p.continuous.continuousOn
      (Set.mem_Ioo.mpr ⟨h.2, h.1⟩)
    exact ⟨x, hx0, hx⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hle p.continuous.continuousOn
      (Set.mem_Ioo.mpr ⟨h.1, h.2⟩)
    exact ⟨x, hx0, hx⟩

/-- The global reversed-Wronskian condition implies the root-local gap
condition. -/
lemma has_gap_root_of_wronskian_pos_succ {n : ℕ}
    {p q : ℝ[X]} (hq_pos : HasPosLeadingCoeff q)
    (hq_deg : q.natDegree = n + 1)
    (hW : ∀ t : ℝ, 0 < q.derivative.eval t * p.eval t -
      q.eval t * p.derivative.eval t)
    (r : Fin (n + 1) → ℝ) (hr_mono : StrictMono r)
    (hr_roots : ∀ k, q.IsRoot (r k)) :
    ∀ k : Fin n, ∃ x, p.IsRoot x ∧ r k.castSucc < x ∧ x < r k.succ :=
  has_gap_root_of_wronskian_pos_succ_atRoots hq_pos hq_deg r hr_mono hr_roots
    fun k ↦ hW (r k)

end RealRooted
