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
  exact fun k ↦ (exists_isRoot_Ioo_of_eval_mul_neg (hr_mono k.castSucc_lt_succ)
    (sign_change_p_of_derivative_mul_pos hq_pos hq_deg hpos r hr_mono hr_roots k)).imp
    fun _ h ↦ ⟨h.2, h.1⟩

end RealRooted
