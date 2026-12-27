module

public import RealRooted.LiuOppositeSigns.RootCount
public import RealRooted.Mathlib.Data.Multiset.Rel
public import RealRooted.RootMultiplicityMatching

/-!
# Root-count stability under close multiset matchings

These lemmas provide the local closedness input for the limiting step in Liu's
opposite-leading-sign theorem.  They compare root counts only at thresholds
separated from the original roots and compare the selected largest roots.
-/

public section

namespace RealRooted

open LiuOppositeSigns Polynomial

/-- Largest roots of closely matched nonzero polynomials are close. -/
theorem IsLargestRoot.abs_sub_lt_of_roots_rel
    {p q : ℝ[X]} {r s δ : ℝ} (hp_ne : p ≠ 0) (hq_ne : q ≠ 0)
    (hr : IsLargestRoot p r) (hs : IsLargestRoot q s)
    (hmatch : Multiset.Rel (fun a b ↦ |b - a| < δ) p.roots q.roots) :
    |s - r| < δ := by
  obtain ⟨b, hb_mem, hrb⟩ := Multiset.exists_mem_of_rel_of_mem hmatch
    ((Polynomial.mem_roots hp_ne).mpr hr.isRoot)
  obtain ⟨a, ha_mem, has⟩ := by
    simpa only [Function.flip_def] using Multiset.exists_mem_of_rel_of_mem
      ((Multiset.rel_flip).2 hmatch) ((Polynomial.mem_roots hq_ne).mpr hs.isRoot)
  rw [abs_lt] at hrb has ⊢
  constructor <;>
    linarith [hrb.1, has.2, hs.roots_le b hb_mem, hr.roots_le a ha_mem]

end RealRooted
