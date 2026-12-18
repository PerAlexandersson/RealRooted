module

public import RealRooted.Interlacing.ResidueCriterion
import RealRooted.Interlacing.OuterDifference
import RealRooted.Interlacing.Residue
import RealRooted.Derivative.Algebra
public import RealRooted.Basic.ProperPosition

public section

open Polynomial BigOperators

noncomputable section

namespace RealRooted

private theorem exists_affine_root_deletion_remainder
    {f g : ℝ[X]} {d : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfd : f.natDegree = d) (hgd : g.natDegree = d + 1)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff) :
    ∃ (α β : ℝ) (r : ℝ[X]),
      0 < α ∧ α = g.leadingCoeff / f.leadingCoeff ∧
      r.degree < (d : WithBot ℕ) ∧
      g = C α * X * f + C β * f + r := by
  let α : ℝ := g.leadingCoeff / f.leadingCoeff
  let u : ℝ[X] := g - C α * (X * f)
  have hxf : X * f ≠ 0 := mul_ne_zero X_ne_zero hf
  have hxfdeg : (X * f).natDegree = d + 1 := by rw [natDegree_X_mul hf, hfd]
  have hxfpos : 0 < (X * f).leadingCoeff := by simpa [leadingCoeff_mul] using hflc
  have hu_deg : u.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    have h := degree_sub_c₀_mul_lt hxf hg (hgd.trans hxfdeg.symm) hxfpos
    simpa [u, α, hxfdeg, leadingCoeff_mul] using h
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos hglc hflc
  have hα_eq : α = g.leadingCoeff / f.leadingCoeff := rfl
  by_cases hu : u = 0
  · refine ⟨α, 0, 0, hα, hα_eq, ?_, ?_⟩
    · exact WithBot.bot_lt_coe d
    · have hu' : g = C α * (X * f) := sub_eq_zero.mp hu
      calc
        g = C α * (X * f) := hu'
        _ = C α * X * f + C 0 * f + 0 := by simp; ring
  · have hu_nat_lt : u.natDegree < d + 1 := by
      have h := hu_deg
      rw [degree_eq_natDegree hu] at h
      exact_mod_cast h
    by_cases hud : u.natDegree < d
    · refine ⟨α, 0, u, hα, hα_eq, ?_, ?_⟩
      · rw [degree_eq_natDegree hu]
        exact_mod_cast hud
      · dsimp [u]
        simp only [C_0, zero_mul, add_zero]
        ring
    · have hud_eq : u.natDegree = d := by lia
      let β : ℝ := u.leadingCoeff / f.leadingCoeff
      let r : ℝ[X] := u - C β * f
      have hr_deg : r.degree < (d : WithBot ℕ) := by
        have h := degree_sub_c₀_mul_lt hf hu (hud_eq.trans hfd.symm) hflc
        simpa [r, β, hfd] using h
      refine ⟨α, β, r, hα, hα_eq, hr_deg, ?_⟩
      dsimp [u, r]
      ring

/-- A coprime positive-leading successor interlacer has a positive root-deletion
expansion. The no-common-root hypothesis is necessary because `StrictInterl`
itself permits shared roots, which would make the corresponding coefficient zero.
The deletion is monic division by `X - C s`. -/
theorem StrictInterl.root_deletion_expansion
    {f g : ℝ[X]} {d : ℕ}
    (hinterl : StrictInterl f g)
    (hfd : f.natDegree = d) (hgd : g.natDegree = d + 1)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff)
    (hfnd : f.roots.Nodup)
    (hno : ∀ s, f.IsRoot s → ¬g.IsRoot s) :
    ∃ (α β : ℝ),
      0 < α ∧
      g = (C α * X + C β) * f -
        ∑ s ∈ f.roots.toFinset,
          C (-g.eval s / f.derivative.eval s) * (f /ₘ (X - C s)) ∧
      ∀ s ∈ f.roots, 0 < -g.eval s / f.derivative.eval s := by
  obtain ⟨α, β, r, hα, hα_eq, hrdeg, hgr⟩ :=
    exists_affine_root_deletion_remainder hinterl.1.1 hinterl.2.1.1 hfd hgd hflc hglc
  have hratio : ∀ s ∈ f.roots, 0 < -g.eval s / f.derivative.eval s := by
    intro s hs
    have hprod := hinterl.eval_mul_derivative_neg_of_left_root_of_no_common hflc hglc hno
      (isRoot_of_mem_roots hs)
    rw [neg_div, neg_pos]
    rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [div_neg_of_pos_of_neg h1 h2, div_neg_of_neg_of_pos h1 h2]
  have hsum_eq :
      (∑ s ∈ f.roots.toFinset,
          C (r.eval s / f.derivative.eval s) * (f /ₘ (X - C s))) = r := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have hr : r = 0 := by
        subst hd
        simpa [hfd] using hrdeg
      simp [hr]
    · have hrdeg' : r.degree < (f.natDegree : WithBot ℕ) := by simpa [hfd] using hrdeg
      simpa [lagInterp] using lagInterp_eq_g hinterl.1.2 hfnd (by lia) hrdeg'
  refine ⟨α, β, hα, ?_, hratio⟩
  have hsum_eval :
      (∑ s ∈ f.roots.toFinset,
          C (-g.eval s / f.derivative.eval s) * (f /ₘ (X - C s))) = -r := by
    refine Eq.trans ?_ (congrArg Neg.neg hsum_eq)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hroot := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hs)
    have hev : r.eval s = g.eval s := by
      rw [hgr]
      simp [hroot.eq_zero]
    rw [hev, neg_div, C_neg, neg_mul]
  rw [hsum_eval, hgr]
  ring

end RealRooted
