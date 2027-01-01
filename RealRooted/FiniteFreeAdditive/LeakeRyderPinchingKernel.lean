module

public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.LeakeRyderDegreeLoss
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# The matched pinching argument over an operator

Leake--Ryder, *On the Further Structure of the Finite Free Convolutions*,
arXiv:1811.06382v1, Proposition 4.4, and its derivative analogue share one argument. Apply a
linear operator (a finite free convolution with a fixed kernel, or the derivative) to
`p = (X - a) * (X - b) * h`, to the pinched polynomials `(X - ν) ^ 2 * h` and to the
remainders `p - (X - ν) ^ 2 * h`, giving `P`, `Q ν` and `R ν = P - Q ν`. Given the
operator-specific facts about these images, a greatest parameter `μ ∈ [(a + b) / 2, b]` with
`largestRoot (Q μ) = largestRoot P` lies strictly above the midpoint, and the remainder
`R μ` has the same largest root. The midpoint exclusion uses the second-coefficient bound at
a degree drop.
-/

public section

open Polynomial Filter Topology Set

namespace RealRooted.LeakeRyder

/-- **Matched pinching kernel** (the common argument of Leake--Ryder, Proposition 4.4, and
its derivative analogue). Let `P`, `Q ν` and `R ν` be the images of `p`, of the pinched
polynomial and of the remainder, as in the module docstring. Assume that above the midpoint
`R ν` has positive leading coefficient, splits and has degree `d > 0`; that at the midpoint
it loses one degree and has negative leading coefficient; that its coefficients are
continuous; that `R b` has no root above `largestRoot P`; and that `R ν` stays below `Q ν`
once `Q ν` has raised the largest root. If `largestRoot ∘ Q` is monotone and continuous, then
every greatest matching parameter `μ` lies strictly above the midpoint and the remainder
`R μ` has largest root `largestRoot P`. -/
theorem midpoint_lt_and_largestRoot_eq_of_isGreatest {P : ℝ[X]} {Q R : ℝ → ℝ[X]}
    {a b μ : ℝ} {d : ℕ} (hab : a < b) (hd : 0 < d)
    (hR : ∀ ν, a + b < 2 * ν →
      HasPosLeadingCoeff (R ν) ∧ (R ν).Splits ∧ (R ν).natDegree = d)
    (hRmid : (R ((a + b) / 2)).natDegree = d - 1 ∧ (R ((a + b) / 2)).leadingCoeff < 0)
    (hRcoeff : ∀ i, Continuous fun ν => (R ν).coeff i)
    (hReval : ∀ ν x, (R ν).eval x = P.eval x - (Q ν).eval x)
    (hRb : ∀ z ∈ (R b).roots, z ≤ largestRoot P)
    (hRlt : ∀ ν, ν ≤ b → a + b < 2 * ν → largestRoot P < largestRoot (Q ν) →
      largestRoot (R ν) < largestRoot (Q ν))
    (hQmono : Monotone fun ν => largestRoot (Q ν))
    (hQcont : Continuous fun ν => largestRoot (Q ν))
    (hP : P.eval (largestRoot P) = 0) (hQ : ∀ ν, (Q ν).eval (largestRoot (Q ν)) = 0)
    (hmax : IsGreatest {ν ∈ Icc ((a + b) / 2) b | largestRoot (Q ν) = largestRoot P} μ) :
    (a + b) / 2 < μ ∧ largestRoot (R μ) = largestRoot P := by
  have hlt_of_gt {ν : ℝ} (hμν : μ < ν) (hνb : ν ≤ b) (hν : a + b < 2 * ν) :
      largestRoot (R ν) < largestRoot (Q ν) := by
    have hle : largestRoot P ≤ largestRoot (Q ν) := hmax.1.2.symm.le.trans (hQmono hμν.le)
    exact hRlt ν hνb hν (hle.lt_of_ne fun e =>
      hμν.not_ge (hmax.2 ⟨⟨hmax.1.1.1.trans hμν.le, hνb⟩, e.symm⟩))
  have hμ : (a + b) / 2 < μ := by
    by_contra hnot
    have heq : μ = (a + b) / 2 := le_antisymm (not_lt.1 hnot) hmax.1.1.1
    have hnear : ∀ᶠ ν in 𝓝[>] ((a + b) / 2), ν ∈ Ioc ((a + b) / 2) b := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds (show (a + b) / 2 < b by linarith))]
        with ν hν hνb
      exact ⟨hν, hνb.le⟩
    have hprops : ∀ᶠ ν in 𝓝[>] ((a + b) / 2),
        HasPosLeadingCoeff (R ν) ∧ (R ν).Splits ∧ (R ν).natDegree = d :=
      hnear.mono fun ν hν => hR ν (by linarith [hν.1])
    have hbound : ∀ᶠ ν in 𝓝[>] ((a + b) / 2), ∀ z ∈ (R ν).roots, z ≤ largestRoot (Q b) :=
      hnear.mono fun ν hν z hz => (le_largestRoot hz).trans
        ((hlt_of_gt (heq ▸ hν.1) hν.2 (by linarith [hν.1])).le.trans (hQmono hν.2))
    obtain ⟨hmiddeg, hmidneg⟩ := hRmid
    have hpred : (R ((a + b) / 2)).coeff (d - 1) < 0 := by
      rwa [← hmiddeg, coeff_natDegree]
    have htop : Tendsto (fun ν => (R ν).coeff d) (𝓝[>] ((a + b) / 2)) (𝓝 0) := by
      rw [← coeff_eq_zero_of_natDegree_lt (p := R ((a + b) / 2)) (n := d)
        (by rw [hmiddeg]; lia)]
      exact (hRcoeff d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hpred.not_ge (coeff_pred_nonneg_of_tendsto hd (hprops.mono fun _ hx => hx.2.2)
      (hprops.mono fun _ hx => hx.2.1) (hprops.mono fun _ hx => hx.1) hbound htop
      ((hRcoeff (d - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  refine ⟨hμ, ?_⟩
  have hμ2 : a + b < 2 * μ := by linarith
  obtain ⟨hRpos, hRs, hRdeg⟩ := hR μ hμ2
  have htroot : largestRoot P ∈ (R μ).roots := by
    refine (mem_roots hRpos.ne_zero).mpr ?_
    change (R μ).eval (largestRoot P) = 0
    rw [hReval, hP, ← hmax.1.2, hQ, sub_self]
  apply le_antisymm _ (le_largestRoot htroot)
  rcases hmax.1.1.2.eq_or_lt with heq | hlt
  · subst μ
    exact largestRoot_le hRs (by rw [hRdeg]; exact hd) hRb
  · have htail : ∀ᶠ ν in 𝓝[>] μ, largestRoot (R ν) ≤ largestRoot (Q ν) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hlt)]
        with ν hν hνb
      exact (hlt_of_gt hν hνb.le (by linarith [show μ < ν from hν])).le
    have hnear : ∀ᶠ ν in 𝓝 μ, a + b < 2 * ν :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hμ2
    have hRc : ContinuousAt (fun ν => largestRoot (R ν)) μ :=
      continuousAt_largestRoot hd (fun i _ => (hRcoeff i).continuousAt)
        (hnear.mono fun ν hν => (degree_eq_iff_natDegree_eq_of_pos hd).2 (hR ν hν).2.2)
        (hnear.mono fun ν hν => (hR ν hν).2.1)
    exact (le_of_tendsto_of_tendsto (hRc.tendsto.mono_left nhdsWithin_le_nhds)
      (hQcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) htail).trans_eq hmax.1.2

end RealRooted.LeakeRyder
