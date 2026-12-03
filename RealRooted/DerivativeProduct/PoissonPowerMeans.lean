module

public import RealRooted.DerivativeProduct.ProductPower
import RealRooted.DerivativeProduct.PoissonPowerRootSums
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import RealRooted.DerivativeProduct.DiamondRecurrence
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

/-!
# Mean roots of Poisson and diamond powers

For nonconstant kernels the Poisson mean tends to negative infinity, excluding a common
compact interval for all output roots. The diamond mean tends to `-1/2`.
These are statements about means, not limiting root measures. Source: RealRooted issue #2364.
-/

public section

noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace RealRooted

/-- The mean root of diamond powers tends to `-1/2`. -/
theorem tendsto_mean_roots_diamondPow {g : ℝ[X]}
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) (hd : g.natDegree ≠ 0) :
    Tendsto (fun n : ℕ =>
      (derivProductPow (X * (X + 1)) (betaCoeff 1) g n).roots.sum /
        (derivProductPow (X * (X + 1)) (betaCoeff 1) g n).natDegree)
      atTop (𝓝 (-1 / 2)) := by
  have ht : Tendsto (fun n : ℕ =>
      (g.roots.sum / g.natDegree + 1 / 2) * (n : ℝ)⁻¹ - 1 / 2)
      atTop (𝓝 (-1 / 2)) := by
    simpa only [mul_zero, zero_sub, neg_div] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (g.roots.sum / g.natDegree + 1 / 2) |>.sub_const (1 / 2)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [roots_sum_diamondPow hg hd (by lia),
    natDegree_derivProductPow_betaCoeff_one hg.ne_zero, Nat.cast_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by lia)
  have hdR : (g.natDegree : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp
  ring

namespace Poisson

/-- The mean root of Poisson powers tends to negative infinity for every nonconstant
nonpositive-rooted kernel. -/
theorem tendsto_mean_roots_starCPow {g : ℝ[X]}
    (hg : IsRealRootedIn (Iic 0) g) (hd : g.natDegree ≠ 0) :
    Tendsto (fun n : ℕ =>
      (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).roots.sum /
        (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).natDegree)
      atTop atBot := by
  have hdR : (0 : ℝ) < g.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hneg : -(g.natDegree : ℝ) / 2 < 0 := by linarith
  have ht : Tendsto (fun n : ℕ =>
      (-(g.natDegree : ℝ) / 2) * n + (g.roots.sum / g.natDegree + g.natDegree / 2))
      atTop atBot :=
    tendsto_atBot_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [roots_sum_div_natDegree_starCPow hg hd (by lia)]
  ring

/-- No common compact interval contains every Poisson power of a nonconstant
nonpositive-rooted kernel. -/
theorem not_exists_isRealRootedIn_Icc_starCPow {g : ℝ[X]}
    (hg : IsRealRootedIn (Iic 0) g) (hd : g.natDegree ≠ 0) :
    ¬ ∃ L U : ℝ, ∀ n : ℕ, IsRealRootedIn (Icc L U)
      (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n) := by
  rintro ⟨L, U, h⟩
  have ht := (tendsto_mean_roots_starCPow hg hd).eventually (eventually_lt_atBot L)
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop 1).and ht).exists
  have hp := h n
  have hsum := Multiset.card_nsmul_le_sum (fun r hr => (hp.mem_of_mem_roots hr).1)
  rw [hp.splits.natDegree_eq_card_roots.symm, nsmul_eq_mul] at hsum
  have hdeg : (0 : ℝ) <
      (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).natDegree := by
    rw [natDegree_starCPow hg.ne_zero]
    exact_mod_cast (Nat.mul_pos (by lia) (Nat.pos_of_ne_zero hd))
  exact (not_le.mpr hlt) ((le_div_iff₀ hdeg).mpr (by simpa only [mul_comm] using hsum))

end Poisson

end RealRooted
