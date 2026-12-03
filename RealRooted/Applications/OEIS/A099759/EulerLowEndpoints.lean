module

public import RealRooted.Applications.OEIS.A099759.EulerSeeds
import RealRooted.GammaTransform.Preservation
import RealRooted.PFPolynomial
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ComputeDegree

/-!
# Uniform low-degree endpoint restoration for A099759

The referee correction to the unpublished short proof requires all endpoint
weights `0 < c ≤ 1` in degrees below ten. We give symbolic gamma identities
and strict sign grids valid throughout that parameter interval. Thus these
cases are not inferred from the ordinary endpoint value `c = 1`.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

private noncomputable def seedGrid : (n : ℕ) → Fin (n / 2 + 1) → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | 2 => ![-16, 0]
  | 3 => ![-16, 0]
  | 4 => ![-16, -1 / 2, 0]
  | 5 => ![-16, -1 / 8, 0]
  | 6 => ![-16, -1, -1 / 32, 0]
  | 7 => ![-16, -1 / 4, -1 / 64, 0]
  | 8 => ![-16, -2, -1 / 8, -1 / 128, 0]
  | 9 => ![-16, -1 / 2, -1 / 16, -1 / 256, 0]
  | _ => fun _ => 0

private theorem endpointGamma_coeff_zero {n : ℕ} (hn : n ≤ 9) (c : ℝ) :
    (endpointGamma n c).coeff 0 = c := by
  interval_cases n <;>
    norm_num [endpointGamma, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]

private theorem endpointGamma_degree_le {n : ℕ} (hn : n ≤ 9) (c : ℝ) :
    (endpointGamma n c).natDegree ≤ n / 2 := by
  interval_cases n <;> simp only [endpointGamma] <;> compute_degree

private theorem seedGrid_strictMono {n : ℕ} (hn : n ≤ 9) : StrictMono (seedGrid n) := by
  interval_cases n <;> norm_num [seedGrid, StrictMono, Fin.forall_fin_succ]

private theorem seedGrid_last {n : ℕ} (hn : n ≤ 9) : seedGrid n (Fin.last (n / 2)) = 0 := by
  interval_cases n <;> norm_num [seedGrid, Fin.last]

private theorem seedGrid_signs {n : ℕ} (hn : n ≤ 9) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (i : Fin (n / 2)) :
    (endpointGamma n c).eval (seedGrid n i.castSucc) *
      (endpointGamma n c).eval (seedGrid n i.succ) < 0 := by
  have hcc : 0 ≤ c * (1 - c) := mul_nonneg hc.le (sub_nonneg.mpr hc1)
  interval_cases n <;> fin_cases i <;>
    norm_num [endpointGamma, seedGrid, eval_add, eval_mul, eval_C, eval_X, eval_pow] <;>
    nlinarith

/-- The gamma seed family has full degree and distinct negative roots for
all endpoint weights in the referee's corrected range. -/
theorem endpointGamma_roots {n : ℕ} (hn : n ≤ 9) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    (endpointGamma n c).natDegree = n / 2 ∧
      (endpointGamma n c).Splits ∧ (endpointGamma n c).roots.Nodup ∧
      ∀ r ∈ (endpointGamma n c).roots, r < 0 := by
  have hne : endpointGamma n c ≠ 0 := by
    intro hz
    have he := endpointGamma_coeff_zero hn c
    rw [hz, coeff_zero] at he
    linarith
  obtain ⟨⟨hd, hs, hnd, hroots⟩, -⟩ :=
    splits_nodup_ordered_roots_of_strict_sign_changes hne (endpointGamma_degree_le hn c)
      (seedGrid n) (seedGrid_strictMono hn) (seedGrid_signs hn hc hc1)
  exact ⟨hd, hs, hnd, fun r hr => (hroots r hr).2.trans_eq (seedGrid_last hn)⟩

/-- Every corrected low-degree endpoint deformation has exactly its degree
many distinct negative roots, uniformly for `0 < c ≤ 1`. -/
theorem endpointRow_low_roots {n : ℕ} (hn : n ≤ 9) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (endpointRow n c).Splits ∧ (endpointRow n c).roots.card = n ∧
      (endpointRow n c).roots.Nodup ∧ ∀ r ∈ (endpointRow n c).roots, r < 0 := by
  obtain ⟨hd, hs, hnd, hneg⟩ := endpointGamma_roots hn hc hc1
  have hpos : HasPosLeadingCoeff (endpointGamma n c) := by
    have heval : 0 < (endpointGamma n c).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, endpointGamma_coeff_zero hn]
      exact hc
    have hprod : 0 < ((endpointGamma n c).roots.map (fun r => (0 : ℝ) - r)).prod := by
      apply Multiset.prod_pos
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
      exact sub_pos.mpr (hneg r hr)
    rw [hs.eval_eq_prod_roots] at heval
    exact (mul_pos_iff_of_pos_right hprod).mp heval
  have hnn := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hs).mpr
    ⟨hpos, fun r hr => (hneg r hr).le⟩).1
  have h0 : 0 < (endpointGamma n c).coeff 0 := by rw [endpointGamma_coeff_zero hn]; exact hc
  have hpf := IsPFPolynomial.of_realRooted_nonneg hnn hs
  have hT := isRealRooted_gammaTransform_of_isRealRooted_of_hasNonnegCoeffs hd.le
    hpos.ne_zero hs hnn
  have hTd : (gammaTransform n (endpointGamma n c)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_gammaTransform_le _ _)
      (by rw [coeff_ambient_gammaTransform]; exact h0.ne')
  have hTnd := (nodup_roots_gammaTransform_iff hpf h0 hd.le).mpr
    ⟨hnd, by
      have hm := Nat.mod_lt n (by decide : 0 < 2)
      have he := Nat.mod_add_div n 2
      lia⟩
  have hTneg : ∀ r ∈ (gammaTransform n (endpointGamma n c)).roots, r < 0 :=
    roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne
    (hasNonnegCoeffs_gammaTransform hnn)
    (by rw [coeff_zero_gammaTransform]; exact h0.ne')
  rw [endpointRow_eq_gammaTransform hn]
  exact ⟨hT.2, (splits_iff_card_roots.mp hT.2).trans hTd, hTnd, hTneg⟩

end RealRooted.Applications.OEIS.A099759
