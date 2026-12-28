module

public import RealRooted.IntervalPreservers.SeparationDefect
import RealRooted.IntervalPreservers.InputMoments
import RealRooted.QuadraticRoot
import Mathlib.Tactic.ComputeDegree

/-!
# The linear quadratic separator

We homogenize the affine coefficient expressions in `e:separator` from
`t:sharp`, §4 of the interval-preserver manuscript. All outputs lie in one
three-dimensional polynomial space.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The second coefficient used in `e:separator`, zero in input degree one. -/
@[expose] def secondInputCoeff (n : ℕ) (p : ℝ[X]) : ℝ :=
  if 2 ≤ n then p.coeff (n - 2) else 0

/-- The homogenization of `e:separator`. The functional `H` is instantiated
with `endpointPenalty n j m` in the separation construction (`t:sharp`). -/
@[expose] def quadraticSeparator (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := C (p.coeff n) * X ^ 2 + C (p.coeff (n - 1) + t * p.coeff n) * X +
    C ((2 * secondInputCoeff n p +
      ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * p.coeff n - w * H p) / 4)
  map_add' p q := by
    simp only [secondInputCoeff, coeff_add, map_add]
    split_ifs <;> simp only [div_eq_mul_inv, map_add, map_sub, map_mul, C_0] <;> ring
  map_smul' c p := by
    change C ((c • p).coeff n) * X ^ 2 +
      C ((c • p).coeff (n - 1) + t * (c • p).coeff n) * X +
      C ((2 * secondInputCoeff n (c • p) +
        ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * (c • p).coeff n -
          w * H (c • p)) / 4) = c • _
    simp only [H.map_smul, smul_eq_mul]
    simp only [secondInputCoeff, smul_eq_C_mul, coeff_C_mul]
    split_ifs <;> simp only [div_eq_mul_inv, map_add, map_sub, map_mul, C_0] <;> ring

/-- The homogenized quadratic has a fixed three-dimensional output space
(`e:separator`). -/
theorem quadraticSeparator_degree_le_two (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) : (quadraticSeparator n j m t w ε H p).natDegree ≤ 2 := by
  change (C (p.coeff n) * X ^ 2 + C (p.coeff (n - 1) + t * p.coeff n) * X +
    C ((2 * secondInputCoeff n p +
      ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * p.coeff n - w * H p) / 4)).natDegree ≤ 2
  compute_degree

/-- The resulting separator has rank at most three (`t:sharp`). -/
theorem quadraticSeparator_rank_le_three (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) : Module.rank ℝ (quadraticSeparator n j m t w ε H).range ≤ 3 := by
  have hsub : (quadraticSeparator n j m t w ε H).range ≤ degreeLT ℝ 3 := by
    rintro q ⟨p, rfl⟩
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by
      exact_mod_cast Nat.lt_succ_of_le (quadraticSeparator_degree_le_two n j m t w ε H p))
  calc
    Module.rank ℝ (quadraticSeparator n j m t w ε H).range ≤
        Module.rank ℝ (degreeLT ℝ 3) := Submodule.rank_mono hsub
    _ = 3 := by
      rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis (degreeLT.basis ℝ 3)]
      simp

/-- The quadratic coefficient is the input leading coordinate (`e:separator`). -/
theorem quadraticSeparator_coeff_two (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    (quadraticSeparator n j m t w ε H p).coeff 2 = p.coeff n := by
  change (C (p.coeff n) * X ^ 2 + C (p.coeff (n - 1) + t * p.coeff n) * X +
    C ((2 * secondInputCoeff n p +
      ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * p.coeff n - w * H p) / 4)).coeff 2 = _
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

/-- The linear coefficient in the homogenized separator (`e:separator`). -/
theorem quadraticSeparator_coeff_one (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    (quadraticSeparator n j m t w ε H p).coeff 1 = p.coeff (n - 1) + t * p.coeff n := by
  change (C (p.coeff n) * X ^ 2 + C (p.coeff (n - 1) + t * p.coeff n) * X +
    C ((2 * secondInputCoeff n p +
      ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * p.coeff n - w * H p) / 4)).coeff 1 = _
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

/-- The separator lowers its degree when the leading input coordinate
vanishes (`t:sharp`, lower-degree tests). -/
theorem quadraticSeparator_degree_le_one (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (hp : p.coeff n = 0) :
    (quadraticSeparator n j m t w ε H p).natDegree ≤ 1 := by
  change (C (p.coeff n) * X ^ 2 + C (p.coeff (n - 1) + t * p.coeff n) * X +
    C ((2 * secondInputCoeff n p +
      ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * p.coeff n - w * H p) / 4)).natDegree ≤ 1
  rw [hp, C_0, zero_mul, zero_add]
  compute_degree

/-- Vanishing of both top input coordinates leaves a constant output
(`t:sharp`, lower-degree tests). -/
theorem quadraticSeparator_degree_eq_zero (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (h0 : p.coeff n = 0)
    (h1 : p.coeff (n - 1) = 0) :
    (quadraticSeparator n j m t w ε H p).natDegree = 0 := by
  simp [quadraticSeparator, h0, h1]

/-- For a missed degree at least two, the separator preserves the degree
filtration on the whole polynomial space (`t:sharp`). -/
theorem quadraticSeparator_filtration (n j m : ℕ) (hn : 2 ≤ n) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    (quadraticSeparator n j m t w ε H p).natDegree ≤ p.natDegree := by
  by_cases hp : 2 ≤ p.natDegree
  · exact (quadraticSeparator_degree_le_two n j m t w ε H p).trans hp
  have hpn : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  by_cases hp0 : p.natDegree = 0
  · have hpn1 : p.coeff (n - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    change (C (p.coeff n) * X ^ 2 + C (p.coeff (n - 1) + t * p.coeff n) * X +
      C ((2 * secondInputCoeff n p +
        ((j : ℝ) - 2 * t * j + (1 - m) * t ^ 2 + ε) * p.coeff n - w * H p) / 4)).natDegree ≤ _
    rw [hpn, hpn1, mul_zero, add_zero, C_0, zero_mul, zero_add, zero_mul, zero_add, hp0]
    simp
  · exact (quadraticSeparator_degree_le_one n j m t w ε H p hpn).trans (by lia)

/-- Every monic input in degree `n-1` gives a monic linear output
(`t:sharp`, lower-degree tests). -/
theorem quadraticSeparator_monic_pred (n j m : ℕ) (hn : 1 ≤ n) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (hp : p.Monic) (hdeg : p.natDegree = n - 1) :
    (quadraticSeparator n j m t w ε H p).Monic ∧
      (quadraticSeparator n j m t w ε H p).natDegree = 1 := by
  have hpn : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  have h1 : (quadraticSeparator n j m t w ε H p).coeff 1 = 1 := by
    rw [quadraticSeparator_coeff_one, hpn, mul_zero, add_zero, ← hdeg,
      coeff_natDegree, hp.leadingCoeff]
  have hd : (quadraticSeparator n j m t w ε H p).natDegree = 1 := by
    apply le_antisymm (quadraticSeparator_degree_le_one n j m t w ε H p hpn)
    apply le_natDegree_of_ne_zero
    rw [h1]
    norm_num
  refine ⟨?_, hd⟩
  change (quadraticSeparator n j m t w ε H p).leadingCoeff = 1
  rw [← coeff_natDegree, hd, h1]

/-- Monic degree-`n` inputs give genuine monic quadratics (`e:separator`). -/
theorem quadraticSeparator_monic_degree (n j m : ℕ) (t w ε : ℝ)
    (H : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (hp : p.Monic) (hdeg : p.natDegree = n) :
    (quadraticSeparator n j m t w ε H p).Monic ∧
      (quadraticSeparator n j m t w ε H p).natDegree = 2 := by
  have h2 : (quadraticSeparator n j m t w ε H p).coeff 2 = 1 := by
    rw [quadraticSeparator_coeff_two, ← hdeg, coeff_natDegree, hp.leadingCoeff]
  have hd : (quadraticSeparator n j m t w ε H p).natDegree = 2 := by
    apply le_antisymm (quadraticSeparator_degree_le_two n j m t w ε H p)
    apply le_natDegree_of_ne_zero
    rw [h2]
    norm_num
  refine ⟨?_, hd⟩
  change (quadraticSeparator n j m t w ε H p).leadingCoeff = 1
  rw [← coeff_natDegree, hd, h2]

/-- The coefficients of the output give the desired discriminant exactly
for every monic interval input of positive degree (`e:separator`). -/
theorem quadraticSeparator_discriminant (u : List ℝ) (hn : 1 ≤ u.length)
    (j m : ℕ) (t w ε : ℝ) (H : ℝ[X] →ₗ[ℝ] ℝ) :
    let q := quadraticSeparator u.length j m t w ε H (input u)
    discrim (q.coeff 2) (q.coeff 1) (q.coeff 0) =
      separationDefect j m t u + w * H (input u) - ε := by
  by_cases htwo : 2 ≤ u.length
  · have hlead : (input u).coeff u.length = 1 := by
      simpa only [← input_natDegree u, coeff_natDegree] using (input_monic u).leadingCoeff
    have hsum := input_first_moment u (by lia)
    have hsum2 := input_second_moment u htwo
    dsimp only
    simp only [quadraticSeparator, LinearMap.coe_mk, AddHom.coe_mk, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, hlead, secondInputCoeff, ite_eq_left htwo]
    norm_num [discrim]
    simp only [separationDefect]
    rw [hsum, hsum2]
    ring
  · have hlen : u.length = 1 := by lia
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, u = [a] := by
      cases u with
      | nil => simp at hlen
      | cons a u =>
        cases u with
        | nil => exact ⟨a, rfl⟩
        | cons b u => simp at hlen
    simp [input, quadraticSeparator, secondInputCoeff, separationDefect, discrim]
    ring

end

end

end RealRooted.IntervalPreservers
