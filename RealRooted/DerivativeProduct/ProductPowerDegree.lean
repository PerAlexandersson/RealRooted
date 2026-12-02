module

public import RealRooted.DerivativeProduct.ProductPowerRoots
public import RealRooted.RootLocation.CommonInterlacer
import Mathlib.Tactic

/-!
# Leading signs for product-power maps

The top coefficient of `S_g p` depends only on the degree and leading coefficient of `p`.
In even degree it is positive for every positive-leading input, regardless of the sign of
`g`. This supplies the common-sign hypothesis in the transport step of
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial Set

namespace RealRooted

variable {w : ℝ[X]} {c : ℕ → ℝ} {g : ℝ[X]}

/-- The leading coefficient of a product-power image is the leading coefficient of the input
times that of the corresponding product power. -/
theorem leadingCoeff_derivProductPowMap_eq_mul (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k)
    (hg : g.natDegree ≠ 0) {J : Set ℝ} {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (derivProductPowMap w c g p).leadingCoeff =
      p.leadingCoeff * (derivProductPow w c g p.natDegree).leadingCoeff := by
  have hg0 : g ≠ 0 := fun h ↦ hg (h ▸ natDegree_zero)
  change (basisTransform (derivProductPow w c g) p).leadingCoeff = _
  have hdeg : (basisTransform (derivProductPow w c g) p).natDegree =
      p.natDegree * g.natDegree := (natDegree_derivProductPowMap hw hA hc0 hc hg hp).2
  rw [leadingCoeff, hdeg,
    coeff_basisTransform, Polynomial.sum_def]
  rw [Finset.sum_eq_single p.natDegree]
  · rw [coeff_natDegree, ← natDegree_derivProductPow hw hA hc0 hc hg0 p.natDegree,
      coeff_natDegree]
  · intro k hk hkn
    have hklt : k < p.natDegree := lt_of_le_of_ne (le_natDegree_of_mem_supp k hk) hkn
    rw [coeff_eq_zero_of_natDegree_lt (p := derivProductPow w c g k) (by
      rw [natDegree_derivProductPow hw hA hc0 hc hg0]
      exact Nat.mul_lt_mul_of_pos_right hklt (Nat.pos_of_ne_zero hg)), mul_zero]
  · intro hnot
    exact False.elim (hnot (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp.ne_zero)))

/-- Even product powers have positive leading coefficient, including for negative-leading
kernels. Associativity pairs the two halves into a self-product. -/
theorem leadingCoeff_derivProductPow_pos_of_even (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k)
    (hassoc : ∀ f q h : ℝ[X], derivProduct w c (derivProduct w c f q) h =
      derivProduct w c f (derivProduct w c q h))
    (hg : g ≠ 0) {n : ℕ} (hn : Even n) :
    0 < (derivProductPow w c g n).leadingCoeff := by
  obtain ⟨k, rfl⟩ := hn
  have hk := derivProductPow_ne_zero hw hA hc0 hc hg k
  rw [derivProductPow_add hc0 hassoc, leadingCoeff_derivProduct hw hA hc0 hc hk hk]
  exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hk))
    (lt_of_lt_of_le zero_lt_one (one_le_derivProductLeadingFactor hA hc0 hc _ _))

/-- In even source degree, interval preservation by a product-power map automatically has
positive output leading coefficients. -/
theorem mapsPosRealRootedIn_derivProductPowMap_of_even (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k)
    (hassoc : ∀ f q h : ℝ[X], derivProduct w c (derivProduct w c f q) h =
      derivProduct w c f (derivProduct w c q h))
    (hg : g.natDegree ≠ 0) {J : Set ℝ} {n : ℕ} (hn : Even n)
    (hT : ∀ p : ℝ[X], p.natDegree = n → IsRealRootedIn J p →
      (derivProductPowMap w c g p).Splits) :
    MapsPosRealRootedIn (derivProductPowMap w c g) n J := by
  intro p hpn hpos hp
  refine ⟨?_, hT p hpn hp⟩
  change 0 < _
  rw [leadingCoeff_derivProductPowMap_eq_mul hw hA hc0 hc hg hp, hpn]
  exact mul_pos hpos (leadingCoeff_derivProductPow_pos_of_even (g := g) hw hA hc0 hc hassoc
    (fun h ↦ hg (h ▸ natDegree_zero)) hn)

end RealRooted
