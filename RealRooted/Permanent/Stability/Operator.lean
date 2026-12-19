module

import RealRooted.LiebSokalPointwise
public import RealRooted.Multiaffine
public import RealRooted.MultivariateStability

/-!
# The stability-preserving operator in the monotone-column proof

This file isolates the analytic step in Proposition 3.3 of P. Brändén,
J. Haglund, M. Visontai, and D. G. Wagner, *Proof of the monotone column
permanent conjecture*, arXiv:1010.2565v2. The repository's pointwise
Lieb--Sokal theorem proves a weighted form of the operator directly.
-/

public section

open scoped BigOperators

namespace RealRooted

noncomputable section

/-- If `P` is real stable, then adjoining a fresh variable by
`k P + z D_c P` preserves real stability for positive `k` and a nonnegative
direction `c`. This is the operator used in the Ferrers-matrix induction of
Brändén--Haglund--Visontai--Wagner, Proposition 3.3. -/
theorem MvRealStable.positive_C_mul_add_fresh_mul_directionalPDeriv
    {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℝ}
    (hP : MvRealStable P) (c : σ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (k : ℝ) (hk : 0 < k) :
    MvRealStable
      (MvPolynomial.C k * MvPolynomial.rename some P +
        MvPolynomial.X none *
          MvPolynomial.rename some (directionalPDeriv c P)) := by
  let d : σ → ℝ := fun i => c i / k
  have hscale : directionalPDeriv c P = MvPolynomial.C k * directionalPDeriv d P := by
    simp only [directionalPDeriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← MvPolynomial.C_mul, show k * d i = c i from mul_div_cancel₀ _ hk.ne']
  have hstable := (hP.directionalPDeriv_pencil d fun i => div_nonneg (hc i) hk.le).C_mul hk.ne'
  convert hstable using 1
  rw [hscale, map_mul, MvPolynomial.rename_C]
  ring

end

end RealRooted
