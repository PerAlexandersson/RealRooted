module

public import RealRooted.Applications.OEIS.A272471.Recurrence
public import RealRooted.Applications.OEIS.A272471.ContractGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Applications.OEIS.A272471.NumeratorFamily
import Mathlib.Tactic

/-!
# Uniform signs for A272471 at its algebraic nodes

We apply the general contracting-cofactor criterion to the denominator factorization
in the unpublished manuscript «A272471 — a short proof for every row» (refereed
version, December 2026). The estimate starts at the first native row. It is the case
`g = 1` of `A272471.Numerator.eval_sign_pos_of_node_of_bounds`, where the contraction
bounds hold for every radius `r > 1`.
-/

public section

namespace RealRooted.Applications.OEIS.A272471

/-- Every admissible algebraic node has the expected strict evaluation sign,
for all native row indices including zero. -/
theorem eval_sign_pos_of_node {θ r p x : ℝ}
    (hr : 1 < r) (hp2 : 2 < p) (hp3 : p < 3)
    (hroot : coefficientPolynomial (r ^ 2) p = 0)
    (hx : x = (p - 1) ^ 2 - (r ^ 2 + 1 / r ^ 2))
    (hp : p = 2 * Real.cos θ * r)
    (hc0 : 0 < Real.cos θ) (hc1 : Real.cos θ < 1)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (n j : ℕ) (hnode : ((n + 3 : ℕ) : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (a272471Polynomial n).eval x := by
  have hr0 : 0 < r := by linarith
  obtain ⟨-, -, -, hbq, hq1, hq0⟩ := contraction_parameters hr hp2 hp3 (by nlinarith)
  rw [← Numerator.polynomial_one]
  exact Numerator.eval_sign_pos_of_node_of_bounds hr hp2 hp3 hbq hq1 hq0 hroot hx hp hc0 hc1
    hθ0 hθπ n j hnode

end RealRooted.Applications.OEIS.A272471
