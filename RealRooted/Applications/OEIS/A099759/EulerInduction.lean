module

public import RealRooted.Applications.OEIS.A099759.EulerIntervals
import RealRooted.Applications.OEIS.A099759.EulerStep
import RealRooted.Applications.OEIS.A099759.EulerSeedAmplitude
import RealRooted.Applications.OEIS.A099759.EulerSeedInterlacing

import RealRooted.Applications.OEIS.A099759.EulerCoefficients
import RealRooted.Applications.OEIS.A099759.EulerRows
import RealRooted.Interlacing.EulerPolynomialForcing

/-!
# All-rank strict interlacing of the A099759 interior rows

The seed certificates and the moving-interval polynomial-forcing step close
the induction from rank eight. The quantitative margin is retained for
restoring the two endpoint coefficients.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The complete interior-row induction, with its point-dependent amplitude bound. -/
theorem interiorRow_interlacing {n : ℕ} (hn : 8 ≤ n) :
    StrictInterl (interiorRow n) (interiorRow (n + 1)) ∧
      IsCoprime (interiorRow n) (interiorRow (n + 1)) ∧
      (∀ r, (interiorRow n).IsRoot r → r < 0) ∧
      (∀ r, (interiorRow (n + 1)).IsRoot r → r < 0) ∧
      EulerAmplitudeBound (amplitudeDomain n) (1 / 2) (amplitudeBudget n)
        (interiorRow n) (interiorRow (n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨hi, hc, hneg, hneg'⟩ := interiorRow_seed_interlacing
    exact ⟨hi, hc, hneg, hneg', interiorRow_seed_amplitude⟩
  | succ n hn ih =>
    obtain ⟨hi, hc, hneg, hneg', hb⟩ := ih
    obtain ⟨hi', hc', hneg'', hb', -⟩ := interiorRow_amplitude_step hn hi hc hneg hneg' hb
    exact ⟨hi', hc', hneg', hneg'', hb'⟩

/-- The strict derivative margin at every covered root, uniformly in the rank. -/
theorem interiorRow_root_margin {n : ℕ} (hn : 8 ≤ n) {t : ℝ}
    (ht : t ∈ amplitudeDomain n) (hr : (interiorRow (n + 1)).IsRoot (-t)) :
    2 * amplitudeBudget n t <
      |2 * t * (1 + t) * (interiorRow (n + 1)).derivative.eval (-t)| := by
  obtain ⟨hi, hc, hneg, hneg', hb⟩ := interiorRow_interlacing hn
  exact (interiorRow_amplitude_step hn hi hc hneg hneg' hb).2.2.2.2 t ht hr

/-- Every interior row from rank eight has exactly its degree many distinct negative roots. -/
theorem interiorRow_roots {n : ℕ} (hn : 8 ≤ n) :
    (interiorRow n).Splits ∧ (interiorRow n).roots.card = n - 2 ∧
      (interiorRow n).roots.Nodup ∧ ∀ r ∈ (interiorRow n).roots, r < 0 := by
  obtain ⟨hi, hc, hneg, -, -⟩ := interiorRow_interlacing hn
  exact ⟨hi.1.2, (splits_iff_card_roots.mp hi.1.2).trans (interiorRow_degree_pos hn).1,
    (hi.hasSimpleRoots_of_isCoprime hc).1.roots_nodup,
    fun r hr => hneg r ((mem_roots hi.1.1).mp hr)⟩

end RealRooted.Applications.OEIS.A099759
