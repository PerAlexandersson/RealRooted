module

public import RealRooted.ObreschkoffConverse
public import RealRooted.RootContinuity
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Converse
public import RealRooted.Basic.ProperPosition

/-!
# Interlacing closure under coefficientwise limits

This file proves that weak interlacing is preserved by coefficientwise limits
when both polynomial degrees stay fixed and all polynomials are monic. The
proof avoids choosing continuously ordered roots: interlacing makes every
real linear combination split, and polynomial root continuity passes that
property to the limit one combination at a time.
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted

/-- A coefficientwise limit of monic, fixed-degree weakly interlacing pairs
again weakly interlaces. -/
theorem interlaces_of_monic_of_coeff_tendsto
    {p q : ℕ → ℝ[X]} {p₀ q₀ : ℝ[X]} {n : ℕ}
    (hpMonic : ∀ k, (p k).Monic) (hqMonic : ∀ k, (q k).Monic)
    (hp₀Monic : p₀.Monic) (hq₀Monic : q₀.Monic)
    (hpDegree : ∀ k, (p k).natDegree = n)
    (hqDegree : ∀ k, (q k).natDegree = n + 1)
    (hp₀Degree : p₀.natDegree = n) (hq₀Degree : q₀.natDegree = n + 1)
    (hInterlaces : ∀ k, Interlaces (p k) (q k))
    (hpCoeff : ∀ i, Tendsto (fun k => (p k).coeff i) atTop (𝓝 (p₀.coeff i)))
    (hqCoeff : ∀ i, Tendsto (fun k => (q k).coeff i) atTop (𝓝 (q₀.coeff i))) :
    Interlaces p₀ q₀ := by
  have hp₀Splits : p₀.Splits :=
    splits_of_monic_of_coeff_tendsto hp₀Monic hpMonic
      (fun k => (hpDegree k).trans hp₀Degree.symm)
      (fun k => (hInterlaces k).2.1.2) hpCoeff
  have hAll : AllComboRealRooted p₀ q₀ := by
    intro α β
    by_cases hβ : β = 0
    · simpa [hβ] using hp₀Splits.C_mul α
    · let r₀ : ℝ[X] := q₀ + C (α / β) * p₀
      let r : ℕ → ℝ[X] := fun k => q k + C (α / β) * p k
      have hDegreeLt₀ : (C (α / β) * p₀).degree < q₀.degree :=
        degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt (by lia))
      have hDegreeLt : ∀ k, (C (α / β) * p k).degree < (q k).degree := fun k =>
        degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt (by rw [hpDegree k, hqDegree k]; lia))
      have hrDegree : ∀ k, (r k).natDegree = r₀.natDegree := fun k => by
        have h1 : (r k).natDegree = (q k).natDegree :=
          natDegree_add_eq_left_of_degree_lt (hDegreeLt k)
        have h2 : r₀.natDegree = q₀.natDegree := natDegree_add_eq_left_of_degree_lt hDegreeLt₀
        rw [h1, h2, hqDegree k, hq₀Degree]
      have hrSplits : ∀ k, (r k).Splits := fun k => by
        simpa [r, add_comm] using
          allComboRealRooted_of_strictInterl (hInterlaces k).toStrictInterl (α / β) 1
      have hrCoeff : ∀ i, Tendsto (fun k => (r k).coeff i) atTop 
          (𝓝 (r₀.coeff i)) := fun i => by
        simp only [r, r₀, coeff_add, coeff_C_mul]
        exact (hqCoeff i).add (tendsto_const_nhds.mul (hpCoeff i))
      have hr₀Splits : r₀.Splits :=
        splits_of_monic_of_coeff_tendsto (hq₀Monic.add_of_left hDegreeLt₀)
          (fun k => (hqMonic k).add_of_left (hDegreeLt k)) hrDegree hrSplits hrCoeff
      have heq : C β * r₀ = C α * p₀ + C β * q₀ := by
        dsimp only [r₀]
        rw [mul_add, ← mul_assoc, ← C_mul, show β * (α / β) = α by field_simp, add_comm]
      exact heq ▸ hr₀Splits.C_mul β
  have hsucc : q₀.natDegree = p₀.natDegree + 1 := by rw [hp₀Degree, hq₀Degree]
  have hor : StrictInterl p₀ q₀ ∨ StrictInterl q₀ p₀ :=
    strictInterl_of_allComboRealRooted hp₀Monic.ne_zero hp₀Splits
      hq₀Monic.ne_zero hAll.right_splits hAll (Or.inl hsucc.symm)
  exact (StrictInterl.forward_of_orientation_of_succDegree hsucc hor).toInterlaces hsucc.symm

end RealRooted
