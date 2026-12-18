module

public import RealRooted.HermiteBiehler
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Closure
public import RealRooted.PFPolynomial
import RealRooted.SamePhaseInterlacing
import RealRooted.HermiteBiehler.ConverseLowDegree
import RealRooted.HermiteBiehler.Forward
public import RealRooted.HermiteBiehler.Basic

/-!
# Closure of Pólya-frequency polynomials and interlacing

This file proves coefficientwise sequential closure for Pólya-frequency
sequences and polynomials.  Its final theorem combines bounded-degree root
closedness with the sign-normalized Hermite--Biehler correspondence to retain
the orientation of the zero-aware interlacing relation `Interl`.
-/

public section

open Filter Matrix Polynomial Topology

noncomputable section

namespace RealRooted

/-- Pointwise limits of Pólya-frequency sequences are Pólya-frequency. -/
theorem IsPolyaFreqSeq.of_tendsto
    {a : ℕ → ℕ → ℝ} {a₀ : ℕ → ℝ}
    (ha : ∀ k, IsPolyaFreqSeq (a k))
    (hlim : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (a₀ i))) :
    IsPolyaFreqSeq a₀ := by
  rw [IsPolyaFreqSeq]
  apply Matrix.IsTotallyNonneg.of_tendsto (fun k => ha k)
  intro i j
  by_cases hji : j ≤ i
  · simpa [toeplitz_apply, hji] using hlim (i - j)
  · simp [toeplitz_apply, hji]

/-- Coefficientwise limits of Pólya-frequency polynomials are
Pólya-frequency.  No degree bound is needed for this coefficient-sequence
statement. -/
theorem IsPFPolynomial.of_coeff_tendsto
    {p : ℕ → ℝ[X]} {p₀ : ℝ[X]}
    (hp : ∀ k, IsPFPolynomial (p k))
    (hlim : ∀ i, Tendsto (fun k => (p k).coeff i) atTop (𝓝 (p₀.coeff i))) :
    IsPFPolynomial p₀ := by
  apply IsPFPolynomial.of_polyaFreqSeq
  exact IsPolyaFreqSeq.of_tendsto (fun k => (hp k).to_sequence) hlim

/-- In a coefficientwise continuous polynomial family, the locus of
Pólya-frequency polynomials is closed. -/
theorem isClosed_isPFPolynomial
    {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    (p : T → ℝ[X])
    (hcoeff : ∀ i : ℕ, Continuous fun t => (p t).coeff i) :
    IsClosed {t | IsPFPolynomial (p t)} := by
  apply IsSeqClosed.isClosed
  intro u t hu hut
  exact IsPFPolynomial.of_coeff_tendsto hu fun i =>
    ((hcoeff i).tendsto t).comp hut

/-- Uniform degree bounds turn coefficientwise convergence into pointwise
evaluation convergence. -/
theorem Polynomial.tendsto_eval_of_coeff_tendsto_of_natDegree_le
    {p : ℕ → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hdeg : ∀ k, (p k).natDegree ≤ N) (hdeg₀ : p₀.natDegree ≤ N)
    (hcoeff : ∀ i, Tendsto (fun k => (p k).coeff i) atTop (𝓝 (p₀.coeff i)))
    (z : ℂ) :
    Tendsto (fun k => (p k).eval z) atTop (𝓝 (p₀.eval z)) := by
  have hsum : Tendsto
      (fun k => ∑ i ∈ Finset.range (N + 1), (p k).coeff i * z ^ i)
      atTop
      (𝓝 (∑ i ∈ Finset.range (N + 1), p₀.coeff i * z ^ i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (hcoeff i).mul_const (z ^ i)
  rw [show (fun k => (p k).eval z) =
      fun k => ∑ i ∈ Finset.range (N + 1), (p k).coeff i * z ^ i by
    funext k
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg k)) z]
  rw [show p₀.eval z =
      ∑ i ∈ Finset.range (N + 1), p₀.coeff i * z ^ i by
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg₀) z]
  exact hsum

/-- A nonzero bounded-degree evaluation limit of upper-half-plane-stable-or-zero
polynomials is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_of_tendsto_eval_of_natDegree_le
    {p : ℕ → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hp₀ : p₀ ≠ 0) (hdeg : ∀ k, (p k).natDegree ≤ N)
    (hstable : ∀ k, p k = 0 ∨ IsUpperHalfPlaneStable (p k))
    (heval : ∀ z, Tendsto (fun k => (p k).eval z) atTop (𝓝 (p₀.eval z))) :
    IsUpperHalfPlaneStable p₀ := by
  intro z hz hzero
  have hzroot : z ∈ p₀.roots := mem_roots'.mpr ⟨hp₀, hzero⟩
  have hzclosed : z ∈ {w : ℂ | w.im ≤ 0} := by
    apply Polynomial.roots_mem_of_tendsto_eval_of_natDegree_le
      (isClosed_le Complex.continuous_im continuous_const) hdeg
      (fun k w hw => ?_) heval z hzroot
    rcases hstable k with hkzero | hkstable
    · simp [hkzero] at hw
    · exact le_of_not_gt fun hwim => hkstable w hwim (mem_roots'.mp hw).2
  exact (not_le_of_gt hz) hzclosed

private theorem interl_of_pf_coeff_tendsto_of_natDegree_le_stable {f : ℝ[X]}
    (hf : IsPFPolynomial f) {c : ℂ} (hc : c ≠ 0) :
    C c * complexify f = 0 ∨ IsUpperHalfPlaneStable (C c * complexify f) := by
  by_cases h : f = 0
  · simp [h]
  · exact .inr
      ((isUpperHalfPlaneStable_complexify_of_splits (hf.ne_zero_and_splits h).2 h).C_mul hc)

/-- Uniformly bounded-degree coefficientwise limits preserve zero-aware
interlacing for Pólya-frequency polynomial pairs. -/
theorem interl_of_pf_coeff_tendsto_of_natDegree_le
    {p q : ℕ → ℝ[X]} {p₀ q₀ : ℝ[X]} {N : ℕ}
    (hp : ∀ k, IsPFPolynomial (p k))
    (hq : ∀ k, IsPFPolynomial (q k))
    (hinterl : ∀ k, Interl (p k) (q k))
    (hpdeg : ∀ k, (p k).natDegree ≤ N)
    (hqdeg : ∀ k, (q k).natDegree ≤ N)
    (hpcoeff : ∀ i, Tendsto (fun k => (p k).coeff i) atTop
      (𝓝 (p₀.coeff i)))
    (hqcoeff : ∀ i, Tendsto (fun k => (q k).coeff i) atTop
      (𝓝 (q₀.coeff i))) :
    Interl p₀ q₀ := by
  by_cases hp₀zero : p₀ = 0
  · exact Or.inl hp₀zero
  by_cases hq₀zero : q₀ = 0
  · exact Or.inr (Or.inl hq₀zero)
  refine .inr (.inr (strictInterl_of_upperHalfPlaneStable_hermiteBiehler
    ((IsPFPolynomial.of_coeff_tendsto hq hqcoeff).hasNonnegCoeffs.pos_leadingCoeff hq₀zero)
    ((IsPFPolynomial.of_coeff_tendsto hp hpcoeff).hasNonnegCoeffs.pos_leadingCoeff hp₀zero) ?_))
  have hHdeg : ∀ k, (hermiteBiehlerPolynomial (q k) (p k)).natDegree ≤ N := fun k =>
    (natDegree_add_le _ _).trans (max_le (by simpa [complexify] using hqdeg k)
      ((natDegree_C_mul_le _ _).trans (by simpa [complexify] using hpdeg k)))
  have hHcoeff : ∀ i, Tendsto (fun k => (hermiteBiehlerPolynomial (q k) (p k)).coeff i) atTop
      (𝓝 ((hermiteBiehlerPolynomial q₀ p₀).coeff i)) := fun i => by
    simp only [hermiteBiehler_coeff]
    exact ((Complex.continuous_ofReal.tendsto _).comp (hqcoeff i)).add
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hpcoeff i)))
  have hH₀deg : (hermiteBiehlerPolynomial q₀ p₀).natDegree ≤ N :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => tendsto_nhds_unique (hHcoeff i)
      (tendsto_const_nhds.congr fun k =>
        (coeff_eq_zero_of_natDegree_lt ((hHdeg k).trans_lt hi)).symm)
  refine isUpperHalfPlaneStable_of_tendsto_eval_of_natDegree_le (fun h => hp₀zero ?_) hHdeg
    (fun k => ?_) (Polynomial.tendsto_eval_of_coeff_tendsto_of_natDegree_le hHdeg hH₀deg hHcoeff)
  · ext n
    simpa [hermiteBiehler_coeff] using congrArg (fun r => (r.coeff n).im) h
  rcases hinterl k with h | h | h
  · simpa [hermiteBiehlerPolynomial, h] using
      interl_of_pf_coeff_tendsto_of_natDegree_le_stable (hq k) one_ne_zero
  · simpa [hermiteBiehlerPolynomial, h] using
      interl_of_pf_coeff_tendsto_of_natDegree_le_stable (hp k) Complex.I_ne_zero
  · exact .inr (hermiteBiehlerForwardPos ((hq k).hasNonnegCoeffs.pos_leadingCoeff h.2.1.1)
      ((hp k).hasNonnegCoeffs.pos_leadingCoeff h.1.1) h)

end RealRooted
