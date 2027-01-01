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
sequences and polynomials.  It then combines bounded-degree root closedness with
the sign-normalized Hermite--Biehler correspondence: strict interlacing with positive
leading coefficients passes to coefficientwise limits along any filter
(`strictInterl_of_tendsto_coeff_of_hermiteBiehler`), and so does the zero-aware
interlacing relation `Interl` for Pólya-frequency pairs.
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
    Tendsto (fun k => (p k).eval z) atTop (𝓝 (p₀.eval z)) :=
  tendsto_eval_of_tendsto_coeff hdeg hdeg₀ hcoeff z

/-- A nonzero bounded-degree evaluation limit, along a nontrivial filter, of polynomials that are
eventually upper-half-plane stable or zero is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_of_eventually_of_tendsto_eval
    {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hp₀ : p₀ ≠ 0) (hdeg : ∀ i, (p i).natDegree ≤ N)
    (hstable : ∀ᶠ i in l, p i = 0 ∨ IsUpperHalfPlaneStable (p i))
    (heval : ∀ z, Tendsto (fun i => (p i).eval z) l (𝓝 (p₀.eval z))) :
    IsUpperHalfPlaneStable p₀ := by
  intro z hz hzero
  refine not_le_of_gt hz (roots_mem_of_eventually_of_tendsto_eval
    (S := {w : ℂ | w.im ≤ 0}) (isClosed_le Complex.continuous_im continuous_const) hdeg
    (hstable.mono fun i hi w hw => hi.elim (fun hi => by simp [hi] at hw) fun hi =>
      le_of_not_gt fun hwim => hi w hwim (mem_roots'.mp hw).2)
    heval z (mem_roots'.mpr ⟨hp₀, hzero⟩))

/-- A nonzero bounded-degree evaluation limit of upper-half-plane-stable-or-zero
polynomials is upper-half-plane stable. -/
theorem isUpperHalfPlaneStable_of_tendsto_eval_of_natDegree_le
    {p : ℕ → ℂ[X]} {p₀ : ℂ[X]} {N : ℕ}
    (hp₀ : p₀ ≠ 0) (hdeg : ∀ k, (p k).natDegree ≤ N)
    (hstable : ∀ k, p k = 0 ∨ IsUpperHalfPlaneStable (p k))
    (heval : ∀ z, Tendsto (fun k => (p k).eval z) atTop (𝓝 (p₀.eval z))) :
    IsUpperHalfPlaneStable p₀ :=
  isUpperHalfPlaneStable_of_eventually_of_tendsto_eval hp₀ hdeg (.of_forall hstable) heval

/-- **Hermite--Biehler closure of interlacing.** Let `p q : ι → ℝ[X]` have uniformly bounded
degree and converge coefficientwise along a nontrivial filter to `f` and `g` with positive
leading coefficients.  If eventually the Hermite--Biehler polynomial `q i + I p i` is
upper-half-plane stable or zero, then `f ≪ g`.  No degree relation between `f` and `g` is
assumed: it follows from the stability of the limit `g + I f`. -/
theorem strictInterl_of_tendsto_coeff_of_hermiteBiehler
    {ι : Type*} {l : Filter ι} [l.NeBot] {p q : ι → ℝ[X]} {f g : ℝ[X]} {N : ℕ}
    (hpdeg : ∀ i, (p i).natDegree ≤ N) (hqdeg : ∀ i, (q i).natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k)))
    (hstable : ∀ᶠ i in l, hermiteBiehlerPolynomial (q i) (p i) = 0 ∨
      IsUpperHalfPlaneStable (hermiteBiehlerPolynomial (q i) (p i)))
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g) :
    StrictInterl f g := by
  refine strictInterl_of_upperHalfPlaneStable_hermiteBiehler hg hf ?_
  have hHdeg : ∀ i, (hermiteBiehlerPolynomial (q i) (p i)).natDegree ≤ N := fun i =>
    (natDegree_add_le _ _).trans (max_le (by simpa [complexify] using hqdeg i)
      ((natDegree_C_mul_le _ _).trans (by simpa [complexify] using hpdeg i)))
  have hHcoeff : ∀ k, Tendsto (fun i => (hermiteBiehlerPolynomial (q i) (p i)).coeff k) l
      (𝓝 ((hermiteBiehlerPolynomial g f).coeff k)) := fun k => by
    simp only [hermiteBiehler_coeff]
    exact ((Complex.continuous_ofReal.tendsto _).comp (hq k)).add
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hp k)))
  refine isUpperHalfPlaneStable_of_eventually_of_tendsto_eval (fun h => hf.ne_zero ?_) hHdeg
    hstable (tendsto_eval_of_tendsto_coeff hHdeg (natDegree_le_of_tendsto_coeff hHdeg hHcoeff)
      hHcoeff)
  ext n
  simpa [hermiteBiehler_coeff] using congrArg (fun r => (r.coeff n).im) h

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
  refine .inr (.inr (strictInterl_of_tendsto_coeff_of_hermiteBiehler hpdeg hqdeg hpcoeff hqcoeff
    (.of_forall fun k => ?_)
    ((IsPFPolynomial.of_coeff_tendsto hp hpcoeff).hasNonnegCoeffs.pos_leadingCoeff hp₀zero)
    ((IsPFPolynomial.of_coeff_tendsto hq hqcoeff).hasNonnegCoeffs.pos_leadingCoeff hq₀zero)))
  rcases hinterl k with h | h | h
  · simpa [hermiteBiehlerPolynomial, h] using
      interl_of_pf_coeff_tendsto_of_natDegree_le_stable (hq k) one_ne_zero
  · simpa [hermiteBiehlerPolynomial, h] using
      interl_of_pf_coeff_tendsto_of_natDegree_le_stable (hp k) Complex.I_ne_zero
  · exact .inr (hermiteBiehlerForwardPos ((hq k).hasNonnegCoeffs.pos_leadingCoeff h.2.1.1)
      ((hp k).hasNonnegCoeffs.pos_leadingCoeff h.1.1) h)

end RealRooted
