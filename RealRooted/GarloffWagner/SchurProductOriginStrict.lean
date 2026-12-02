module

public import RealRooted.GarloffWagner.SchurProductOrigin
public import Mathlib.Algebra.Polynomial.FieldDivision
import RealRooted.GarloffWagner.SchurProductStrict
import RealRooted.MultiplierSequence.ProperPositionPF
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.WagnerX.ListInterlacing
import Mathlib.Tactic

/-!
# Strict Schur products after removing the forced origin factor

For a nonproportional ordered PF pair `f ≪ g`, the origin factor of `f`
also divides `g`. If the PF kernel has positive constant coefficient and
degree larger than that origin multiplicity, the two factorial products,
after division by the common origin factor, are coprime and directed
interlacing. Both quotients have simple real roots.

Source: unpublished manuscript, origin classification in RealRooted #2685,
https://github.com/PerAlexandersson/RealRooted/issues/2685.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Removing a power of `X` preserves the PF property. -/
theorem IsPFPolynomial.of_X_pow_mul {f : ℝ[X]} {m : ℕ}
    (hf : IsPFPolynomial (X ^ m * f)) : IsPFPolynomial f := by
  induction m with
  | zero => simpa only [pow_zero, one_mul] using hf
  | succ m ih =>
    apply ih
    exact hf.of_X_sub_C_mul_factor (u := 0)
      (by rw [map_zero, sub_zero, pow_succ', mul_assoc])

/-- Directed interlacing descends through a common power of `X`. -/
theorem StrictInterl.of_X_pow_mul {f g : ℝ[X]} {m : ℕ}
    (hfg : StrictInterl (X ^ m * f) (X ^ m * g)) : StrictInterl f g := by
  induction m with
  | zero => simpa only [pow_zero, one_mul] using hfg
  | succ m ih =>
    apply ih
    apply StrictInterl.of_mul_X_sub_C_both (r := 0)
    simpa only [map_zero, sub_zero, pow_succ', mul_assoc] using hfg

/-- The right polynomial of an ordered PF pair has at least as large an
origin multiplicity. Applying the variable-shift duality also covers equal
degrees and repeated roots. -/
theorem StrictInterl.rootMultiplicity_zero_le {f g : ℝ[X]}
    (hfg : StrictInterl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) :
    f.rootMultiplicity 0 ≤ g.rootMultiplicity 0 := by
  have h := (strictInterl_mul_X_of_strictInterl_of_nonneg hfg
    hf.hasNonnegCoeffs hg.hasNonnegCoeffs).rootMultiplicity_bounds 0
  have heq : (X * f).rootMultiplicity 0 = f.rootMultiplicity 0 + 1 := by
    simpa only [map_zero, sub_zero, pow_one, mul_comm] using
      rootMultiplicity_mul_X_sub_C_pow (a := (0 : ℝ)) (n := 1) hfg.1.1
  rw [heq, Nat.add_sub_cancel] at h
  exact h.2

/-- Every iterated derivative of a PF polynomial is PF, including zero. -/
private theorem isPFPolynomial_iterate_derivative {p : ℝ[X]}
    (hp : IsPFPolynomial p) (m : ℕ) : IsPFPolynomial (Polynomial.derivative^[m] p) := by
  induction m with
  | zero => exact hp
  | succ m ih => simpa only [Function.iterate_succ_apply'] using ih.derivative

/-- Positive constant and linear coefficients of the derivative kernel
follow from the strict degree bound. -/
private theorem coeff_zero_one_iterate_derivative_pos {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) {m : ℕ} (hm : m < p.natDegree) :
    0 < (Polynomial.derivative^[m] p).coeff 0 ∧ 0 < (Polynomial.derivative^[m] p).coeff 1 := by
  constructor
  · rw [coeff_iterate_derivative, zero_add, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr (le_refl m))
      (hp.coeff_pos_of_coeff_zero_pos hp0 hm.le)
  · rw [coeff_iterate_derivative, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr (by lia : m ≤ 1 + m))
      (hp.coeff_pos_of_coeff_zero_pos hp0 (by lia : 1 + m ≤ p.natDegree))

/-- Factoring out the forced origin power makes a nonproportional ordered
PF pair strictly separated by every positive-constant PF kernel of larger
degree. The endpoint includes coprimality and simplicity of both quotients;
the original outputs may retain a repeated origin root. -/
theorem StrictInterl.factorialHadamardProduct_div_X_pow {f g p : ℝ[X]}
    (hfg : StrictInterl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g)
    (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0)
    (hprop : ∀ c : ℝ, g ≠ C c * f) (hdeg : f.rootMultiplicity 0 < p.natDegree) :
    let F := factorialHadamardProduct f p /ₘ X ^ f.rootMultiplicity 0
    let G := factorialHadamardProduct g p /ₘ X ^ f.rootMultiplicity 0
    StrictInterl F G ∧ IsCoprime F G ∧ HasSimpleRoots F ∧ HasSimpleRoots G := by
  let m := f.rootMultiplicity 0
  obtain ⟨F, hF, hF0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hfg.1.1 0
  simp only [map_zero, sub_zero] at hF hF0
  have hgdvd : X ^ m ∣ g := by
    simpa only [map_zero, sub_zero] using
      (le_rootMultiplicity_iff hfg.2.1.1).mp (hfg.rootMultiplicity_zero_le hf hg)
  obtain ⟨G, hG⟩ := hgdvd
  have hFpf : IsPFPolynomial F :=
    IsPFPolynomial.of_X_pow_mul (by rwa [← hF])
  have hGpf : IsPFPolynomial G :=
    IsPFPolynomial.of_X_pow_mul (by rwa [← hG])
  have hFG : StrictInterl F G :=
    StrictInterl.of_X_pow_mul (m := m) (by rwa [← hF, ← hG])
  have hFconst : F.coeff 0 ≠ 0 := by rwa [X_dvd_iff] at hF0
  have hFGprop : ∀ c : ℝ, G ≠ C c * F := by
    intro c hc
    apply hprop c
    rw [hG, hc, hF]
    ring
  have hkernel := coeff_zero_one_iterate_derivative_pos hp hp0 hdeg
  have hstrict := hFG.factorialHadamardProduct_right_of_not_proportional hFpf hGpf
    (isPFPolynomial_iterate_derivative hp m) hFconst hkernel.1.ne' hkernel.2.ne' hFGprop
  have hsimple := hstrict.1.hasSimpleRoots_of_isCoprime hstrict.2
  have hquotf : factorialHadamardProduct f p /ₘ X ^ m =
      factorialHadamardProduct F (Polynomial.derivative^[m] p) := by
    rw [hF, factorialHadamardProduct_X_pow_mul_left]
    exact mul_divByMonic_cancel_left _ (monic_X.pow m)
  have hquotg : factorialHadamardProduct g p /ₘ X ^ m =
      factorialHadamardProduct G (Polynomial.derivative^[m] p) := by
    rw [hG, factorialHadamardProduct_X_pow_mul_left]
    exact mul_divByMonic_cancel_left _ (monic_X.pow m)
  dsimp only
  change StrictInterl (factorialHadamardProduct f p /ₘ X ^ m)
    (factorialHadamardProduct g p /ₘ X ^ m) ∧ _
  rw [hquotf, hquotg]
  exact ⟨hstrict.1, hstrict.2, hsimple⟩

/-- Divisibility by an origin power survives the factorial product, and
monic division recovers its exact cofactor. -/
private theorem factorialHadamardProduct_eq_X_pow_mul_divByMonic
    {f p : ℝ[X]} {m : ℕ} (h : X ^ m ∣ f) :
    factorialHadamardProduct f p =
      X ^ m * (factorialHadamardProduct f p /ₘ X ^ m) := by
  obtain ⟨F, rfl⟩ := h
  rw [factorialHadamardProduct_X_pow_mul_left,
    mul_divByMonic_cancel_left _ (monic_X.pow m)]

/-- The normalized gcd of the two factorial products is exactly the forced
origin factor. This is equivalent to coprimality after that factor is removed. -/
theorem StrictInterl.gcd_factorialHadamardProduct {f g p : ℝ[X]}
    (hfg : StrictInterl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g)
    (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0)
    (hprop : ∀ c : ℝ, g ≠ C c * f) (hdeg : f.rootMultiplicity 0 < p.natDegree) :
    gcd (factorialHadamardProduct f p) (factorialHadamardProduct g p) =
      X ^ f.rootMultiplicity 0 := by
  let m := f.rootMultiplicity 0
  have hdf : X ^ m ∣ f := by
    simpa only [map_zero, sub_zero] using pow_rootMultiplicity_dvd f 0
  have hdg : X ^ m ∣ g := by
    simpa only [map_zero, sub_zero] using
      (le_rootMultiplicity_iff hfg.2.1.1).mp (hfg.rootMultiplicity_zero_le hf hg)
  have hcop := (hfg.factorialHadamardProduct_div_X_pow hf hg hp hp0 hprop hdeg).2.1
  have hunit := hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hone := normalize_eq_one.mpr hunit
  rw [NormalizedGCDMonoid.normalize_gcd] at hone
  change gcd (factorialHadamardProduct f p) (factorialHadamardProduct g p) = X ^ m
  conv_lhs =>
    rw [factorialHadamardProduct_eq_X_pow_mul_divByMonic hdf,
      factorialHadamardProduct_eq_X_pow_mul_divByMonic hdg, _root_.gcd_mul_left,
      (monic_X.pow m).normalize_eq_self, hone, mul_one]

end RealRooted
