module

public import RealRooted.FiniteFreeAdditive
import RealRooted.ElementaryDifferential
import RealRooted.LiebSokalOperator.Linearity
public import RealRooted.Multiaffine.Reciprocal
public import RealRooted.Polarization
public import RealRooted.LiebSokalOperator

/-!
# Finite-free additive convolution differential identity

This module contains the algebraic bridge from polarized multiaffine
polynomials to finite-free additive convolution.  Stability and
real-rootedness preservation are deliberately left to a later layer.
-/

public section

open Polynomial BigOperators

namespace RealRooted

noncomputable section

private theorem signedMultiaffineReciprocal_polarization_eq_sum
    (d : ℕ) (p : ℂ[X]) :
    signedMultiaffineReciprocal (polarization d p) =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.C
          ((-1 : ℂ) ^ (d - i) * p.coeff (d - i) / (d.choose i : ℂ)) *
          MvPolynomial.esymm (Fin d) ℂ i := by
  rw [polarization_eq_sum]
  rw [signedMultiaffineReciprocal_sum]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel]
  rw [signedMultiaffineReciprocal_C_mul
      (MvPolynomial.IsMultiaffine.esymm _),
    signedMultiaffineReciprocal_esymm d (d - i) (by lia)]
  rw [Nat.sub_sub_self hi']
  rw [Nat.choose_symm hi']
  rw [← mul_assoc, ← MvPolynomial.C_mul]
  congr 1
  ring_nf

private theorem polarization_reflect_eq_sum (d : ℕ) (p : ℂ[X]) :
    polarization d p =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C (p.coeff (d - j) / (d.choose j : ℂ)) *
          MvPolynomial.esymm (Fin d) ℂ (d - j) := by
  rw [polarization_eq_sum]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm hj']

private theorem diagonal_applyNegDifferential_term
    (d i j : ℕ) (hij : i + j ≤ d) (a b : ℂ) :
    diagonalProjection d
        (applyNegDifferential
          (MvPolynomial.C ((-1 : ℂ) ^ (d - i) * a / (d.choose i : ℂ)) *
            MvPolynomial.esymm (Fin d) ℂ i)
          (MvPolynomial.C (b / (d.choose j : ℂ)) *
            MvPolynomial.esymm (Fin d) ℂ (d - j))) =
      Polynomial.C
          ((-1 : ℂ) ^ d * a * b *
            ((i + j).choose j : ℂ) * (d.choose (d - i - j) : ℂ) /
              ((d.choose i : ℂ) * (d.choose j : ℂ))) *
        Polynomial.X ^ (d - i - j) := by
  rw [applyNegDifferential_C_mul_left, applyNegDifferential_C_mul_right,
    applyNegDifferential_esymm i (d - j), ite_eq_left (by lia : i ≤ d - j)]
  simp only [Fintype.card_fin]
  simp only [← MvPolynomial.smul_eq_C_mul, map_smul]
  rw [map_nsmul, diagonalProjection_esymm]
  simp only [Polynomial.smul_eq_C_mul, nsmul_eq_mul]
  rw [show d + i - (d - j) = i + j by lia,
    show d - j - i = d - i - j by lia,
    ← Nat.choose_symm (Nat.le_add_right i j)]
  simp only [Nat.add_sub_cancel_left]
  rw [show ((i + j).choose j : ℂ[X]) = Polynomial.C ((i + j).choose j : ℂ) by simp]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hsign : (-1 : ℂ) ^ (d - i) * (-1) ^ i = (-1) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel (by lia : i ≤ d)]
  linear_combination (a * b * (i + j).choose j * (d.choose (d - i - j) : ℂ) /
    ((d.choose i : ℂ) * (d.choose j : ℂ))) * hsign

private theorem sum_square_eq_triangle
    {A : Type*} [AddCommMonoid A] (d : ℕ) (F : ℕ → ℕ → A) :
    (∑ i ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (d + 1), if i + j ≤ d then F i j else 0) =
    ∑ i ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (d + 1 - i), F i j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := Finset.mem_range.mp hi
  lia

private theorem C_map_finiteFreeAdditiveConvolutionCoeff
    (d k : ℕ) (p q : ℝ[X]) :
    Polynomial.C
        (Complex.ofRealHom (finiteFreeAdditiveConvolutionCoeff d p q k)) =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C
            ((finiteFreeAdditiveConvolutionGamma d i (k - i) : ℂ) *
              (p.map Complex.ofRealHom).coeff (d - i) *
              (q.map Complex.ofRealHom).coeff (d - (k - i))) := by
  simp only [finiteFreeAdditiveConvolutionCoeff, map_sum, map_mul, Polynomial.coeff_map,
    Complex.ofRealHom_eq_coe]

/- One polarized pair evaluates to its triangular convolution summand. -/
private theorem diagonal_applyNegDifferential_polarization_term
    (d : ℕ) (p q : ℝ[X]) (i j : ℕ) (hj : j ≤ d) :
    diagonalProjection d
        (applyNegDifferential
          (MvPolynomial.C ((-1 : ℂ) ^ (d - i) *
            (p.map Complex.ofRealHom).coeff (d - i) / (d.choose i : ℂ)) *
            MvPolynomial.esymm (Fin d) ℂ i)
          (MvPolynomial.C ((q.map Complex.ofRealHom).coeff (d - j) /
            (d.choose j : ℂ)) * MvPolynomial.esymm (Fin d) ℂ (d - j))) =
      if i + j ≤ d then
        Polynomial.C
            ((-1 : ℂ) ^ d *
              (finiteFreeAdditiveConvolutionGamma d i j : ℂ) *
              (p.map Complex.ofRealHom).coeff (d - i) *
              (q.map Complex.ofRealHom).coeff (d - j)) *
          Polynomial.X ^ (d - i - j)
      else 0 := by
  by_cases hij : i + j ≤ d
  · rw [ite_eq_left hij, diagonal_applyNegDifferential_term d i j hij]
    have hgamma :
        (finiteFreeAdditiveConvolutionGamma d i j : ℂ) =
          ((i + j).choose j : ℂ) * (d.choose (d - i - j) : ℂ) /
            ((d.choose i : ℂ) * (d.choose j : ℂ)) := by
      rw [finiteFreeAdditiveConvolutionGamma_eq_choose_ratio d i j hij]
      have hchoose : d.choose (i + j) = d.choose (d - i - j) := by
        simpa only [Nat.sub_sub] using (Nat.choose_symm hij).symm
      rw [hchoose]
      simp only [Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_natCast]
    rw [hgamma]
    congr 1
    ring_nf
  · rw [ite_eq_right hij]
    have hijd : ¬ i ≤ d - j := by
      intro h
      exact hij ((Nat.le_sub_iff_add_le hj).mp h)
    rw [applyNegDifferential_C_mul_left,
      applyNegDifferential_C_mul_right,
      applyNegDifferential_esymm i (d - j), ite_eq_right hijd]
    simp

/- The square sum of polarized terms restricts to the convolution triangle. -/
private theorem sum_diagonal_applyNegDifferential_polarization_eq_triangle
    (d : ℕ) (p q : ℝ[X]) :
    (∑ i ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (d + 1),
        diagonalProjection d
          (applyNegDifferential
            (MvPolynomial.C ((-1 : ℂ) ^ (d - i) *
              (p.map Complex.ofRealHom).coeff (d - i) / (d.choose i : ℂ)) *
              MvPolynomial.esymm (Fin d) ℂ i)
            (MvPolynomial.C ((q.map Complex.ofRealHom).coeff (d - j) /
              (d.choose j : ℂ)) * MvPolynomial.esymm (Fin d) ℂ (d - j)))) =
      ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1 - i),
          Polynomial.C
              ((-1 : ℂ) ^ d *
                (finiteFreeAdditiveConvolutionGamma d i j : ℂ) *
                (p.map Complex.ofRealHom).coeff (d - i) *
                (q.map Complex.ofRealHom).coeff (d - j)) *
            Polynomial.X ^ (d - i - j) := by
  trans ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
    if i + j ≤ d then
      Polynomial.C ((-1 : ℂ) ^ d * (finiteFreeAdditiveConvolutionGamma d i j : ℂ) *
        (p.map Complex.ofRealHom).coeff (d - i) *
        (q.map Complex.ofRealHom).coeff (d - j)) * Polynomial.X ^ (d - i - j)
    else 0
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      diagonal_applyNegDifferential_polarization_term d p q i j
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · exact sum_square_eq_triangle d _

/- One triangular row is the corresponding mapped convolution coefficient. -/
private theorem sum_finiteFreeAdditiveGamma_row
    (d m : ℕ) (p q : ℝ[X]) :
    (∑ k ∈ Finset.range (m + 1),
      Polynomial.C
          ((-1 : ℂ) ^ d *
            (finiteFreeAdditiveConvolutionGamma d k (m - k) : ℂ) *
            (p.map Complex.ofRealHom).coeff (d - k) *
            (q.map Complex.ofRealHom).coeff (d - (m - k))) *
        Polynomial.X ^ (d - k - (m - k))) =
      Polynomial.C ((-1 : ℂ) ^ d) *
        (Polynomial.C
            (Complex.ofRealHom (finiteFreeAdditiveConvolutionCoeff d p q m)) *
          Polynomial.X ^ (d - m)) := by
  rw [C_map_finiteFreeAdditiveConvolutionCoeff, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.sub_sub_sub_cancel_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp only [← mul_assoc, ← Polynomial.C_mul]

/-- Signed reciprocal polarization followed by negative differential
evaluation and diagonal projection realizes finite-free additive convolution.
The identity is algebraic; it does not assert stability or real-rootedness. -/
theorem diagonal_applyNegDifferential_signedPolarization
    (d : ℕ) (p q : ℝ[X]) :
    diagonalProjection d
        (applyNegDifferential
          (signedMultiaffineReciprocal
            (polarization d (p.map Complex.ofRealHom)))
          (polarization d (q.map Complex.ofRealHom))) =
      Polynomial.C ((-1 : ℂ) ^ d) *
        (finiteFreeAdditiveConvolution d p q).map Complex.ofRealHom := by
  rw [signedMultiaffineReciprocal_polarization_eq_sum]
  rw [polarization_reflect_eq_sum]
  rw [applyNegDifferential_doubleSum]
  rw [map_sum]
  simp_rw [map_sum]
  rw [sum_diagonal_applyNegDifferential_polarization_eq_triangle]
  rw [← Finset.sum_range_diag_flip]
  unfold finiteFreeAdditiveConvolution
  rw [Polynomial.map_sum]
  simp_rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _hm
  exact sum_finiteFreeAdditiveGamma_row d m p q

end

end RealRooted
