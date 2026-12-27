module

public import RealRooted.CoefficientShape.LiuMao

/-!
# Euler-numerator form of the Ehrhart product corollary

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.

Source: `Papers/arxiv_2609_11589/Main.lean`, the algebraic step of the binary and finite-product
Ehrhart corollaries. Yanxin Liu and Jianxi Mao, *Preservation of log-concavity under Hadamard
products*, arXiv:2609.11589, Corollary 5.1 (Corollary 15 in the current extracted text).

We use the existing `polynomialValueEulerNumerator`, with coefficient hypotheses at the
numerator's intrinsic degree. For Ehrhart polynomials `p` and `q`, the geometric identification
is `h*(P × Q) = polynomialValueEulerNumerator (p * q)`; the finite-product result includes the
empty product. This module proves the algebraic conclusion without introducing a second
h*-polynomial definition. The baseline has no general lattice-polytope or h*-polynomial API,
so the geometric identification and existence of Ehrhart polynomials remain outside this port.
-/

public section

open Polynomial

namespace RealRooted.LiuMao

/-- A polynomial's LC-NIZ coefficient condition extends to every degree cap. -/
theorem LCNIZ.coeff_extend {p : ℝ[X]} (hp : LCNIZ p.natDegree p.coeff) (d : ℕ) :
    LCNIZ d p.coeff :=
  (hp.glc fun _ hk => coeff_eq_zero_of_natDegree_lt hk).lcniz d

/-- Binary Euler-numerator product closure with hypotheses and conclusion at intrinsic degrees.
For Ehrhart polynomials, these are the h*-polynomials of the factors and their product. -/
theorem lcniz_polynomialValueEulerNumerator_mul {p q : ℝ[X]}
    (hp : LCNIZ (polynomialValueEulerNumerator p).natDegree
      (polynomialValueEulerNumerator p).coeff)
    (hq : LCNIZ (polynomialValueEulerNumerator q).natDegree
      (polynomialValueEulerNumerator q).coeff) :
    LCNIZ (polynomialValueEulerNumerator (p * q)).natDegree
      (polynomialValueEulerNumerator (p * q)).coeff := by
  have h : LCNIZ (p * q).natDegree (polynomialValueEulerNumerator (p * q)).coeff :=
    coeffLCNIZ_polynomialValueEulerNumerator_mul p q
      (hp.coeff_extend p.natDegree) (hq.coeff_extend q.natDegree)
  exact (h.glc fun k hk =>
    coeff_eq_zero_of_natDegree_lt
      ((natDegree_polynomialValueEulerNumerator_le _).trans_lt hk)).lcniz _

/-- Finite-product Euler-numerator closure, including the empty product.
Applied to Ehrhart polynomials this is the algebraic part of the finite-product h* corollary. -/
theorem lcniz_polynomialValueEulerNumerator_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, LCNIZ (polynomialValueEulerNumerator (p i)).natDegree
      (polynomialValueEulerNumerator (p i)).coeff) :
    LCNIZ (polynomialValueEulerNumerator (∏ i ∈ s, p i)).natDegree
      (polynomialValueEulerNumerator (∏ i ∈ s, p i)).coeff := by
  refine Finset.prod_induction p
    (fun q => LCNIZ (polynomialValueEulerNumerator q).natDegree
      (polynomialValueEulerNumerator q).coeff)
    (fun _ _ => lcniz_polynomialValueEulerNumerator_mul) ?_ hp
  simp only [polynomialValueEulerNumerator_one, natDegree_one]
  refine ⟨fun k hk => ?_, fun k hk hkd => by lia, fun i j k hij hjk hkd _ _ => by lia⟩
  obtain rfl : k = 0 := by lia
  simp

end RealRooted.LiuMao
