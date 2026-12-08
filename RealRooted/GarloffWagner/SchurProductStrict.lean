module

public import RealRooted.GarloffWagner.Algebra
public import RealRooted.PFPolynomial
public import RealRooted.SimpleRoots
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.MultiplierSequence.PolyaSchur.Schur
import RealRooted.MultiplierSequence.PolyaSchur.SchurSimple
import RealRooted.Linear
import RealRooted.Wronskian.ZeroSet
import Mathlib.Tactic

/-!
# Strict interlacing under Schur's factorial product

Schur's root-separation theorem also handles a simple zero at the origin:
factoring out `X` differentiates the other input. Consequently, a real-rooted
pencil whose constant and linear coefficients are linearly independent is
sent to a pencil of simple polynomials by every PF factorial multiplier with
nonzero constant and linear coefficients.

The two images are coprime. For an ordered PF input pair, the existing
Garloff--Wagner theorem fixes the orientation, giving genuine strict
interlacing even when the multiplier truncates the degrees. The inputs may
have repeated or common roots. This supplies the strictness step for the
factored bipartite series in RealRooted issue #2685.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Schur's factorial product has simple roots when the left input has a
simple zero at the origin and the right PF input has nonzero linear
coefficient. Factoring out `X` replaces the right input by its derivative. -/
theorem IsPFPolynomial.hasSimpleRoots_factorialHadamardProduct_of_coeff_zero
    {f p : ℝ[X]} (hp : IsPFPolynomial p) (hf : f.Splits)
    (hf0 : f.coeff 0 = 0) (hf1 : f.coeff 1 ≠ 0) (hp1 : p.coeff 1 ≠ 0) :
    HasSimpleRoots (RealRooted.factorialHadamardProduct f p) := by
  have hdiv : f.divX.Splits :=
    (DegreeDropReversal.splits_iff_divX_splits_of_coeff_zero hf0).mp hf
  have hdiv0 : f.divX.coeff 0 ≠ 0 := by simpa [coeff_divX] using hf1
  have hder0 : p.derivative.coeff 0 ≠ 0 := by simpa [coeff_derivative] using hp1
  have hs := hp.derivative.hasSimpleRoots_factorialHadamardProduct hdiv hdiv0 hder0
  have hconst : (RealRooted.factorialHadamardProduct f.divX p.derivative).coeff 0 ≠ 0 := by
    simpa using mul_ne_zero hdiv0 hder0
  have hfactor : RealRooted.factorialHadamardProduct f p =
      X * RealRooted.factorialHadamardProduct f.divX p.derivative := by
    conv_lhs => rw [DegreeDropReversal.eq_X_mul_divX_of_coeff_zero hf0]
    rw [factorialHadamardProduct_comm (X * f.divX) p,
      factorialHadamardProduct_X_mul_right,
      factorialHadamardProduct_comm p.derivative f.divX]
  rw [hfactor]
  exact hs.X_mul (by simpa only [IsRoot.def, ← coeff_zero_eq_eval_zero] using hconst)

/-- A nonzero vector cannot annihilate two independent coefficient columns. -/
private theorem coeff_zero_or_one_ne_zero_linearCombo {f g : ℝ[X]}
    (hdet : f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0 ≠ 0)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (C a * f + C b * g).coeff 0 ≠ 0 ∨ (C a * f + C b * g).coeff 1 ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : a * f.coeff 0 + b * g.coeff 0 = 0 := by
    simpa only [coeff_add, coeff_C_mul] using h.1
  have h1 : a * f.coeff 1 + b * g.coeff 1 = 0 := by
    simpa only [coeff_add, coeff_C_mul] using h.2
  have ha : a * (f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0) = 0 := by
    linear_combination g.coeff 1 * h0 - g.coeff 0 * h1
  have hb : b * (f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0) = 0 := by
    linear_combination f.coeff 0 * h1 - f.coeff 1 * h0
  exact hab.elim (fun h => h ((mul_eq_zero.mp ha).resolve_right hdet))
    (fun h => h ((mul_eq_zero.mp hb).resolve_right hdet))

/-- Every nontrivial image pencil under a PF factorial multiplier has simple
roots if the input pencil is real-rooted and its constant and linear
coefficient columns are independent. No input simplicity or degree bound is
required. -/
theorem AllComboRealRooted.hasSimpleRoots_factorialHadamardProduct
    {f g p : ℝ[X]} (hfg : AllComboRealRooted f g) (hp : IsPFPolynomial p)
    (hp0 : p.coeff 0 ≠ 0) (hp1 : p.coeff 1 ≠ 0)
    (hdet : f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0 ≠ 0)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    HasSimpleRoots
      (C a * factorialHadamardProduct f p + C b * factorialHadamardProduct g p) := by
  have hc := coeff_zero_or_one_ne_zero_linearCombo hdet hab
  have hs : HasSimpleRoots (factorialHadamardProduct (C a * f + C b * g) p) := by
    by_cases h0 : (C a * f + C b * g).coeff 0 = 0
    · exact hp.hasSimpleRoots_factorialHadamardProduct_of_coeff_zero (hfg a b) h0
        (hc.resolve_left (fun h => h h0)) hp1
    · exact hp.hasSimpleRoots_factorialHadamardProduct (hfg a b) h0 hp0
  simpa only [factorialHadamardProduct_add_left, factorialHadamardProduct_C_mul_left]
    using hs

/-- The two factorial-product images of a real-rooted pencil are coprime if
the constant and linear coefficient columns of the input are independent
and the PF multiplier has nonzero constant and linear coefficients. -/
theorem AllComboRealRooted.isCoprime_factorialHadamardProduct
    {f g p : ℝ[X]} (hfg : AllComboRealRooted f g) (hp : IsPFPolynomial p)
    (hp0 : p.coeff 0 ≠ 0) (hp1 : p.coeff 1 ≠ 0)
    (hdet : f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0 ≠ 0) :
    IsCoprime (factorialHadamardProduct f p) (factorialHadamardProduct g p) := by
  let F := factorialHadamardProduct f p
  let G := factorialHadamardProduct g p
  have hs (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) : HasSimpleRoots (C a * F + C b * G) :=
    hfg.hasSimpleRoots_factorialHadamardProduct hp hp0 hp1 hdet hab
  have hF : HasSimpleRoots F := by simpa using hs 1 0 (Or.inl one_ne_zero)
  have hFs : F.Splits :=
    (factorialHadamardProduct_eq_zero_or_splits_of_isPFPolynomial
      hfg.left_splits hp).resolve_left hF.ne_zero
  change IsCoprime F G
  apply isCoprime_of_no_common_real_root_of_isRealRooted hF.ne_zero hFs
  intro r hfr hgr
  have hnonzero : -F.derivative.eval r ≠ 0 :=
    neg_ne_zero.mpr (hF.eval_derivative_ne_zero hfr)
  have hsimple := hs (G.derivative.eval r) (-F.derivative.eval r) (Or.inr hnonzero)
  have hroot :
      (C (G.derivative.eval r) * F + C (-F.derivative.eval r) * G).IsRoot r := by
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, hfr.eq_zero, hgr.eq_zero,
      mul_zero, add_zero]
  apply hsimple.eval_derivative_ne_zero hroot
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_add, eval_mul, eval_C]
  ring

/-- A fixed PF factorial multiplier separates an ordered PF pair whenever
the constant and linear coefficient columns are independent. The result
includes coprimality, so the interlacing is genuinely strict. Degree
truncation and equal output degrees are allowed. -/
theorem StrictInterl.factorialHadamardProduct_right {f g p : ℝ[X]}
    (hfg : StrictInterl f g) (hf : IsPFPolynomial f) (hg : IsPFPolynomial g)
    (hp : IsPFPolynomial p) (hp0 : p.coeff 0 ≠ 0) (hp1 : p.coeff 1 ≠ 0)
    (hdet : f.coeff 0 * g.coeff 1 - f.coeff 1 * g.coeff 0 ≠ 0) :
    StrictInterl (factorialHadamardProduct f p) (factorialHadamardProduct g p) ∧
      IsCoprime (factorialHadamardProduct f p) (factorialHadamardProduct g p) := by
  have hall := allComboRealRooted_of_strictInterl hfg
  have hF : HasSimpleRoots (factorialHadamardProduct f p) := by
    simpa using hall.hasSimpleRoots_factorialHadamardProduct hp hp0 hp1 hdet
      (a := 1) (b := 0) (Or.inl one_ne_zero)
  have hG : HasSimpleRoots (factorialHadamardProduct g p) := by
    simpa using hall.hasSimpleRoots_factorialHadamardProduct hp hp0 hp1 hdet
      (a := 0) (b := 1) (Or.inr one_ne_zero)
  have hweak := StrictInterl.interl_factorialHadamardProduct_right hf hg hp hfg
  exact ⟨hweak.toStrictInterl_of_ne hF.ne_zero hG.ne_zero,
    hall.isCoprime_factorialHadamardProduct hp hp0 hp1 hdet⟩

/-- A fixed PF factorial multiplier strictly separates every nonproportional
ordered PF pair whose left constant coefficient is nonzero. Common and
repeated input roots are allowed; no separate coefficient determinant test
is needed. -/
theorem StrictInterl.factorialHadamardProduct_right_of_not_proportional
    {f g p : ℝ[X]} (hfg : StrictInterl f g)
    (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hp : IsPFPolynomial p)
    (hf0 : f.coeff 0 ≠ 0) (hp0 : p.coeff 0 ≠ 0) (hp1 : p.coeff 1 ≠ 0)
    (hprop : ∀ c : ℝ, g ≠ C c * f) :
    StrictInterl (factorialHadamardProduct f p) (factorialHadamardProduct g p) ∧
      IsCoprime (factorialHadamardProduct f p) (factorialHadamardProduct g p) := by
  apply hfg.factorialHadamardProduct_right hf hg hp hp0 hp1
  intro hdet
  obtain ⟨c, hc⟩ :=
    (hfg.coeff_zero_mul_coeff_one_eq_iff_C_mul
      (hf.hasNonnegCoeffs.pos_leadingCoeff hfg.1.1)
      (hg.hasNonnegCoeffs.pos_leadingCoeff hfg.2.1.1) hf0).mp (sub_eq_zero.mp hdet)
  exact hprop c hc

/-- In the successive-degree case, nonproportionality is automatic. This
strict factorial-product theorem still applies when the output degrees
agree because the fixed multiplier truncates both inputs. -/
theorem StrictInterl.factorialHadamardProduct_right_of_natDegree_lt
    {f g p : ℝ[X]} (hfg : StrictInterl f g)
    (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hp : IsPFPolynomial p)
    (hf0 : f.coeff 0 ≠ 0) (hp0 : p.coeff 0 ≠ 0) (hp1 : p.coeff 1 ≠ 0)
    (hdeg : f.natDegree < g.natDegree) :
    StrictInterl (factorialHadamardProduct f p) (factorialHadamardProduct g p) ∧
      IsCoprime (factorialHadamardProduct f p) (factorialHadamardProduct g p) := by
  apply hfg.factorialHadamardProduct_right_of_not_proportional hf hg hp hf0 hp0 hp1
  intro c hc
  have hle : (C c * f).natDegree ≤ f.natDegree := natDegree_C_mul_le c f
  rw [← hc] at hle
  exact (not_le_of_gt hdeg) hle

end RealRooted
