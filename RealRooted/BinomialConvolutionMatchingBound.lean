module

public import RealRooted.BinomialConvolutionMatching
public import RealRooted.Hermite.Basic
public import Mathlib.Analysis.Real.Sqrt
public import RealRooted.Hermite.Gaussian
import RealRooted.Hermite.Grace
import RealRooted.Hermite.Roots
import RealRooted.Apolarity
public import RealRooted.HermiteBiehler.Basic
import RealRooted.ExponentialRows.QuarticGaussian

/-!
# The sharp Hermite output interval of the matching derivative map

Let `a > 0`, `b ≥ 0`, `R ≥ 0`, `γ = 2b/a`, and let `h` bound the zeros of the probabilists'
Hermite polynomial `He_n` from above. If `f` has degree `n` and all its roots in `[-R, 0]`,
then every root of `A_{a,b} f` lies in

`[-(1/a) ((√γ h + √(γ h² + 4R)) / 2)², 0]`.

When `h` is the largest zero of `He_n`, the left endpoint is attained by `(u + R)ⁿ`. This is
the sharp output interval of the weighted-matching extension in RealRooted #2360.

The issue proves the bound by moving the input roots one at a time. Instead, we use Grace's
apolarity theorem. At a real point `x`, the value `A_{a,b} f(x)` is the finite Gaussian
evaluation, with variance parameter `b x`, of the translate `f(· + a x)`. That evaluation is
an apolar pairing with the homogeneous Hermite polynomial `H_n(·, b x)`. Hence if
`A_{a,b} f(x) = 0`, Grace's theorem puts a zero `√(-2 b x) ρ` of `H_n(·, b x)` into every
closed disk containing the roots `-a x - rᵢ` of the translate. Here `ρ` is a zero of `He_n`,
and the disk on the diameter `[-a x - R, -a x]` gives `-a x - R ≤ √(-2 b x) h`. The extremal
input `(u + R)ⁿ` is evaluated with the homogeneous Hermite identity.
-/

public section

open Polynomial Finset
open Set (Icc)

noncomputable section

namespace RealRooted

/-- The even-derivative operator with exponential coefficients is the finite heat diagonal. -/
theorem evenDerivativeOperator_exp_eq_heatDiagonal (c : ℝ) (p : ℝ[X]) :
    evenDerivativeOperator (fun k => c ^ k / k.factorial) p = heatDiagonal c p := by
  rw [evenDerivativeOperator_eq_sum_range (m := p.natDegree + 1) (by lia),
    heatDiagonal_eq_sum_even]

/-- At a real point, the matching derivative map is the heat operator at the frozen time
`b x`, evaluated at `a x`. -/
theorem eval_matchingDerivativeMap {a : ℝ} (ha : a ≠ 0) (b : ℝ) (p : ℝ[X]) (x : ℝ) :
    (matchingDerivativeMap a b p).eval x = (gaussianHeat (b * x) p).eval (a * x) := by
  rw [matchingDerivativeMap_apply, eval_comp, eval_mul, eval_C, eval_X,
    evenDerivativeOperator_exp_eq_heatDiagonal, eval_heatDiagonal]
  congr 2
  field_simp

/-- Gaussian evaluation of a real polynomial at a real variance parameter is real. -/
theorem im_gaussianEval_complexify (s : ℝ) (q : ℝ[X]) :
    (gaussianEval (s : ℂ) (complexify q)).im = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [complexify, Polynomial.map_add, gaussianEval_add, Complex.add_im,
      ← complexify, ← complexify, hp, hq, add_zero]
  | monomial n c =>
    have hm := map_hermiteHomogeneous Complex.ofRealHom 0 s n
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_zero] at hm
    rw [complexify, map_monomial, gaussianEval_monomial, Complex.ofRealHom_eq_coe, ← hm,
      ← Complex.ofReal_mul, Complex.ofReal_im]

/-- **Gaussian form of the heat operator.** `exp(s D²) p` evaluated at a real point `y` is
the finite Gaussian evaluation of the translate `p(· + y)`. -/
theorem ofReal_eval_gaussianHeat (s y : ℝ) (p : ℝ[X]) :
    (((gaussianHeat s p).eval y : ℝ) : ℂ) =
      gaussianEval (s : ℂ) ((complexify p).comp (X + C (y : ℂ))) := by
  have hmap : (complexify p).comp (X + C (y : ℂ)) = complexify (taylor y p) := by
    simp [complexify, taylor_apply, Polynomial.map_comp]
  apply Complex.ext
  · rw [Complex.ofReal_re, gaussianHeat, eval_taylorDifferentialOperator_exp_mul_sq]
  · rw [Complex.ofReal_im, hmap, im_gaussianEval_complexify]

/-- Gaussian evaluation of a shifted power is a homogeneous Hermite polynomial. -/
theorem gaussianEval_X_add_C_pow (s β : ℂ) (n : ℕ) :
    gaussianEval s ((X + C β) ^ n) = hermiteHomogeneous β s n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    rw [pow_succ', add_mul, gaussianEval_add, gaussianEval_X_mul, gaussianEval_C_mul,
      derivative_X_add_C_pow, gaussianEval_C_mul, Nat.add_sub_cancel, ih, ih',
      hermiteHomogeneous_add_two]
    push_cast
    ring

/-- Zeros of a homogeneous Hermite polynomial with real parameter `-c ≤ 0` are the real
numbers `√(2c) ρ` with `He_n(ρ) = 0`; in particular they are at most `√(2c) h` when `h` bounds
the zeros of `He_n`. -/
theorem re_le_of_isRoot_hermiteHomogeneousPoly {c h : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hh : ∀ ρ, (hermiteReal n).IsRoot ρ → ρ ≤ h) {z : ℂ}
    (hz : (hermiteHomogeneousPoly (-(c : ℂ)) n).IsRoot z) : z.re ≤ √(2 * c) * h := by
  have hz' : hermiteHomogeneous z (-(c : ℂ)) n = 0 := by
    simpa only [IsRoot.def, hermiteHomogeneousPoly, eval_hermiteHomogeneous] using hz
  rcases hc.eq_or_lt with rfl | hc
  · rw [Complex.ofReal_zero, neg_zero, hermiteHomogeneous_zero_right] at hz'
    rw [pow_eq_zero_iff'.mp hz' |>.1, Complex.zero_re, mul_zero, Real.sqrt_zero, zero_mul]
  set w : ℂ := ((√(2 * c) : ℝ) : ℂ)
  have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hw : w ^ 2 = -2 * -(c : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hroot : ((hermiteReal n).map Complex.ofRealHom).IsRoot (z / w) := by
    have hh' := hermiteHomogeneous_mul hw (z / w) n
    rw [mul_div_cancel₀ z hw0, hz'] at hh'
    exact (mul_eq_zero.mp hh'.symm).resolve_left (pow_ne_zero _ hw0)
  obtain ⟨ρ, hρ⟩ := (hermiteReal_splits n).mem_range_of_isRoot (hermiteReal_ne_zero n) hroot
  rw [Complex.ofRealHom_eq_coe] at hρ
  have hρr : (hermiteReal n).IsRoot ρ := by
    have := hroot
    rw [← hρ, IsRoot.def, eval_map, ← Complex.ofRealHom_eq_coe, eval₂_hom,
      Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at this
    exact this
  have hzw : z = w * ρ := by rw [hρ, mul_div_cancel₀ z hw0]
  rw [hzw, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (hh ρ hρr) (Real.sqrt_nonneg _)

/-- The roots of the translate `p(· + y)` of a `[-R, 0]`-rooted polynomial lie in the closed
disk on the diameter `[-y - R, -y]`. -/
theorem mem_closedBall_of_isRoot_complexify_comp {p : ℝ[X]} {R y : ℝ}
    (hp : IsRealRootedIn (Icc (-R) 0) p) {z : ℂ}
    (hz : ((complexify p).comp (X + C (y : ℂ))).IsRoot z) :
    z ∈ Metric.closedBall ((-y - R / 2 : ℝ) : ℂ) (R / 2) := by
  rw [IsRoot.def, eval_comp, eval_add, eval_X, eval_C] at hz
  obtain ⟨ρ, hρ⟩ := hp.2.1.mem_range_of_isRoot hp.1
    (show (p.map Complex.ofRealHom).IsRoot (z + y) from hz)
  have hρr : ρ ∈ p.roots := by
    rw [mem_roots hp.1, IsRoot.def]
    rw [complexify, ← hρ, eval_map, eval₂_at_apply, map_eq_zero] at hz
    exact hz
  have hmem := hp.2.2 ρ hρr
  rw [Complex.ofRealHom_eq_coe] at hρ
  have hz' : z = ((ρ - y : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, hρ]
    ring
  rw [hz', Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hmem.1, hmem.2]

/-- The real-number step of the output bound: a point `x` to the left of the bound violates
the root inequality `-a x - R ≤ √(-2 b x) h` delivered by Grace's theorem. -/
theorem lt_of_lt_matchingHermiteBound {a b R h x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hlt : x < -(1 / a) * ((√(2 * b / a) * h + √(2 * b / a * h ^ 2 + 4 * R)) / 2) ^ 2) :
    √(2 * -(b * x)) * h < -(a * x) - R := by
  set g := √(2 * b / a)
  set S := √(2 * b / a * h ^ 2 + 4 * R)
  have hg2 : g ^ 2 = 2 * b / a := Real.sq_sqrt (by positivity)
  have hS2 : S ^ 2 = 2 * b / a * h ^ 2 + 4 * R := Real.sq_sqrt (by positivity)
  set ξ := (g * h + S) / 2
  have haξ : ξ ^ 2 < -(a * x) := by
    have := mul_lt_mul_of_pos_left hlt ha
    rw [← mul_assoc, mul_neg, mul_one_div_cancel ha.ne', neg_one_mul] at this
    linarith
  have hx0 : x < 0 := by nlinarith [sq_nonneg ξ]
  set t := √(-(a * x))
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
  have ht2 : t ^ 2 = -(a * x) := Real.sq_sqrt (by nlinarith)
  have hsq : √(2 * -(b * x)) = g * t := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have htξ : ξ < t := (le_abs_self ξ).trans_lt (abs_lt_of_sq_lt_sq (ht2 ▸ haξ) ht0.le)
  have hgS : g * h ≤ S := (le_abs_self _).trans (Real.abs_le_sqrt (by
    rw [mul_pow, hg2]
    linarith))
  have hprod : (t - ξ) * (t - (g * h - S) / 2) = t ^ 2 - g * h * t - R := by
    linear_combination (h ^ 2 / 4) * hg2 - (1 / 4 : ℝ) * hS2
  have hpos : 0 < (t - ξ) * (t - (g * h - S) / 2) :=
    mul_pos (sub_pos.mpr htξ) (by linarith)
  rw [hsq, ← ht2]
  nlinarith

/-- **Sharp Hermite output bound** (RealRooted #2360, weighted-matching extension). Let
`a > 0`, `b ≥ 0`, `R ≥ 0`, let `p` have all roots in `[-R, 0]`, and let `h` bound the zeros of
`He_n`, `n = deg p`, from above. Then every root of `A_{a,b} p` is at least
`-(1/a) ((√γ h + √(γ h² + 4R)) / 2)²`, where `γ = 2b/a`. -/
theorem le_of_isRoot_matchingDerivativeMap {a b R h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : 0 ≤ R) {p : ℝ[X]} (hp : IsRealRootedIn (Icc (-R) 0) p)
    (hh : ∀ ρ, (hermiteReal p.natDegree).IsRoot ρ → ρ ≤ h) {x : ℝ}
    (hx : (matchingDerivativeMap a b p).IsRoot x) :
    -(1 / a) * ((√(2 * b / a) * h + √(2 * b / a * h ^ 2 + 4 * R)) / 2) ^ 2 ≤ x := by
  by_contra hlt
  have hbound := lt_of_lt_matchingHermiteBound ha hb hR (lt_of_not_ge hlt)
  have hx0 : x < 0 := by
    have := lt_of_not_ge hlt
    have : -(1 / a) * ((√(2 * b / a) * h + √(2 * b / a * h ^ 2 + 4 * R)) / 2) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by simp [ha.le]) (sq_nonneg _)
    linarith
  set n := p.natDegree
  set Q := (complexify p).comp (X + C ((a * x : ℝ) : ℂ))
  have hQdeg : Q.natDegree = n := by
    rw [natDegree_comp, complexify, natDegree_map, natDegree_X_add_C, mul_one]
  have hgauss : gaussianEval ((b * x : ℝ) : ℂ) Q = 0 := by
    rw [← ofReal_eval_gaussianHeat, ← eval_matchingDerivativeMap ha.ne', hx.eq_zero,
      Complex.ofReal_zero]
  obtain ⟨f, hf⟩ := exists_binomialLift_eq Q hQdeg.le
  obtain ⟨g, hg⟩ := exists_binomialLift_eq (hermiteHomogeneousPoly ((b * x : ℝ) : ℂ) n)
    (hermiteHomogeneousPoly_monic _ n).2.le
  have hap : AreApolar n f g := by
    rw [AreApolar, apolarPairing_eq_gaussianEval hf hg, hgauss]
  obtain ⟨z, hzmem, hzroot⟩ := exists_isRoot_mem_closedBall_of_areApolar
    (by linarith : 0 ≤ R / 2) (by rw [hf, hQdeg])
    (by rw [hg]; exact (hermiteHomogeneousPoly_monic _ n).2) hap
    (fun z hz => mem_closedBall_of_isRoot_complexify_comp hp (by rwa [hf] at hz))
  rw [hg, show ((b * x : ℝ) : ℂ) = -((-(b * x) : ℝ) : ℂ) by push_cast; ring] at hzroot
  have hre := re_le_of_isRoot_hermiteHomogeneousPoly (by nlinarith) hh hzroot
  rw [Metric.mem_closedBall, Complex.dist_eq] at hzmem
  have hzre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hzmem)).1
  rw [Complex.sub_re, Complex.ofReal_re] at hzre
  linarith

/-- **The output interval.** Under the hypotheses of `le_of_isRoot_matchingDerivativeMap`,
`A_{a,b} p` is rooted in `[-(1/a) ((√γ h + √(γ h² + 4R)) / 2)², 0]`, `γ = 2b/a`. -/
theorem IsRealRootedIn.matchingDerivativeMap_Icc {a b R h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : 0 ≤ R) {p : ℝ[X]} (hp : IsRealRootedIn (Icc (-R) 0) p)
    (hh : ∀ ρ, (hermiteReal p.natDegree).IsRoot ρ → ρ ≤ h) :
    IsRealRootedIn
      (Icc (-(1 / a) * ((√(2 * b / a) * h + √(2 * b / a * h ^ 2 + 4 * R)) / 2) ^ 2) 0)
      (RealRooted.matchingDerivativeMap a b p) := by
  obtain ⟨hne, hs, hroots⟩ :=
    IsRealRootedIn.matchingDerivativeMap ha hb (hp.mono Set.Icc_subset_Iic_self)
  exact ⟨hne, hs, fun r hr => ⟨le_of_isRoot_matchingDerivativeMap ha hb hR hp hh
    (isRoot_of_mem_roots hr), hroots r hr⟩⟩

/-- **Sharpness of the output bound.** If `h` is a zero of `He_n`, then the left endpoint
`-(1/a) ((√γ h + √(γ h² + 4R)) / 2)²`, `γ = 2b/a`, is a root of `A_{a,b}((u + R)ⁿ)`. -/
theorem isRoot_matchingDerivativeMap_X_add_C_pow {a b R h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : 0 ≤ R) {n : ℕ} (hroot : (hermiteReal n).IsRoot h) :
    (matchingDerivativeMap a b ((X + C R) ^ n)).IsRoot
      (-(1 / a) * ((√(2 * b / a) * h + √(2 * b / a * h ^ 2 + 4 * R)) / 2) ^ 2) := by
  set g := √(2 * b / a)
  set S := √(2 * b / a * h ^ 2 + 4 * R)
  have hg2 : g ^ 2 = 2 * b / a := Real.sq_sqrt (by positivity)
  have hS2 : S ^ 2 = 2 * b / a * h ^ 2 + 4 * R := Real.sq_sqrt (by positivity)
  set ξ := (g * h + S) / 2
  have hcomp : (complexify ((X + C R) ^ n)).comp (X + C ((a * (-(1 / a) * ξ ^ 2) : ℝ) : ℂ)) =
      (X + C (((-(g * ξ)) * h : ℝ) : ℂ)) ^ n := by
    have hβ : a * (-(1 / a) * ξ ^ 2) + R = -(g * ξ) * h := by
      field_simp
      linear_combination (-(1 / 4) : ℝ) * hS2 + (h ^ 2 / 4) * hg2
    rw [complexify, Polynomial.map_pow, Polynomial.map_add, map_X, map_C, pow_comp, add_comp,
      X_comp, C_comp, ← hβ, Complex.ofRealHom_eq_coe, add_assoc, ← C_add, Complex.ofReal_add]
  rw [IsRoot.def, eval_matchingDerivativeMap ha.ne', ← Complex.ofReal_eq_zero,
    ofReal_eval_gaussianHeat, hcomp, gaussianEval_X_add_C_pow, Complex.ofReal_mul]
  have hw : (((-(g * ξ)) : ℝ) : ℂ) ^ 2 = -2 * ((b * (-(1 / a) * ξ ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    push_cast
    rw [neg_sq, mul_pow, ← Complex.ofReal_pow, hg2]
    push_cast
    field_simp
  rw [hermiteHomogeneous_mul hw, eval_map, show ((h : ℝ) : ℂ) = Complex.ofRealHom h from rfl,
    eval₂_at_apply,
    hroot.eq_zero, map_zero, mul_zero]

/-- **The sharp output interval.** If `h` is the largest zero of `He_n`, then
`-(1/a) ((√γ h + √(γ h² + 4R)) / 2)²`, `γ = 2b/a`, is the least root of `A_{a,b} p` over all
degree-`n` polynomials `p` rooted in `[-R, 0]`. -/
theorem isLeast_isRoot_matchingDerivativeMap {a b R h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hR : 0 ≤ R) {n : ℕ} (hroot : (hermiteReal n).IsRoot h)
    (hmax : ∀ ρ, (hermiteReal n).IsRoot ρ → ρ ≤ h) :
    IsLeast {x | ∃ p : ℝ[X], p.natDegree = n ∧ IsRealRootedIn (Icc (-R) 0) p ∧
        (matchingDerivativeMap a b p).IsRoot x}
      (-(1 / a) * ((√(2 * b / a) * h + √(2 * b / a * h ^ 2 + 4 * R)) / 2) ^ 2) := by
  refine ⟨⟨(X + C R) ^ n, by rw [(monic_X_add_C R).natDegree_pow, natDegree_X_add_C,
    mul_one], ⟨pow_ne_zero _ (X_add_C_ne_zero R), (Splits.X_add_C R).pow _, fun s hs => ?_⟩,
    isRoot_matchingDerivativeMap_X_add_C_pow ha hb hR hroot⟩, ?_⟩
  · rw [roots_pow, roots_X_add_C, Multiset.mem_nsmul, Multiset.mem_singleton] at hs
    rw [hs.2]
    exact ⟨le_rfl, neg_nonpos.mpr hR⟩
  · rintro x ⟨p, hn, hp, hx⟩
    exact le_of_isRoot_matchingDerivativeMap ha hb hR hp (hn ▸ hmax) hx

end RealRooted
