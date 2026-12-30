module

public import RealRooted.Interlacing.QuadraticOrbitPringsheim
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The critical strip `ρ_* ≤ ρ < 2` of the quadratic differential orbit

For `0 ≤ ρ < 2` the analytic inverse of the moment series of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` is `φ = q H` with `q(x) = 1 - ρ x + x²` and
`H(x) = (2 / δ) (arctan ((2 x - ρ) / δ) + arctan (ρ / δ))`, `δ = √(4 - ρ²)`
(`quadraticOrbitInverse`, RealRooted issue #2110).  Below `ρ_* = 2 sin (π / 4 + 1 / 2)`
(`quadraticOrbitRhoStar`) `φ' > 0` on `[0, ∞)` and every large row has a nonreal zero
(`IsQuadraticDifferentialOrbit.nonreal_root_of_lt_rhoStar`).  RealRooted issue #2114, §5,
describes the strip `ρ_* ≤ ρ < 2`: with `θ = arcsin (ρ / 2)` and `v ≥ 1` the solution of
`arctan v + 1 / (2 v) = θ`, the *conditional* upper endpoint of a limiting root measure (if
real-rooted rows occur at arbitrarily large indices) is `b = 4 v / (δ (1 + v²))`.  It equals
`1 / cos (π / 4 + 1 / 2)` at `ρ_*`.  Above `ρ_*` the upper density vanishes as a square root;
at `ρ_*` the critical point is degenerate, `φ' = φ'' = 0` and `φ''' = 4 / δ² > 0`.

This file proves the unconditional, real-variable part of §5:

* `quadraticOrbitStripParam`, `quadraticOrbitStripParam_spec`, `quadraticOrbitStripParam_unique`:
  the parameter `v(ρ)`; `quadraticOrbitStripParam_rhoStar`: `v(ρ_*) = 1`;
  `one_lt_quadraticOrbitStripParam`: `v(ρ) > 1` for `ρ > ρ_*`;
* `quadraticOrbitStripEndpoint`, `quadraticOrbitStripEndpoint_rhoStar`: the conditional endpoint
  `b(ρ) = 4 v / (δ (1 + v²))` and `b(ρ_*) = 1 / cos (π / 4 + 1 / 2)`;
* `quadraticOrbitStripCriticalPoint`, `quadraticOrbitStripCriticalPoint_pos`,
  `deriv_quadraticOrbitInverse_pos_of_lt_stripCritical`,
  `deriv_quadraticOrbitInverse_stripCritical`, `quadraticOrbitInverse_stripCritical`:
  `a = (ρ - δ v) / 2 > 0` is the first positive critical point of `φ`, with critical value
  `φ(a) = 1 / b(ρ)`; this is the analogue of §2 that locates `b` as `1 / φ(a)`;
* `iteratedDeriv_two_quadraticOrbitInverse_stripCritical`:
  `φ''(a) = 2 (1 - v²) / (δ v (1 + v²))`, negative for `ρ > ρ_*`
  (`iteratedDeriv_two_quadraticOrbitInverse_stripCritical_neg`, square-root edge);
* `iteratedDeriv_two_quadraticOrbitInverse_rhoStar`,
  `iteratedDeriv_three_quadraticOrbitInverse_rhoStar`: at `ρ_*`, `φ''(a) = 0` and
  `φ'''(a) = 4 / δ²` (cube-root edge).

The conditional statements about limiting measures (a weak limit with moments `m_k` and the
top `b(ρ)` of its support, under the hypothesis that real-rooted rows occur at arbitrarily large
indices) are in `QuadraticOrbitStripMeasure`; the issue itself leaves the hypothesis open, and
full support and edge densities on the strip are not formalized.
The limit `4` of `b` at `ρ = 2` is `tendsto_quadraticOrbitStripEndpoint_two`, the strict
monotonicity of `b` on the strip is in `QuadraticOrbitStripMonotone`, and the real cube-root
inversion of `φ` at `ρ_*` is in `QuadraticOrbitCubeRootEdge`.

The monotonicity of `arctan v + 1 / (2 v)` on `[1, ∞)` (derivative
`(v² - 1) / (2 v² (1 + v²))`) gives existence and uniqueness of `v`, the identity
`arctan (ρ / δ) = θ` gives `φ'(a) = 1 - 2 v (θ - arctan v) = 0`, and the remaining identities
are direct computations with `q(a) = δ² (1 + v²) / 4` and `H(a) = 1 / (δ v)`.  The closed form
of `H`, `q > 0` and `φ' = (2 x - ρ) H + 1` are the private API of `QuadraticOrbitPringsheim`,
imported with `import all`.
-/

public section

open Filter Topology Set
open scoped Real

noncomputable section

namespace RealRooted

/-! ### The function `F(v) = arctan v + 1 / (2 v)` -/

/-- `F(v) = arctan v + 1 / (2 v)`. -/
private def stripF (v : ℝ) : ℝ := Real.arctan v + (2 * v)⁻¹

private lemma hasDerivAt_stripF {v : ℝ} (hv : 0 < v) :
    HasDerivAt stripF (1 / (1 + v ^ 2) - 2 / (2 * v) ^ 2) v := by
  refine ((Real.hasDerivAt_arctan v).add (((hasDerivAt_id' v).const_mul 2).inv
    (by positivity : (2 : ℝ) * v ≠ 0))).congr_deriv ?_
  ring

private lemma strictMonoOn_stripF : StrictMonoOn stripF (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun v hv => (hasDerivAt_stripF (by linarith [mem_Ici.1 hv])).continuousAt.continuousWithinAt)
    fun v hv => by
      rw [interior_Ici] at hv
      have hv1 : 1 < v := hv
      rw [(hasDerivAt_stripF (by linarith)).deriv, sub_pos,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith

private lemma stripF_one : stripF 1 = π / 4 + 1 / 2 := by
  rw [stripF, Real.arctan_one]
  norm_num

/-! ### The strip -/

private lemma rhoStar_bounds :
    π / 4 + 1 / 2 < π / 2 ∧ 0 < Real.cos (π / 4 + 1 / 2) ∧ 2 < quadraticOrbitRhoStar ^ 2 ∧
      0 < quadraticOrbitRhoStar := by
  have hpi := Real.pi_gt_three
  have h1 : π / 4 + 1 / 2 < π / 2 := by linarith
  refine ⟨h1, Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩, ?_, ?_⟩
  swap
  · rw [quadraticOrbitRhoStar]
    have := Real.sin_pos_of_pos_of_lt_pi (x := π / 4 + 1 / 2) (by positivity) (by linarith)
    positivity
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 4) (y := π / 4 + 1 / 2)
    (by linarith) h1.le (by linarith)
  rw [Real.sin_pi_div_four] at hs
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 < √2 := by positivity
  rw [quadraticOrbitRhoStar]
  nlinarith

/-- `arctan (ρ / δ) = arcsin (ρ / 2)` for `0 ≤ ρ < 2`, `δ = √(4 - ρ²)`. -/
private lemma arctan_div_sqrt_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) :
    Real.arctan (ρ / √(4 - ρ ^ 2)) = Real.arcsin (ρ / 2) := by
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have hδsq : √(4 - ρ ^ 2) ^ 2 = 4 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have harg : ρ / √(4 - ρ ^ 2) / √(1 + (ρ / √(4 - ρ ^ 2)) ^ 2) = ρ / 2 := by
    have : 1 + (ρ / √(4 - ρ ^ 2)) ^ 2 = (2 / √(4 - ρ ^ 2)) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
  rw [Real.arctan_eq_arcsin, harg]

/-- Basic facts on the strip: `0 < ρ`, `1 < ρ / δ`, `F(1) ≤ θ < F(ρ / δ)`. -/
private lemma strip_facts {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    0 < ρ ∧ 0 < √(4 - ρ ^ 2) ∧ √(4 - ρ ^ 2) ^ 2 = 4 - ρ ^ 2 ∧ 1 < ρ / √(4 - ρ ^ 2) ∧
      stripF 1 ≤ Real.arcsin (ρ / 2) ∧ Real.arcsin (ρ / 2) < stripF (ρ / √(4 - ρ ^ 2)) := by
  obtain ⟨h1, -, hsq, hs0⟩ := rhoStar_bounds
  have hpi := Real.pi_gt_three
  have hρ0 : 0 < ρ := hs0.trans_le hρ
  have hδ := sqrt_four_sub_pos hρ0.le hρ2
  have hδsq : √(4 - ρ ^ 2) ^ 2 = 4 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hρδ : 1 < ρ / √(4 - ρ ^ 2) := by
    rw [one_lt_div hδ]
    nlinarith
  refine ⟨hρ0, hδ, hδsq, hρδ, ?_, ?_⟩
  · rw [stripF_one, Real.le_arcsin_iff_sin_le ⟨by linarith, h1.le⟩ ⟨by linarith, by linarith⟩]
    rw [quadraticOrbitRhoStar] at hρ
    linarith
  · rw [stripF, arctan_div_sqrt_eq hρ0.le hρ2, lt_add_iff_pos_right]
    positivity

/-- A solution `v ≥ 1` of `F v = arcsin (ρ / 2)`, by intermediate values. -/
private lemma exists_stripF_eq {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    ∃ v, 1 ≤ v ∧ stripF v = Real.arcsin (ρ / 2) := by
  obtain ⟨-, -, -, hρδ, hF1, hF2⟩ := strip_facts hρ hρ2
  have hcont : ContinuousOn stripF (Icc 1 (ρ / √(4 - ρ ^ 2))) := fun v hv =>
    (hasDerivAt_stripF (by linarith [hv.1])).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hvθ⟩ := intermediate_value_Icc hρδ.le hcont ⟨hF1, hF2.le⟩
  exact ⟨v, hv.1, hvθ⟩

open scoped Classical in
/-- The parameter `v(ρ)` of RealRooted issue #2114, §5: for `ρ_* ≤ ρ < 2` the unique `v ≥ 1`
with `arctan v + 1 / (2 v) = arcsin (ρ / 2)` (`quadraticOrbitStripParam_spec`,
`quadraticOrbitStripParam_unique`).  The value is only meaningful on that strip. -/
def quadraticOrbitStripParam (ρ : ℝ) : ℝ :=
  if h : ∃ v, 1 ≤ v ∧ Real.arctan v + (2 * v)⁻¹ = Real.arcsin (ρ / 2) then h.choose else 1

/-- The conditional upper endpoint `b(ρ) = 4 v / (δ (1 + v²))` of RealRooted issue #2114, §5,
with `δ = √(4 - ρ²)` and `v = quadraticOrbitStripParam ρ`; meaningful for `ρ_* ≤ ρ < 2`. -/
def quadraticOrbitStripEndpoint (ρ : ℝ) : ℝ :=
  4 * quadraticOrbitStripParam ρ / (√(4 - ρ ^ 2) * (1 + quadraticOrbitStripParam ρ ^ 2))

/-- The critical point `a(ρ) = (ρ - δ v) / 2` of `φ = quadraticOrbitInverse ρ` on the strip
(RealRooted issue #2114, §5), with `δ = √(4 - ρ²)` and `v = quadraticOrbitStripParam ρ`. -/
def quadraticOrbitStripCriticalPoint (ρ : ℝ) : ℝ :=
  (ρ - √(4 - ρ ^ 2) * quadraticOrbitStripParam ρ) / 2

/-- `v(ρ) ≥ 1` solves `arctan v + 1 / (2 v) = arcsin (ρ / 2)` for `ρ_* ≤ ρ < 2`. -/
theorem quadraticOrbitStripParam_spec {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    1 ≤ quadraticOrbitStripParam ρ ∧
      Real.arctan (quadraticOrbitStripParam ρ) + (2 * quadraticOrbitStripParam ρ)⁻¹ =
        Real.arcsin (ρ / 2) := by
  have h : ∃ v, 1 ≤ v ∧ Real.arctan v + (2 * v)⁻¹ = Real.arcsin (ρ / 2) :=
    exists_stripF_eq hρ hρ2
  rw [quadraticOrbitStripParam, dite_eq_left h]
  exact h.choose_spec

/-- The solution `v ≥ 1` of `arctan v + 1 / (2 v) = arcsin (ρ / 2)` is unique. -/
theorem quadraticOrbitStripParam_unique {ρ v : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hv : 1 ≤ v) (heq : Real.arctan v + (2 * v)⁻¹ = Real.arcsin (ρ / 2)) :
    v = quadraticOrbitStripParam ρ := by
  obtain ⟨h1, h2⟩ := quadraticOrbitStripParam_spec hρ hρ2
  exact strictMonoOn_stripF.injOn hv h1 (by rw [stripF, stripF, heq, h2])

private lemma rhoStar_lt_two : quadraticOrbitRhoStar < 2 := by
  obtain ⟨h1, -, -, -⟩ := rhoStar_bounds
  have hpi := Real.pi_gt_three
  have hs : Real.sin (π / 4 + 1 / 2) < Real.sin (π / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
  rw [Real.sin_pi_div_two] at hs
  rw [quadraticOrbitRhoStar]
  linarith

/-- `v(ρ_*) = 1`. -/
theorem quadraticOrbitStripParam_rhoStar : quadraticOrbitStripParam quadraticOrbitRhoStar = 1 := by
  obtain ⟨h1, -, -, -⟩ := rhoStar_bounds
  have hpi := Real.pi_gt_three
  refine (quadraticOrbitStripParam_unique le_rfl rhoStar_lt_two le_rfl ?_).symm
  · have h := stripF_one
    rw [stripF] at h
    rw [h, quadraticOrbitRhoStar, mul_div_cancel_left₀ _ two_ne_zero,
      Real.arcsin_sin (by linarith) h1.le]

/-- `v(ρ) > 1` for `ρ_* < ρ < 2`. -/
theorem one_lt_quadraticOrbitStripParam {ρ : ℝ} (hρ : quadraticOrbitRhoStar < ρ) (hρ2 : ρ < 2) :
    1 < quadraticOrbitStripParam ρ := by
  obtain ⟨h1, h2⟩ := quadraticOrbitStripParam_spec hρ.le hρ2
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts hρ.le hρ2
  refine lt_of_le_of_ne h1 fun h => ?_
  rw [← h] at h2
  have hF := stripF_one
  rw [stripF, h2] at hF
  have hs := congrArg Real.sin hF
  rw [Real.sin_arcsin (by linarith) (by linarith)] at hs
  rw [quadraticOrbitRhoStar] at hρ
  linarith

/-! ### The critical point -/

/-- `2 a - ρ = -δ v`, `H(a) = 1 / (δ v)` and `q(a) = δ² (1 + v²) / 4`. -/
private lemma strip_critical {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    2 * quadraticOrbitStripCriticalPoint ρ - ρ = -(√(4 - ρ ^ 2) * quadraticOrbitStripParam ρ) ∧
      quadraticOrbitIntegral ρ (quadraticOrbitStripCriticalPoint ρ) =
        (√(4 - ρ ^ 2) * quadraticOrbitStripParam ρ)⁻¹ ∧
      1 - ρ * quadraticOrbitStripCriticalPoint ρ + quadraticOrbitStripCriticalPoint ρ ^ 2 =
        √(4 - ρ ^ 2) ^ 2 * (1 + quadraticOrbitStripParam ρ ^ 2) / 4 := by
  obtain ⟨hρ0, hδ, hδsq, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, hv⟩ := quadraticOrbitStripParam_spec hρ hρ2
  set δ := √(4 - ρ ^ 2) with hδdef
  set v := quadraticOrbitStripParam ρ with hvdef
  have hv0 : v ≠ 0 := by linarith
  have ha : quadraticOrbitStripCriticalPoint ρ = (ρ - δ * v) / 2 := by
    rw [quadraticOrbitStripCriticalPoint]
  have h2a : 2 * quadraticOrbitStripCriticalPoint ρ - ρ = -(δ * v) := by
    rw [ha]
    ring
  refine ⟨h2a, ?_, ?_⟩
  · rw [quadraticOrbitIntegral, ← hδdef, h2a, neg_div, mul_div_cancel_left₀ _ hδ.ne',
      Real.arctan_neg, arctan_div_sqrt_eq hρ0.le hρ2, ← hv]
    field_simp
    ring
  · rw [ha]
    linear_combination (-1 / 4 : ℝ) * hδsq

/-- `v(ρ) < ρ / δ`. -/
private lemma stripParam_lt {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    quadraticOrbitStripParam ρ < ρ / √(4 - ρ ^ 2) := by
  obtain ⟨-, -, -, hρδ, -, hF⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, hv⟩ := quadraticOrbitStripParam_spec hρ hρ2
  refine (strictMonoOn_stripF.lt_iff_lt hv1 (mem_Ici.2 hρδ.le)).1 ?_
  rw [stripF, hv]
  exact hF

/-- The critical point `a(ρ)` is positive for `ρ_* ≤ ρ < 2`. -/
theorem quadraticOrbitStripCriticalPoint_pos {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) : 0 < quadraticOrbitStripCriticalPoint ρ := by
  obtain ⟨-, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  have h := (lt_div_iff₀ hδ).1 (stripParam_lt hρ hρ2)
  rw [quadraticOrbitStripCriticalPoint]
  linarith

/-- **`a(ρ)` is a critical point of `φ` (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`,
`φ'(a) = 0` with `φ = quadraticOrbitInverse ρ` and `a = quadraticOrbitStripCriticalPoint ρ`. -/
theorem deriv_quadraticOrbitInverse_stripCritical {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) :
    deriv (quadraticOrbitInverse ρ) (quadraticOrbitStripCriticalPoint ρ) = 0 := by
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, -⟩ := quadraticOrbitStripParam_spec hρ hρ2
  obtain ⟨h2a, hHa, -⟩ := strip_critical hρ hρ2
  have hne : √(4 - ρ ^ 2) * quadraticOrbitStripParam ρ ≠ 0 := mul_ne_zero hδ.ne' (by linarith)
  rw [(hasDerivAt_quadraticOrbitInverse hρ0.le hρ2 _).deriv, h2a, hHa, neg_mul,
    mul_inv_cancel₀ hne, neg_add_cancel]

/-- **`a(ρ)` is the first critical point (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`, `φ' > 0` on
`(-∞, a)`, in particular on `[0, a)`.  With `u = (ρ - 2 x) / δ > v` this is
`2 u (θ - arctan u) < 1`, from the monotonicity of `arctan u + 1 / (2 u)`. -/
theorem deriv_quadraticOrbitInverse_pos_of_lt_stripCritical {ρ : ℝ}
    (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) {x : ℝ}
    (hx : x < quadraticOrbitStripCriticalPoint ρ) : 0 < deriv (quadraticOrbitInverse ρ) x := by
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, hv⟩ := quadraticOrbitStripParam_spec hρ hρ2
  rw [(hasDerivAt_quadraticOrbitInverse hρ0.le hρ2 x).deriv, quadraticOrbitIntegral,
    arctan_div_sqrt_eq hρ0.le hρ2]
  set δ := √(4 - ρ ^ 2) with hδdef
  set v := quadraticOrbitStripParam ρ with hvdef
  set u := (ρ - 2 * x) / δ with hudef
  have hvu : v < u := by
    rw [hudef, lt_div_iff₀ hδ]
    rw [quadraticOrbitStripCriticalPoint, ← hδdef, ← hvdef] at hx
    linarith
  have hu : 0 < u := by linarith
  have harg : (2 * x - ρ) / δ = -u := by
    rw [hudef, ← neg_div]
    ring_nf
  have h2 : 2 * x - ρ = -(u * δ) := by
    rw [hudef]
    field_simp
    ring
  rw [harg, Real.arctan_neg, h2]
  have hF := strictMonoOn_stripF hv1 (mem_Ici.2 (hv1.trans hvu.le)) hvu
  rw [stripF, stripF, hv] at hF
  have key : 2 * u * (Real.arcsin (ρ / 2) - Real.arctan u) < 1 := by
    calc 2 * u * (Real.arcsin (ρ / 2) - Real.arctan u) < 2 * u * (2 * u)⁻¹ :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  have : -(u * δ) * (2 / δ * (-Real.arctan u + Real.arcsin (ρ / 2))) =
      -(2 * u * (Real.arcsin (ρ / 2) - Real.arctan u)) := by
    field_simp
    ring
  rw [this]
  linarith

/-- **The critical value is `1 / b(ρ)` (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`,
`φ(a) = q(a) H(a) = δ (1 + v²) / (4 v) = 1 / b(ρ)` with `b = quadraticOrbitStripEndpoint ρ`. -/
theorem quadraticOrbitInverse_stripCritical {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) :
    quadraticOrbitInverse ρ (quadraticOrbitStripCriticalPoint ρ) =
      (quadraticOrbitStripEndpoint ρ)⁻¹ := by
  obtain ⟨-, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, -⟩ := quadraticOrbitStripParam_spec hρ hρ2
  obtain ⟨-, hHa, hqa⟩ := strip_critical hρ hρ2
  have hv0 : quadraticOrbitStripParam ρ ≠ 0 := by linarith
  rw [quadraticOrbitInverse, hqa, hHa, quadraticOrbitStripEndpoint]
  field_simp

/-! ### Higher derivatives of `φ` -/

private lemma hasDerivAt_phiDeriv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    HasDerivAt (fun x => (2 * x - ρ) * quadraticOrbitIntegral ρ x + 1)
      (2 * quadraticOrbitIntegral ρ x + (2 * x - ρ) / (1 - ρ * x + x ^ 2)) x := by
  refine ((((hasDerivAt_id' x).const_mul 2).sub_const ρ).mul
    (hasDerivAt_quadraticOrbitIntegral hρ0 hρ2 x)).add_const 1 |>.congr_deriv ?_
  ring

private lemma hasDerivAt_phiDeriv2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    HasDerivAt (fun x => 2 * quadraticOrbitIntegral ρ x + (2 * x - ρ) / (1 - ρ * x + x ^ 2))
      (2 / (1 - ρ * x + x ^ 2) +
        (2 * (1 - ρ * x + x ^ 2) - (2 * x - ρ) ^ 2) / (1 - ρ * x + x ^ 2) ^ 2) x := by
  have hq : HasDerivAt (fun x => 1 - ρ * x + x ^ 2) (2 * x - ρ) x :=
    (((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul ρ)).add
      (hasDerivAt_pow 2 x)).congr_deriv (by push_cast; ring)
  have hq0 := (q_pos hρ0 hρ2 x).ne'
  refine (((hasDerivAt_quadraticOrbitIntegral hρ0 hρ2 x).const_mul 2).add
    ((((hasDerivAt_id' x).const_mul 2).sub_const ρ).div hq hq0)).congr_deriv ?_
  field_simp

private lemma iteratedDeriv_two_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) :
    iteratedDeriv 2 (quadraticOrbitInverse ρ) =
      fun x => 2 * quadraticOrbitIntegral ρ x + (2 * x - ρ) / (1 - ρ * x + x ^ 2) := by
  have h : deriv (quadraticOrbitInverse ρ) =
      fun x => (2 * x - ρ) * quadraticOrbitIntegral ρ x + 1 :=
    funext fun x => (hasDerivAt_quadraticOrbitInverse hρ0 hρ2 x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h]
  exact funext fun x => (hasDerivAt_phiDeriv hρ0 hρ2 x).deriv

private lemma iteratedDeriv_three_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) :
    iteratedDeriv 3 (quadraticOrbitInverse ρ) = fun x => 2 / (1 - ρ * x + x ^ 2) +
      (2 * (1 - ρ * x + x ^ 2) - (2 * x - ρ) ^ 2) / (1 - ρ * x + x ^ 2) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_eq hρ0 hρ2]
  exact funext fun x => (hasDerivAt_phiDeriv2 hρ0 hρ2 x).deriv

/-- **`φ''` at the critical point (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`,
`φ''(a) = 2 (1 - v²) / (δ v (1 + v²))` with `δ = √(4 - ρ²)` and `v = v(ρ)`. -/
theorem iteratedDeriv_two_quadraticOrbitInverse_stripCritical {ρ : ℝ}
    (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    iteratedDeriv 2 (quadraticOrbitInverse ρ) (quadraticOrbitStripCriticalPoint ρ) =
      2 * (1 - quadraticOrbitStripParam ρ ^ 2) /
        (√(4 - ρ ^ 2) * quadraticOrbitStripParam ρ * (1 + quadraticOrbitStripParam ρ ^ 2)) := by
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, -⟩ := quadraticOrbitStripParam_spec hρ hρ2
  obtain ⟨h2a, hHa, hqa⟩ := strip_critical hρ hρ2
  have hv0 : quadraticOrbitStripParam ρ ≠ 0 := by linarith
  rw [iteratedDeriv_two_eq hρ0.le hρ2]
  simp only
  rw [hHa, h2a, hqa]
  field_simp
  ring

/-- **Square-root edge above `ρ_*` (issue #2114, §5).**  For `ρ_* < ρ < 2`, `φ''(a) < 0`, so
`φ` has a nondegenerate maximum at its first critical point. -/
theorem iteratedDeriv_two_quadraticOrbitInverse_stripCritical_neg {ρ : ℝ}
    (hρ : quadraticOrbitRhoStar < ρ) (hρ2 : ρ < 2) :
    iteratedDeriv 2 (quadraticOrbitInverse ρ) (quadraticOrbitStripCriticalPoint ρ) < 0 := by
  obtain ⟨-, hδ, -, -, -, -⟩ := strip_facts hρ.le hρ2
  have hv := one_lt_quadraticOrbitStripParam hρ hρ2
  rw [iteratedDeriv_two_quadraticOrbitInverse_stripCritical hρ.le hρ2]
  refine div_neg_of_neg_of_pos (by nlinarith) ?_
  have : 0 < quadraticOrbitStripParam ρ := by linarith
  positivity

/-- **Degenerate critical point at `ρ_*` (issue #2114, §5).**  At `ρ = ρ_*` (where `v = 1`),
`φ''(a) = 0`. -/
theorem iteratedDeriv_two_quadraticOrbitInverse_rhoStar :
    iteratedDeriv 2 (quadraticOrbitInverse quadraticOrbitRhoStar)
      (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) = 0 := by
  rw [iteratedDeriv_two_quadraticOrbitInverse_stripCritical le_rfl rhoStar_lt_two,
    quadraticOrbitStripParam_rhoStar]
  norm_num

/-- **Cube-root edge at `ρ_*` (issue #2114, §5).**  At `ρ = ρ_*`, `φ'''(a) = 4 / δ² > 0` with
`δ = √(4 - ρ_*²)`; with `φ'(a) = φ''(a) = 0` this is the degenerate critical point. -/
theorem iteratedDeriv_three_quadraticOrbitInverse_rhoStar :
    iteratedDeriv 3 (quadraticOrbitInverse quadraticOrbitRhoStar)
      (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) =
      4 / √(4 - quadraticOrbitRhoStar ^ 2) ^ 2 := by
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts le_rfl rhoStar_lt_two
  obtain ⟨h2a, -, hqa⟩ := strip_critical le_rfl rhoStar_lt_two
  rw [iteratedDeriv_three_eq hρ0.le rhoStar_lt_two]
  simp only
  rw [h2a, hqa, quadraticOrbitStripParam_rhoStar]
  field_simp
  ring

/-- **The conditional endpoint at `ρ_*` (issue #2114, §5).**
`b(ρ_*) = 1 / cos (π / 4 + 1 / 2) = 3.5518...`, since `v(ρ_*) = 1` and
`δ = √(4 - ρ_*²) = 2 cos (π / 4 + 1 / 2)`. -/
theorem quadraticOrbitStripEndpoint_rhoStar :
    quadraticOrbitStripEndpoint quadraticOrbitRhoStar = (Real.cos (π / 4 + 1 / 2))⁻¹ := by
  obtain ⟨-, hc, -, -⟩ := rhoStar_bounds
  have hδ : √(4 - quadraticOrbitRhoStar ^ 2) = 2 * Real.cos (π / 4 + 1 / 2) := by
    rw [show 4 - quadraticOrbitRhoStar ^ 2 = (2 * Real.cos (π / 4 + 1 / 2)) ^ 2 by
      rw [quadraticOrbitRhoStar, mul_pow, mul_pow, Real.cos_sq']
      ring, Real.sqrt_sq (by positivity)]
  rw [quadraticOrbitStripEndpoint, quadraticOrbitStripParam_rhoStar, hδ]
  field_simp
  norm_num

/-! ### The conditional endpoint tends to `4` at `ρ = 2` -/

/-- `t - t³ / 3 ≤ arctan t` for `t ≥ 0`. -/
private lemma sub_cube_le_arctan {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 3 ≤ Real.arctan t := by
  have hd : ∀ s, HasDerivAt (fun s => Real.arctan s - (s - s ^ 3 / 3))
      (1 / (1 + s ^ 2) - (1 - s ^ 2)) s := fun s => by
    refine ((Real.hasDerivAt_arctan s).sub ((hasDerivAt_id' s).sub
      ((hasDerivAt_pow 3 s).div_const 3))).congr_deriv ?_
    push_cast
    ring
  have hmono : MonotoneOn (fun s => Real.arctan s - (s - s ^ 3 / 3)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s _ => by
        rw [(hd s).deriv, sub_nonneg, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s ^ 2)]
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  norm_num at h
  linarith

/-- `y = 1 / v(ρ)`. -/
private def stripY (ρ : ℝ) : ℝ := (quadraticOrbitStripParam ρ)⁻¹

/-- `z = δ / ρ = tan (arccos (ρ / 2))`. -/
private def stripZ (ρ : ℝ) : ℝ := √(4 - ρ ^ 2) / ρ

/-- With `y = 1 / v` and `z = δ / ρ`, the equation for `v` reads `arctan y - y / 2 = arctan z`,
whence `2 z - 2 z³ / 3 ≤ y ≤ 2 z + 144 z³`. -/
private lemma strip_yz_bounds {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    0 < stripZ ρ ∧ 0 < stripY ρ ∧ 2 * stripZ ρ - 2 * stripZ ρ ^ 3 / 3 ≤ stripY ρ ∧
      stripY ρ ≤ 2 * stripZ ρ + 144 * stripZ ρ ^ 3 := by
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hv1, hv⟩ := quadraticOrbitStripParam_spec hρ hρ2
  rw [stripY, stripZ]
  set δ := √(4 - ρ ^ 2) with hδdef
  set v := quadraticOrbitStripParam ρ with hvdef
  have hy0 : 0 < v⁻¹ := inv_pos.2 (by linarith)
  have hy1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
  have hz0 : 0 < δ / ρ := div_pos hδ hρ0
  have hF : Real.arctan v⁻¹ - v⁻¹ / 2 = Real.arctan (δ / ρ) := by
    have e1 := Real.arctan_inv_of_pos (by linarith : 0 < v)
    have e2 := Real.arctan_inv_of_pos (div_pos hρ0 hδ)
    rw [inv_div, arctan_div_sqrt_eq hρ0.le hρ2] at e2
    rw [e1, e2, ← hv, mul_inv]
    ring
  have a1 := Real.arctan_le_self hy0.le
  have a2 := sub_cube_le_arctan hy0.le
  have a3 := Real.arctan_le_self hz0.le
  have a4 := sub_cube_le_arctan hz0.le
  have hy3 : v⁻¹ ^ 3 ≤ v⁻¹ := pow_le_of_le_one hy0.le hy1 (by norm_num)
  have h6 : v⁻¹ ≤ 6 * (δ / ρ) := by linarith
  have h216 : v⁻¹ ^ 3 ≤ 216 * (δ / ρ) ^ 3 := by
    calc v⁻¹ ^ 3 ≤ (6 * (δ / ρ)) ^ 3 := pow_le_pow_left₀ hy0.le h6 3
      _ = 216 * (δ / ρ) ^ 3 := by ring
  exact ⟨hz0, hy0, by linarith, by linarith⟩

/-- **The conditional endpoint tends to `4` (issue #2114, §5).**  `b(ρ) → 4 = b(2)` as
`ρ ↑ 2`: with `y = 1 / v` and `z = δ / ρ`, `y / (2 z) → 1` and `b = 4 (y / (2 z)) (2 / ρ) /
(1 + y²)`. -/
theorem tendsto_quadraticOrbitStripEndpoint_two :
    Tendsto quadraticOrbitStripEndpoint (𝓝[<] 2) (𝓝 4) := by
  have hev : ∀ᶠ ρ in 𝓝[<] (2 : ℝ), ρ ∈ Ioo quadraticOrbitRhoStar 2 :=
    Ioo_mem_nhdsLT rhoStar_lt_two
  have hZ : Tendsto stripZ (𝓝[<] 2) (𝓝 0) := by
    have hc : Continuous fun ρ : ℝ => √(4 - ρ ^ 2) := by fun_prop
    have h : Tendsto stripZ (𝓝 2) (𝓝 (√(4 - 2 ^ 2) / 2)) :=
      (hc.continuousAt.div continuousAt_id two_ne_zero).tendsto
    rw [show (4 : ℝ) - 2 ^ 2 = 0 by norm_num, Real.sqrt_zero, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ρ => stripY ρ / (2 * stripZ ρ)) (𝓝[<] 2) (𝓝 1) := by
    have hlo : Tendsto (fun ρ => 1 - stripZ ρ ^ 2 / 3) (𝓝[<] 2) (𝓝 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub ((hZ.pow 2).div_const 3) using 2
      norm_num
    have hhi : Tendsto (fun ρ => 1 + 72 * stripZ ρ ^ 2) (𝓝[<] 2) (𝓝 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add ((hZ.pow 2).const_mul 72) using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev] with ρ hρ
      obtain ⟨hz, -, hl, -⟩ := strip_yz_bounds hρ.1.le hρ.2
      rw [le_div_iff₀ (by positivity)]
      linear_combination hl
    · filter_upwards [hev] with ρ hρ
      obtain ⟨hz, -, -, hh⟩ := strip_yz_bounds hρ.1.le hρ.2
      rw [div_le_iff₀ (by positivity)]
      linear_combination hh
  have hY : Tendsto stripY (𝓝[<] 2) (𝓝 0) := by
    have h := (hZ.const_mul 2).mul hR
    rw [mul_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hev] with ρ hρ
    obtain ⟨hz, -, -, -⟩ := strip_yz_bounds hρ.1.le hρ.2
    field_simp
  have h2 : Tendsto (fun ρ : ℝ => 2 / ρ) (𝓝[<] 2) (𝓝 1) := by
    have h : Tendsto (fun ρ : ℝ => 2 / ρ) (𝓝 2) (𝓝 (2 / 2)) :=
      tendsto_const_nhds.div tendsto_id two_ne_zero
    rw [div_self two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := ((hR.const_mul 4).mul h2).div ((hY.pow 2).const_add 1) (by norm_num)
  rw [show (4 : ℝ) * 1 * 1 / (1 + 0 ^ 2) = 4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [hev] with ρ hρ
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts hρ.1.le hρ.2
  obtain ⟨hv1, -⟩ := quadraticOrbitStripParam_spec hρ.1.le hρ.2
  have hv0 : quadraticOrbitStripParam ρ ≠ 0 := by linarith
  change 4 * (stripY ρ / (2 * stripZ ρ)) * (2 / ρ) / (1 + stripY ρ ^ 2) = _
  rw [stripY, stripZ, quadraticOrbitStripEndpoint]
  field_simp
  ring

end RealRooted
