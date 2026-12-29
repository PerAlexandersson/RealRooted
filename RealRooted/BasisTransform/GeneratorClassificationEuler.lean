module

public import RealRooted.BasisTransform.GeneratorClassificationSemigroup
import RealRooted.Derivative.Algebra
import RealRooted.IteratedDerivativeShift
import RealRooted.LaguerreInequalities.SignAlternation
import RealRooted.PFPolynomial.PreserverClosure
import RealRooted.RootLocation.Closed
import RealRooted.RootLocation.DerivativeSigns
import RealRooted.SameDegreeDerivative
import RealRooted.WagnerX.NonnegativeRoots
import Mathlib.Tactic

/-!
# Classification of filtration-preserving generators of root-preserving semigroups

Let `L` preserve the degree filtration of `ℝ[X]` up to degree `N ≥ 2` and let
`T_t = exp (t L)` be the operator exponential on the degree-`N` space. We prove that every
`T_t`, `t ≥ 0`, preserves standard polynomials (positive leading coefficient) rooted in

* the nonpositive ray iff `L = γ + (a + d X) D + (b X - c X²) D²` with `a, b, c ≥ 0`;
* the real line iff `L = γ + q₁ D + q₂ D²` with `deg q₁ ≤ 1`, `deg q₂ ≤ 2` and `q₂ ≤ 0`;
* a bounded interval `[ℓ, h]` iff `L = γ + q₁ D + c (X - ℓ)(X - h) D²` with `c ≥ 0`,
  `deg q₁ ≤ 1` and `q₁(ℓ) ≤ 0 ≤ q₁(h)`.

The same statements hold on all of `ℝ[X]`, through the compatible restrictions to every
degree bound.

Necessity is proved in `GeneratorClassificationSemigroup`. Sufficiency follows the Euler
step of the manuscript. For a polynomial `f` with simple roots and a critical point `ρ`,
`f(ρ) f''(ρ) < 0`, so `f(ρ) [(I + s L) f](ρ) > 0` once `1 + s γ > 0`; the sign alternation
at the critical points proves that `(I + s L) f` splits. Repeated roots are handled by
approximation inside the root set. On the ray the step preserves nonnegative coefficients;
on the interval the endpoint conditions keep the output signs outside `[ℓ, h]`. The choice
of `s` is uniform on the degree-`N` space, and `exp (t L) f = lim (I + (t / M) L) ^ M f`
together with closure of the root classes finishes the proof.
Source: the main theorem in RealRooted issue #2173, unpublished manuscript.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology

namespace RealRooted.GeneratorClassification

/-! ## Approximation by simple roots inside the root set -/

private theorem tendsto_eval_map_of_tendsto_coeff {p : ℕ → ℝ[X]} {p₀ : ℝ[X]} {N : ℕ}
    (hdeg : ∀ k, (p k).natDegree ≤ N) (hdeg₀ : p₀.natDegree ≤ N)
    (hp : ∀ i, Tendsto (fun k => (p k).coeff i) atTop (𝓝 (p₀.coeff i))) (z : ℂ) :
    Tendsto (fun k => ((p k).map Complex.ofRealHom).eval z) atTop
      (𝓝 ((p₀.map Complex.ofRealHom).eval z)) := by
  have h : ∀ q : ℝ[X], q.natDegree ≤ N → (q.map Complex.ofRealHom).eval z =
      ∑ i ∈ Finset.range (N + 1), (q.coeff i : ℂ) * z ^ i := fun q hq => by
    rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
    rfl
  simp only [h _ (hdeg _), h _ hdeg₀]
  exact tendsto_finsetSum _ fun i _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hp i)).mul_const _

/-- Every polynomial rooted in a set without isolated points is a coefficientwise limit of
polynomials rooted there, of the same degree and leading coefficient, with simple roots. -/
private theorem exists_simple_approx {S : Set ℝ}
    (hS : ∀ r ∈ S, ∀ δ : ℝ, 0 < δ → ∃ a b : ℝ, a < b ∧
      Set.Ioo a b ⊆ S ∩ Set.Ioo (r - δ) (r + δ))
    {f : ℝ[X]} (hf : IsRealRootedIn S f) :
    ∃ g : ℕ → ℝ[X], (∀ k, IsRealRootedIn S (g k) ∧ (g k).natDegree = f.natDegree ∧
      (g k).leadingCoeff = f.leadingCoeff ∧
        ∀ r, (g k).IsRoot r → (derivative (g k)).eval r ≠ 0) ∧
      ∀ i, Tendsto (fun k => (g k).coeff i) atTop (𝓝 (f.coeff i)) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hroot (r : ℝ) : ¬ f.IsRoot r := fun hr => hf.ne_zero (by
        rw [eq_C_of_natDegree_eq_zero hn] at hr ⊢
        simpa using hr)
      exact ⟨fun _ => f, fun _ => ⟨hf, hn, rfl, fun r hr => (hroot r hr).elim⟩,
        fun i => tendsto_const_nhds⟩
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero (hf.splits.roots_ne_zero (by lia))
    have huS : u ∈ S := hf.mem_of_mem_roots hu
    have hfac : f = (X - C u) * (f /ₘ (X - C u)) :=
      (mul_divByMonic_eq_iff_isRoot.mpr (isRoot_of_mem_roots hu)).symm
    set q := f /ₘ (X - C u)
    have hq : IsRealRootedIn S q := (IsRealRootedIn.mul_iff.mp (hfac ▸ hf)).2
    have hqdeg : q.natDegree + 1 = n := by
      rw [← hn, hfac, natDegree_mul (X_sub_C_ne_zero u) hq.ne_zero, natDegree_X_sub_C, add_comm]
    have hqlc : q.leadingCoeff = f.leadingCoeff := by
      rw [hfac, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
    obtain ⟨g, hg, hgc⟩ := ih q.natDegree (by lia) hq rfl
    have hchoose (k : ℕ) : ∃ ρ : ℝ, ρ ∈ S ∧ |ρ - u| < 1 / ((k : ℝ) + 1) ∧
        ¬ (g k).IsRoot ρ := by
      obtain ⟨a, b, hab, hsub⟩ := hS u huS (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨ρ, hρ, hρt⟩ := (Set.Ioo_infinite hab).exists_notMem_finset ((g k).roots.toFinset)
      refine ⟨ρ, (hsub hρ).1, ?_, fun hr => hρt ?_⟩
      · obtain ⟨h1, h2⟩ := (hsub hρ).2
        rw [abs_lt]
        constructor <;> linarith
      · exact Multiset.mem_toFinset.mpr ((mem_roots (hg k).1.ne_zero).mpr hr)
    choose ρ hρS hρu hρroot using hchoose
    have hρlim : Tendsto ρ atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hρu k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun k => (X - C (ρ k)) * g k, fun k => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
    · exact (IsRealRootedIn.X_sub_C (hρS k)).mul (hg k).1
    · rw [natDegree_mul (X_sub_C_ne_zero _) (hg k).1.ne_zero, natDegree_X_sub_C, (hg k).2.1,
        ← hqdeg, add_comm]
    · rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, (hg k).2.2.1, hqlc]
    · intro r hr
      rw [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hr
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C]
      by_cases hrρ : r = ρ k
      · rw [hrρ, sub_self, zero_mul, add_zero]
        exact hρroot k
      · have hgr : (g k).eval r = 0 := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hrρ)
        rw [hgr, zero_add]
        exact mul_ne_zero (sub_ne_zero.mpr hrρ) ((hg k).2.2.2 r hgr)
    · have hcoeff (a : ℝ) (p : ℝ[X]) (i : ℕ) :
          ((X - C a) * p).coeff i = (X * p).coeff i - a * p.coeff i := by
        rw [sub_mul, coeff_sub, coeff_C_mul]
      rw [hfac]
      simp only [hcoeff]
      rcases i with _ | i
      · simp only [coeff_X_mul_zero, zero_sub]
        exact (hρlim.mul (hgc 0)).neg
      · simp only [coeff_X_mul]
        exact (hgc i).sub (hρlim.mul (hgc (i + 1)))

/-! ## The Euler step -/

/-- A generator of the form `γ + q₁ D + q₂ D²` with `deg q₁ ≤ 1` and `deg q₂ ≤ 2` preserves
the degree filtration. -/
theorem filtration_of_form {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ : ℝ} {q₁ q₂ : ℝ[X]}
    (hq₁ : q₁.natDegree ≤ 1) (hq₂ : q₂.natDegree ≤ 2)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p)) :
    ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree := by
  intro p hp
  rw [hform p hp]
  have h1 := natDegree_derivative_le p
  have h2 := natDegree_derivative_le (derivative p)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (natDegree_C_mul_le _ _) ?_)) ?_)
  · by_cases hp0 : p.natDegree = 0
    · rw [derivative_of_natDegree_zero hp0, mul_zero, natDegree_zero]
      exact Nat.zero_le _
    · exact natDegree_mul_le.trans (by lia)
  · by_cases hp1 : p.natDegree ≤ 1
    · rw [derivative_of_natDegree_zero (show (derivative p).natDegree = 0 by lia), mul_zero,
        natDegree_zero]
      exact Nat.zero_le _
    · exact natDegree_mul_le.trans (by lia)

private theorem euler_apply {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ : ℝ} {q₁ q₂ : ℝ[X]}
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p))
    (s : ℝ) {f : ℝ[X]} (hf : f.natDegree ≤ N) :
    (1 + s • L) f =
      C (1 + s * γ) * f + C s * (q₁ * derivative f + q₂ * derivative (derivative f)) := by
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, hform f hf,
    smul_eq_C_mul, map_add, map_mul, map_one]
  ring

private theorem natDegree_euler_le {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) (s : ℝ) {f : ℝ[X]}
    (hfN : f.natDegree ≤ N) : ((1 + s • L) f).natDegree ≤ f.natDegree := by
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]
  exact (natDegree_add_le _ _).trans (max_le le_rfl ((natDegree_smul_le _ _).trans (hL f hfN)))

private theorem euler_natDegree_leadingCoeff {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {s : ℝ} {f : ℝ[X]}
    (hfN : f.natDegree ≤ N) (hflc : 0 < f.leadingCoeff)
    (hs : 0 < 1 + s * (L (X ^ f.natDegree)).coeff f.natDegree) :
    ((1 + s • L) f).natDegree = f.natDegree ∧ 0 < ((1 + s • L) f).leadingCoeff := by
  have hcoeff : ((1 + s • L) f).coeff f.natDegree =
      (1 + s * (L (X ^ f.natDegree)).coeff f.natDegree) * f.leadingCoeff := by
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, coeff_add,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_apply_of_natDegree_le hL le_rfl hfN]
    rw [leadingCoeff]
    ring
  have hpos : 0 < ((1 + s • L) f).coeff f.natDegree := by
    rw [hcoeff]
    exact mul_pos hs hflc
  have hdeg : ((1 + s • L) f).natDegree = f.natDegree :=
    le_antisymm (natDegree_euler_le hL s hfN) (le_natDegree_of_ne_zero hpos.ne')
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg]
  exact hpos

/-- **Euler step for simple roots.** If `f` splits with simple roots, `1 + s γ > 0`, `s ≥ 0`
and `q₂ ≤ 0` at the critical points of `f`, then `(1 + s γ) f + s (q₁ f' + q₂ f'')` splits,
provided it keeps the degree and has positive leading coefficient. -/
private theorem splits_euler_of_simple {f q₁ q₂ : ℝ[X]} {s γ : ℝ} (hs : 0 ≤ s)
    (hγ : 0 < 1 + s * γ) (hf : f.Splits) (hflc : 0 < f.leadingCoeff)
    (hsimple : ∀ r, f.IsRoot r → (derivative f).eval r ≠ 0)
    (hq₂ : 2 ≤ f.natDegree → ∀ ρ, (derivative f).IsRoot ρ → q₂.eval ρ ≤ 0)
    (hdeg : (C (1 + s * γ) * f + C s * (q₁ * derivative f +
      q₂ * derivative (derivative f))).natDegree = f.natDegree)
    (hlc : 0 < (C (1 + s * γ) * f + C s * (q₁ * derivative f +
      q₂ * derivative (derivative f))).leadingCoeff) :
    (C (1 + s * γ) * f + C s * (q₁ * derivative f +
      q₂ * derivative (derivative f))).Splits := by
  by_cases h2 : f.natDegree ≤ 1
  · exact Splits.of_natDegree_le_one (by lia)
  push Not at h2
  have hd' : (derivative f).natDegree = f.natDegree - 1 := natDegree_derivative f
  have hlc' : 0 < (derivative f).leadingCoeff := HasPosLeadingCoeff.derivative hflc (by lia)
  refine splits_of_eval_mul_derivative_neg hf.derivative (by lia) (mul_pos hlc hlc')
    fun ρ hρ => ?_
  have hfρ : f.eval ρ ≠ 0 := fun h0 => hsimple ρ h0 hρ
  have hlag : (derivative (derivative f)).eval ρ * f.eval ρ < 0 := by
    simpa [hρ.eq_zero] using deriv2_mul_lt_deriv_sq_at_non_root hf (by lia) hfρ
  have hq := hq₂ (by lia) ρ hρ
  simp only [eval_add, eval_mul, eval_C, hρ.eq_zero, mul_zero, zero_add]
  nlinarith [mul_neg_of_pos_of_neg hγ hlag, mul_nonneg hs (mul_nonneg (neg_nonneg.mpr hq)
    (sq_nonneg ((derivative (derivative f)).eval ρ)))]

/-- **Euler step, splitting.** The Euler step `1 + s L` maps every standard polynomial rooted
in `S` to a split polynomial, when `q₂ ≤ 0` on `S`, the critical points of polynomials rooted
in `S` stay in `S`, and `S` has no isolated points. -/
private theorem splits_euler {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ : ℝ} {q₁ q₂ : ℝ[X]}
    (hq₁ : q₁.natDegree ≤ 1) (hq₂ : q₂.natDegree ≤ 2)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p))
    {S : Set ℝ}
    (hS : ∀ r ∈ S, ∀ δ : ℝ, 0 < δ → ∃ a b : ℝ, a < b ∧
      Set.Ioo a b ⊆ S ∩ Set.Ioo (r - δ) (r + δ))
    (hcrit : ∀ f : ℝ[X], IsRealRootedIn S f → 2 ≤ f.natDegree →
      ∀ ρ, (derivative f).IsRoot ρ → ρ ∈ S)
    (hq₂S : ∀ r ∈ S, q₂.eval r ≤ 0)
    {s : ℝ} (hs : 0 ≤ s) (hsl : ∀ j ≤ N, 0 < 1 + s * (L (X ^ j)).coeff j)
    {f : ℝ[X]} (hfN : f.natDegree ≤ N) (hflc : 0 < f.leadingCoeff)
    (hf : IsRealRootedIn S f) : ((1 + s • L) f).Splits := by
  have hL := filtration_of_form hq₁ hq₂ hform
  have hγ : 0 < 1 + s * γ := by
    simpa [hform 1 (by simp)] using hsl 0 (Nat.zero_le N)
  obtain ⟨g, hg, hgc⟩ := exists_simple_approx hS hf
  have hgN (k : ℕ) : (g k).natDegree ≤ N := (hg k).2.1 ▸ hfN
  have hglc (k : ℕ) : 0 < (g k).leadingCoeff := (hg k).2.2.1 ▸ hflc
  have hEg (k : ℕ) : 0 < ((1 + s • L) (g k)).leadingCoeff ∧ ((1 + s • L) (g k)).Splits := by
    obtain ⟨hd, hlc⟩ := euler_natDegree_leadingCoeff hL (hgN k) (hglc k) (hsl _ (hgN k))
    refine ⟨hlc, ?_⟩
    rw [euler_apply hform s (hgN k)] at hd hlc ⊢
    exact splits_euler_of_simple hs hγ (hg k).1.splits (hglc k) (hg k).2.2.2
      (fun h2 ρ hρ => hq₂S ρ (hcrit _ (hg k).1 h2 ρ hρ)) hd hlc
  have hcoeff := tendsto_coeff_linearMap_apply_of_coeff_tendsto (1 + s • L) hgN hgc
  obtain ⟨hd, hlc⟩ := euler_natDegree_leadingCoeff hL hfN hflc (hsl _ hfN)
  have hdegk (k : ℕ) : ((1 + s • L) (g k)).natDegree ≤ N :=
    (natDegree_euler_le hL s (hgN k)).trans (hgN k)
  exact (IsRealRootedIn.of_tendsto_eval isClosed_univ (leadingCoeff_ne_zero.mp hlc.ne') hdegk
    (fun k => IsRealRootedIn.univ_iff.mpr ⟨leadingCoeff_ne_zero.mp (hEg k).1.ne', (hEg k).2⟩)
    (tendsto_eval_map_of_tendsto_coeff hdegk (hd ▸ hfN) hcoeff)).splits

/-! ## The Euler step on the three root sets -/

private theorem euler_step_line {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ : ℝ} {q₁ q₂ : ℝ[X]}
    (hq₁ : q₁.natDegree ≤ 1) (hq₂ : q₂.natDegree ≤ 2)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p))
    (hneg : ∀ r, q₂.eval r ≤ 0) {s : ℝ} (hs : 0 ≤ s)
    (hsl : ∀ j ≤ N, 0 < 1 + s * (L (X ^ j)).coeff j) {f : ℝ[X]} (hfN : f.natDegree ≤ N)
    (hflc : 0 < f.leadingCoeff) (hf : IsRealRootedIn Set.univ f) :
    IsRealRootedIn Set.univ ((1 + s • L) f) ∧ 0 < ((1 + s • L) f).leadingCoeff := by
  have hlc := (euler_natDegree_leadingCoeff (filtration_of_form hq₁ hq₂ hform) hfN hflc
    (hsl _ hfN)).2
  refine ⟨IsRealRootedIn.univ_iff.mpr ⟨leadingCoeff_ne_zero.mp hlc.ne', ?_⟩, hlc⟩
  exact splits_euler hq₁ hq₂ hform (S := Set.univ)
    (fun r _ δ hδ => ⟨r - δ, r + δ, by linarith, fun x hx => ⟨trivial, hx⟩⟩)
    (fun _ _ _ _ _ => trivial) (fun r _ => hneg r) hs hsl hfN hflc hf

private theorem coeff_ray_form (γ a d b c : ℝ) (p : ℝ[X]) (j : ℕ) :
    (C γ * p + (C a + C d * X) * derivative p +
      (C b * X - C c * X ^ 2) * derivative (derivative p)).coeff j =
      (γ + d * j - c * (j * (j - 1))) * p.coeff j + ((j + 1) * (a + b * j)) * p.coeff (j + 1) := by
  have e : C γ * p + (C a + C d * X) * derivative p +
      (C b * X - C c * X ^ 2) * derivative (derivative p) =
      C γ * p + C a * derivative p + C d * (X * derivative p) +
        C b * (X * derivative (derivative p)) - C c * (X ^ 2 * derivative (derivative p)) := by
    ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rcases j with _ | _ | j
  · simp [coeff_derivative]
  · simp [coeff_derivative, coeff_X_mul, coeff_X_pow_mul']
    ring
  · simp [coeff_derivative, coeff_X_mul, coeff_X_pow_mul']
    ring

private theorem euler_step_ray {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ a d b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + (C a + C d * X) * derivative p +
        (C b * X - C c * X ^ 2) * derivative (derivative p))
    {s : ℝ} (hs : 0 ≤ s) (hsl : ∀ j ≤ N, 0 < 1 + s * (L (X ^ j)).coeff j) {f : ℝ[X]}
    (hfN : f.natDegree ≤ N) (hflc : 0 < f.leadingCoeff) (hf : IsRealRootedIn (Set.Iic 0) f) :
    IsRealRootedIn (Set.Iic 0) ((1 + s • L) f) ∧ 0 < ((1 + s • L) f).leadingCoeff := by
  have hq₁ : (C a + C d * X).natDegree ≤ 1 := by compute_degree
  have hq₂ : (C b * X - C c * X ^ 2).natDegree ≤ 2 := by compute_degree
  have hL := filtration_of_form hq₁ hq₂ hform
  have hlc := (euler_natDegree_leadingCoeff hL hfN hflc (hsl _ hfN)).2
  have hsplit := splits_euler hq₁ hq₂ hform (S := Set.Iic 0)
    (fun r hr δ hδ => ⟨r - δ, r, by linarith, fun x hx =>
      ⟨(hx.2.trans_le hr).le, hx.1, by linarith [hx.2]⟩⟩)
    (fun g hg h2 ρ hρ => roots_derivative_mem_Iic_of_roots_mem_Iic hg.splits h2
      (fun r hr => hg.mem_of_mem_roots hr) ρ
      ((mem_roots (derivative_ne_zero.mpr (by lia))).mpr hρ))
    (fun r hr => by
      have hr' : r ≤ 0 := hr
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      nlinarith [mul_nonneg hb (neg_nonneg.mpr hr'), mul_nonneg hc (sq_nonneg r)])
    hs hsl hfN hflc hf
  have hfnn : HasNonnegCoeffs f :=
    ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hf.splits).2
      ⟨hflc, fun r hr => hf.mem_of_mem_roots hr⟩).1
  have hdiag (j : ℕ) (hj : j ≤ N) :
      (L (X ^ j)).coeff j = γ + d * j - c * (j * (j - 1)) := by
    rw [hform _ (by simpa using hj), coeff_ray_form]
    simp [coeff_X_pow]
  have hnn : HasNonnegCoeffs ((1 + s • L) f) := by
    intro j
    have e : ((1 + s • L) f).coeff j = f.coeff j + s * (L f).coeff j := by
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [e, hform f hfN, coeff_ray_form]
    by_cases hj : j ≤ f.natDegree
    · have h1 := hsl j (hj.trans hfN)
      rw [hdiag j (hj.trans hfN)] at h1
      have hw : 0 ≤ ((j : ℝ) + 1) * (a + b * j) := by positivity
      nlinarith [mul_nonneg h1.le (hfnn j), mul_nonneg (mul_nonneg hs hw) (hfnn (j + 1))]
    · rw [coeff_eq_zero_of_natDegree_lt (by lia),
        coeff_eq_zero_of_natDegree_lt (show f.natDegree < j + 1 by lia)]
      simp
  exact ⟨⟨leadingCoeff_ne_zero.mp hlc.ne', hsplit,
    fun r hr => roots_nonpos_of_hasNonnegCoeffs hnn r hr⟩, hlc⟩

private theorem eval_euler_interval_ne_zero {f q₁ : ℝ[X]} {ℓ h c s γ : ℝ} (hℓh : ℓ < h)
    (hf : IsRealRootedIn (Set.Icc ℓ h) f) (hflc : 0 < f.leadingCoeff) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hγ : 0 < 1 + s * γ) (hq₁ : q₁.natDegree ≤ 1) (hℓ : q₁.eval ℓ ≤ 0)
    (hh : 0 ≤ q₁.eval h) {x : ℝ} (hx : x ∉ Set.Icc ℓ h) :
    (C (1 + s * γ) * f + C s * (q₁ * derivative f +
      C c * (X - C ℓ) * (X - C h) * derivative (derivative f))).eval x ≠ 0 := by
  have hlin := eq_X_add_C_of_natDegree_le_one hq₁
  have hev (y : ℝ) : q₁.eval y = q₁.coeff 1 * y + q₁.coeff 0 := by
    conv_lhs => rw [hlin]
    simp
  rw [hev] at hℓ hh
  have hfx : f.eval x ≠ 0 := fun h0 => hx (hf.mem_of_isRoot h0)
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, hev]
  by_cases hxl : x < ℓ
  · have hv : 0 ≤ q₁.coeff 1 := by
      by_contra hv
      push Not at hv
      nlinarith [mul_neg_of_neg_of_pos hv (sub_pos.mpr hℓh)]
    have hIci : IsRealRootedIn (Set.Ici x) f := hf.mono fun y hy => hxl.le.trans hy.1
    have s0 := hIci.negOnePow_mul_eval_iterate_derivative_nonneg 0
    have s1 := hIci.negOnePow_mul_eval_iterate_derivative_nonneg 1
    have s2 := hIci.negOnePow_mul_eval_iterate_derivative_nonneg 2
    simp only [Function.iterate_zero, id_eq, add_zero, Function.iterate_succ,
      Function.comp_apply] at s0 s1 s2
    set e : ℝ := (-1) ^ f.natDegree
    have he : e ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_succ] at s1
    rw [pow_add, show ((-1 : ℝ) ^ 2) = 1 by norm_num, mul_one] at s2
    have hA : 0 < e * f.leadingCoeff * f.eval x :=
      lt_of_le_of_ne s0 (mul_ne_zero (mul_ne_zero he hflc.ne') hfx).symm
    have hB : 0 ≤ -(e * f.leadingCoeff * (derivative f).eval x) := by linarith
    have hq : q₁.coeff 1 * x + q₁.coeff 0 ≤ 0 := by nlinarith
    have hw : 0 ≤ c * ((x - ℓ) * (x - h)) :=
      mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hℓh]))
    intro h0
    have key : 0 < (1 + s * γ) * (e * f.leadingCoeff * f.eval x) +
        s * ((-(q₁.coeff 1 * x + q₁.coeff 0)) * (-(e * f.leadingCoeff * (derivative f).eval x)) +
          c * ((x - ℓ) * (x - h)) * (e * f.leadingCoeff * (derivative (derivative f)).eval x)) :=
      add_pos_of_pos_of_nonneg (mul_pos hγ hA) (mul_nonneg hs (add_nonneg
        (mul_nonneg (neg_nonneg.mpr hq) hB) (mul_nonneg hw s2)))
    have : e * f.leadingCoeff * ((1 + s * γ) * f.eval x + s * ((q₁.coeff 1 * x + q₁.coeff 0) *
        (derivative f).eval x + c * (x - ℓ) * (x - h) * (derivative (derivative f)).eval x)) =
        0 := by rw [h0, mul_zero]
    nlinarith
  · have hxh : h < x := by
      by_contra hxh
      exact hx ⟨not_lt.mp hxl, not_lt.mp hxh⟩
    have hv : 0 ≤ q₁.coeff 1 := by
      by_contra hv
      push Not at hv
      nlinarith [mul_neg_of_neg_of_pos hv (sub_pos.mpr hℓh)]
    have hIic : IsRealRootedIn (Set.Iic x) f := hf.mono fun y hy => hy.2.trans hxh.le
    have s0 := hIic.leadingCoeff_mul_eval_iterate_derivative_nonneg 0
    have s1 := hIic.leadingCoeff_mul_eval_iterate_derivative_nonneg 1
    have s2 := hIic.leadingCoeff_mul_eval_iterate_derivative_nonneg 2
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ,
      Function.comp_apply] at s0 s1 s2
    have hA : 0 < f.leadingCoeff * f.eval x :=
      lt_of_le_of_ne s0 (mul_ne_zero hflc.ne' hfx).symm
    have hq : 0 ≤ q₁.coeff 1 * x + q₁.coeff 0 := by nlinarith
    have hw : 0 ≤ c * ((x - ℓ) * (x - h)) :=
      mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
    intro h0
    have key : 0 < (1 + s * γ) * (f.leadingCoeff * f.eval x) +
        s * ((q₁.coeff 1 * x + q₁.coeff 0) * (f.leadingCoeff * (derivative f).eval x) +
          c * ((x - ℓ) * (x - h)) * (f.leadingCoeff * (derivative (derivative f)).eval x)) :=
      add_pos_of_pos_of_nonneg (mul_pos hγ hA) (mul_nonneg hs (add_nonneg
        (mul_nonneg hq s1) (mul_nonneg hw s2)))
    have : f.leadingCoeff * ((1 + s * γ) * f.eval x + s * ((q₁.coeff 1 * x + q₁.coeff 0) *
        (derivative f).eval x + c * (x - ℓ) * (x - h) * (derivative (derivative f)).eval x)) =
        0 := by rw [h0, mul_zero]
    nlinarith

private theorem euler_step_interval {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ c ℓ h : ℝ}
    {q₁ : ℝ[X]} (hℓh : ℓ < h) (hc : 0 ≤ c) (hq₁ : q₁.natDegree ≤ 1) (hℓ : q₁.eval ℓ ≤ 0)
    (hh : 0 ≤ q₁.eval h)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + C c * (X - C ℓ) * (X - C h) * derivative (derivative p))
    {s : ℝ} (hs : 0 ≤ s) (hsl : ∀ j ≤ N, 0 < 1 + s * (L (X ^ j)).coeff j) {f : ℝ[X]}
    (hfN : f.natDegree ≤ N) (hflc : 0 < f.leadingCoeff)
    (hf : IsRealRootedIn (Set.Icc ℓ h) f) :
    IsRealRootedIn (Set.Icc ℓ h) ((1 + s • L) f) ∧ 0 < ((1 + s • L) f).leadingCoeff := by
  have hq₂ : (C c * (X - C ℓ) * (X - C h)).natDegree ≤ 2 := by compute_degree
  have hL := filtration_of_form hq₁ hq₂ hform
  have hlc := (euler_natDegree_leadingCoeff hL hfN hflc (hsl _ hfN)).2
  have hγ : 0 < 1 + s * γ := by
    simpa [hform 1 (by simp)] using hsl 0 (Nat.zero_le N)
  have hsplit := splits_euler hq₁ hq₂ hform (S := Set.Icc ℓ h)
    (fun r hr δ hδ => ⟨max ℓ (r - δ), min h (r + δ),
      max_lt (lt_min hℓh (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith)),
      fun x hx => ⟨⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩,
        (le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩⟩)
    (fun g hg h2 ρ hρ => roots_derivative_mem_Icc_of_roots_mem_Icc hg.splits h2
      (fun r hr => hg.mem_of_mem_roots hr) ρ
      ((mem_roots (derivative_ne_zero.mpr (by lia))).mpr hρ))
    (fun r hr => by
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (by linarith [hr.1]))
        (by linarith [hr.2]))
    hs hsl hfN hflc hf
  refine ⟨IsRealRootedIn.iff_isRoot.mpr ⟨leadingCoeff_ne_zero.mp hlc.ne', hsplit,
    fun r hr => ?_⟩, hlc⟩
  by_contra hrS
  rw [IsRoot.def, euler_apply hform s hfN] at hr
  exact eval_euler_interval_ne_zero hℓh hf hflc hc hs hγ hq₁ hℓ hh hrS hr

/-! ## From the Euler step to the exponential -/

private theorem rooted_generatorSemigroup_of_step {N : ℕ} {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {S : Set ℝ}
    (hSc : IsClosed S)
    (hstep : ∀ s : ℝ, 0 ≤ s → (∀ j ≤ N, 0 < 1 + s * (L (X ^ j)).coeff j) →
      ∀ f : ℝ[X], f.natDegree ≤ N → 0 < f.leadingCoeff → IsRealRootedIn S f →
        IsRealRootedIn S ((1 + s • L) f) ∧ 0 < ((1 + s • L) f).leadingCoeff)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ[X]} (hfN : f.natDegree ≤ N) (hflc : 0 < f.leadingCoeff)
    (hf : IsRealRootedIn S f) : IsRealRootedIn S (generatorSemigroup N L t f) := by
  have hσ : Tendsto (fun n : ℕ => t / (n + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (N + 1),
      0 < 1 + t / (n + 1 : ℕ) * (L (X ^ j)).coeff j := by
    rw [Filter.eventually_all_finset]
    intro j _
    have h := (hσ.mul_const ((L (X ^ j)).coeff j)).const_add 1
    rw [zero_mul, add_zero] at h
    exact h.eventually (lt_mem_nhds one_pos)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hiter (n : ℕ) (hn : K ≤ n) (M : ℕ) :
      (((1 + (t / (n + 1 : ℕ)) • L) ^ M) f).natDegree ≤ N ∧
        0 < (((1 + (t / (n + 1 : ℕ)) • L) ^ M) f).leadingCoeff ∧
        IsRealRootedIn S (((1 + (t / (n + 1 : ℕ)) • L) ^ M) f) := by
    induction M with
    | zero =>
        simp only [pow_zero, one_apply_eq_self]
        exact ⟨hfN, hflc, hf⟩
    | succ M ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        rw [pow_succ', mul_apply_eq_comp]
        obtain ⟨h4, h5⟩ := hstep _ (by positivity)
          (fun j hj => hK n hn j (Finset.mem_range.mpr (by lia))) _ h1 h2 h3
        exact ⟨(natDegree_euler_le hL _ h1).trans h1, h5, h4⟩
  have hne : generatorSemigroup N L t f ≠ 0 := by
    intro h0
    have h := leadingCoeff_generatorSemigroup hL t hfN
    rw [h0, leadingCoeff_zero] at h
    have := mul_pos (Real.exp_pos (t * (L (X ^ f.natDegree)).coeff f.natDegree)) hflc
    linarith
  have hlim (i : ℕ) := (tendsto_coeff_euler_generatorSemigroup hL t hfN i).comp
    (tendsto_add_atTop_nat K)
  exact IsRealRootedIn.of_tendsto_eval hSc hne
    (fun k => (hiter (k + K) (by lia) (k + K + 1)).1)
    (fun k => (hiter (k + K) (by lia) (k + K + 1)).2.2)
    (tendsto_eval_map_of_tendsto_coeff (fun k => (hiter (k + K) (by lia) (k + K + 1)).1)
      (natDegree_generatorSemigroup_le N L t f) hlim)

/-! ## Sufficiency and the classification at a fixed degree bound -/

/-- **Sufficiency on the real line.** If `L = γ + q₁ D + q₂ D²` on the degree-`N` space with
`deg q₁ ≤ 1`, `deg q₂ ≤ 2` and `q₂ ≤ 0` on `ℝ`, then every `exp (t L)`, `t ≥ 0`, preserves
real-rootedness of standard polynomials of degree at most `N`. -/
theorem generatorSemigroup_preserves_line_of_form {N : ℕ} {L : Module.End ℝ ℝ[X]} {γ : ℝ}
    {q₁ q₂ : ℝ[X]} (hq₁ : q₁.natDegree ≤ 1) (hq₂ : q₂.natDegree ≤ 2) (hneg : ∀ r, q₂.eval r ≤ 0)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p)) :
    ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (generatorSemigroup N L t p) :=
  fun _ ht _ hp hlc hr => rooted_generatorSemigroup_of_step (filtration_of_form hq₁ hq₂ hform)
    isClosed_univ (fun _ hs hsl _ hfN hflc hf =>
      euler_step_line hq₁ hq₂ hform hneg hs hsl hfN hflc hf) ht hp hlc hr

/-- **Sufficiency on the nonpositive ray.** If `L = γ + (a + d X) D + (b X - c X²) D²` on the
degree-`N` space with `a, b, c ≥ 0`, then every `exp (t L)`, `t ≥ 0`, preserves standard
polynomials of degree at most `N` with nonpositive roots. -/
theorem generatorSemigroup_preserves_ray_of_form {N : ℕ} {L : Module.End ℝ ℝ[X]}
    {γ a d b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + (C a + C d * X) * derivative p +
        (C b * X - C c * X ^ 2) * derivative (derivative p)) :
    ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (generatorSemigroup N L t p) := by
  have hq₁ : (C a + C d * X).natDegree ≤ 1 := by compute_degree
  have hq₂ : (C b * X - C c * X ^ 2).natDegree ≤ 2 := by compute_degree
  exact fun _ ht _ hp hlc hr => rooted_generatorSemigroup_of_step
    (filtration_of_form hq₁ hq₂ hform) isClosed_Iic (fun _ hs hsl _ hfN hflc hf =>
      euler_step_ray ha hb hc hform hs hsl hfN hflc hf) ht hp hlc hr

/-- **Sufficiency on a bounded interval.** If `L = γ + q₁ D + c (X - ℓ)(X - h) D²` on the
degree-`N` space with `ℓ < h`, `c ≥ 0`, `deg q₁ ≤ 1` and `q₁(ℓ) ≤ 0 ≤ q₁(h)`, then every
`exp (t L)`, `t ≥ 0`, preserves standard polynomials of degree at most `N` rooted in
`[ℓ, h]`. -/
theorem generatorSemigroup_preserves_interval_of_form {N : ℕ} {L : Module.End ℝ ℝ[X]}
    {γ c ℓ h : ℝ} {q₁ : ℝ[X]} (hℓh : ℓ < h) (hc : 0 ≤ c) (hq₁ : q₁.natDegree ≤ 1)
    (hℓ : q₁.eval ℓ ≤ 0) (hh : 0 ≤ q₁.eval h)
    (hform : ∀ p : ℝ[X], p.natDegree ≤ N →
      L p = C γ * p + q₁ * derivative p + C c * (X - C ℓ) * (X - C h) * derivative (derivative p)) :
    ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Icc ℓ h) p →
        IsRealRootedIn (Set.Icc ℓ h) (generatorSemigroup N L t p) := by
  have hq₂ : (C c * (X - C ℓ) * (X - C h)).natDegree ≤ 2 := by compute_degree
  exact fun _ ht _ hp hlc hr => rooted_generatorSemigroup_of_step
    (filtration_of_form hq₁ hq₂ hform) isClosed_Icc (fun _ hs hsl _ hfN hflc hf =>
      euler_step_interval hℓh hc hq₁ hℓ hh hform hs hsl hfN hflc hf) ht hp hlc hr

/-- **Generator classification on the real line** (issue #2173, main theorem, item 2). For
`N ≥ 2` and `L` preserving the degree filtration, every `exp (t L)`, `t ≥ 0`, preserves
real-rootedness of standard polynomials of degree at most `N` iff `L = γ + q₁ D + q₂ D²`
there with `deg q₁ ≤ 1`, `deg q₂ ≤ 2` and `q₂ ≤ 0` on `ℝ`. -/
theorem generatorSemigroup_preserves_line_iff {N : ℕ} (hN : 2 ≤ N) {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (generatorSemigroup N L t p)) ↔
      ∃ γ : ℝ, ∃ q₁ q₂ : ℝ[X], q₁.natDegree ≤ 1 ∧ q₂.natDegree ≤ 2 ∧ (∀ r, q₂.eval r ≤ 0) ∧
        ∀ p : ℝ[X], p.natDegree ≤ N →
          L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p) := by
  constructor
  · intro hpres
    obtain ⟨hneg, hform⟩ := generator_form_of_preserves_line hN hL hpres
    exact ⟨_, _, _, natDegree_differentialCoefficient_le L N hL (by lia),
      natDegree_differentialCoefficient_le L N hL hN, hneg, hform⟩
  · rintro ⟨γ, q₁, q₂, hq₁, hq₂, hneg, hform⟩
    exact generatorSemigroup_preserves_line_of_form hq₁ hq₂ hneg hform

/-- **Generator classification on the nonpositive ray** (issue #2173, main theorem, item 1).
For `N ≥ 2` and `L` preserving the degree filtration, every `exp (t L)`, `t ≥ 0`, preserves
standard polynomials of degree at most `N` with nonpositive roots iff
`L = γ + (a + d X) D + (b X - c X²) D²` there with `a, b, c ≥ 0`. -/
theorem generatorSemigroup_preserves_ray_iff {N : ℕ} (hN : 2 ≤ N) {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (generatorSemigroup N L t p)) ↔
      ∃ γ a d b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ p : ℝ[X], p.natDegree ≤ N →
        L p = C γ * p + (C a + C d * X) * derivative p +
          (C b * X - C c * X ^ 2) * derivative (derivative p) := by
  constructor
  · intro hpres
    obtain ⟨ha, hb, hc, hform⟩ := generator_form_of_preserves_ray hN hL hpres
    exact ⟨_, _, _, _, _, ha, hb, hc, hform⟩
  · rintro ⟨γ, a, d, b, c, ha, hb, hc, hform⟩
    exact generatorSemigroup_preserves_ray_of_form ha hb hc hform

/-- **Generator classification on a bounded interval** (issue #2173, main theorem, item 3).
For `N ≥ 2`, `ℓ < h` and `L` preserving the degree filtration, every `exp (t L)`, `t ≥ 0`,
preserves standard polynomials of degree at most `N` rooted in `[ℓ, h]` iff
`L = γ + q₁ D + c (X - ℓ)(X - h) D²` there with `c ≥ 0`, `deg q₁ ≤ 1` and
`q₁(ℓ) ≤ 0 ≤ q₁(h)`. -/
theorem generatorSemigroup_preserves_interval_iff {N : ℕ} (hN : 2 ≤ N)
    {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ N → (L p).natDegree ≤ p.natDegree) {ℓ h : ℝ} (hℓh : ℓ < h) :
    (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Icc ℓ h) p →
        IsRealRootedIn (Set.Icc ℓ h) (generatorSemigroup N L t p)) ↔
      ∃ γ c : ℝ, ∃ q₁ : ℝ[X], 0 ≤ c ∧ q₁.natDegree ≤ 1 ∧ q₁.eval ℓ ≤ 0 ∧ 0 ≤ q₁.eval h ∧
        ∀ p : ℝ[X], p.natDegree ≤ N →
          L p = C γ * p + q₁ * derivative p +
            C c * (X - C ℓ) * (X - C h) * derivative (derivative p) := by
  constructor
  · intro hpres
    obtain ⟨hc, hℓ, hh, hform⟩ := generator_form_of_preserves_interval hN hL hℓh hpres
    exact ⟨_, _, _, hc, natDegree_differentialCoefficient_le L N hL (by lia), hℓ, hh, hform⟩
  · rintro ⟨γ, c, q₁, hc, hq₁, hℓ, hh, hform⟩
    exact generatorSemigroup_preserves_interval_of_form hℓh hc hq₁ hℓ hh hform

/-! ## The classification on all of `ℝ[X]` -/

/-- **Line classification on `ℝ[X]`.** For `L` preserving every degree filtration, all the
compatible exponentials `exp (t L)` on the degree-`N` spaces, `N ≥ 2`, `t ≥ 0`, preserve
real-rootedness of standard polynomials iff `L = γ + q₁ D + q₂ D²` on `ℝ[X]` with
`deg q₁ ≤ 1`, `deg q₂ ≤ 2` and `q₂ ≤ 0`. -/
theorem generatorSemigroup_preserves_line_iff_forall {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], (L p).natDegree ≤ p.natDegree) :
    (∀ N, 2 ≤ N → ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn Set.univ p →
        IsRealRootedIn Set.univ (generatorSemigroup N L t p)) ↔
      ∃ γ : ℝ, ∃ q₁ q₂ : ℝ[X], q₁.natDegree ≤ 1 ∧ q₂.natDegree ≤ 2 ∧ (∀ r, q₂.eval r ≤ 0) ∧
        ∀ p : ℝ[X], L p = C γ * p + q₁ * derivative p + q₂ * derivative (derivative p) := by
  constructor
  · intro hpres
    refine ⟨(differentialCoefficient L 0).coeff 0, differentialCoefficient L 1,
      differentialCoefficient L 2,
      natDegree_differentialCoefficient_le L 2 (fun p _ => hL p) (by norm_num),
      natDegree_differentialCoefficient_le L 2 (fun p _ => hL p) le_rfl,
      (generator_form_of_preserves_line le_rfl (fun p _ => hL p) (hpres 2 le_rfl)).1,
      fun p => ?_⟩
    exact (generator_form_of_preserves_line (le_max_left 2 p.natDegree) (fun q _ => hL q)
      (hpres _ (le_max_left _ _))).2 p (le_max_right _ _)
  · rintro ⟨γ, q₁, q₂, hq₁, hq₂, hneg, hform⟩ N _
    exact generatorSemigroup_preserves_line_of_form hq₁ hq₂ hneg fun p _ => hform p

/-- **Ray classification on `ℝ[X]`.** For `L` preserving every degree filtration, all the
compatible exponentials `exp (t L)`, `t ≥ 0`, preserve standard polynomials with nonpositive
roots in every degree iff `L = γ + (a + d X) D + (b X - c X²) D²` on `ℝ[X]` with
`a, b, c ≥ 0`. -/
theorem generatorSemigroup_preserves_ray_iff_forall {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], (L p).natDegree ≤ p.natDegree) :
    (∀ N, 2 ≤ N → ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Iic 0) p →
        IsRealRootedIn (Set.Iic 0) (generatorSemigroup N L t p)) ↔
      ∃ γ a d b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ p : ℝ[X],
        L p = C γ * p + (C a + C d * X) * derivative p +
          (C b * X - C c * X ^ 2) * derivative (derivative p) := by
  constructor
  · intro hpres
    obtain ⟨ha, hb, hc, -⟩ := generator_form_of_preserves_ray le_rfl (fun p _ => hL p)
      (hpres 2 le_rfl)
    exact ⟨(differentialCoefficient L 0).coeff 0, (differentialCoefficient L 1).coeff 0,
      (differentialCoefficient L 1).coeff 1, (differentialCoefficient L 2).coeff 1,
      -(differentialCoefficient L 2).coeff 2, ha, hb, hc, fun p =>
        (generator_form_of_preserves_ray (le_max_left 2 p.natDegree) (fun q _ => hL q)
          (hpres _ (le_max_left _ _))).2.2.2 p (le_max_right _ _)⟩
  · rintro ⟨γ, a, d, b, c, ha, hb, hc, hform⟩ N _
    exact generatorSemigroup_preserves_ray_of_form ha hb hc fun p _ => hform p

/-- **Interval classification on `ℝ[X]`.** For `ℓ < h` and `L` preserving every degree
filtration, all the compatible exponentials `exp (t L)`, `t ≥ 0`, preserve standard
polynomials rooted in `[ℓ, h]` in every degree iff `L = γ + q₁ D + c (X - ℓ)(X - h) D²` on
`ℝ[X]` with `c ≥ 0`, `deg q₁ ≤ 1` and `q₁(ℓ) ≤ 0 ≤ q₁(h)`. -/
theorem generatorSemigroup_preserves_interval_iff_forall {L : Module.End ℝ ℝ[X]}
    (hL : ∀ p : ℝ[X], (L p).natDegree ≤ p.natDegree) {ℓ h : ℝ} (hℓh : ℓ < h) :
    (∀ N, 2 ≤ N → ∀ t : ℝ, 0 ≤ t → ∀ p : ℝ[X], p.natDegree ≤ N →
      0 < p.leadingCoeff → IsRealRootedIn (Set.Icc ℓ h) p →
        IsRealRootedIn (Set.Icc ℓ h) (generatorSemigroup N L t p)) ↔
      ∃ γ c : ℝ, ∃ q₁ : ℝ[X], 0 ≤ c ∧ q₁.natDegree ≤ 1 ∧ q₁.eval ℓ ≤ 0 ∧ 0 ≤ q₁.eval h ∧
        ∀ p : ℝ[X], L p = C γ * p + q₁ * derivative p +
          C c * (X - C ℓ) * (X - C h) * derivative (derivative p) := by
  constructor
  · intro hpres
    obtain ⟨hc, hℓ, hh, -⟩ := generator_form_of_preserves_interval le_rfl (fun p _ => hL p)
      hℓh (hpres 2 le_rfl)
    exact ⟨(differentialCoefficient L 0).coeff 0, (differentialCoefficient L 2).coeff 2,
      differentialCoefficient L 1, hc,
      natDegree_differentialCoefficient_le L 2 (fun p _ => hL p) (by norm_num), hℓ, hh,
      fun p => (generator_form_of_preserves_interval (le_max_left 2 p.natDegree)
        (fun q _ => hL q) hℓh (hpres _ (le_max_left _ _))).2.2.2 p (le_max_right _ _)⟩
  · rintro ⟨γ, c, q₁, hc, hq₁, hℓ, hh, hform⟩ N _
    exact generatorSemigroup_preserves_interval_of_form hℓh hc hq₁ hℓ hh fun p _ => hform p

end RealRooted.GeneratorClassification
