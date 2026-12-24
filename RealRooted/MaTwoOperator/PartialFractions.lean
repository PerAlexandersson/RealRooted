module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
import RealRooted.Interlacing.Residue
import RealRooted.Mathlib.Algebra.Polynomial.FieldDivision
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import RealRooted.SimpleRoots
import RealRooted.Basic.PolynomialFacts

/-!
# Partial fractions at simple real roots

General facts about a real polynomial `g` with simple real roots (RealRooted #2972).

* A right-root criterion: if `deg g = deg f + 1`, both leading coefficients are positive and
  `f(u) g'(u) > 0` at every root `u` of `g`, then `StrictInterl f g`.
* Partial fractions: for `deg f < deg g`, at every `x` with `g(x) ≠ 0`,
  `f(x) / g(x) = ∑ f(u) / g'(u) / (x - u)` and the corresponding formula for the derivative of
  `f / g`.
* The Lagrange construction `f = ∑ c_u g / (X - u)` with positive weights `c_u` gives a
  polynomial of degree one less, with positive leading coefficient, interlaced by `g`.
-/

public section

open Polynomial

namespace RealRooted

/-! ## The right-root criterion -/

/-- Right-root criterion: if `g` has simple real roots, `deg g = deg f + 1`, both leading
coefficients are positive, and `f(u) g'(u) > 0` at every root `u` of `g`, then `f` is
strictly interlaced by `g`. -/
theorem strictInterl_of_eval_mul_derivative_pos_right {f g : ℝ[X]}
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g) (hgs : g.Splits)
    (hgn : g.roots.Nodup) (hdeg : g.natDegree = f.natDegree + 1)
    (hsign : ∀ r, g.IsRoot r → 0 < f.eval r * g.derivative.eval r) :
    StrictInterl f g := by
  obtain ⟨bf, hbf⟩ := exists_root_upper_bound f
  obtain ⟨bg, hbg⟩ := exists_root_upper_bound g
  have hfR : ∀ r ∈ f.roots, r ≤ max bf bg + 1 := fun r hr =>
    (hbf r hr).trans (by linarith [le_max_left bf bg])
  have hgR : ∀ r ∈ g.roots, r ≤ max bf bg + 1 := fun r hr =>
    (hbg r hr).trans (by linarith [le_max_right bf bg])
  have hdegF : ((X - C (max bf bg + 1)) * f).natDegree = f.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) hf.ne_zero, natDegree_X_sub_C, add_comm]
  have he : StrictInterl g ((X - C (max bf bg + 1)) * f) := by
    apply strictInterl_of_eval_mul_derivative_nonpos hg hgs hgn
      (hasPosLeadingCoeff_X_sub_C_mul hf) (by lia) (by lia)
    intro r hr
    have hrR : r - (max bf bg + 1) ≤ 0 :=
      sub_nonpos.mpr (hgR r ((mem_roots hg.ne_zero).2 hr))
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hrR (hsign r hr).le
  have hfs : f.Splits := he.2.1.2.of_dvd he.2.1.1 (dvd_mul_left f _)
  exact (strictInterl_iff_strictInterl_mul_X_sub_C_of_roots_le _ hfs hgs hf hg hfR hgR
    hdeg.symm).2 he

/-! ## Linear cofactors -/

/-- Away from the root, the linear cofactor of `g` at a root `u` evaluates to
`g(x) / (x - u)`. -/
theorem eval_divByMonic_X_sub_C_of_ne {g : ℝ[X]} {u x : ℝ} (hu : g.IsRoot u) (hx : x ≠ u) :
    (g /ₘ (X - C u)).eval x = g.eval x / (x - u) := by
  have h := congrArg (eval x) (mul_divByMonic_eq_iff_isRoot.2 hu)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  rw [← h, mul_div_cancel_left₀ _ (sub_ne_zero.2 hx)]

/-- The Wronskian-type numerator of the linear cofactor `q = g /ₘ (X - C u)` at a root `u`:
`q'(x) g(x) - q(x) g'(x) = -(g(x)^2 / (x - u)^2)` for `x ≠ u`. -/
theorem eval_derivative_divByMonic_X_sub_C_mul_sub {g : ℝ[X]} {u x : ℝ} (hu : g.IsRoot u)
    (hx : x ≠ u) :
    (g /ₘ (X - C u)).derivative.eval x * g.eval x -
        (g /ₘ (X - C u)).eval x * g.derivative.eval x =
      -(g.eval x ^ 2 / (x - u) ^ 2) := by
  have hg : (X - C u) * (g /ₘ (X - C u)) = g := mul_divByMonic_eq_iff_isRoot.2 hu
  have h0 : g.eval x = (x - u) * (g /ₘ (X - C u)).eval x := by
    nth_rw 1 [← hg]
    simp
  have h1 : g.derivative.eval x =
      (g /ₘ (X - C u)).eval x + (x - u) * (g /ₘ (X - C u)).derivative.eval x := by
    nth_rw 1 [← hg]
    simp [derivative_mul]
  have hxu : x - u ≠ 0 := sub_ne_zero.2 hx
  rw [h0, h1]
  field_simp
  ring

/-! ## Partial fractions -/

/-- A weighted sum of linear cofactors evaluates at a root `v` of `g` to `c v * g'(v)`. -/
theorem eval_sum_C_mul_divByMonic_of_isRoot {g : ℝ[X]} (hg0 : g ≠ 0) (c : ℝ → ℝ) {v : ℝ}
    (hv : g.IsRoot v) :
    (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))).eval v =
      c v * g.derivative.eval v := by
  rw [eval_finsetSum, Finset.sum_eq_single v]
  · rw [eval_mul, eval_C, eval_divByMonic_at_root hv]
  · intro u hu huv
    rw [eval_mul, eval_divByMonic_at_other_root
      ((mem_roots hg0).1 (Multiset.mem_toFinset.1 hu)) hv huv.symm, mul_zero]
  · intro h
    exact absurd (Multiset.mem_toFinset.2 ((mem_roots hg0).2 hv)) h

/-- Lagrange interpolation at the simple roots of `g`: if `deg f < deg g` then
`f = ∑ (f(u) / g'(u)) • g /ₘ (X - u)`. -/
theorem eq_sum_C_mul_divByMonic {f g : ℝ[X]} (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : f.natDegree < g.natDegree) :
    f = ∑ u ∈ g.roots.toFinset,
      C (f.eval u / g.derivative.eval u) * (g /ₘ (X - C u)) :=
  (lagInterp_eq_g hgs hgn (by lia)
    (degree_le_natDegree.trans_lt (by exact_mod_cast hdeg))).symm

/-- Partial fractions: if `g` has simple real roots, `deg f < deg g` and `g(x) ≠ 0`, then
`f(x) / g(x) = ∑ f(u) / g'(u) / (x - u)` over the roots `u` of `g`. -/
theorem eval_div_eval_eq_sum {f g : ℝ[X]} (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : f.natDegree < g.natDegree) {x : ℝ} (hx : g.eval x ≠ 0) :
    f.eval x / g.eval x =
      ∑ u ∈ g.roots.toFinset, f.eval u / g.derivative.eval u / (x - u) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hdeg
  conv_lhs => rw [eq_sum_C_mul_divByMonic hgs hgn hdeg]
  rw [eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hur : g.IsRoot u := (mem_roots hg0).1 (Multiset.mem_toFinset.1 hu)
  have hxu : x ≠ u := by
    rintro rfl
    exact hx hur
  have hxu' : x - u ≠ 0 := sub_ne_zero.2 hxu
  rw [eval_mul, eval_C, eval_divByMonic_X_sub_C_of_ne hur hxu]
  field_simp

/-- Partial fractions for the derivative: if `g` has simple real roots, `deg f < deg g` and
`g(x) ≠ 0`, then `(f'(x) g(x) - f(x) g'(x)) / g(x)^2 = -∑ f(u) / g'(u) / (x - u)^2`. -/
theorem eval_derivative_div_eq_neg_sum {f g : ℝ[X]} (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : f.natDegree < g.natDegree) {x : ℝ} (hx : g.eval x ≠ 0) :
    (f.derivative.eval x * g.eval x - f.eval x * g.derivative.eval x) / g.eval x ^ 2 =
      -∑ u ∈ g.roots.toFinset, f.eval u / g.derivative.eval u / (x - u) ^ 2 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hdeg
  have key : f.derivative.eval x * g.eval x - f.eval x * g.derivative.eval x =
      ∑ u ∈ g.roots.toFinset,
        f.eval u / g.derivative.eval u * -(g.eval x ^ 2 / (x - u) ^ 2) := by
    conv_lhs => rw [eq_sum_C_mul_divByMonic hgs hgn hdeg]
    rw [derivative_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hur : g.IsRoot u := (mem_roots hg0).1 (Multiset.mem_toFinset.1 hu)
    have hxu : x ≠ u := by
      rintro rfl
      exact hx hur
    have h := eval_derivative_divByMonic_X_sub_C_mul_sub hur hxu
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    linear_combination (f.eval u / g.derivative.eval u) * h
  rw [key, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hur : g.IsRoot u := (mem_roots hg0).1 (Multiset.mem_toFinset.1 hu)
  have hxu : x - u ≠ 0 := by
    rintro h
    exact hx (by rwa [sub_eq_zero.1 h])
  field_simp

/-! ## The Lagrange construction -/

/-- The natural degree of a weighted sum of linear cofactors of `g` is at most
`deg g - 1`. -/
theorem natDegree_sum_C_mul_divByMonic_le (g : ℝ[X]) (s : Finset ℝ) (c : ℝ → ℝ) :
    (∑ u ∈ s, C (c u) * (g /ₘ (X - C u))).natDegree ≤ g.natDegree - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_divByMonic _ (monic_X_sub_C u), natDegree_X_sub_C]

/-- The coefficient of `X ^ (deg g - 1)` in a weighted sum of linear cofactors of `g` is
`lc(g)` times the sum of the weights. -/
theorem coeff_sum_C_mul_divByMonic {g : ℝ[X]} (hg : 0 < g.natDegree) (s : Finset ℝ)
    (c : ℝ → ℝ) :
    (∑ u ∈ s, C (c u) * (g /ₘ (X - C u))).coeff (g.natDegree - 1) =
      g.leadingCoeff * ∑ u ∈ s, c u := by
  rw [finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hq : (g /ₘ (X - C u)).natDegree = g.natDegree - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C u), natDegree_X_sub_C]
  rw [coeff_C_mul, ← hq, coeff_natDegree,
    Polynomial.leadingCoeff_divByMonic_X_sub_C _ (natDegree_pos_iff_degree_pos.1 hg).ne', mul_comm]

/-- The Lagrange construction with positive weights on the roots of `g` lowers the degree by
exactly one and has positive leading coefficient. -/
theorem natDegree_add_one_and_hasPosLeadingCoeff_sum_C_mul_divByMonic {g : ℝ[X]}
    (hg : HasPosLeadingCoeff g) (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : 0 < g.natDegree) {c : ℝ → ℝ} (hc : ∀ u, g.IsRoot u → 0 < c u) :
    (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))).natDegree + 1 = g.natDegree ∧
      HasPosLeadingCoeff (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))) := by
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hgn, hgs.natDegree_eq_card_roots]
  have hne : g.roots.toFinset.Nonempty := Finset.card_pos.1 (by lia)
  have hsum : 0 < ∑ u ∈ g.roots.toFinset, c u := Finset.sum_pos (fun u hu =>
    hc u ((mem_roots hg.ne_zero).1 (Multiset.mem_toFinset.1 hu))) hne
  have hcoeff := coeff_sum_C_mul_divByMonic hdeg g.roots.toFinset c
  have hpos : 0 < g.leadingCoeff * ∑ u ∈ g.roots.toFinset, c u := mul_pos hg hsum
  have hnat : (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))).natDegree =
      g.natDegree - 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sum_C_mul_divByMonic_le g _ c)
      (hcoeff ▸ hpos.ne')
  refine ⟨by lia, ?_⟩
  rw [HasPosLeadingCoeff, leadingCoeff, hnat, hcoeff]
  exact hpos

/-- The Lagrange construction with positive weights on the roots of `g` has degree
`deg g - 1`. -/
theorem natDegree_sum_C_mul_divByMonic_add_one {g : ℝ[X]}
    (hg : HasPosLeadingCoeff g) (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : 0 < g.natDegree) {c : ℝ → ℝ} (hc : ∀ u, g.IsRoot u → 0 < c u) :
    (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))).natDegree + 1 = g.natDegree :=
  (natDegree_add_one_and_hasPosLeadingCoeff_sum_C_mul_divByMonic hg hgs hgn hdeg hc).1

/-- The Lagrange construction with positive weights on the roots of `g` has positive leading
coefficient. -/
theorem hasPosLeadingCoeff_sum_C_mul_divByMonic {g : ℝ[X]}
    (hg : HasPosLeadingCoeff g) (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : 0 < g.natDegree) {c : ℝ → ℝ} (hc : ∀ u, g.IsRoot u → 0 < c u) :
    HasPosLeadingCoeff (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))) :=
  (natDegree_add_one_and_hasPosLeadingCoeff_sum_C_mul_divByMonic hg hgs hgn hdeg hc).2

/-- The Lagrange construction with positive weights `c u` on the roots of `g` is strictly
interlaced by `g`. -/
theorem strictInterl_sum_C_mul_divByMonic {g : ℝ[X]}
    (hg : HasPosLeadingCoeff g) (hgs : g.Splits) (hgn : g.roots.Nodup)
    (hdeg : 0 < g.natDegree) {c : ℝ → ℝ} (hc : ∀ u, g.IsRoot u → 0 < c u) :
    StrictInterl (∑ u ∈ g.roots.toFinset, C (c u) * (g /ₘ (X - C u))) g := by
  obtain ⟨hnat, hpos⟩ :=
    natDegree_add_one_and_hasPosLeadingCoeff_sum_C_mul_divByMonic hg hgs hgn hdeg hc
  refine strictInterl_of_eval_mul_derivative_pos_right hpos hg hgs hgn hnat.symm ?_
  intro u hu
  have hder : g.derivative.eval u ≠ 0 :=
    (HasSimpleRoots.of_roots_nodup hg.ne_zero hgn).eval_derivative_ne_zero hu
  rw [eval_sum_C_mul_divByMonic_of_isRoot hg.ne_zero c hu, mul_assoc]
  exact mul_pos (hc u hu) (mul_self_pos.2 hder)

/-- No root of `g` is a root of the Lagrange construction with nonzero weights. -/
theorem not_isRoot_sum_C_mul_divByMonic {g : ℝ[X]} (hg0 : g ≠ 0) (hgn : g.roots.Nodup)
    {c : ℝ → ℝ} {u : ℝ} (hu : g.IsRoot u) (hc : c u ≠ 0) :
    ¬ (∑ v ∈ g.roots.toFinset, C (c v) * (g /ₘ (X - C v))).IsRoot u := by
  have hder : g.derivative.eval u ≠ 0 :=
    (HasSimpleRoots.of_roots_nodup hg0 hgn).eval_derivative_ne_zero hu
  rw [IsRoot.def, eval_sum_C_mul_divByMonic_of_isRoot hg0 c hu]
  exact mul_ne_zero hc hder

end RealRooted
