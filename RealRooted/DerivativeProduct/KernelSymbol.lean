module

public import RealRooted.RootLocation.Basic
public import RealRooted.MultiplierSequence.Infinite
public import RealRooted.BorceaBranden.FiniteOrderWeylPreserver
import RealRooted.BorceaBranden.Applications.ComplexDiagonalRootLocation
import Mathlib.Tactic

/-!
# Stable Weyl symbols for derivative products

The fixed-factor derivative-product symbol is stable whenever the real kernel lies in the
nonpositive region of a quadratic weight with nonnegative quadratic coefficient. This gives
selected-variable upper-half-plane stability with any set of spectator variables.

Source: P. Brändén, *On linear transformations preserving the Pólya frequency property*,
Theorem 3.11; Borcea–Brändén, *The Lee–Yang and Pólya–Schur programs. I*, Theorems 1.3–1.4.
The symbol calculation is extracted from `DerivativeProduct.KernelSufficiency`.
-/

public section

open Polynomial Set

namespace RealRooted

noncomputable section

namespace DerivativeProduct

/-- The root location behind the sufficiency criterion: if `w r ≤ 0` for a real `r`, `w` is a
quadratic with nonnegative leading coefficient, `x` lies in the open upper half-plane and
`w x * z = r - x`, then `z` lies in the closed upper half-plane. -/
private theorem im_nonneg_of_weight_mul_eq {W : ℝ[X]} (hW : W.natDegree ≤ 2)
    (hA : 0 ≤ W.coeff 2) {r : ℝ} (hr : W.eval r ≤ 0) {x z : ℂ} (hx : 0 < x.im)
    (hz : (complexify W).eval x * z = (r : ℂ) - x) : 0 ≤ z.im := by
  have hWx : (complexify W).eval x =
      (W.coeff 0 : ℂ) + (W.coeff 1 : ℂ) * x + (W.coeff 2 : ℂ) * x ^ 2 := by
    rw [complexify, eval_map, eval₂_eq_sum_range' _ (show W.natDegree < 3 by lia)]
    simp [Finset.sum_range_succ]
  have hWr : W.eval r = W.coeff 0 + W.coeff 1 * r + W.coeff 2 * r ^ 2 := by
    rw [eval_eq_sum_range' (show W.natDegree < 3 by lia)]
    simp [Finset.sum_range_succ]
  have hne : (complexify W).eval x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hz
    have hi := congrArg Complex.im hz
    simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im] at hi
    linarith
  have hz' : z = ((r : ℂ) - x) / (complexify W).eval x := by
    apply (eq_div_iff hne).mpr
    rwa [mul_comm]
  rw [hz', Complex.div_im, ← sub_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  rw [hWx]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two,
    zero_mul, add_zero, zero_add, zero_sub, sub_zero]
  have hfactor :
      -x.im * (W.coeff 0 + W.coeff 1 * x.re + W.coeff 2 * (x.re * x.re - x.im * x.im)) -
          (r - x.re) * (W.coeff 1 * x.im + W.coeff 2 * (x.re * x.im + x.im * x.re)) =
        x.im * (-(W.coeff 0 + W.coeff 1 * r + W.coeff 2 * r ^ 2) +
          W.coeff 2 * ((x.re - r) ^ 2 + x.im ^ 2)) := by ring
  rw [hfactor]
  exact mul_nonneg hx.le (add_nonneg (neg_nonneg.mpr (hWr ▸ hr))
    (mul_nonneg hA (add_nonneg (sq_nonneg _) (sq_nonneg _))))

open BorceaBranden in
/-- The signed Weyl symbol of a fixed-factor derivative product does not vanish in
the product of two open upper half-planes. -/
theorem sum_eval_mul_neg_pow_ne_zero {γ : ℕ → ℝ} (hγ : IsPFMultiplierSequence γ)
    (hγ0 : ∀ n, 0 < γ n)
    {W : ℝ[X]} (hW : W.natDegree ≤ 2) (hA : 0 ≤ W.coeff 2) {f : ℝ[X]}
    (hf : IsRealRootedIn {r | W.eval r ≤ 0} f) {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    ∑ j : Fin (f.natDegree + 1),
      (complexify (C (γ j / ((j : ℕ).factorial : ℝ)) *
        W ^ (j : ℕ) * (derivative^[j]) f)).eval x *
        (-y) ^ (j : ℕ) ≠ 0 := by
  have hγne : ∀ n, γ n ≠ 0 := fun n ↦ (hγ0 n).ne'
  set F := complexify f with hF
  set Wx := (complexify W).eval x with hWx
  set P : ℂ[X] := (taylor x F).comp (C Wx * X) with hP
  have hFx : F.eval x ≠ 0 :=
    eval_complexify_ne_zero_of_splits_of_im_pos hf.splits hf.ne_zero hx
  have hP0 : P ≠ 0 := by
    intro h
    have h0 : P.eval 0 = F.eval x := by simp [hP, taylor_eval]
    rw [h, eval_zero] at h0
    exact hFx h0.symm
  have hFnat : F.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Complex.ofRealHom.injective f
  have hPnat : P.natDegree ≤ f.natDegree := by
    have h1 : (C Wx * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    calc P.natDegree ≤ (taylor x F).natDegree * (C Wx * X).natDegree := natDegree_comp_le
      _ ≤ f.natDegree * 1 := by rw [natDegree_taylor, hFnat]; exact Nat.mul_le_mul_left _ h1
      _ = f.natDegree := mul_one _
  have hroots : ∀ z ∈ P.roots, 0 ≤ z.im := by
    intro z hz
    have hroot : P.eval z = 0 := (mem_roots hP0).mp hz
    rw [hP, eval_comp, eval_mul, eval_C, eval_X, taylor_eval, hF,
      eval_complexify_eq_prod hf.splits] at hroot
    rcases mul_eq_zero.mp hroot with h | h
    · exact absurd (by simpa using h) (leadingCoeff_ne_zero.mpr hf.ne_zero)
    · obtain ⟨r, hr, hrz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
      refine im_nonneg_of_weight_mul_eq hW hA (hf.mem_of_mem_roots hr) hx ?_
      linear_combination hrz
  have hD := IsPFMultiplierSequence.roots_im_nonneg_complexDiagonal hγ hγne hP0 hroots
  have hD0 := realDiagonalOperator_ne_zero hγne hP0
  have hDnat : (realDiagonalOperator γ P).natDegree < f.natDegree + 1 :=
    Nat.lt_succ_of_le ((natDegree_realDiagonalOperator_le γ P).trans hPnat)
  have hterm : ∀ j : ℕ,
      (complexify (C (γ j / (j.factorial : ℝ)) * W ^ j * (derivative^[j]) f)).eval x *
        (-y) ^ j = (realDiagonalOperator γ P).coeff j * (-y) ^ j := by
    intro j
    have hd : (derivative^[j]) F = C (j.factorial : ℂ) * hasseDeriv j F := by
      have := congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := j)) F
      rw [LinearMap.smul_apply, nsmul_eq_mul] at this
      rw [← this]
      simp
    have hfact : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hc : complexify (C (γ j / (j.factorial : ℝ)) * W ^ j * (derivative^[j]) f) =
        C ((γ j : ℂ) / (j.factorial : ℂ)) * (complexify W) ^ j * (derivative^[j]) F := by
      rw [hF, ← complexify_iterate_derivative]
      simp [complexify]
    rw [hc, coeff_realDiagonalOperator, hP, comp_C_mul_X_coeff, taylor_coeff, hd]
    simp only [eval_mul, eval_C, eval_pow, hWx]
    field_simp
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (complexify (C (γ j / (j.factorial : ℝ)) * W ^ j *
    (derivative^[j]) f)).eval x * (-y) ^ j) (f.natDegree + 1)]
  simp only [hterm]
  rw [← eval_eq_sum_range' hDnat]
  intro h
  have hmem : -y ∈ (realDiagonalOperator γ P).roots := (mem_roots hD0).mpr h
  have := hD _ hmem
  simp only [Complex.neg_im] at this
  linarith


/-- The selected-variable Weyl symbol of a derivative product is stable, with arbitrary
spectator variables. -/
theorem signedWeylSymbol_stable {σ : Type*} (q : σ) {γ : ℕ → ℝ}
    (hγ : IsPFMultiplierSequence γ) (hγpos : ∀ n, 0 < γ n)
    {W : ℝ[X]} (hW : W.natDegree ≤ 2) (hA : 0 ≤ W.coeff 2) {f : ℝ[X]}
    (hf : IsRealRootedIn {r | W.eval r ≤ 0} f) :
    MvUpperHalfPlaneStable (BorceaBranden.signedWeylSymbol f.natDegree
      (fun j : Fin (f.natDegree + 1) ↦
        (complexify (C (γ j / ((j : ℕ).factorial : ℝ)) * W ^ (j : ℕ) *
          (derivative^[j]) f)).toMvPolynomial q)) := by
  intro z hz
  have h := sum_eval_mul_neg_pow_ne_zero hγ hγpos hW hA hf (hz (some q)) (hz none)
  simp only [BorceaBranden.signedWeylSymbol, map_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_rename, Function.comp_apply, MvPolynomial.eval_C, MvPolynomial.eval_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_toMvPolynomial]
  convert h using 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fixed-kernel derivative products preserve upper-half-plane stability in a selected
variable, allowing zero output and arbitrary spectator variables. -/
theorem finiteOrderWeylOperator_stable {σ : Type*} [Finite σ] (q : σ) {γ : ℕ → ℝ}
    (hγ : IsPFMultiplierSequence γ) (hγpos : ∀ n, 0 < γ n)
    {W : ℝ[X]} (hW : W.natDegree ≤ 2) (hA : 0 ≤ W.coeff 2) {f : ℝ[X]}
    (hf : IsRealRootedIn {r | W.eval r ≤ 0} f) {p : MvPolynomial σ ℂ}
    (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero (BorceaBranden.finiteOrderWeylOperator q f.natDegree
      (fun j : Fin (f.natDegree + 1) ↦
        (complexify (C (γ j / ((j : ℕ).factorial : ℝ)) * W ^ (j : ℕ) *
          (derivative^[j]) f)).toMvPolynomial q) p) :=
  MvUpperHalfPlaneStable.finiteOrderWeylOperator q f.natDegree _
    (signedWeylSymbol_stable q hγ hγpos hW hA hf) hp

end DerivativeProduct

end

end RealRooted
