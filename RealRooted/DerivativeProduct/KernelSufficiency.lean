module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import RealRooted.MultiplierSequence.Infinite
import RealRooted.BorceaBranden.Applications.ComplexDiagonalRootLocation
import RealRooted.DerivativeProduct.KernelWeyl
import RealRooted.DerivativeProduct.KernelSymbol
import RealRooted.MultiplierSequence.InvPochhammer
import Mathlib.Tactic

/-!
# Sufficiency in the fixed-factor criterion for derivative products

Let `w` be a quadratic weight with nonnegative `X ^ 2`-coefficient `A` and let `γ` be a positive
PF multiplier sequence with `γ 0 = 1`.  For a nonzero real-rooted `f` all of whose roots `r`
satisfy `w r ≤ 0`, the map `g ↦ ∑ k, γ k / k! * w ^ k * f ^ (k) * g ^ (k)` sends nonzero
real-rooted polynomials to real-rooted polynomials.

The proof applies the finite-order Weyl-symbol theorem
(`RealRooted.sum_mul_iterate_derivative_eq_zero_or_splits`).  The signed symbol is
`∑ j, γ j * (hasseDeriv j f) (x) * (-w (x) y) ^ j`, which is the PF multiplier `γ` applied to the
Taylor polynomial `s ↦ f (x + w x * s)`.  Its roots `s = (r - x) / w x` lie in the closed upper
half-plane exactly when `w r ≤ 0` (this uses `A ≥ 0`), and a PF multiplier preserves that root
location (`IsPFMultiplierSequence.roots_im_nonneg_complexDiagonal`).

For the associative family `assocProduct` and the diamond family `betaProduct` the sequence is
`1 / (β)_k` up to a geometric factor, a PF multiplier sequence whose Jensen polynomials are
Laguerre polynomials.  This is the sufficiency direction of Theorem 2 in issue #2369 and of the
kernel characterization in issue #2363, after P. Brändén, *On linear transformations preserving
the Pólya frequency property*, Theorem 3.11 (arXiv:math/0403364).
-/

public section

open Polynomial Set

namespace RealRooted

noncomputable section


/-- **Fixed-factor sufficiency for derivative products.**  Let `w` be a quadratic weight with
nonnegative `X ^ 2`-coefficient and `γ` a positive PF multiplier sequence with `γ 0 = 1`.  If `f`
is real-rooted with every root in `{r | w r ≤ 0}`, then
`g ↦ ∑ k, γ k / k! * w ^ k * f ^ (k) * g ^ (k)` sends nonzero real-rooted polynomials to nonzero
real-rooted polynomials.  (Brändén, *On linear transformations preserving the Pólya frequency
property*, Thm 3.11; the Weyl-symbol proof is the finite-order case of Borcea–Brändén.) -/
theorem derivProduct_isRealRootedIn_univ {γ : ℕ → ℝ} (hγ : IsPFMultiplierSequence γ)
    (hγ0 : ∀ n, 0 < γ n) (hγ1 : γ 0 = 1) {W : ℝ[X]} (hW : W.natDegree ≤ 2)
    (hA : 0 ≤ W.coeff 2) {f g : ℝ[X]} (hf : IsRealRootedIn {r | W.eval r ≤ 0} f)
    (hg : IsRealRootedIn univ g) :
    IsRealRootedIn univ (derivProduct W (fun k ↦ γ k / (k.factorial : ℝ)) f g) := by
  have hc0 : (fun k ↦ γ k / (k.factorial : ℝ)) 0 = 1 := by simp [hγ1]
  have hc : ∀ k, 0 ≤ (fun k ↦ γ k / (k.factorial : ℝ)) k := fun k ↦ by
    have := hγ0 k
    positivity
  rw [IsRealRootedIn.univ_iff] at hg ⊢
  have hne := derivProduct_ne_zero hW hA hc0 hc hf.ne_zero hg.1
  refine ⟨hne, ?_⟩
  have hout := sum_mul_iterate_derivative_eq_zero_or_splits (m := f.natDegree)
    (fun j ↦ C (γ j / ((j : ℕ).factorial : ℝ)) * W ^ (j : ℕ) * (derivative^[j]) f)
    (fun x y hx hy ↦ DerivativeProduct.sum_eval_mul_neg_pow_ne_zero hγ hγ0 hW hA hf hx hy) hg.1 hg.2
  have hsum : ∑ j : Fin (f.natDegree + 1),
      C (γ j / ((j : ℕ).factorial : ℝ)) * W ^ (j : ℕ) * (derivative^[j]) f *
        (derivative^[j]) g = derivProduct W (fun k ↦ γ k / (k.factorial : ℝ)) f g := by
    rw [derivProduct]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ C (γ k / (k.factorial : ℝ)) * W ^ k *
      (derivative^[k]) f * (derivative^[k]) g) (f.natDegree + 1)
  rw [hsum] at hout
  exact hout.resolve_left hne

/-- The roots of the diamond weight `X * (X + 1)` where it is nonpositive form `[-1, 0]`. -/
theorem setOf_eval_X_mul_X_add_one_nonpos :
    {r : ℝ | (X * (X + 1) : ℝ[X]).eval r ≤ 0} = Icc (-1) 0 := by
  ext r
  simp only [mem_ofPred_eq, eval_mul, eval_X, eval_add, eval_one, mem_Icc]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (r + 1 / 2)]
  · rintro ⟨h1, h2⟩
    nlinarith

/-- **Diamond family, sufficiency.**  For `β > 0`, a kernel `f` rooted in `[-1, 0]` acts on
nonzero real-rooted polynomials by `g ↦ f *_β g`, producing real-rooted polynomials.  The case
`β = 1` is the diamond product.  The proof uses that `1 / (β)_k` is a PF multiplier sequence
(its Jensen polynomials are Laguerre polynomials). -/
theorem betaProduct_isRealRootedIn_univ {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1) 0) f) (hg : IsRealRootedIn univ g) :
    IsRealRootedIn univ (betaProduct β f g) := by
  have hcoeff : betaCoeff β = fun k ↦ ((ascPochhammer ℝ k).eval β)⁻¹ / (k.factorial : ℝ) := by
    funext k
    rw [betaCoeff, one_div, mul_inv, mul_comm, div_eq_mul_inv]
  rw [betaProduct, hcoeff]
  refine derivProduct_isRealRootedIn_univ (isPFMultiplierSequence_inv_ascPochhammer hβ)
    (fun n ↦ inv_pos.mpr (ascPochhammer_pos n β hβ)) (by simp) natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) ?_ hg
  rwa [setOf_eval_X_mul_X_add_one_nonpos]

/-- **Associative family, sufficiency.**  For `a > 0` and a quadratic weight `w` with nonnegative
`X ^ 2`-coefficient, a kernel `f` real-rooted with `w ≤ 0` at all its roots acts on nonzero
real-rooted polynomials by `g ↦ assocProduct a w f g`, producing real-rooted polynomials.  This is
the sufficiency direction of Theorem 2 of issue #2369. -/
theorem assocProduct_isRealRootedIn_univ {a : ℝ} (ha : 0 < a) {w : ℝ[X]} (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) {f g : ℝ[X]} (hf : IsRealRootedIn {r | w.eval r ≤ 0} f)
    (hg : IsRealRootedIn univ g) :
    IsRealRootedIn univ (assocProduct a w f g) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · -- `A = 0`: the product is `derivProduct (C a * w)` with the coefficients `1 / k!`
    have hcoeff : assocCoeff a (w.coeff 2) = fun k ↦ a ^ k * ((1 : ℝ) / (k.factorial : ℝ)) := by
      funext k
      simp [assocCoeff, ← hA0, div_eq_mul_inv]
    rw [assocProduct, hcoeff, ← derivProduct_C_mul_weight]
    refine derivProduct_isRealRootedIn_univ (γ := fun _ ↦ 1) isPFMultiplierSequence_one_sequence
      (fun _ ↦ one_pos) rfl ((natDegree_C_mul_le _ _).trans hw)
      (by rw [coeff_C_mul, ← hA0, mul_zero]) ?_ hg
    refine hf.mono fun r hr ↦ ?_
    simp only [mem_ofPred_eq, eval_mul, eval_C] at hr ⊢
    exact mul_nonpos_of_nonneg_of_nonpos ha.le hr
  · -- `A > 0`: the product is `derivProduct (A⁻¹ • w)` with the coefficients `1 / (k! * (β)_k)`
    have hAne : w.coeff 2 ≠ 0 := hApos.ne'
    have hβ : 0 < (a * w.coeff 2)⁻¹ := inv_pos.mpr (mul_pos ha hApos)
    have hcoeff : assocCoeff a (w.coeff 2) = fun k ↦ (w.coeff 2)⁻¹ ^ k *
        (((ascPochhammer ℝ k).eval (a * w.coeff 2)⁻¹)⁻¹ / (k.factorial : ℝ)) := by
      funext k
      have h1 := pow_mul_assocCoeff a (w.coeff 2) k
      rw [assocCoeff_one_eq_betaCoeff (mul_pos ha hApos), betaCoeff] at h1
      have hk : w.coeff 2 ^ k ≠ 0 := pow_ne_zero _ hAne
      have h2 : assocCoeff a (w.coeff 2) k =
          (w.coeff 2 ^ k)⁻¹ * (w.coeff 2 ^ k * assocCoeff a (w.coeff 2) k) := by field_simp
      rw [h2, h1, inv_pow, one_div, mul_inv, div_eq_mul_inv, mul_comm ((k.factorial : ℝ)⁻¹)]
    rw [assocProduct, hcoeff, ← derivProduct_C_mul_weight]
    refine derivProduct_isRealRootedIn_univ (isPFMultiplierSequence_inv_ascPochhammer hβ)
      (fun n ↦ inv_pos.mpr (ascPochhammer_pos n _ hβ)) (by simp)
      ((natDegree_C_mul_le _ _).trans hw)
      (by rw [coeff_C_mul, inv_mul_cancel₀ hAne]; exact zero_le_one) ?_ hg
    refine hf.mono fun r hr ↦ ?_
    simp only [mem_ofPred_eq, eval_mul, eval_C] at hr ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hApos.le) hr


end

end RealRooted
