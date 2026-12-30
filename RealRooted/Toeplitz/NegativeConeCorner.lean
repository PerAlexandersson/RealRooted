module

public import RealRooted.Toeplitz.BandedSchur
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.RingTheory.PowerSeries.Geometric
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.GroupTheory.Perm.Fin
import RealRooted.PositiveInverseAverage.Series
import Mathlib.Tactic

/-!
# Corner minors of the seven-diagonal negative cone

For the negative-cone symbol `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³` with `U = δ + 6A + 3B`,
`V = δ + 3A + 6B` (RealRooted issue #2157), condensation reduces the consecutive Turán
expressions of the finite sections to the corner minors `H_n(x) = det T_n(z (b(z) - x))`. This
file proves:

* `det_laurentSection_bandedSymbol_two`: the two-row Schur (Jacobi complementary minor)
  identity `det T_{n+1}(f / z²) = f(0)^{n+3} (g_{n+1}² - g_n g_{n+2})`, `g = 1 / f`;
* `negativeConeCorner_pos`: `H_n(x) > 0` for every `n`, for `x ≥ 0`, assuming the sector
  separation premise of the issue (comment of 2026-11-02), stated as a factorization of
  `z³ (b(z) - x)` with real factors;
* `negativeConeCorner_zero_pos`: `H_n(0) > 0` for every `n`, unconditionally.

The proof of positivity follows the issue: renewal positivity of `(-1)ʲ hⱼ`, positivity of the
complete homogeneous series of the triple `P, c ± i d` after translation by `c`, a nonnegative
outer pair, and the alternating ratio bounds.

The radial zero barrier and the Bernstein certificate, which establish the separation premise
on the whole interval `0 < x < L`, are in `RealRooted.Toeplitz.NegativeConeSeparation`.
-/

public section

noncomputable section

namespace RealRooted.Toeplitz

section Jacobi

open Polynomial

/-- The lower-triangular `N × N` Toeplitz block of a sequence. -/
private def lowerToep (a : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then a (i - j) else 0

/-- Adapted from `toepMat_mul` in `RealRooted.EdreiThoma.PFSeries`: lower-triangular Toeplitz
blocks of mutually inverse sequences are inverse matrices. -/
private theorem lowerToep_mul {a c : ℕ → ℝ}
    (hconv : ∀ n, ∑ k ∈ Finset.range (n + 1), c k * a (n - k) = if n = 0 then 1 else 0)
    (N : ℕ) : lowerToep a N * lowerToep c N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lowerToep, Matrix.of_apply, Matrix.one_apply]
  set F : ℕ → ℝ := fun l => (if l ≤ (i : ℕ) then a (i - l) else 0) *
    (if (j : ℕ) ≤ l then c (l - j) else 0) with hF
  have hz (l : ℕ) (hl : ¬ ((j : ℕ) ≤ l ∧ l ≤ i)) : F l = 0 := by
    simp only [hF]
    split_ifs <;> simp_all
  change ∑ l : Fin N, F l = _
  rcases lt_or_ge (i : ℕ) j with hij | hij
  · rw [ite_eq_right (Fin.ne_of_lt hij)]
    exact Finset.sum_eq_zero fun l _ => hz l (by lia)
  · rw [Fin.sum_univ_eq_sum_range F N,
      ← Finset.sum_subset (s₁ := Finset.Ico (j : ℕ) (i + 1))
        (fun l hl => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 i.2))
        fun l _ hl => hz l fun h => hl (Finset.mem_Ico.mpr ⟨h.1, Nat.lt_succ_of_le h.2⟩),
      Finset.sum_Ico_eq_sum_range, show (i : ℕ) + 1 - j = (i - j : ℕ) + 1 by lia]
    refine (Finset.sum_congr rfl fun q hq => ?_).trans ((hconv (i - j)).trans ?_)
    · simp only [Finset.mem_range] at hq
      simp only [hF]
      rw [ite_eq_left (by lia), ite_eq_left (by lia), mul_comm,
        Nat.add_sub_cancel_left, Nat.sub_add_eq]
    · exact if_congr ((by lia : (i : ℕ) - j = 0 ↔ (i : ℕ) = j).trans Fin.ext_iff.symm)
        rfl rfl

/-- The rotation of `Fin (m + 2)` that moves the first two indices to the end. -/
private def rot2 (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  (finCongr (Nat.add_comm m 2)).trans finAddFlip

private theorem rot2_val (m : ℕ) (i : Fin (m + 2)) :
    (rot2 m i : ℕ) = if (i : ℕ) < 2 then m + i else i - 2 := by
  obtain ⟨k, hk⟩ := i
  simp only [rot2, Equiv.trans_apply, finCongr_apply]
  split_ifs with h
  · rw [Fin.cast_mk, finAddFlip_apply_mk_left h]
  · rw [Fin.cast_mk, finAddFlip_apply_mk_right (by lia) (by lia)]

private theorem sign_rot2 (m : ℕ) : Equiv.Perm.sign (rot2 m) = 1 := by
  set ρ := finRotate (m + 2)
  have hρ (i : Fin (m + 2)) :
      (ρ i : ℕ) = if (i : ℕ) = m + 1 then 0 else (i : ℕ) + 1 := by
    rw [coe_finRotate]
    by_cases h : i = Fin.last (m + 1)
    · have h' : (i : ℕ) = m + 1 := by rw [h, Fin.val_last]
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : (i : ℕ) ≠ m + 1 := fun h' => h (Fin.ext (by rw [h', Fin.val_last]))
      rw [ite_eq_right h, ite_eq_right h']
  have hid : rot2 m * ρ * ρ = 1 := by
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq, rot2_val, hρ]
    have := i.isLt
    split_ifs <;> lia
  have hs := congrArg Equiv.Perm.sign hid
  rw [map_mul, map_mul, map_one, mul_assoc, Int.units_mul_self, mul_one] at hs
  exact hs

/-- The splitting of `Fin (m + 2)` into its first two indices and the rest. -/
private def split2 (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

private theorem split2_inl (m : ℕ) (a : Fin 2) : (split2 m (Sum.inl a) : ℕ) = a := by
  simp [split2]

private theorem split2_inr (m : ℕ) (k : Fin m) : (split2 m (Sum.inr k) : ℕ) = 2 + k := by
  simp [split2]
  lia

/-- **The corner Toeplitz determinant as a two-row minor of the inverse series.** For a
polynomial `f` with `f(0) ≠ 0`, the Toeplitz section of `f(z) / z²` satisfies
`det T_{n+1} = f(0)^{n+3} (g_{n+1}² - g_n g_{n+2})`, where `g_k` are the coefficients of the
power series `1 / f`. This is Jacobi's complementary-minor identity. -/
theorem det_laurentSection_bandedSymbol_two (f : ℝ[X]) (hf : f.coeff 0 ≠ 0) (n : ℕ) :
    (laurentSection (bandedSymbol f 2) (n + 1)).det =
      f.coeff 0 ^ (n + 3) *
        (PowerSeries.coeff (n + 1) (f : PowerSeries ℝ)⁻¹ ^ 2 -
          PowerSeries.coeff n (f : PowerSeries ℝ)⁻¹ *
            PowerSeries.coeff (n + 2) (f : PowerSeries ℝ)⁻¹) := by
  set g : ℕ → ℝ := fun k => PowerSeries.coeff k (f : PowerSeries ℝ)⁻¹ with hg
  have hcc : PowerSeries.constantCoeff (f : PowerSeries ℝ) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hconv (m : ℕ) : ∑ k ∈ Finset.range (m + 1), g k * f.coeff (m - k) =
      if m = 0 then 1 else 0 := by
    have h := congrArg (PowerSeries.coeff m) (PowerSeries.inv_mul_cancel _ hcc)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q => PowerSeries.coeff p (f : PowerSeries ℝ)⁻¹ *
        PowerSeries.coeff q (f : PowerSeries ℝ)), PowerSeries.coeff_one] at h
    simpa only [hg, Polynomial.coeff_coe] using h
  have hAB := lowerToep_mul (a := fun k => f.coeff k) (c := g) hconv (n + 1 + 2)
  have key := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
    _ _ hAB (split2 (n + 1)) (rot2 (n + 1)) 1
  rw [sign_rot2, Equiv.Perm.sign_one] at key
  have hL : (lowerToep (fun k => f.coeff k) (n + 1 + 2)).submatrix
      (⇑(1 : Equiv.Perm (Fin (n + 1 + 2))) ∘ ⇑(split2 (n + 1)) ∘ Sum.inr)
      (⇑(rot2 (n + 1)) ∘ ⇑(split2 (n + 1)) ∘ Sum.inr) =
      laurentSection (bandedSymbol f 2) (n + 1) := by
    ext k l
    have hr : (rot2 (n + 1) (split2 (n + 1) (Sum.inr l)) : ℕ) = l := by
      rw [rot2_val, split2_inr, ite_eq_right (by lia)]
      lia
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
      lowerToep, Matrix.of_apply, laurentSection, bandedSymbol, split2_inr]
    rw [hr]
    by_cases h : (k : ℤ) - (l : ℤ) < -(2 : ℕ)
    · rw [ite_eq_right (by lia), ite_eq_left h]
    · rw [ite_eq_left (by lia), ite_eq_right h]
      congr 1
      lia
  have hR : (lowerToep g (n + 1 + 2)).submatrix
      (⇑(rot2 (n + 1)) ∘ ⇑(split2 (n + 1)) ∘ Sum.inl)
      (⇑(1 : Equiv.Perm (Fin (n + 1 + 2))) ∘ ⇑(split2 (n + 1)) ∘ Sum.inl) =
      !![g (n + 1), g n; g (n + 2), g (n + 1)] := by
    ext a b
    have hr := rot2_val (n + 1) (split2 (n + 1) (Sum.inl a))
    rw [split2_inl, ite_eq_left a.isLt] at hr
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
      lowerToep, Matrix.of_apply, hr, split2_inl]
    fin_cases a <;> fin_cases b <;> simp
  have hdet : (lowerToep (fun k => f.coeff k) (n + 1 + 2)).det = f.coeff 0 ^ (n + 3) := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [lowerToep, Matrix.of_apply, le_refl, ite_true, Nat.sub_self,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro i j hij
      have : i < j := hij
      simp only [lowerToep, Matrix.of_apply]
      rw [ite_eq_right (by rw [Fin.lt_def] at this; lia)]
  rw [hL, hR, hdet, Matrix.det_fin_two_of] at key
  rw [key]
  simp only [hg, Units.val_one, Int.cast_one, one_mul]
  ring

end Jacobi

/-! ### Coefficient positivity of power series -/

section Positivity

open PowerSeries

private theorem coeff_mul_nonneg {φ ψ : PowerSeries ℝ} (hφ : ∀ n, 0 ≤ coeff n φ)
    (hψ : ∀ n, 0 ≤ coeff n ψ) (n : ℕ) : 0 ≤ coeff n (φ * ψ) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hφ _) (hψ _)

private theorem coeff_le_coeff_mul {φ ψ : PowerSeries ℝ} (hφ : ∀ n, 0 ≤ coeff n φ)
    (hψ : ∀ n, 0 ≤ coeff n ψ) (n : ℕ) : coeff n φ * coeff 0 ψ ≤ coeff n (φ * ψ) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 φ * coeff p.2 ψ)
    (fun p _ => mul_nonneg (hφ _) (hψ _))
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n) :
      ((n, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n)

private theorem inv_one_sub_C_mul_X (a : ℝ) :
    (1 - C a * X : PowerSeries ℝ)⁻¹ = mk fun n => a ^ n := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a

/-- The reciprocal of `(1 - a X)(1 + b X)` has nonnegative coefficients for `0 ≤ b ≤ a`. -/
private theorem coeff_inv_outer_nonneg {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    0 ≤ coeff n (((1 - C a * X) * (1 - C (-b) * X) : PowerSeries ℝ)⁻¹) := by
  rw [PowerSeries.mul_inv_rev, inv_one_sub_C_mul_X, inv_one_sub_C_mul_X, coeff_mul]
  simp only [coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (-b) ^ i * a ^ j)]
  have hg := geom_sum₂_mul (-b) a (n + 1)
  have hidx : ∀ i ∈ Finset.range (n + 1), (-b) ^ i * a ^ (n + 1 - 1 - i) =
      (-b) ^ i * a ^ (n - i) := fun i _ => by rw [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hidx] at hg
  rcases (add_nonneg hb (hb.trans hab)).eq_or_lt with h0 | hpos
  · have hb0 : b = 0 := by linarith
    have ha0 : a = 0 := by linarith
    refine Finset.sum_nonneg fun i _ => ?_
    rw [hb0, ha0, neg_zero]
    positivity
  · have hle : (-b) ^ (n + 1) ≤ a ^ (n + 1) := by
      calc (-b) ^ (n + 1) ≤ |(-b) ^ (n + 1)| := le_abs_self _
        _ = b ^ (n + 1) := by rw [abs_pow, abs_neg, abs_of_nonneg hb]
        _ ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    nlinarith

/-- The reciprocal of `(1 - e X)(1 + d² X²)` has nonnegative coefficients for `|d| ≤ e`. -/
private theorem coeff_inv_quadratic_nonneg {e d : ℝ} (hd : |d| ≤ e) (n : ℕ) :
    0 ≤ coeff n (((1 - C e * X) * (1 + C (d ^ 2) * X ^ 2) : PowerSeries ℝ)⁻¹) := by
  have he : 0 ≤ e := (abs_nonneg d).trans hd
  set W : PowerSeries ℝ := ((1 - C (e ^ 2) * X) * (1 - C (-d ^ 2) * X))⁻¹ with hW
  have hWnn : ∀ k, 0 ≤ coeff k W := fun k => coeff_inv_outer_nonneg (sq_nonneg d)
    (by nlinarith [abs_nonneg d, sq_abs d]) k
  have hden : constantCoeff ((1 - C (e ^ 2) * X) * (1 - C (-d ^ 2) * X) : PowerSeries ℝ) ≠ 0 := by
    simp
  have hden2 : expand 2 two_ne_zero ((1 - C (e ^ 2) * X) * (1 - C (-d ^ 2) * X)) =
      ((1 - C (e ^ 2) * X ^ 2) * (1 + C (d ^ 2) * X ^ 2) : PowerSeries ℝ) := by
    simp only [map_mul, map_sub, map_one, expand_C, expand_X, map_neg]
    ring
  have hexp : expand 2 two_ne_zero W *
      ((1 - C (e ^ 2) * X ^ 2) * (1 + C (d ^ 2) * X ^ 2)) = 1 := by
    rw [← hden2, ← map_mul, hW, PowerSeries.inv_mul_cancel _ hden, map_one]
  have hK : ((1 - C e * X) * (1 + C (d ^ 2) * X ^ 2) : PowerSeries ℝ)⁻¹ =
      (1 + C e * X) * expand 2 two_ne_zero W := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    simp only [map_pow] at hexp ⊢
    linear_combination hexp
  rw [hK]
  refine coeff_mul_nonneg (fun k => ?_) (fun k => ?_) n
  · simp only [map_add, coeff_one, coeff_C_mul, coeff_X]
    split_ifs <;> linarith
  · rw [coeff_expand]
    split_ifs
    · exact hWnn _
    · exact le_rfl

private theorem coeff_pow_nonneg {φ : PowerSeries ℝ} (hφ : ∀ k, 0 ≤ coeff k φ) (m : ℕ) :
    ∀ k, 0 ≤ coeff k (φ ^ m) := by
  induction m with
  | zero =>
    intro k
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    intro k
    rw [pow_succ]
    exact coeff_mul_nonneg ih hφ k

/-- **Positivity of the triple.** If `0 ≤ c` and `c + |d| ≤ P`, the reciprocal of
`(1 - P X)(1 - 2c X + (c² + d²) X²)` has `n`-th coefficient at least `cⁿ`. The proof translates
by `c`: with `y = 1 - c X` and `s = X / y`, the reciprocal is `y⁻³ K(s)` for the
nonnegative series `K = 1 / ((1 - (P - c) X)(1 + d² X²))`. -/
private theorem coeff_inv_triple_ge {P c d : ℝ} (hc : 0 ≤ c) (hcd : c + |d| ≤ P) (n : ℕ) :
    c ^ n ≤ coeff n (((1 - C P * X) * (1 - C (2 * c) * X + C (c ^ 2 + d ^ 2) * X ^ 2) :
      PowerSeries ℝ)⁻¹) := by
  set e := P - c with he_def
  have hed : |d| ≤ e := by rw [he_def]; linarith
  set Y : PowerSeries ℝ := (1 - C c * X)⁻¹ with hY
  have hY1 : (1 - C c * X) * Y = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hYc : ∀ k, coeff k Y = c ^ k := fun k => by rw [hY, inv_one_sub_C_mul_X, coeff_mk]
  have hYnn : ∀ k, 0 ≤ coeff k Y := fun k => by rw [hYc]; positivity
  set s : PowerSeries ℝ := X * Y with hs_def
  have hs0 : constantCoeff s = 0 := by simp [hs_def]
  have hs : HasSubst s := HasSubst.of_constantCoeff_zero' hs0
  have hsnn : ∀ k, 0 ≤ coeff k s :=
    coeff_mul_nonneg (fun k => by rw [coeff_X]; split_ifs <;> norm_num) hYnn
  set Kq : PowerSeries ℝ := ((1 - C e * X) * (1 + C (d ^ 2) * X ^ 2))⁻¹ with hKq
  have hden : constantCoeff ((1 - C e * X) * (1 + C (d ^ 2) * X ^ 2) : PowerSeries ℝ) ≠ 0 := by
    simp
  have hC (r : ℝ) : subst s (C r) = C r := by rw [subst_C]; rfl
  have h1 : subst s (1 : PowerSeries ℝ) = 1 := by simpa using hC 1
  have hsub : (1 - C e * s) * (1 + C (d ^ 2) * s ^ 2) * subst s Kq = 1 := by
    have h := congrArg (subst s) (PowerSeries.mul_inv_cancel _ hden)
    simp only [subst_mul hs, subst_sub hs, subst_add hs, subst_pow hs, subst_X hs, hC, h1] at h
    exact h
  have hA1 : (1 - C P * X) * Y = 1 - C e * s := by
    have hP : C P = C c + C e := by rw [← map_add, he_def, add_sub_cancel]
    rw [hP, hs_def]
    linear_combination hY1
  have hA2 : (1 - C (2 * c) * X + C (c ^ 2 + d ^ 2) * X ^ 2) * Y ^ 2 =
      1 + C (d ^ 2) * s ^ 2 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [hs_def]
    linear_combination ((1 - C c * X) * Y + 1) * hY1
  have htr : (Y ^ 3 * subst s Kq) *
      ((1 - C P * X) * (1 - C (2 * c) * X + C (c ^ 2 + d ^ 2) * X ^ 2)) = 1 := by
    linear_combination
      (subst s Kq * ((1 - C (2 * c) * X + C (c ^ 2 + d ^ 2) * X ^ 2) * Y ^ 2)) * hA1 +
      (subst s Kq * (1 - C e * s)) * hA2 + hsub
  rw [((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr htr).symm]
  have hSnn : ∀ k, 0 ≤ coeff k (subst s Kq) := fun k => by
    rw [coeff_subst' hs]
    exact finsum_nonneg fun m => by
      rw [smul_eq_mul]
      exact mul_nonneg (coeff_inv_quadratic_nonneg hed m) (coeff_pow_nonneg hsnn m k)
  have hS0 : coeff 0 (subst s Kq) = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero (a := s) hs0 Kq
    rw [coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.constantCoeff (subst s Kq) = 1
    rw [h, hKq, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_inv]
    simp
  have hY2 : coeff 0 (Y ^ 2) = 1 := by
    rw [pow_two, coeff_mul]
    simp [hYc]
  have hY3 : c ^ n ≤ coeff n (Y ^ 3) := by
    have h := coeff_le_coeff_mul hYnn (coeff_pow_nonneg hYnn 2) n
    rw [hYc, hY2, mul_one, ← pow_succ'] at h
    exact h
  calc c ^ n ≤ coeff n (Y ^ 3) := hY3
    _ = coeff n (Y ^ 3) * coeff 0 (subst s Kq) := by rw [hS0, mul_one]
    _ ≤ coeff n (Y ^ 3 * subst s Kq) :=
      coeff_le_coeff_mul (coeff_pow_nonneg hYnn 3) hSnn n

/-- **Renewal positivity.** For `p, q, r ≥ 0` and `s ≤ p r`, the reciprocal of
`1 - p X² - q X³ - r X⁴ + s X⁶` has nonnegative coefficients, bounded below by those of
`1 / (1 - p X²)`. It is `1 / ((1 - p X²)(1 - r X⁴))` times the reciprocal of
`1 - (q X³ + (p r - s) X⁶) / ((1 - p X²)(1 - r X⁴))`. -/
private theorem coeff_inv_renewal {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : s ≤ p * r) (n : ℕ) :
    0 ≤ coeff n ((1 - C p * X ^ 2 - C q * X ^ 3 - C r * X ^ 4 + C s * X ^ 6 :
      PowerSeries ℝ)⁻¹) ∧
    coeff n ((1 - C p * X ^ 2 : PowerSeries ℝ)⁻¹) ≤
      coeff n ((1 - C p * X ^ 2 - C q * X ^ 3 - C r * X ^ 4 + C s * X ^ 6 :
        PowerSeries ℝ)⁻¹) := by
  have hM1 : ∀ k, 0 ≤ coeff k (1 - C p * X ^ 2 : PowerSeries ℝ)⁻¹ :=
    PositiveInverseAverage.coeff_inv_nonneg_of_coeff_nonpos (by simp) fun k hk => by
      simp only [map_sub, coeff_one, coeff_C_mul, coeff_X_pow, hk, ↓reduceIte]
      split_ifs <;> linarith
  have hM2 : ∀ k, 0 ≤ coeff k (1 - C r * X ^ 4 : PowerSeries ℝ)⁻¹ :=
    PositiveInverseAverage.coeff_inv_nonneg_of_coeff_nonpos (by simp) fun k hk => by
      simp only [map_sub, coeff_one, coeff_C_mul, coeff_X_pow, hk, ↓reduceIte]
      split_ifs <;> linarith
  obtain ⟨M, hM⟩ : ∃ M : PowerSeries ℝ, M = (1 - C p * X ^ 2) * (1 - C r * X ^ 4) := ⟨_, rfl⟩
  have hMinv : M⁻¹ = (1 - C p * X ^ 2)⁻¹ * (1 - C r * X ^ 4)⁻¹ := by
    rw [hM, PowerSeries.mul_inv_rev, mul_comm]
  have hMnn : ∀ k, 0 ≤ coeff k M⁻¹ := fun k => by rw [hMinv]; exact coeff_mul_nonneg hM1 hM2 k
  have hMM : M * M⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hM])
  obtain ⟨Nn, hNn⟩ : ∃ Nn : PowerSeries ℝ, Nn = C q * X ^ 3 + C (p * r - s) * X ^ 6 :=
    ⟨_, rfl⟩
  have hNnn : ∀ k, 0 ≤ coeff k Nn := fun k => by
    rw [hNn, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    split_ifs <;> nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z : PowerSeries ℝ, Z = 1 - Nn * M⁻¹ := ⟨_, rfl⟩
  have hZ0 : constantCoeff Z = 1 := by simp [hZ, hNn]
  have hZnn : ∀ k, 0 ≤ coeff k Z⁻¹ :=
    PositiveInverseAverage.coeff_inv_nonneg_of_coeff_nonpos hZ0 fun k hk => by
      rw [hZ, map_sub, coeff_one, ite_eq_right hk, zero_sub, neg_nonpos]
      exact coeff_mul_nonneg hNnn hMnn k
  have hZ0' : coeff 0 Z⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hZ0, inv_one]
  have hD : (1 - C p * X ^ 2 - C q * X ^ 3 - C r * X ^ 4 + C s * X ^ 6 : PowerSeries ℝ) =
      M * Z := by
    rw [hZ, hNn, hM]
    rw [hM] at hMM
    simp only [map_sub, map_mul] at hMM ⊢
    linear_combination (C q * X ^ 3 + (C p * C r - C s) * X ^ 6) * hMM
  have hDinv : (1 - C p * X ^ 2 - C q * X ^ 3 - C r * X ^ 4 + C s * X ^ 6 :
      PowerSeries ℝ)⁻¹ = (1 - C p * X ^ 2)⁻¹ * (1 - C r * X ^ 4)⁻¹ * Z⁻¹ := by
    rw [hD, PowerSeries.mul_inv_rev, hMinv, mul_comm]
  rw [hDinv]
  refine ⟨coeff_mul_nonneg (coeff_mul_nonneg hM1 hM2) hZnn n, ?_⟩
  have h2 := coeff_le_coeff_mul (coeff_mul_nonneg hM1 hM2) hZnn n
  have h3 := coeff_le_coeff_mul hM1 hM2 n
  have hM20 : coeff 0 (1 - C r * X ^ 4 : PowerSeries ℝ)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
    simp
  rw [hZ0', mul_one] at h2
  rw [hM20, mul_one] at h3
  linarith

/-- The even coefficients of `1 / (1 - p X²)`. -/
private theorem coeff_inv_one_sub_X_sq (p : ℝ) (k : ℕ) :
    coeff (2 * k) ((1 - C p * X ^ 2 : PowerSeries ℝ)⁻¹) = p ^ k := by
  have h : (1 - C p * X ^ 2 : PowerSeries ℝ)⁻¹ =
      expand 2 two_ne_zero (mk fun n => p ^ n) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), ← inv_one_sub_C_mul_X,
      show (1 - C p * X ^ 2 : PowerSeries ℝ) = expand 2 two_ne_zero (1 - C p * X) by
        simp only [map_sub, map_one, map_mul, expand_C, expand_X],
      ← map_mul, PowerSeries.inv_mul_cancel _ (by simp), map_one]
  rw [h, coeff_expand_mul, coeff_mk]

/-- **The ratio argument.** If `(-1)ʲ Nⱼ ≥ 0` and `N_{j+1} + R Nⱼ > 0` for all `j`, with
`R > 0`, then `(-1)^{m+1} (N_{m+1}² - N_m N_{m+2}) > 0`. -/
private theorem ratio_pos {R : ℝ} (hR : 0 < R) {N : ℕ → ℝ} (hsign : ∀ j, 0 ≤ (-1) ^ j * N j)
    (hstep : ∀ j, 0 < N (j + 1) + R * N j) (m : ℕ) :
    0 < (-1) ^ (m + 1) * (N (m + 1) ^ 2 - N m * N (m + 2)) := by
  have h0 := hsign m
  have h1 := hsign (m + 1)
  have h2 := hsign (m + 2)
  have s0 := hstep m
  have s1 := hstep (m + 1)
  rw [pow_succ] at h1 ⊢
  rw [pow_succ, pow_succ] at h2
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow] at h0 h1 h2 ⊢
    have hNm : 0 < N m := by nlinarith
    nlinarith [mul_pos hNm s1, mul_nonneg (by linarith : 0 ≤ -N (m + 1)) s0.le]
  · rw [hm.neg_one_pow] at h0 h1 h2 ⊢
    have hN1 : 0 < N (m + 1) := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ -N m) s1.le, mul_pos hN1 s0]

end Positivity

/-! ### The corner minors of the negative cone -/

section Corner

open Polynomial

/-- The real sextic `z³ b(z)` of the seven-diagonal negative-cone symbol
`b(z) = -A z⁻³ + U z⁻¹ + V z - B z³`, `U = δ + 6A + 3B`, `V = δ + 3A + 6B`
(RealRooted issue #2157). Its sections are `laurentSection (bandedSymbol _ 3) n`. -/
@[expose] def negativeConeSexticReal (A B δ : ℝ) : ℝ[X] :=
  C (-A) + C (δ + 6 * A + 3 * B) * X ^ 2 + C (δ + 3 * A + 6 * B) * X ^ 4 + C (-B) * X ^ 6

/-- The corner minor `H_n(x) = det T_n(z (b(z) - x))` of the negative cone: the Toeplitz section
of the symbol `(z³ (b(z) - x)) / z²`. -/
@[expose] def negativeConeCorner (A B δ x : ℝ) (n : ℕ) : ℝ :=
  (laurentSection (bandedSymbol (negativeConeSexticReal A B δ - C x * X ^ 3) 2) n).det

private theorem coeff_zero_negativeCone_sub (A B δ x : ℝ) :
    (negativeConeSexticReal A B δ - C x * X ^ 3).coeff 0 = -A := by
  simp [negativeConeSexticReal]

/-- The normalized reciprocal of `z³ (b(z) - x)`, as a power series. -/
private theorem normalized_negativeCone (A B δ x : ℝ) (hA : A ≠ 0) :
    PowerSeries.C (-A)⁻¹ *
        ((negativeConeSexticReal A B δ - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ) =
      1 - PowerSeries.C ((δ + 6 * A + 3 * B) / A) * PowerSeries.X ^ 2 +
        PowerSeries.C (x / A) * PowerSeries.X ^ 3 -
        PowerSeries.C ((δ + 3 * A + 6 * B) / A) * PowerSeries.X ^ 4 +
        PowerSeries.C (B / A) * PowerSeries.X ^ 6 := by
  simp only [negativeConeSexticReal, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have hA' : -A ≠ 0 := neg_ne_zero.mpr hA
  have e (t : ℝ) : PowerSeries.C (-A)⁻¹ * PowerSeries.C t = PowerSeries.C (-(t / A)) := by
    rw [← map_mul]
    congr 1
    rw [← neg_inv, div_eq_mul_inv]
    ring
  have e0 : PowerSeries.C (-A)⁻¹ * PowerSeries.C (-A) = (1 : PowerSeries ℝ) := by
    rw [← map_mul, inv_mul_cancel₀ hA', map_one]
  have eB : PowerSeries.C (-A)⁻¹ * PowerSeries.C (-B) = PowerSeries.C (B / A) := by
    rw [e]
    congr 1
    ring
  simp only [map_neg] at e
  linear_combination e0 + PowerSeries.X ^ 2 * e (δ + 6 * A + 3 * B) -
    PowerSeries.X ^ 3 * e x + PowerSeries.X ^ 4 * e (δ + 3 * A + 6 * B) +
    PowerSeries.X ^ 6 * eB

private theorem rescale_C_neg_one (t : ℝ) :
    PowerSeries.rescale (-1 : ℝ) (PowerSeries.C t) = PowerSeries.C t := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

private theorem rescale_normalized (p q r s : ℝ) :
    PowerSeries.rescale (-1 : ℝ) (1 - PowerSeries.C p * PowerSeries.X ^ 2 +
        PowerSeries.C q * PowerSeries.X ^ 3 - PowerSeries.C r * PowerSeries.X ^ 4 +
        PowerSeries.C s * PowerSeries.X ^ 6) =
      1 - PowerSeries.C p * PowerSeries.X ^ 2 - PowerSeries.C q * PowerSeries.X ^ 3 -
        PowerSeries.C r * PowerSeries.X ^ 4 + PowerSeries.C s * PowerSeries.X ^ 6 := by
  simp only [map_add, map_sub, map_one, map_mul, map_pow, rescale_C_neg_one,
    PowerSeries.rescale_neg_one_X]
  ring

private theorem rescale_inv (φ : PowerSeries ℝ) (h : PowerSeries.constantCoeff φ ≠ 0) :
    PowerSeries.rescale (-1 : ℝ) φ⁻¹ = (PowerSeries.rescale (-1 : ℝ) φ)⁻¹ := by
  have h' : PowerSeries.constantCoeff (PowerSeries.rescale (-1 : ℝ) φ) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.eq_inv_iff_mul_eq_one h', ← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]

private theorem negativeCone_renewal_le {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hδ : 0 ≤ δ) :
    B / A ≤ (δ + 6 * A + 3 * B) / A * ((δ + 3 * A + 6 * B) / A) := by
  have hUV : B * A ≤ (δ + 6 * A + 3 * B) * (δ + 3 * A + 6 * B) := by
    nlinarith [mul_nonneg hδ hA.le, mul_nonneg hδ hB.le, sq_nonneg δ, mul_pos hA hA,
      mul_pos hB hB, mul_pos hA hB]
  rw [div_mul_div_comm, div_le_div_iff₀ hA (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hUV hA.le]

/-- The determinant formula of the corner minor in terms of the normalized reciprocal `N` of
`z³ (b(z) - x)`: `H_{m+1} = A^{m+1} (-1)^{m+1} (N_{m+1}² - N_m N_{m+2})`. -/
private theorem negativeConeCorner_succ_eq {A B δ x : ℝ} (hA : A ≠ 0) (m : ℕ) :
    negativeConeCorner A B δ x (m + 1) = A ^ (m + 1) * ((-1) ^ (m + 1) *
      (PowerSeries.coeff (m + 1) (PowerSeries.C (-A)⁻¹ *
          ((negativeConeSexticReal A B δ - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ))⁻¹ ^ 2 -
        PowerSeries.coeff m (PowerSeries.C (-A)⁻¹ *
          ((negativeConeSexticReal A B δ - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ))⁻¹ *
        PowerSeries.coeff (m + 2) (PowerSeries.C (-A)⁻¹ *
          ((negativeConeSexticReal A B δ - C x * X ^ 3 : ℝ[X]) : PowerSeries ℝ))⁻¹)) := by
  set f := negativeConeSexticReal A B δ - C x * X ^ 3 with hf
  have hf0 : f.coeff 0 = -A := coeff_zero_negativeCone_sub A B δ x
  have hNg (k : ℕ) : PowerSeries.coeff k (PowerSeries.C (-A)⁻¹ * (f : PowerSeries ℝ))⁻¹ =
      PowerSeries.coeff k (f : PowerSeries ℝ)⁻¹ * (-A) := by
    rw [PowerSeries.mul_inv_rev, PowerSeries.C_inv, inv_inv, PowerSeries.coeff_mul_C]
  rw [negativeConeCorner, ← hf, det_laurentSection_bandedSymbol_two f
    (by rw [hf0]; exact neg_ne_zero.mpr hA) m, hf0, hNg, hNg, hNg]
  rw [show (-A) ^ (m + 3) = (-1) ^ (m + 1) * A ^ (m + 1) * A ^ 2 by rw [neg_pow]; ring]
  ring

/-- **Positivity of the corner minors from the separation premise** (RealRooted issue #2157,
comment of 2026-11-02). Let `A, B > 0`, `δ ≥ 0`, `x ≥ 0`, and suppose that `z³ (b(z) - x)`
factors as `-A (1 + R z)(1 - P z)(1 - 2c z + (c² + d²) z²)(1 - a₁ z)(1 + a₂ z)` with `R > 0`,
`c > 0`, `c + |d| ≤ P` and `0 ≤ a₂ ≤ a₁`. Then `H_n(x) > 0` for every `n`.

In terms of the inverse roots `-r₋, r₊, ρ e^{± iθ}, s₊, -s₋` of the issue, `R = 1/r₋`,
`P = 1/r₊`, `c ± i d = ρ⁻¹ e^{∓ iθ}`, `a₁ = 1/s₊` and `a₂ = 1/s₋`; the condition `c + |d| ≤ P`
is the separation inequality `ρ / r₊ ≥ cos θ + sin θ`. The proof is the two-row Schur identity,
renewal positivity of `(-1)ʲ hⱼ`, positivity of the complete homogeneous series after removing
`-R`, and the alternating ratio bounds. -/
theorem negativeConeCorner_pos {A B δ x : ℝ} (hA : 0 < A) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hx : 0 ≤ x) {R P c d a₁ a₂ : ℝ} (hR : 0 < R) (hc : 0 < c) (hP : c + |d| ≤ P)
    (ha₂ : 0 ≤ a₂) (ha : a₂ ≤ a₁)
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-A) * ((1 + C R * X) *
      ((1 - C P * X) * (1 - C (2 * c) * X + C (c ^ 2 + d ^ 2) * X ^ 2) *
        ((1 - C a₁ * X) * (1 + C a₂ * X))))) (n : ℕ) :
    0 < negativeConeCorner A B δ x n := by
  rcases n with _ | m
  · simp [negativeConeCorner]
  rw [negativeConeCorner_succ_eq hA.ne']
  set f := negativeConeSexticReal A B δ - C x * X ^ 3 with hf
  set N : PowerSeries ℝ := (PowerSeries.C (-A)⁻¹ * (f : PowerSeries ℝ))⁻¹ with hN
  have hcc : PowerSeries.constantCoeff (PowerSeries.C (-A)⁻¹ * (f : PowerSeries ℝ)) ≠ 0 := by
    rw [normalized_negativeCone A B δ x hA.ne']
    simp
  have hsign (j : ℕ) : 0 ≤ (-1) ^ j * PowerSeries.coeff j N := by
    rw [← PowerSeries.coeff_rescale, hN, rescale_inv _ hcc, normalized_negativeCone A B δ x hA.ne',
      rescale_normalized]
    refine (coeff_inv_renewal (by positivity) (by positivity) (by positivity) ?_ j).1
    exact negativeCone_renewal_le hA hB hδ
  obtain ⟨Tr, hTr⟩ : ∃ Tr : PowerSeries ℝ, Tr = (1 - PowerSeries.C P * PowerSeries.X) *
      (1 - PowerSeries.C (2 * c) * PowerSeries.X +
        PowerSeries.C (c ^ 2 + d ^ 2) * PowerSeries.X ^ 2) := ⟨_, rfl⟩
  obtain ⟨Ou, hOu⟩ : ∃ Ou : PowerSeries ℝ, Ou = (1 - PowerSeries.C a₁ * PowerSeries.X) *
      (1 - PowerSeries.C (-a₂) * PowerSeries.X) := ⟨_, rfl⟩
  have hps : PowerSeries.C (-A)⁻¹ * (f : PowerSeries ℝ) =
      (1 + PowerSeries.C R * PowerSeries.X) * (Tr * Ou) := by
    rw [hfac, hTr, hOu]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    have hCA : PowerSeries.C (-A)⁻¹ * PowerSeries.C (-A) = (1 : PowerSeries ℝ) := by
      rw [← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hA.ne'), map_one]
    rw [← mul_assoc, hCA, one_mul, map_neg]
    ring
  have hK : (1 + PowerSeries.C R * PowerSeries.X) * N = Tr⁻¹ * Ou⁻¹ := by
    rw [hN, hps, PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev, mul_comm, mul_assoc,
      PowerSeries.inv_mul_cancel _ (by simp), mul_one, mul_comm]
  have hTrge (k : ℕ) : c ^ k ≤ PowerSeries.coeff k Tr⁻¹ := hTr ▸ coeff_inv_triple_ge hc.le hP k
  have hTrnn (k : ℕ) : 0 ≤ PowerSeries.coeff k Tr⁻¹ := (pow_nonneg hc.le k).trans (hTrge k)
  have hOunn (k : ℕ) : 0 ≤ PowerSeries.coeff k Ou⁻¹ := hOu ▸ coeff_inv_outer_nonneg ha₂ ha k
  have hOu0 : PowerSeries.coeff 0 Ou⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hOu]
    simp
  have hstep (j : ℕ) : 0 < PowerSeries.coeff (j + 1) N + R * PowerSeries.coeff j N := by
    have h := congrArg (PowerSeries.coeff (j + 1)) hK
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] at h
    rw [h]
    have h2 := coeff_le_coeff_mul hTrnn hOunn (j + 1)
    rw [hOu0, mul_one] at h2
    exact (pow_pos hc (j + 1)).trans_le ((hTrge (j + 1)).trans h2)
  exact mul_pos (pow_pos hA _) (ratio_pos hR hsign hstep m)

/-- **The corner minors at `x = 0`** are positive for every cone parameter, unconditionally:
at `x = 0` the normalized reciprocal of `z³ b(z)` is even, and its even coefficients are positive
by renewal positivity. -/
theorem negativeConeCorner_zero_pos {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hδ : 0 ≤ δ)
    (n : ℕ) : 0 < negativeConeCorner A B δ 0 n := by
  rcases n with _ | m
  · simp [negativeConeCorner]
  rw [negativeConeCorner_succ_eq hA.ne']
  set f := negativeConeSexticReal A B δ - C 0 * X ^ 3 with hf
  set N : PowerSeries ℝ := (PowerSeries.C (-A)⁻¹ * (f : PowerSeries ℝ))⁻¹ with hN
  have hcc : PowerSeries.constantCoeff (PowerSeries.C (-A)⁻¹ * (f : PowerSeries ℝ)) ≠ 0 := by
    rw [normalized_negativeCone A B δ 0 hA.ne']
    simp
  have hres : PowerSeries.rescale (-1 : ℝ) N =
      (1 - PowerSeries.C ((δ + 6 * A + 3 * B) / A) * PowerSeries.X ^ 2 -
        PowerSeries.C (0 / A) * PowerSeries.X ^ 3 -
        PowerSeries.C ((δ + 3 * A + 6 * B) / A) * PowerSeries.X ^ 4 +
        PowerSeries.C (B / A) * PowerSeries.X ^ 6)⁻¹ := by
    rw [hN, rescale_inv _ hcc, normalized_negativeCone A B δ 0 hA.ne', rescale_normalized]
  have hfix : PowerSeries.rescale (-1 : ℝ) N = N := by
    rw [hres, hN, normalized_negativeCone A B δ 0 hA.ne']
    simp
  have hodd (j : ℕ) (hj : Odd j) : PowerSeries.coeff j N = 0 := by
    have h := congrArg (PowerSeries.coeff j) hfix
    rw [PowerSeries.coeff_rescale, hj.neg_one_pow] at h
    linarith
  have heven (k : ℕ) : 0 < PowerSeries.coeff (2 * k) N := by
    have h : PowerSeries.coeff (2 * k) N =
        PowerSeries.coeff (2 * k) (PowerSeries.rescale (-1 : ℝ) N) := by
      rw [PowerSeries.coeff_rescale, (even_two_mul k).neg_one_pow, one_mul]
    rw [h, hres]
    have hb := (coeff_inv_renewal (q := 0 / A) (by positivity) (by positivity) (by positivity)
      (negativeCone_renewal_le hA hB hδ) (2 * k)).2
    rw [coeff_inv_one_sub_X_sq] at hb
    exact (pow_pos (by positivity) k).trans_le hb
  refine mul_pos (pow_pos hA _) ?_
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hodd (m + 1) (by rw [hk]; exact ⟨k, by ring⟩), pow_succ, Even.neg_one_pow ⟨k, hk⟩]
    have h1 := heven k
    have h2 := heven (k + 1)
    rw [show 2 * k = m by lia] at h1
    rw [show 2 * (k + 1) = m + 2 by lia] at h2
    nlinarith [mul_pos h1 h2]
  · rw [hodd m ⟨k, hk⟩, hodd (m + 2) ⟨k + 1, by lia⟩, pow_succ,
      Odd.neg_one_pow ⟨k, hk⟩]
    have h1 := heven (k + 1)
    rw [show 2 * (k + 1) = m + 1 by lia] at h1
    nlinarith [mul_pos h1 h1]

end Corner

end RealRooted.Toeplitz
