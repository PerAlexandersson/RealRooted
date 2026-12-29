module

public import RealRooted.RootLocation.TriangularEigenpolynomial
public import RealRooted.Transforms.BrandenE.Basic
public import RealRooted.Basic.ProperPosition
import RealRooted.Derivative.Interlacing
import RealRooted.Interlacing.Closure
import RealRooted.Transforms.BrandenE.RootDomain
import Mathlib.Tactic

/-!
# Interlacing of triangular eigenpolynomials and Brändén's `E` transform

Let `T` be a triangular operator (`IsTriangularOperator`) with diagonal entries `λ_j`, and let
`E_n` be its monic eigenpolynomials (`triangularEigenpoly`), obtained as coefficientwise limits
of the normalized iterates `λ_n ^ (-k) T ^ k f`
(`RealRooted.RootLocation.TriangularEigenpolynomial`).  This file adds the interlacing
statement and the classical application of
[RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357).

* `IsTriangularOperator.interlaces_eigenpoly_of_orbit`: if `|λ_j| < |λ_n|` for `j < n`,
  `|λ_j| < |λ_{n+1}|` for `j ≤ n`, and `T ^ k f` interlaces `T ^ k g` for all `k` and some monic
  `f`, `g` of degrees `n`, `n + 1`, then `E_n` interlaces `E_{n+1}` (weakly).  The proof passes
  the interlacing of the normalized iterates to the limit
  (`interlaces_of_monic_of_coeff_tendsto`).
* `IsTriangularOperator.interlaces_triangularEigenpoly`: the same conclusion if `T` maps
  polynomials rooted in a nonempty set `I` to polynomials rooted in `I` and preserves directed
  interlacing of `I`-rooted pairs of degrees `n`, `n + 1`; the orbit starts at `(X - r) ^ n`,
  `(X - r) ^ (n + 1)` with `r ∈ I`.  `IsTriangularOperator.interlaces_eigenpoly_of_preserves` is
  the version without a root domain.  Strict interlacing is not claimed.
* Brändén's `E` transform (`brandenELinearMap`, `E (X ^ n) = ∑_j j! S(n, j) X ^ j`) is triangular
  with `λ_n = n!` (`diagEntry_brandenELinearMap`), so `λ_n` strictly dominates for `n ≠ 1`.
  Since `E` preserves roots in `[-1, 0]` (Brändén, arXiv:math/0403364, Lemma 4.4; here
  `IsRealRootedIn.brandenE_Icc`), its monic eigenpolynomials `E_n`, `n ≠ 1`
  (`brandenEEigenpoly`), are unique, are the limits of `(n!) ^ (-k) E ^ k f`, and are rooted in
  `[-1, 0]` (`isRealRootedIn_brandenEEigenpoly`).  For example `E_2 = X ^ 2 + X`.  For `n = 1`
  every monic linear polynomial is fixed by `E`, so uniqueness fails.  These are the
  barycentric-subdivision eigenpolynomials studied by Delucchi–Pixton–Sabalka
  (arXiv:1002.3201, §§3–4); they are not a new family.

Interlacing of consecutive `E_n` for Brändén's transform is not proved here: it would require
`E` to preserve directed interlacing of `[-1, 0]`-rooted pairs of consecutive degrees, which is
not available in the library.
-/

public section

open Polynomial Filter Topology Set

noncomputable section

namespace RealRooted

namespace IsTriangularOperator

variable {T : ℝ[X] →ₗ[ℝ] ℝ[X]}

/-! ### Interlacing of consecutive eigenpolynomials -/

/-- The iterates of a triangular operator on a monic degree-`n` polynomial have degree `n`
and leading coefficient `λ_n ^ k`, provided `λ_n ≠ 0`. -/
private theorem pow_apply_spec (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) {f : ℝ[X]} (hf : f.Monic) (hfn : f.natDegree = n) (k : ℕ) :
    ((T ^ k) f).coeff n = diagEntry T n ^ k ∧ ((T ^ k) f).natDegree = n := by
  have hf' : f.degree < ↑(n + 1) :=
    degree_le_natDegree.trans_lt (by rw [hfn]; exact_mod_cast Nat.lt_succ_self n)
  have hc : ((T ^ k) f).coeff n = diagEntry T n ^ k := by
    rw [hT.coeff_pow_apply_of_degree_lt_succ hf', ← hfn, hf.coeff_natDegree, mul_one]
  have hle : ((T ^ k) f).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.2 fun m hm =>
      coeff_eq_zero_of_degree_lt ((hT.degree_pow_apply_lt hf' k).trans_le
        (by exact_mod_cast hm))
  exact ⟨hc, natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact pow_ne_zero _ hlam)⟩

/-- The normalized iterates `λ_n ^ (-k) T ^ k f` of a monic degree-`n` polynomial are monic of
degree `n`. -/
private theorem normalized_spec (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) {f : ℝ[X]} (hf : f.Monic) (hfn : f.natDegree = n) (k : ℕ) :
    (C (diagEntry T n ^ k)⁻¹ * (T ^ k) f).Monic ∧
      (C (diagEntry T n ^ k)⁻¹ * (T ^ k) f).natDegree = n := by
  obtain ⟨hc, hd⟩ := hT.pow_apply_spec hlam hf hfn k
  have hk : diagEntry T n ^ k ≠ 0 := pow_ne_zero _ hlam
  have h1 : (C (diagEntry T n ^ k)⁻¹ * (T ^ k) f).coeff n = 1 := by
    rw [coeff_C_mul, hc, inv_mul_cancel₀ hk]
  have hle : (C (diagEntry T n ^ k)⁻¹ * (T ^ k) f).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans hd.le
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩

/-- **Interlacing passes to the eigenpolynomials.** Let `T` be triangular with `λ_n ≠ 0`,
`|λ_j| < |λ_n|` for `j < n` and `|λ_j| < |λ_{n+1}|` for `j ≤ n`.  If `T ^ k f` interlaces
`T ^ k g` for every `k`, where `f` and `g` are monic of degrees `n` and `n + 1`, then `E_n`
interlaces `E_{n+1}`. -/
theorem interlaces_eigenpoly_of_orbit (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) (hdom : ∀ j < n, |diagEntry T j| < |diagEntry T n|)
    (hdom' : ∀ j < n + 1, |diagEntry T j| < |diagEntry T (n + 1)|) {f g : ℝ[X]}
    (hf : f.Monic) (hfn : f.natDegree = n) (hg : g.Monic) (hgn : g.natDegree = n + 1)
    (hfg : ∀ k, Interlaces ((T ^ k) f) ((T ^ k) g)) :
    Interlaces (triangularEigenpoly T n) (triangularEigenpoly T (n + 1)) := by
  have hlam' : diagEntry T (n + 1) ≠ 0 :=
    abs_pos.1 ((abs_nonneg _).trans_lt (hdom' n (Nat.lt_succ_self n)))
  have hne : ∀ j < n, diagEntry T j ≠ diagEntry T n := fun j hj h =>
    (hdom j hj).ne (by rw [h])
  have hne' : ∀ j < n + 1, diagEntry T j ≠ diagEntry T (n + 1) := fun j hj h =>
    (hdom' j hj).ne (by rw [h])
  refine interlaces_of_monic_of_coeff_tendsto
    (p := fun k => C (diagEntry T n ^ k)⁻¹ * (T ^ k) f)
    (q := fun k => C (diagEntry T (n + 1) ^ k)⁻¹ * (T ^ k) g)
    (fun k => (hT.normalized_spec hlam hf hfn k).1)
    (fun k => (hT.normalized_spec hlam' hg hgn k).1)
    (hT.monic_triangularEigenpoly hne) (hT.monic_triangularEigenpoly hne')
    (fun k => (hT.normalized_spec hlam hf hfn k).2)
    (fun k => (hT.normalized_spec hlam' hg hgn k).2)
    (hT.natDegree_triangularEigenpoly hne) (hT.natDegree_triangularEigenpoly hne')
    (fun k => ?_) (fun i => ?_) (fun i => ?_)
  · refine (((hfg k).toStrictInterl.C_mul_left (inv_ne_zero (pow_ne_zero k hlam))).C_mul_right
      (inv_ne_zero (pow_ne_zero k hlam'))).toInterlaces ?_
    rw [(hT.normalized_spec hlam hf hfn k).2, (hT.normalized_spec hlam' hg hgn k).2]
  · simpa only [coeff_C_mul] using hT.tendsto_coeff_pow_apply_eigenpoly hlam hdom hf hfn i
  · simpa only [coeff_C_mul] using hT.tendsto_coeff_pow_apply_eigenpoly hlam' hdom' hg hgn i

/-- `(X - r) ^ n` interlaces `(X - r) ^ (n + 1)`. -/
private theorem interlaces_X_sub_C_pow (r : ℝ) (n : ℕ) :
    Interlaces ((X - C r) ^ n) ((X - C r) ^ (n + 1)) := by
  have h := derivative_interlaces_of_natDegree_ne_zero ((Splits.X_sub_C r).pow (n + 1))
    (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]; exact Nat.succ_ne_zero n)
  rw [derivative_X_sub_C_pow, Nat.add_sub_cancel] at h
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h' := h.toStrictInterl.C_mul_left (inv_ne_zero hn)
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn, C_1, one_mul] at h'
  refine h'.toInterlaces ?_
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- **Interlacing of consecutive eigenpolynomials** (root-domain version).  Let `T` be
triangular with `λ_n ≠ 0`, `|λ_j| < |λ_n|` for `j < n` and `|λ_j| < |λ_{n+1}|` for `j ≤ n`.
Suppose `T` maps polynomials of degree at most `n + 1` rooted in `I` to `0` or to polynomials
rooted in `I`, and sends every interlacing pair `p`, `q` of `I`-rooted polynomials with
`deg q = n + 1` to an interlacing pair `T p`, `T q`.  If `I` is nonempty, then `E_n` interlaces
`E_{n+1}`. -/
theorem interlaces_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) (hdom : ∀ j < n, |diagEntry T j| < |diagEntry T n|)
    (hdom' : ∀ j < n + 1, |diagEntry T j| < |diagEntry T (n + 1)|) {I : Set ℝ} {r : ℝ}
    (hr : r ∈ I) (hmaps : MapsRealRootedIn T (n + 1) I I)
    (hpres : ∀ p q, IsRealRootedIn I p → IsRealRootedIn I q → q.natDegree = n + 1 →
      Interlaces p q → Interlaces (T p) (T q)) :
    Interlaces (triangularEigenpoly T n) (triangularEigenpoly T (n + 1)) := by
  have hlam' : diagEntry T (n + 1) ≠ 0 :=
    abs_pos.1 ((abs_nonneg _).trans_lt (hdom' n (Nat.lt_succ_self n)))
  have hf : ((X - C r) ^ n).Monic := (monic_X_sub_C r).pow n
  have hg : ((X - C r) ^ (n + 1)).Monic := (monic_X_sub_C r).pow (n + 1)
  have hfn : ((X - C r) ^ n).natDegree = n := by simp
  have hgn : ((X - C r) ^ (n + 1)).natDegree = n + 1 := by simp
  have step : ∀ {p : ℝ[X]} {m : ℕ}, m ≤ n + 1 → diagEntry T m ≠ 0 → p.Monic →
      p.natDegree = m → ∀ k, IsRealRootedIn I ((T ^ k) p) →
        IsRealRootedIn I ((T ^ (k + 1)) p) := by
    intro p m hm hlm hp hpm k hk
    obtain ⟨hc, hd⟩ := hT.pow_apply_spec hlm hp hpm (k + 1)
    have hne0 : (T ^ (k + 1)) p ≠ 0 := fun h0 => by
      rw [h0, coeff_zero] at hc
      exact pow_ne_zero _ hlm hc.symm
    rw [pow_succ', mul_apply_eq_comp] at hne0 ⊢
    exact (hmaps _ ((hT.pow_apply_spec hlm hp hpm k).2.trans_le hm) hk).resolve_left hne0
  have horbit : ∀ k, IsRealRootedIn I ((T ^ k) ((X - C r) ^ n)) ∧
      IsRealRootedIn I ((T ^ k) ((X - C r) ^ (n + 1))) ∧
        Interlaces ((T ^ k) ((X - C r) ^ n)) ((T ^ k) ((X - C r) ^ (n + 1))) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      exact ⟨(IsRealRootedIn.X_sub_C hr).pow n, (IsRealRootedIn.X_sub_C hr).pow (n + 1),
        interlaces_X_sub_C_pow r n⟩
    | succ k ih =>
      refine ⟨step (Nat.le_succ n) hlam hf hfn k ih.1, step le_rfl hlam' hg hgn k ih.2.1, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact hpres _ _ ih.1 ih.2.1 (hT.pow_apply_spec hlam' hg hgn k).2 ih.2.2
  exact hT.interlaces_eigenpoly_of_orbit hlam hdom hdom' hf hfn hg hgn fun k => (horbit k).2.2

/-- **Interlacing of consecutive eigenpolynomials** (global version).  If, under the dominance
hypotheses of `interlaces_eigenpoly_of_orbit`, `T` sends every interlacing pair `p`, `q` with
`deg q = n + 1` to an interlacing pair, then `E_n` interlaces `E_{n+1}`. -/
theorem interlaces_eigenpoly_of_preserves (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) (hdom : ∀ j < n, |diagEntry T j| < |diagEntry T n|)
    (hdom' : ∀ j < n + 1, |diagEntry T j| < |diagEntry T (n + 1)|)
    (hpres : ∀ p q, q.natDegree = n + 1 → Interlaces p q → Interlaces (T p) (T q)) :
    Interlaces (triangularEigenpoly T n) (triangularEigenpoly T (n + 1)) := by
  have hlam' : diagEntry T (n + 1) ≠ 0 :=
    abs_pos.1 ((abs_nonneg _).trans_lt (hdom' n (Nat.lt_succ_self n)))
  have hg : ((X - C (0 : ℝ)) ^ (n + 1)).Monic := (monic_X_sub_C 0).pow (n + 1)
  have hgn : ((X - C (0 : ℝ)) ^ (n + 1)).natDegree = n + 1 := by simp
  refine hT.interlaces_eigenpoly_of_orbit hlam hdom hdom' ((monic_X_sub_C (0 : ℝ)).pow n)
    (by simp) hg hgn fun k => ?_
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    exact interlaces_X_sub_C_pow 0 n
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact hpres _ _ (hT.pow_apply_spec hlam' hg hgn k).2 ih

end IsTriangularOperator

/-! ### Brändén's `E` transform -/

/-- Brändén's `E` transform as a linear map: `E (X ^ n)` is the ordered Bell polynomial
`∑_j j! S(n, j) X ^ j`, equivalently `E (binomial X n) = X ^ n`. -/
def brandenELinearMap : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := brandenE
  map_add' := brandenE_add
  map_smul' a p := by rw [brandenE_smul, RingHom.id_apply, smul_eq_C_mul]

/-- `brandenELinearMap p = brandenE p`. -/
theorem brandenELinearMap_apply (p : ℝ[X]) : brandenELinearMap p = brandenE p := by
  simp [brandenELinearMap]

/-- Brändén's `E` transform is triangular. -/
theorem isTriangularOperator_brandenELinearMap : IsTriangularOperator brandenELinearMap :=
  fun n => by rw [brandenELinearMap_apply, brandenE_X_pow, orderedBellPolynomial_natDegree]

/-- The diagonal entries of `E` are `λ_n = n!`. -/
theorem diagEntry_brandenELinearMap (n : ℕ) : diagEntry brandenELinearMap n = n.factorial := by
  rw [diagEntry, brandenELinearMap_apply, brandenE_X_pow, coeff_orderedBellPolynomial_self]

/-- For `n ≠ 1`, `λ_n = n!` strictly dominates `λ_j = j!` for `j < n`. -/
private theorem abs_diagEntry_brandenELinearMap_lt {n j : ℕ} (hn : n ≠ 1) (hj : j < n) :
    |diagEntry brandenELinearMap j| < |diagEntry brandenELinearMap n| := by
  rw [diagEntry_brandenELinearMap, diagEntry_brandenELinearMap, Nat.abs_cast, Nat.abs_cast,
    Nat.cast_lt]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Nat.one_lt_factorial.2 (by lia)
  · exact (Nat.factorial_lt hj0).2 hj

private theorem diagEntry_brandenELinearMap_ne_zero (n : ℕ) :
    diagEntry brandenELinearMap n ≠ 0 := by
  rw [diagEntry_brandenELinearMap]
  exact_mod_cast Nat.factorial_ne_zero n

private theorem diagEntry_brandenELinearMap_ne {n : ℕ} (hn : n ≠ 1) :
    ∀ j < n, diagEntry brandenELinearMap j ≠ diagEntry brandenELinearMap n := fun j hj h =>
  (abs_diagEntry_brandenELinearMap_lt hn hj).ne (by rw [h])

/-- The monic degree-`n` eigenpolynomial `E_n` of Brändén's `E` transform for the eigenvalue
`n!`; it is unique for `n ≠ 1`. -/
def brandenEEigenpoly (n : ℕ) : ℝ[X] :=
  triangularEigenpoly brandenELinearMap n

/-- **Eigenpolynomials of `E`.** For `n ≠ 1`, `E_n` is monic of degree `n` and
`E (E_n) = n! E_n`. -/
theorem brandenEEigenpoly_spec {n : ℕ} (hn : n ≠ 1) :
    (brandenEEigenpoly n).Monic ∧ (brandenEEigenpoly n).natDegree = n ∧
      brandenE (brandenEEigenpoly n) = C (n.factorial : ℝ) * brandenEEigenpoly n := by
  have hT := isTriangularOperator_brandenELinearMap
  have hne := diagEntry_brandenELinearMap_ne hn
  refine ⟨hT.monic_triangularEigenpoly hne, hT.natDegree_triangularEigenpoly hne, ?_⟩
  have h := hT.apply_triangularEigenpoly hne
  rw [brandenELinearMap_apply, diagEntry_brandenELinearMap, smul_eq_C_mul] at h
  exact h

/-- **Uniqueness.** For `n ≠ 1`, every monic degree-`n` polynomial `p` with `E p = n! p` is
`E_n`. -/
theorem eq_brandenEEigenpoly {n : ℕ} (hn : n ≠ 1) {p : ℝ[X]} (hp : p.Monic)
    (hpn : p.natDegree = n) (hEp : brandenE p = C (n.factorial : ℝ) * p) :
    p = brandenEEigenpoly n :=
  isTriangularOperator_brandenELinearMap.eq_triangularEigenpoly
    (diagEntry_brandenELinearMap_ne hn) hp hpn
    (by rw [brandenELinearMap_apply, diagEntry_brandenELinearMap, smul_eq_C_mul, hEp])

/-- **Normalized iterates of `E` converge to `E_n`.** For `n ≠ 1` and every monic `f` of degree
`n`, `(n!) ^ (-k) E ^ k f → E_n` coefficientwise. -/
theorem tendsto_coeff_brandenELinearMap_pow {n : ℕ} (hn : n ≠ 1) {f : ℝ[X]} (hf : f.Monic)
    (hfn : f.natDegree = n) (j : ℕ) :
    Tendsto (fun k => ((n.factorial : ℝ) ^ k)⁻¹ * ((brandenELinearMap ^ k) f).coeff j) atTop
      (𝓝 ((brandenEEigenpoly n).coeff j)) := by
  have h := isTriangularOperator_brandenELinearMap.tendsto_coeff_pow_apply_eigenpoly
    (diagEntry_brandenELinearMap_ne_zero n)
    (fun j hj => abs_diagEntry_brandenELinearMap_lt hn hj) hf hfn j
  rwa [diagEntry_brandenELinearMap] at h

private theorem neg_one_add_sqrt_two_div_two_le : -(1 + √2) / 2 ≤ -1 := by
  have : 1 ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private theorem zero_le_sqrt_two_sub_one_div_two : 0 ≤ (√2 - 1) / 2 := by
  have : 1 ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- `E` maps polynomials rooted in `[-1, 0]` to polynomials rooted in `[-1, 0]`. -/
theorem mapsRealRootedIn_brandenELinearMap (n : ℕ) :
    MapsRealRootedIn brandenELinearMap n (Icc (-1) 0) (Icc (-1) 0) := fun _ _ hp =>
  Or.inr (IsRealRootedIn.brandenE_Icc neg_one_add_sqrt_two_div_two_le le_rfl le_rfl
    zero_le_sqrt_two_sub_one_div_two hp)

/-- **Root location.** For `n ≠ 1`, the eigenpolynomial `E_n` of Brändén's `E` transform has all
its roots in `[-1, 0]`. -/
theorem isRealRootedIn_brandenEEigenpoly {n : ℕ} (hn : n ≠ 1) :
    IsRealRootedIn (Icc (-1) 0) (brandenEEigenpoly n) :=
  isTriangularOperator_brandenELinearMap.isRealRootedIn_triangularEigenpoly
    (diagEntry_brandenELinearMap_ne_zero n)
    (fun j hj => abs_diagEntry_brandenELinearMap_lt hn hj) isClosed_Icc
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num) (mapsRealRootedIn_brandenELinearMap n)

/-- The first nontrivial eigenpolynomial: `E_2 = X ^ 2 + X`. -/
theorem brandenEEigenpoly_two : brandenEEigenpoly 2 = X ^ 2 + X := by
  refine (eq_brandenEEigenpoly (by norm_num) ?_ ?_ ?_).symm
  · exact (monic_X_pow 2).add_of_left (by rw [degree_X, degree_X_pow]; norm_num)
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X, degree_X_pow]; norm_num),
      natDegree_X_pow]
  · have h1 : orderedBellPolynomial (R := ℝ) 1 = X := by
      rw [orderedBellPolynomial_succ, orderedBellPolynomial_zero, derivative_one]
      ring
    have h2 : orderedBellPolynomial (R := ℝ) 2 = 2 * X ^ 2 + X := by
      rw [orderedBellPolynomial_succ, h1, derivative_X]
      ring
    have hX : brandenE (X : ℝ[X]) = X := by
      rw [← pow_one (X : ℝ[X]), brandenE_X_pow, h1, pow_one]
    rw [brandenE_add, brandenE_X_pow, h2, hX, Nat.factorial_two, Nat.cast_ofNat, map_ofNat]
    ring

end RealRooted
