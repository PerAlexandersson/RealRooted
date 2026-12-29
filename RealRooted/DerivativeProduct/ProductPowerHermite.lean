module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.RootVieta.Newton
public import RealRooted.Mathlib.RingTheory.PowerSeries.NewtonSums
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import RealRooted.DerivativeProduct.ProductPowerGenerators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Explicit Hermite inequalities for the singleton shift locus

Let `⋆ = assocProduct a w` be an associative derivative product and `g` a nonconstant
polynomial.  By `forall_isRealRootedIn_singleton_iff_hermite`, a source value `r` passes the
singleton test (the map `S_g` sends every polynomial rooted in `{r}` to a real-rooted one) if
and only if the Hermite matrices of the monic polynomials `(g - r) / lc g` and
`(g ⋆ g - 2 r g + r ^ 2) / lc (g ⋆ g)` are positive semidefinite.  Here we make this an explicit
system of polynomial inequalities in `r` (issue #2371, the Hermite-matrix encoding of the set
`A_g`).

* **Principal minors** (`Matrix.IsHermitian.posSemidef_iff_det_submatrix_nonneg`).  A real
  symmetric matrix is positive semidefinite if and only if all its principal minors are
  nonnegative.  The characteristic polynomial expands into principal minors, so it has no
  negative root.
* **Parametric Newton sums** (`paramNewtonSum`, `eval_paramNewtonSum`).  For a monic polynomial
  `P` in `x` whose coefficients are polynomials in a parameter `r`, the Newton sums of the
  specializations `P(r, x)` are the values at `r` of explicit polynomials, defined by Newton's
  recursion over `ℝ[X]`.  The Hermite matrix of `P(r, x)` is the specialization of a fixed
  matrix `paramHermiteMatrix P` over `ℝ[X]` (`hermiteMatrix_map_evalRingHom`), and `P(r, x)`
  splits if and only if every principal minor of that matrix is nonnegative at `r`
  (`splits_map_evalRingHom_iff`).
* **The singleton shift locus** (`forall_isRealRootedIn_singleton_iff_minors`).  With the
  parametric families `levelFamily g` of degree `d = deg g` and `squareLevelFamily a w g` of
  degree `2 d`, the singleton test at `r` holds if and only if all principal minors of the two
  parametric Hermite matrices are nonnegative at `r`.  Hence the set of passing shifts is cut out
  by finitely many polynomial inequalities (`exists_finset_setOf_singleton_eq`), including
  repeated roots.
-/

public section

open Polynomial Set

noncomputable section

/-! ### Positive semidefiniteness by principal minors -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If all principal minors of a real matrix are nonnegative, its characteristic polynomial
does not vanish at negative arguments. -/
private theorem eval_charpoly_ne_zero_of_det_submatrix_nonneg {A : Matrix n n ℝ}
    (hA : ∀ s : Finset n, 0 ≤ (A.submatrix (Subtype.val : s → n) Subtype.val).det)
    {t : ℝ} (ht : t < 0) : A.charpoly.eval t ≠ 0 := by
  set N := Fintype.card n with hN
  set D : ℕ → ℝ := fun j => ∑ s ∈ Finset.univ.powersetCard (N - j),
    (A.submatrix (Subtype.val : s → n) Subtype.val).det with hD
  have hnt : (0 : ℝ) < -t := neg_pos.mpr ht
  have hsum : A.charpoly.eval t =
      (-1 : ℝ) ^ N * ∑ j ∈ Finset.range (N + 1), D j * (-t) ^ j := by
    rw [eval_eq_sum_range, A.charpoly_natDegree_eq_dim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoeff := A.charpoly_coeff_eq_sum_minors (N - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hjN] at hcoeff
    rw [hcoeff, show (-1 : ℝ) ^ N = (-1) ^ (N - j) * (-1) ^ j by
      rw [← pow_add, Nat.sub_add_cancel hjN], show t ^ j = (-1 : ℝ) ^ j * (-t) ^ j by
      rw [← mul_pow]; norm_num]
    ring
  have hpos : 0 < ∑ j ∈ Finset.range (N + 1), D j * (-t) ^ j := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg
      (Finset.sum_nonneg fun s _ => hA s) (pow_pos hnt j).le)
      ⟨N, Finset.self_mem_range_succ N, ?_⟩
    simpa [hD] using pow_pos hnt N
  rw [hsum]
  exact mul_ne_zero (pow_ne_zero N (by norm_num)) hpos.ne'

omit [Fintype n] in
/-- **Principal-minor criterion.**  A real symmetric matrix is positive semidefinite if and only
if all its principal minors are nonnegative. -/
theorem IsHermitian.posSemidef_iff_det_submatrix_nonneg [Finite n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset n, 0 ≤ (A.submatrix (Subtype.val : s → n) Subtype.val).det := by
  have := Fintype.ofFinite n
  refine ⟨fun h s => (h.submatrix _).det_nonneg, fun h => ?_⟩
  refine hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  by_contra hi
  apply eval_charpoly_ne_zero_of_det_submatrix_nonneg h (not_le.mp hi)
  rw [hA.charpoly_eq, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Matrix

namespace RealRooted

/-! ### Newton sums of parametric families -/

/-- Newton's recursion commutes with ring homomorphisms applied to the coefficients. -/
private theorem powerSeries_newtonSum_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : PowerSeries R) (k : ℕ) :
    PowerSeries.newtonSum (PowerSeries.map φ f) k = φ (PowerSeries.newtonSum f k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [PowerSeries.newtonSum_of_pos _ hk, PowerSeries.newtonSum_of_pos _ hk, map_sub,
        map_sum]
      simp only [PowerSeries.coeff_map, map_mul, map_pow, map_neg, map_one, map_natCast]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.mem_filter.mp hq
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'.1
      rw [ih q.2 (by have := hq'.2.1; lia)]

/-- For a monic real polynomial, the positive Newton sums are given by Newton's recursion on
its signed normalized coefficients. -/
private theorem newtonSum_eq_powerSeries_newtonSum {p : ℝ[X]} (hp : p.Monic) {k : ℕ}
    (hk : 0 < k) :
    newtonSum p k = PowerSeries.newtonSum (PowerSeries.mk (monicElementaryCoeff p)) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [newtonSum_eq_monicElementaryCoeff_sub_sum hp k hk, PowerSeries.newtonSum_of_pos _ hk,
      PowerSeries.coeff_mk]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_filter.mp hq
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'.1
    rw [PowerSeries.coeff_mk, ih q.2 (by have := hq'.2.1; lia) (by have := hq'.2.2; lia)]

/-- The zeroth Newton sum counts the complex roots. -/
private theorem newtonSum_zero_eq_natDegree (p : ℝ[X]) : newtonSum p 0 = p.natDegree := by
  have h := (IsAlgClosed.splits (p.map Complex.ofRealHom)).natDegree_eq_card_roots
  rw [natDegree_map] at h
  simp [newtonSum, complexNewtonSum, complexRoots, Multiset.powerSum, ← h]

/-- The signed normalized coefficients `(-1) ^ i * P_{n - i}` of a polynomial `P` in `x` over
the parameter ring `ℝ[X]`, extended by zero above `n = deg_x P`. -/
def paramElementaryCoeff (P : ℝ[X][X]) (i : ℕ) : ℝ[X] :=
  if i ≤ P.natDegree then (-1) ^ i * P.coeff (P.natDegree - i) else 0

/-- The Newton sums of a polynomial `P` in `x` over the parameter ring `ℝ[X]`, as polynomials
in the parameter: `deg_x P` in degree zero, and Newton's recursion on the signed coefficients in
positive degree. -/
def paramNewtonSum (P : ℝ[X][X]) (k : ℕ) : ℝ[X] :=
  if k = 0 then (P.natDegree : ℝ[X])
  else PowerSeries.newtonSum (PowerSeries.mk (paramElementaryCoeff P)) k

/-- The Hermite matrix of a parametric polynomial: the Hankel matrix of its parametric Newton
sums. -/
def paramHermiteMatrix (P : ℝ[X][X]) : Matrix (Fin P.natDegree) (Fin P.natDegree) ℝ[X] :=
  fun i j => paramNewtonSum P (i + j)

/-- **Newton sums are polynomial in the parameter.**  For a monic parametric polynomial `P`, the
Newton sums of the specialization `P(r, x)` are the values at `r` of `paramNewtonSum P`. -/
theorem eval_paramNewtonSum {P : ℝ[X][X]} (hP : P.Monic) (r : ℝ) (k : ℕ) :
    (paramNewtonSum P k).eval r = newtonSum (P.map (evalRingHom r)) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [paramNewtonSum, newtonSum_zero_eq_natDegree, hP.natDegree_map]
  · simp only [paramNewtonSum, hk.ne', ↓reduceIte]
    rw [← coe_evalRingHom, ← powerSeries_newtonSum_map,
      newtonSum_eq_powerSeries_newtonSum (hP.map _) hk]
    congr 1
    ext i
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, paramElementaryCoeff,
      monicElementaryCoeff, hP.natDegree_map, coeff_map]
    split_ifs <;> simp

/-- The Hermite matrix of a specialization is the specialization of the parametric Hermite
matrix. -/
theorem hermiteMatrix_map_evalRingHom {P : ℝ[X][X]} (hP : P.Monic) (r : ℝ) :
    hermiteMatrix (P.map (evalRingHom r)) =
      ((paramHermiteMatrix P).map (eval r)).submatrix (finCongr (hP.natDegree_map _))
        (finCongr (hP.natDegree_map _)) := by
  ext i j
  simp [hermiteMatrix, paramHermiteMatrix, eval_paramNewtonSum hP]

/-- The Hermite matrix of a specialization is positive semidefinite if and only if every
principal minor of the parametric Hermite matrix is nonnegative at the parameter value. -/
theorem posSemidef_hermiteMatrix_map_iff {P : ℝ[X][X]} (hP : P.Monic) (r : ℝ) :
    (hermiteMatrix (P.map (evalRingHom r))).PosSemidef ↔
      ∀ s : Finset (Fin P.natDegree),
        0 ≤ ((paramHermiteMatrix P).submatrix (Subtype.val : s → Fin P.natDegree)
          Subtype.val).det.eval r := by
  have hH : ((paramHermiteMatrix P).map (eval r)).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by simp [paramHermiteMatrix, add_comm]
  rw [hermiteMatrix_map_evalRingHom hP, Matrix.posSemidef_submatrix_equiv,
    hH.posSemidef_iff_det_submatrix_nonneg]
  refine forall_congr' fun s => ?_
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

/-- **Explicit real-rootedness test for a parametric family.**  A specialization `P(r, x)` of a
monic parametric polynomial splits if and only if all principal minors of the parametric Hermite
matrix are nonnegative at `r`. -/
theorem splits_map_evalRingHom_iff {P : ℝ[X][X]} (hP : P.Monic) (r : ℝ) :
    (P.map (evalRingHom r)).Splits ↔
      ∀ s : Finset (Fin P.natDegree),
        0 ≤ ((paramHermiteMatrix P).submatrix (Subtype.val : s → Fin P.natDegree)
          Subtype.val).det.eval r := by
  rw [splits_iff_hermiteMatrix_posSemidef (hP.map _), posSemidef_hermiteMatrix_map_iff hP]

/-! ### The two parametric families of the singleton test -/

/-- The parametric family `(f + h(r, x)) / lc f`, a polynomial in `x` over the parameter ring
`ℝ[X]`. -/
def normalizedFamily (f : ℝ[X]) (h : ℝ[X][X]) : ℝ[X][X] :=
  C (C f.leadingCoeff⁻¹) * (f.map C + h)

/-- A perturbation of lower degree keeps the normalized family monic. -/
theorem monic_normalizedFamily {f : ℝ[X]} {h : ℝ[X][X]} (hf : f ≠ 0)
    (hh : h.natDegree < f.natDegree) : (normalizedFamily f h).Monic := by
  have hdeg : h.degree < (f.map C).degree :=
    degree_lt_degree (by rwa [natDegree_map_eq_of_injective C_injective])
  refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [leadingCoeff_add_of_degree_lt' hdeg, leadingCoeff_map_of_injective C_injective, ← C_mul,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf), C_1]

/-- A perturbation of lower degree does not change the degree in `x`. -/
theorem natDegree_normalizedFamily {f : ℝ[X]} {h : ℝ[X][X]} (hf : f ≠ 0)
    (hh : h.natDegree < f.natDegree) : (normalizedFamily f h).natDegree = f.natDegree := by
  have hdeg : h.degree < (f.map C).degree :=
    degree_lt_degree (by rwa [natDegree_map_eq_of_injective C_injective])
  rw [normalizedFamily, natDegree_C_mul (C_ne_zero.mpr
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))), natDegree_add_eq_left_of_degree_lt hdeg,
    natDegree_map_eq_of_injective C_injective]

/-- Specializing the normalized family at `r`. -/
theorem map_normalizedFamily (f : ℝ[X]) (h : ℝ[X][X]) (r : ℝ) :
    (normalizedFamily f h).map (evalRingHom r) =
      C f.leadingCoeff⁻¹ * (f + h.map (evalRingHom r)) := by
  have hid : (evalRingHom r).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by
    ext
    simp
  simp [normalizedFamily, Polynomial.map_map, hid]

/-- The level family `(g - r) / lc g`, as a polynomial in `x` over the parameter ring. -/
def levelFamily (g : ℝ[X]) : ℝ[X][X] :=
  normalizedFamily g (-C (X : ℝ[X]))

/-- The square-level family `(g ⋆ g - 2 r g + r ^ 2) / lc (g ⋆ g)`, as a polynomial in `x`
over the parameter ring. -/
def squareLevelFamily (a : ℝ) (w g : ℝ[X]) : ℝ[X][X] :=
  normalizedFamily (assocProduct a w g g) (C ((X : ℝ[X]) ^ 2) - C (2 * X) * g.map C)

variable {a : ℝ} {w g : ℝ[X]}

/-- Specializing the level family at `r`. -/
theorem map_levelFamily (r : ℝ) :
    (levelFamily g).map (evalRingHom r) = C g.leadingCoeff⁻¹ * (g - C r) := by
  simp [levelFamily, map_normalizedFamily, sub_eq_add_neg]

/-- Specializing the square-level family at `r`. -/
theorem map_squareLevelFamily (r : ℝ) :
    (squareLevelFamily a w g).map (evalRingHom r) =
      C (assocProduct a w g g).leadingCoeff⁻¹ *
        (assocProduct a w g g - 2 * C r * g + C r ^ 2) := by
  have hid : (evalRingHom r).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by
    ext
    simp
  simp only [squareLevelFamily, map_normalizedFamily, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_C, Polynomial.map_map, hid, Polynomial.map_id, coe_evalRingHom,
    eval_X, C_pow, C_mul, map_ofNat, Polynomial.map_ofNat]
  ring

/-- The level family is monic of degree `deg g`. -/
theorem levelFamily_monic_natDegree (hg : g.natDegree ≠ 0) :
    (levelFamily g).Monic ∧ (levelFamily g).natDegree = g.natDegree := by
  have hg0 : g ≠ 0 := fun h => hg (by simp [h])
  have hh : (-C (X : ℝ[X]) : ℝ[X][X]).natDegree < g.natDegree := by
    rw [natDegree_neg, natDegree_C]
    lia
  exact ⟨monic_normalizedFamily hg0 hh, natDegree_normalizedFamily hg0 hh⟩

/-- The square-level family is monic of degree `2 deg g`. -/
theorem squareLevelFamily_monic_natDegree (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) :
    (squareLevelFamily a w g).Monic ∧
      (squareLevelFamily a w g).natDegree = 2 * g.natDegree := by
  have hg0 : g ≠ 0 := fun h => hg (by simp [h])
  have hc0 := assocCoeff_zero a (w.coeff 2)
  have hc := assocCoeff_nonneg ha.le hA
  have hK : (assocProduct a w g g).natDegree = 2 * g.natDegree := by
    rw [assocProduct, natDegree_derivProduct hw hA hc0 hc hg0 hg0]
    ring
  have hh : (C ((X : ℝ[X]) ^ 2) - C (2 * X) * g.map C).natDegree <
      (assocProduct a w g g).natDegree := by
    refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C, hK]
    refine max_lt (by lia) ((natDegree_C_mul_le _ _).trans_lt ?_)
    rw [natDegree_map_eq_of_injective C_injective]
    lia
  have hK0 := derivProduct_ne_zero hw hA hc0 hc hg0 hg0
  exact ⟨monic_normalizedFamily hK0 hh, (natDegree_normalizedFamily hK0 hh).trans hK⟩

/-- **Newton sums of the first Hermite matrix are polynomial in `r`.** -/
theorem newtonSum_level_eq_eval (hg : g.natDegree ≠ 0) (r : ℝ) (k : ℕ) :
    newtonSum (C g.leadingCoeff⁻¹ * (g - C r)) k = (paramNewtonSum (levelFamily g) k).eval r := by
  rw [eval_paramNewtonSum (levelFamily_monic_natDegree hg).1, map_levelFamily]

/-- **Newton sums of the second Hermite matrix are polynomial in `r`.** -/
theorem newtonSum_squareLevel_eq_eval (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (r : ℝ) (k : ℕ) :
    newtonSum (C (assocProduct a w g g).leadingCoeff⁻¹ *
        (assocProduct a w g g - 2 * C r * g + C r ^ 2)) k =
      (paramNewtonSum (squareLevelFamily a w g) k).eval r := by
  rw [eval_paramNewtonSum (squareLevelFamily_monic_natDegree ha hw hA hg).1,
    map_squareLevelFamily]

/-- **Explicit minor inequalities of the singleton shift locus** (issue #2371).  For nonconstant
`g`, the map `S_g` sends every polynomial rooted in `{r}` to a real-rooted polynomial if and only
if every principal minor of the parametric Hermite matrices of `levelFamily g` (size `deg g`) and
of `squareLevelFamily a w g` (size `2 deg g`) is nonnegative at `r`. -/
theorem forall_isRealRootedIn_singleton_iff_minors (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (r : ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn {r} p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
      (∀ s : Finset (Fin (levelFamily g).natDegree),
        0 ≤ ((paramHermiteMatrix (levelFamily g)).submatrix
          (Subtype.val : s → Fin (levelFamily g).natDegree) Subtype.val).det.eval r) ∧
      ∀ s : Finset (Fin (squareLevelFamily a w g).natDegree),
        0 ≤ ((paramHermiteMatrix (squareLevelFamily a w g)).submatrix
          (Subtype.val : s → Fin (squareLevelFamily a w g).natDegree) Subtype.val).det.eval r := by
  rw [forall_isRealRootedIn_singleton_iff_hermite ha hw hA hg, ← map_levelFamily,
    ← map_squareLevelFamily, posSemidef_hermiteMatrix_map_iff (levelFamily_monic_natDegree hg).1,
    posSemidef_hermiteMatrix_map_iff (squareLevelFamily_monic_natDegree ha hw hA hg).1]

/-- **The singleton shift locus is basic semialgebraic.**  For nonconstant `g`, there is a finite
set of polynomials (the principal minors of the two parametric Hermite matrices) whose
simultaneous nonnegativity at `r` is exactly the singleton test at `r`. -/
theorem exists_finset_setOf_singleton_eq (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) :
    ∃ T : Finset ℝ[X], {r : ℝ | ∀ p : ℝ[X], IsRealRootedIn {r} p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)} =
        {r | ∀ Q ∈ T, 0 ≤ Q.eval r} := by
  classical
  refine ⟨Finset.univ.image (fun s : Finset (Fin (levelFamily g).natDegree) =>
      ((paramHermiteMatrix (levelFamily g)).submatrix
        (Subtype.val : s → Fin (levelFamily g).natDegree) Subtype.val).det) ∪
    Finset.univ.image (fun s : Finset (Fin (squareLevelFamily a w g).natDegree) =>
      ((paramHermiteMatrix (squareLevelFamily a w g)).submatrix
        (Subtype.val : s → Fin (squareLevelFamily a w g).natDegree) Subtype.val).det), ?_⟩
  ext r
  simp only [mem_ofPred_eq, forall_isRealRootedIn_singleton_iff_minors ha hw hA hg r,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h₁, h₂⟩ Q (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact h₁ s
    · exact h₂ s
  · exact fun h => ⟨fun s => h _ (Or.inl ⟨s, rfl⟩), fun s => h _ (Or.inr ⟨s, rfl⟩)⟩

end RealRooted
