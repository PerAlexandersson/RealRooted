module

public import RealRooted.RootLocation.Basic
public import RealRooted.PFPolynomial
public import Mathlib.Analysis.SpecificLimits.Basic
import RealRooted.RootLocation.Closed
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Eigenpolynomials of triangular root-preserving operators

Let `T` be a linear operator on polynomials which does not raise degrees, so that
`T (X ^ n) = λ_n X ^ n + ∑_{j < n} a_{j,n} X ^ j` (`IsTriangularOperator`, `diagEntry`).
This file formalizes the general part of
[RealRooted #2357](https://github.com/PerAlexandersson/RealRooted/issues/2357).

* `IsTriangularOperator.existsUnique_monic_eigenpolynomial`: if `λ_n ≠ λ_j` for all `j < n`,
  there is a unique monic degree-`n` polynomial `E_n` with `T E_n = λ_n E_n`
  (`triangularEigenpoly`).
* `IsTriangularOperator.sub_mul_coeff_triangularEigenpoly`: its coefficients satisfy the exact
  triangular recursion `(λ_n - λ_j) e_j = ∑_{j < r ≤ n} a_{j,r} e_r`.
* `IsTriangularOperator.tendsto_coeff_pow_apply`: if `|λ_j| < |λ_n|` for all `j < n` and
  `λ_n ≠ 0`, then `λ_n ^ (-k) T ^ k f → [X ^ n] f • E_n` coefficientwise for every `f` of degree
  at most `n`; for monic `f` of degree `n` the limit is `E_n`.
* `IsTriangularOperator.isRealRootedIn_triangularEigenpoly`: if moreover `T` maps polynomials
  of degree at most `n` rooted in a nonempty closed set `I` to polynomials rooted in `I`, then
  `E_n` is rooted in `I`: start the normalized iteration at `(X - r) ^ n` with `r ∈ I`.
* `IsTriangularOperator.triangularEigenpoly_dilateOutput_spec` (constructive scaling): if
  `λ_n > 0` for `n ≤ N`, `T` sends positive-leading polynomials of degree at most `N` rooted in
  `[-1, 0]` to PF polynomials, `B_n = (a_{n-1,n} + n λ_{n-1}) / λ_n ≤ β` for `1 ≤ n ≤ N` and
  `c > β ≥ 0`, then `U f (x) = (T f) (c x)` (`dilateOutput`) maps `[-1, 0]`-rooted inputs to
  `[-β / c, 0]`-rooted outputs, has strictly increasing eigenvalues `c ^ n λ_n`, and monic
  eigenpolynomials `E_n`, `n ≤ N`, rooted in `[-β / c, 0]`.
* `IsTriangularOperator.eq_self_of_mapsRealRootedIn_bounded` (rigidity): a unitriangular
  operator preserving roots in a nonempty bounded set is the identity in the degree box.

The contraction step is elementary: below degree `n` the operator `λ_n⁻¹ T` is triangular with
diagonal entries of absolute value `< 1`, and a downward induction on the coefficient index
reduces it to the scalar recursion `a_{k+1} = μ a_k + b_k` with `|μ| < 1` and `b_k → 0`
(`tendsto_zero_of_eq_mul_add`).  Lower diagonal entries may repeat and carry Jordan blocks;
only the strict dominance of `λ_n` is used.
-/

@[expose] public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted

section Algebra

variable {K : Type*} [Field K]

/-- A linear operator on polynomials is *triangular* if it does not raise the degree of a
monomial, i.e. its matrix in the monomial basis is upper triangular. -/
def IsTriangularOperator (T : K[X] →ₗ[K] K[X]) : Prop :=
  ∀ n, (T (X ^ n)).natDegree ≤ n

/-- The `n`-th diagonal entry `λ_n` of an operator in the monomial basis: the coefficient of
`X ^ n` in `T (X ^ n)`. -/
def diagEntry (T : K[X] →ₗ[K] K[X]) (n : ℕ) : K :=
  (T (X ^ n)).coeff n

/-- Expansion of a coefficient of `T p` in the monomial basis, for `deg p < n`. -/
theorem coeff_linearMap_apply_eq_sum (T : K[X] →ₗ[K] K[X]) {p : K[X]} {n : ℕ}
    (hp : p.degree < n) (j : ℕ) :
    (T p).coeff j = ∑ i ∈ Finset.range n, p.coeff i * (T (X ^ i)).coeff j := by
  have hsum : p = ∑ i ∈ Finset.range n, p.coeff i • (X ^ i : K[X]) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · conv_lhs => rw [as_sum_range' p n ((natDegree_lt_iff_degree_lt hp0).2 hp)]
      simp [smul_X_eq_monomial]
  conv_lhs => rw [hsum]
  simp [map_sum]

private theorem eq_zero_of_degree_lt_zero {p : K[X]} (hp : p.degree < ↑(0 : ℕ)) : p = 0 := by
  rw [degree_lt_iff_coeff_zero] at hp
  ext m
  simpa using hp m (Nat.zero_le m)

private theorem degree_lt_of_degree_lt_succ_of_coeff {p : K[X]} {n : ℕ}
    (hp : p.degree < ↑(n + 1)) (hn : p.coeff n = 0) : p.degree < n := by
  rw [degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  rcases eq_or_lt_of_le hm with h | h
  · rwa [← h]
  · exact hp m h

private theorem degree_lt_succ_of_degree_lt {p : K[X]} {n : ℕ} (hp : p.degree < n) :
    p.degree < ↑(n + 1) := by
  rw [degree_lt_iff_coeff_zero] at hp ⊢
  exact fun m hm => hp m (by lia)

private theorem degree_lt_succ_of_natDegree_le {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    p.degree < ↑(n + 1) := by
  rw [degree_lt_iff_coeff_zero]
  exact fun m hm => coeff_eq_zero_of_natDegree_lt (by lia)

private theorem natDegree_le_of_degree_lt_succ {p : K[X]} {n : ℕ} (hp : p.degree < ↑(n + 1)) :
    p.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun m hm => (degree_lt_iff_coeff_zero _ _).1 hp m (by lia)

namespace IsTriangularOperator

variable {T : K[X] →ₗ[K] K[X]}

/-- The coefficient of `X ^ j` in `T (X ^ i)` vanishes for `i < j`. -/
theorem coeff_apply_X_pow_of_lt (hT : IsTriangularOperator T) {i j : ℕ} (hij : i < j) :
    (T (X ^ i)).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((hT i).trans_lt hij)

/-- A triangular operator preserves the condition `deg p < n`. -/
theorem degree_apply_lt (hT : IsTriangularOperator T) {p : K[X]} {n : ℕ}
    (hp : p.degree < n) : (T p).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_linearMap_apply_eq_sum T hp]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hT.coeff_apply_X_pow_of_lt (by simp only [Finset.mem_range] at hi; lia), mul_zero]

/-- The iterates of a triangular operator preserve the condition `deg p < n`. -/
theorem degree_pow_apply_lt (hT : IsTriangularOperator T) {p : K[X]} {n : ℕ}
    (hp : p.degree < n) (k : ℕ) : ((T ^ k) p).degree < n := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hT.degree_apply_lt ih

/-- The top coefficient of `T p` for `deg p ≤ n`: `[X ^ n] T p = λ_n [X ^ n] p`. -/
theorem coeff_apply_of_degree_lt_succ (hT : IsTriangularOperator T) {p : K[X]} {n : ℕ}
    (hp : p.degree < ↑(n + 1)) : (T p).coeff n = diagEntry T n * p.coeff n := by
  rw [coeff_linearMap_apply_eq_sum T hp, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    diagEntry, mul_comm]
  intro i hi
  rw [hT.coeff_apply_X_pow_of_lt (Finset.mem_range.1 hi), mul_zero]

/-- The top coefficient of `T ^ k p` for `deg p ≤ n` is `λ_n ^ k [X ^ n] p`. -/
theorem coeff_pow_apply_of_degree_lt_succ (hT : IsTriangularOperator T) {p : K[X]} {n : ℕ}
    (hp : p.degree < ↑(n + 1)) (k : ℕ) :
    ((T ^ k) p).coeff n = diagEntry T n ^ k * p.coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      hT.coeff_apply_of_degree_lt_succ (hT.degree_pow_apply_lt hp k), ih]
    ring

/-- **Injectivity of `T - μ` below degree `n`.** If `μ` differs from all diagonal entries
`λ_j`, `j < n`, then `T p = μ p` and `deg p < n` force `p = 0`. -/
theorem eq_zero_of_apply_eq_smul (hT : IsTriangularOperator T) {μ : K} {n : ℕ}
    (hμ : ∀ j < n, diagEntry T j ≠ μ) {p : K[X]} (hp : p.degree < n) (hTp : T p = μ • p) :
    p = 0 := by
  induction n generalizing p with
  | zero => exact eq_zero_of_degree_lt_zero hp
  | succ n ih =>
    refine ih (fun j hj => hμ j (by lia)) (degree_lt_of_degree_lt_succ_of_coeff hp ?_) hTp
    have h := hT.coeff_apply_of_degree_lt_succ hp
    rw [hTp, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
    have h' : (diagEntry T n - μ) * p.coeff n = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (hμ n (by lia)))

/-- **Surjectivity of `T - μ` below degree `n`.** If `μ` differs from all diagonal entries
`λ_j`, `j < n`, every `q` with `deg q < n` is `T p - μ p` for some `p` with `deg p < n`. -/
theorem exists_apply_sub_smul_eq (hT : IsTriangularOperator T) {μ : K} {n : ℕ}
    (hμ : ∀ j < n, diagEntry T j ≠ μ) {q : K[X]} (hq : q.degree < n) :
    ∃ p : K[X], p.degree < n ∧ T p - μ • p = q := by
  induction n generalizing q with
  | zero => exact ⟨0, by simp, by simp [eq_zero_of_degree_lt_zero hq]⟩
  | succ n ih =>
    have hne : diagEntry T n - μ ≠ 0 := sub_ne_zero.2 (hμ n (by lia))
    obtain ⟨c, hc⟩ : ∃ c : K, c = q.coeff n / (diagEntry T n - μ) := ⟨_, rfl⟩
    have hcX : (C c * X ^ n).degree < ↑(n + 1) :=
      degree_lt_succ_of_natDegree_le (natDegree_C_mul_X_pow_le c n)
    have hr : (q - (T (C c * X ^ n) - μ • (C c * X ^ n))).degree < ↑(n + 1) :=
      (degree_sub_le _ _).trans_lt (max_lt hq ((degree_sub_le _ _).trans_lt
        (max_lt (hT.degree_apply_lt hcX) ((degree_smul_le _ _).trans_lt hcX))))
    have hcoeff : (q - (T (C c * X ^ n) - μ • (C c * X ^ n))).coeff n = 0 := by
      have hc' : (diagEntry T n - μ) * c = q.coeff n := by rw [hc]; field_simp
      rw [coeff_sub, coeff_sub, hT.coeff_apply_of_degree_lt_succ hcX,
        AddMonoidAlgebra.coeff_smul_apply, coeff_C_mul, coeff_X_pow_self, mul_one, smul_eq_mul]
      linear_combination -hc'
    obtain ⟨p, hp, hpq⟩ := ih (fun j hj => hμ j (by lia))
      (degree_lt_of_degree_lt_succ_of_coeff hr hcoeff)
    refine ⟨C c * X ^ n + p, (degree_add_le _ _).trans_lt
      (max_lt hcX (degree_lt_succ_of_degree_lt hp)), ?_⟩
    rw [map_add, smul_add]
    linear_combination hpq

/-- **Triangular eigenpolynomial, existence.** If `λ_j ≠ λ_n` for all `j < n`, then `T` has a
monic eigenpolynomial of degree `n` for the eigenvalue `λ_n`. -/
theorem exists_monic_eigenpolynomial (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) :
    ∃ E : K[X], E.Monic ∧ E.natDegree = n ∧ T E = diagEntry T n • E := by
  have hXn : (X ^ n : K[X]).degree < ↑(n + 1) :=
    degree_lt_succ_of_natDegree_le (natDegree_X_pow_le n)
  have hq : (T (X ^ n) - diagEntry T n • X ^ n).degree < (n : WithBot ℕ) := by
    refine degree_lt_of_degree_lt_succ_of_coeff ((degree_sub_le _ _).trans_lt
      (max_lt (hT.degree_apply_lt hXn) ((degree_smul_le _ _).trans_lt hXn))) ?_
    rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow_self, diagEntry, smul_eq_mul,
      mul_one, sub_self]
  obtain ⟨p, hp, hpq⟩ := hT.exists_apply_sub_smul_eq hdist hq
  refine ⟨X ^ n - p, monic_X_pow_sub hp, ?_, ?_⟩
  · refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  · rw [map_sub, smul_sub]
    linear_combination -hpq

/-- **Triangular eigenpolynomial, uniqueness.** If `λ_j ≠ λ_n` for all `j < n`, two monic
degree-`n` eigenpolynomials for `λ_n` coincide. -/
theorem eq_of_monic_eigenpolynomial (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) {E F : K[X]} (hE : E.Monic)
    (hEn : E.natDegree = n) (hTE : T E = diagEntry T n • E) (hF : F.Monic)
    (hFn : F.natDegree = n) (hTF : T F = diagEntry T n • F) : E = F := by
  have hdeg : (E - F).degree < (n : WithBot ℕ) := by
    refine degree_lt_of_degree_lt_succ_of_coeff ((degree_sub_le _ _).trans_lt (max_lt
      (degree_lt_succ_of_natDegree_le hEn.le) (degree_lt_succ_of_natDegree_le hFn.le))) ?_
    rw [coeff_sub, ← hEn, hE.coeff_natDegree, hEn, ← hFn, hF.coeff_natDegree, sub_self]
  exact sub_eq_zero.1 (hT.eq_zero_of_apply_eq_smul hdist hdeg (by rw [map_sub, hTE, hTF, smul_sub]))

/-- **Triangular eigenpolynomial.** If `λ_j ≠ λ_n` for all `j < n`, then `T` has a unique
monic eigenpolynomial of degree `n` for the eigenvalue `λ_n`. -/
theorem existsUnique_monic_eigenpolynomial (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) :
    ∃! E : K[X], E.Monic ∧ E.natDegree = n ∧ T E = diagEntry T n • E := by
  obtain ⟨E, hE⟩ := hT.exists_monic_eigenpolynomial hdist
  exact ⟨E, hE, fun F hF =>
    hT.eq_of_monic_eigenpolynomial hdist hF.1 hF.2.1 hF.2.2 hE.1 hE.2.1 hE.2.2⟩

end IsTriangularOperator

open Classical in
/-- The monic degree-`n` eigenpolynomial `E_n` of `T` for the eigenvalue `λ_n = diagEntry T n`,
when one exists (it is unique when `λ_j ≠ λ_n` for `j < n`); `0` otherwise. -/
def triangularEigenpoly (T : K[X] →ₗ[K] K[X]) (n : ℕ) : K[X] :=
  if h : ∃ E : K[X], E.Monic ∧ E.natDegree = n ∧ T E = diagEntry T n • E then h.choose else 0

namespace IsTriangularOperator

variable {T : K[X] →ₗ[K] K[X]}

private theorem triangularEigenpoly_spec (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) :
    (triangularEigenpoly T n).Monic ∧ (triangularEigenpoly T n).natDegree = n ∧
      T (triangularEigenpoly T n) = diagEntry T n • triangularEigenpoly T n := by
  unfold triangularEigenpoly
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (hT.exists_monic_eigenpolynomial hdist) h

/-- `E_n` is monic. -/
theorem monic_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) : (triangularEigenpoly T n).Monic :=
  (hT.triangularEigenpoly_spec hdist).1

/-- `E_n` has degree `n`. -/
theorem natDegree_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) : (triangularEigenpoly T n).natDegree = n :=
  (hT.triangularEigenpoly_spec hdist).2.1

/-- `E_n` is an eigenpolynomial of `T` for `λ_n`. -/
theorem apply_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) :
    T (triangularEigenpoly T n) = diagEntry T n • triangularEigenpoly T n :=
  (hT.triangularEigenpoly_spec hdist).2.2

/-- Every monic degree-`n` eigenpolynomial for `λ_n` is `E_n`. -/
theorem eq_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) {E : K[X]} (hE : E.Monic)
    (hEn : E.natDegree = n) (hTE : T E = diagEntry T n • E) : E = triangularEigenpoly T n :=
  hT.eq_of_monic_eigenpolynomial hdist hE hEn hTE (hT.monic_triangularEigenpoly hdist)
    (hT.natDegree_triangularEigenpoly hdist) (hT.apply_triangularEigenpoly hdist)

/-- **Exact coefficient recursion.** Every degree-`n` eigenpolynomial `E` for `λ_n`
satisfies `(λ_n - λ_j) e_j = ∑_{j < r ≤ n} a_{j,r} e_r`, where `a_{j,r} = [X ^ j] T (X ^ r)`. -/
theorem sub_mul_coeff_eq_sum (hT : IsTriangularOperator T) {n : ℕ} {E : K[X]}
    (hEn : E.natDegree ≤ n) (hTE : T E = diagEntry T n • E) (j : ℕ) :
    (diagEntry T n - diagEntry T j) * E.coeff j =
      ∑ r ∈ Finset.Ioc j n, (T (X ^ r)).coeff j * E.coeff r := by
  rcases lt_or_ge n j with hnj | hjn
  · rw [coeff_eq_zero_of_natDegree_lt (hEn.trans_lt hnj), Finset.Ioc_eq_empty (by lia)]
    simp
  have hE : E.degree < ↑(n + 1) := degree_lt_succ_of_natDegree_le hEn
  have h := coeff_linearMap_apply_eq_sum T hE j
  rw [hTE, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) (by lia : j ≤ n + 1),
    Finset.sum_eq_zero (fun i hi => by
      rw [hT.coeff_apply_X_pow_of_lt (Finset.mem_Ico.1 hi).2, mul_zero]),
    zero_add, Finset.sum_eq_sum_Ico_succ_bot (by lia : j < n + 1),
    Finset.Ico_add_one_add_one_eq_Ioc] at h
  have hdj : (T (X ^ j)).coeff j = diagEntry T j := rfl
  rw [hdj] at h
  rw [Finset.sum_congr rfl fun r _ => mul_comm _ _]
  linear_combination h

/-- **Exact coefficient formula** for `E_n`:
`e_j = (∑_{j < r ≤ n} a_{j,r} e_r) / (λ_n - λ_j)` for `j < n`. -/
theorem coeff_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hdist : ∀ j < n, diagEntry T j ≠ diagEntry T n) {j : ℕ} (hj : j < n) :
    (triangularEigenpoly T n).coeff j =
      (∑ r ∈ Finset.Ioc j n, (T (X ^ r)).coeff j * (triangularEigenpoly T n).coeff r) /
        (diagEntry T n - diagEntry T j) := by
  rw [← hT.sub_mul_coeff_eq_sum (hT.natDegree_triangularEigenpoly hdist).le
    (hT.apply_triangularEigenpoly hdist) j,
    mul_div_cancel_left₀ _ (sub_ne_zero.2 (hdist j hj).symm)]

end IsTriangularOperator

end Algebra

/-! ### Coefficientwise convergence of normalized iterates -/

/-- **Scalar contraction.** If `a (k + 1) = μ a k + b k` with `|μ| < 1` and `b k → 0`, then
`a k → 0`. -/
theorem tendsto_zero_of_eq_mul_add {a b : ℕ → ℝ} {μ : ℝ} (hμ : |μ| < 1)
    (hab : ∀ k, a (k + 1) = μ * a k + b k) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  have h1 : 0 < 1 - |μ| := by linarith
  obtain ⟨K, hK⟩ := hb (ε * (1 - |μ|) / 2) (by positivity)
  have hbound : ∀ m, |a (K + m)| ≤ |μ| ^ m * |a K| + ε / 2 := by
    intro m
    induction m with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith
    | succ m ih =>
      have hbK := hK (K + m) (by lia)
      rw [Real.dist_eq, sub_zero] at hbK
      rw [← add_assoc, hab, pow_succ]
      calc |μ * a (K + m) + b (K + m)| ≤ |μ * a (K + m)| + |b (K + m)| := abs_add_le _ _
        _ = |μ| * |a (K + m)| + |b (K + m)| := by rw [abs_mul]
        _ ≤ |μ| * (|μ| ^ m * |a K| + ε / 2) + ε * (1 - |μ|) / 2 := by
          gcongr
        _ = |μ| ^ m * |μ| * |a K| + ε / 2 := by ring
  have hpow : Tendsto (fun m => |μ| ^ m * |a K|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg μ) hμ).mul_const |a K|
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hpow) (ε / 2) (by positivity)
  refine ⟨K + M, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm := hM (M + m) (by lia)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  rw [Real.dist_eq, sub_zero, add_assoc]
  linarith [hbound (M + m)]

namespace IsTriangularOperator

variable {T : ℝ[X] →ₗ[ℝ] ℝ[X]}

/-- **Triangular contraction.** If all diagonal entries `λ_j`, `j < n`, of a triangular
operator `S` have absolute value `< 1`, then `S ^ k g → 0` coefficientwise for `deg g < n`. -/
theorem tendsto_coeff_pow_apply_zero {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS : IsTriangularOperator S)
    {n : ℕ} (hdiag : ∀ j < n, |diagEntry S j| < 1) {g : ℝ[X]} (hg : g.degree < n) (j : ℕ) :
    Tendsto (fun k => ((S ^ k) g).coeff j) atTop (𝓝 0) := by
  suffices h : ∀ m j, n ≤ j + m → Tendsto (fun k => ((S ^ k) g).coeff j) atTop (𝓝 0) from
    h n j (by lia)
  intro m
  induction m with
  | zero =>
    intro j hj
    refine tendsto_const_nhds.congr fun k => ?_
    exact ((degree_lt_iff_coeff_zero _ _).1 (hS.degree_pow_apply_lt hg k) j (by lia)).symm
  | succ m ih =>
    intro j hj
    rcases le_or_gt n j with hnj | hjn
    · exact ih j (by lia)
    refine tendsto_zero_of_eq_mul_add (hdiag j hjn)
      (b := fun k => ∑ i ∈ (Finset.range n).erase j,
        ((S ^ k) g).coeff i * (S (X ^ i)).coeff j) (fun k => ?_) ?_
    · rw [pow_succ', mul_apply_eq_comp,
        coeff_linearMap_apply_eq_sum S (hS.degree_pow_apply_lt hg k),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hjn), diagEntry]
      ring
    · have h : ∀ i ∈ (Finset.range n).erase j, Tendsto
          (fun k => ((S ^ k) g).coeff i * (S (X ^ i)).coeff j) atTop (𝓝 0) := by
        intro i hi
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hij | hij
        · simp [hS.coeff_apply_X_pow_of_lt hij]
        · simpa using (ih i (by lia)).mul_const ((S (X ^ i)).coeff j)
      simpa using tendsto_finsetSum _ h

private theorem isTriangularOperator_smul (hT : IsTriangularOperator T) (c : ℝ) :
    IsTriangularOperator (c • T) :=
  fun n => (natDegree_smul_le c _).trans (hT n)

private theorem diagEntry_smul (c : ℝ) (j : ℕ) : diagEntry (c • T) j = c * diagEntry T j := by
  simp [diagEntry]

/-- **Coefficientwise convergence of normalized iterates.** Let `T` be triangular with
`λ_n ≠ 0` strictly dominating `|λ_j|` for `j < n`, and let `E` be a monic degree-`n`
eigenpolynomial for `λ_n`.  For every `f` of degree at most `n`,
`λ_n ^ (-k) T ^ k f → [X ^ n] f • E` coefficientwise. -/
theorem tendsto_coeff_pow_apply (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) (hdom : ∀ j < n, |diagEntry T j| < |diagEntry T n|)
    {E : ℝ[X]} (hE : E.Monic) (hEn : E.natDegree = n) (hTE : T E = diagEntry T n • E)
    {f : ℝ[X]} (hf : f.degree < ↑(n + 1)) (j : ℕ) :
    Tendsto (fun k => (diagEntry T n ^ k)⁻¹ * ((T ^ k) f).coeff j) atTop
      (𝓝 (f.coeff n * E.coeff j)) := by
  set S : ℝ[X] →ₗ[ℝ] ℝ[X] := (diagEntry T n)⁻¹ • T with hSdef
  have hS : IsTriangularOperator S := isTriangularOperator_smul hT _
  have hdiag : ∀ j < n, |diagEntry S j| < 1 := by
    intro j hj
    rw [hSdef, diagEntry_smul, abs_mul, abs_inv, inv_mul_lt_one₀ (abs_pos.2 hlam)]
    exact hdom j hj
  have hSE : S E = E := by
    rw [hSdef, LinearMap.smul_apply, hTE, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hSkE : ∀ k, (S ^ k) E = E := fun k => by
    rw [pow_apply_eq_iterate]
    exact Function.iterate_fixed hSE k
  have hg : (f - C (f.coeff n) * E).degree < (n : WithBot ℕ) := by
    refine degree_lt_of_degree_lt_succ_of_coeff ((degree_sub_le _ _).trans_lt
      (max_lt hf (degree_lt_succ_of_natDegree_le ((natDegree_C_mul_le _ _).trans hEn.le)))) ?_
    rw [coeff_sub, coeff_C_mul, ← hEn, hE.coeff_natDegree, mul_one, sub_self]
  have hSk : ∀ k, (diagEntry T n ^ k)⁻¹ * ((T ^ k) f).coeff j =
      f.coeff n * E.coeff j + ((S ^ k) (f - C (f.coeff n) * E)).coeff j := by
    intro k
    rw [map_sub, C_mul', map_smul, hSkE, coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, hSdef, smul_pow, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, inv_pow]
    ring
  simp_rw [hSk]
  simpa using tendsto_const_nhds.add (hS.tendsto_coeff_pow_apply_zero hdiag hg j)

/-- **Convergence to the eigenpolynomial.** Under the dominance hypotheses of
`tendsto_coeff_pow_apply`, for every monic `f` of degree `n` the normalized iterates
`λ_n ^ (-k) T ^ k f` converge coefficientwise to `E_n`. -/
theorem tendsto_coeff_pow_apply_eigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) (hdom : ∀ j < n, |diagEntry T j| < |diagEntry T n|)
    {f : ℝ[X]} (hf : f.Monic) (hfn : f.natDegree = n) (j : ℕ) :
    Tendsto (fun k => (diagEntry T n ^ k)⁻¹ * ((T ^ k) f).coeff j) atTop
      (𝓝 ((triangularEigenpoly T n).coeff j)) := by
  have hne : ∀ j < n, diagEntry T j ≠ diagEntry T n := fun j hj h =>
    (hdom j hj).ne (by rw [h])
  have hf' : f.degree < ↑(n + 1) := degree_lt_succ_of_natDegree_le hfn.le
  simpa [← hfn, hf.coeff_natDegree] using hT.tendsto_coeff_pow_apply hlam hdom
    (hT.monic_triangularEigenpoly hne) (hT.natDegree_triangularEigenpoly hne)
    (hT.apply_triangularEigenpoly hne) hf' j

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

/-- **Closed root domains pass to the eigenpolynomial.** Let `T` be triangular with
`λ_n ≠ 0` strictly dominating `|λ_j|` for `j < n`, and suppose `T` sends polynomials of degree
at most `n` rooted in the closed set `I` to `0` or to polynomials rooted in `I`.  If `I` is
nonempty, then the monic eigenpolynomial `E_n` is rooted in `I`. -/
theorem isRealRootedIn_triangularEigenpoly (hT : IsTriangularOperator T) {n : ℕ}
    (hlam : diagEntry T n ≠ 0) (hdom : ∀ j < n, |diagEntry T j| < |diagEntry T n|)
    {I : Set ℝ} (hI : IsClosed I) {r : ℝ} (hr : r ∈ I) (hmaps : MapsRealRootedIn T n I I) :
    IsRealRootedIn I (triangularEigenpoly T n) := by
  have hne : ∀ j < n, diagEntry T j ≠ diagEntry T n := fun j hj h =>
    (hdom j hj).ne (by rw [h])
  set f : ℝ[X] := (X - C r) ^ n with hfdef
  have hfm : f.Monic := (monic_X_sub_C r).pow n
  have hfn : f.natDegree = n := by simp [hfdef]
  have hf' : f.degree < ↑(n + 1) := degree_lt_succ_of_natDegree_le hfn.le
  have hdegk : ∀ k, ((T ^ k) f).natDegree ≤ n := fun k =>
    natDegree_le_of_degree_lt_succ (hT.degree_pow_apply_lt hf' k)
  have hroot : ∀ k, IsRealRootedIn I ((T ^ k) f) := by
    intro k
    induction k with
    | zero => simpa [hfdef] using (IsRealRootedIn.X_sub_C hr).pow n
    | succ k ih =>
      have hne0 : (T ^ (k + 1)) f ≠ 0 := by
        intro h0
        have h := hT.coeff_pow_apply_of_degree_lt_succ hf' (k + 1)
        have hf1 : f.coeff n = 1 := by rw [← hfn]; exact hfm.coeff_natDegree
        rw [h0, coeff_zero, hf1, mul_one] at h
        exact pow_ne_zero _ hlam h.symm
      have hk := hmaps _ (hdegk k) ih
      rw [pow_succ', mul_apply_eq_comp] at hne0 ⊢
      exact hk.resolve_left hne0
  have hEm := hT.monic_triangularEigenpoly hne
  refine IsRealRootedIn.of_tendsto_eval hI hEm.ne_zero
    (p := fun k => C (diagEntry T n ^ k)⁻¹ * (T ^ k) f) (N := n)
    (fun k => natDegree_C_mul_le _ _ |>.trans (hdegk k))
    (fun k => (IsRealRootedIn.C_mul_iff (inv_ne_zero (pow_ne_zero _ hlam))).2 (hroot k)) ?_
  refine tendsto_eval_map_of_tendsto_coeff
    (fun k => natDegree_C_mul_le _ _ |>.trans (hdegk k))
    (hT.natDegree_triangularEigenpoly hne).le (fun i => ?_)
  simpa only [coeff_C_mul] using hT.tendsto_coeff_pow_apply_eigenpoly hlam hdom hfm hfn i

end IsTriangularOperator

/-! ### Constructive output scaling -/

/-- The scaling bound `B_n = (a_{n-1,n} + n λ_{n-1}) / λ_n` of issue #2357, where
`a_{n-1,n} = [X ^ (n - 1)] T (X ^ n)`. -/
def scalingBound (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) : ℝ :=
  ((T (X ^ n)).coeff (n - 1) + n * diagEntry T (n - 1)) / diagEntry T n

/-- The output-dilated operator `U f (x) = (T f) (c x)`. -/
def dilateOutput (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (c : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (aeval (C c * X)).toLinearMap ∘ₗ T

/-- `dilateOutput T c p = (T p).comp (c X)`. -/
theorem dilateOutput_apply (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (c : ℝ) (p : ℝ[X]) :
    dilateOutput T c p = (T p).comp (C c * X) := by
  simp [dilateOutput, comp_eq_aeval]

/-- The diagonal entries of `U f (x) = (T f) (c x)` are `c ^ n λ_n`. -/
theorem diagEntry_dilateOutput (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (c : ℝ) (n : ℕ) :
    diagEntry (dilateOutput T c) n = c ^ n * diagEntry T n := by
  rw [diagEntry, dilateOutput_apply, comp_C_mul_X_coeff, diagEntry, mul_comm]

private theorem isRealRootedIn_neg_iff {S : Set ℝ} {q : ℝ[X]} :
    IsRealRootedIn S (-q) ↔ IsRealRootedIn S q := by
  rw [show -q = C (-1) * q by simp]
  exact IsRealRootedIn.C_mul_iff (by norm_num)

private theorem isRealRootedIn_X_pow (n : ℕ) : IsRealRootedIn (Set.Icc (-1) 0) (X ^ n : ℝ[X]) := by
  simpa using (IsRealRootedIn.X_sub_C (S := Set.Icc (-1 : ℝ) 0) (r := 0) (by norm_num)).pow n

/-- **Constructive scaling: strictly increasing eigenvalues.** Under the hypotheses of
`isRealRootedIn_Icc_apply`, if `β < c` then the diagonal entries `μ_n = c ^ n λ_n` of
`U f (x) = (T f) (c x)` increase strictly for `n ≤ N`; this uses `a_{n-1,n} ≥ 0` (since
`T (X ^ n)` is PF), whence `λ_{n-1} / λ_n ≤ B_n`. -/
theorem diagEntry_dilateOutput_lt_succ {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {N : ℕ}
    (hpos : ∀ n ≤ N, 0 < diagEntry T n)
    (hPF : ∀ p : ℝ[X], p.natDegree ≤ N → HasPosLeadingCoeff p →
      IsRealRootedIn (Set.Icc (-1) 0) p → IsPFPolynomial (T p))
    {β : ℝ} (hβ : ∀ n, 1 ≤ n → n ≤ N → scalingBound T n ≤ β) {c : ℝ} (hc0 : 0 < c)
    (hc : β < c) {k : ℕ} (hk : k + 1 ≤ N) :
    diagEntry (dilateOutput T c) k < diagEntry (dilateOutput T c) (k + 1) := by
  have ha : 0 ≤ (T (X ^ (k + 1))).coeff k :=
    (hPF _ ((natDegree_X_pow_le _).trans hk) (by simp [HasPosLeadingCoeff])
      (isRealRootedIn_X_pow _)).hasNonnegCoeffs k
  have hB := hβ (k + 1) (by lia) hk
  rw [scalingBound, Nat.add_sub_cancel, div_le_iff₀ (hpos _ hk)] at hB
  have hk0 : 0 ≤ diagEntry T k := (hpos k (by lia)).le
  have hlt : diagEntry T k < c * diagEntry T (k + 1) := by
    have : diagEntry T k ≤ β * diagEntry T (k + 1) := by
      push_cast at hB
      nlinarith
    nlinarith [hpos _ hk]
  rw [diagEntry_dilateOutput, diagEntry_dilateOutput, pow_succ]
  nlinarith [mul_pos (sub_pos.2 hlt) (pow_pos hc0 k)]

namespace IsTriangularOperator

variable {T : ℝ[X] →ₗ[ℝ] ℝ[X]}

/-- Output dilation keeps an operator triangular. -/
theorem dilateOutput (hT : IsTriangularOperator T) (c : ℝ) :
    IsTriangularOperator (dilateOutput T c) := fun n =>
  natDegree_le_iff_coeff_eq_zero.2 fun m hm => by
    rw [dilateOutput_apply, comp_C_mul_X_coeff, hT.coeff_apply_X_pow_of_lt hm, zero_mul]

/-- The second-highest coefficient of `T p` for `deg p ≤ k + 1`:
`[X ^ k] T p = λ_k [X ^ k] p + a_{k,k+1} [X ^ (k + 1)] p`. -/
theorem coeff_apply_of_degree_lt_add_two (hT : IsTriangularOperator T) {p : ℝ[X]} {k : ℕ}
    (hp : p.degree < ↑(k + 1 + 1)) :
    (T p).coeff k = diagEntry T k * p.coeff k + (T (X ^ (k + 1))).coeff k * p.coeff (k + 1) := by
  rw [coeff_linearMap_apply_eq_sum T hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero, diagEntry]
  · ring
  · intro i hi
    rw [hT.coeff_apply_X_pow_of_lt (Finset.mem_range.1 hi), mul_zero]

/-- **Output root window.** Suppose `λ_n > 0` for `n ≤ N` and `T` sends every
positive-leading polynomial of degree at most `N` rooted in `[-1, 0]` to a Pólya-frequency
polynomial.  If `B_n ≤ β` for `1 ≤ n ≤ N`, then such inputs are sent to polynomials rooted in
`[-β, 0]`: the sum of the output root magnitudes is
`(a_{m-1,m} + λ_{m-1} b_{m-1}) / λ_m ≤ B_m`, where `b_{m-1} ∈ [0, m]` is the next coefficient
of the monic input. -/
theorem isRealRootedIn_Icc_apply (hT : IsTriangularOperator T) {N : ℕ}
    (hpos : ∀ n ≤ N, 0 < diagEntry T n)
    (hPF : ∀ p : ℝ[X], p.natDegree ≤ N → HasPosLeadingCoeff p →
      IsRealRootedIn (Set.Icc (-1) 0) p → IsPFPolynomial (T p))
    {β : ℝ} (hβ : ∀ n, 1 ≤ n → n ≤ N → scalingBound T n ≤ β) {p : ℝ[X]}
    (hpN : p.natDegree ≤ N) (hlead : HasPosLeadingCoeff p)
    (hp : IsRealRootedIn (Set.Icc (-1) 0) p) : IsRealRootedIn (Set.Icc (-β) 0) (T p) := by
  have hpf := hPF p hpN hlead hp
  have hp' : p.degree < ↑(p.natDegree + 1) := degree_lt_succ_of_natDegree_le le_rfl
  have hqm : (T p).coeff p.natDegree = diagEntry T p.natDegree * p.leadingCoeff :=
    hT.coeff_apply_of_degree_lt_succ hp'
  have hqlead : 0 < (T p).coeff p.natDegree := by
    rw [hqm]
    exact mul_pos (hpos _ hpN) hlead
  have hqdeg : (T p).natDegree = p.natDegree :=
    le_antisymm (natDegree_le_of_degree_lt_succ (hT.degree_apply_lt hp'))
      (le_natDegree_of_ne_zero hqlead.ne')
  have hq0 : T p ≠ 0 := fun h => by simp [h] at hqlead
  refine ⟨hq0, hpf.splits, fun ρ hρ => ⟨?_, hpf.roots_nonpos ρ hρ⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, p.natDegree = k + 1 := by
    refine ⟨p.natDegree - 1, ?_⟩
    have h1 := card_roots' (T p)
    have h2 : 0 < Multiset.card (T p).roots := Multiset.card_pos_iff_exists_mem.2 ⟨ρ, hρ⟩
    lia
  -- Vieta for the output and for the input.
  have hVq := hpf.splits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hqm' : (T p).coeff (k + 1) = diagEntry T (k + 1) * p.leadingCoeff := by
    rw [← hk]
    exact hqm
  rw [nextCoeff_of_natDegree_pos (by lia), leadingCoeff, hqdeg, hk, Nat.add_sub_cancel,
    hqm'] at hVq
  have hVp := hp.splits.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by lia), hk, Nat.add_sub_cancel] at hVp
  have hqk := hT.coeff_apply_of_degree_lt_add_two (p := p) (k := k)
    (degree_lt_succ_of_natDegree_le hk.le)
  have hℓ : p.coeff (k + 1) = p.leadingCoeff := by rw [leadingCoeff, hk]
  rw [hℓ] at hqk
  -- Output roots: `ρ ≥ ∑ roots`, since all roots are nonpositive.
  have hρsum : (T p).roots.sum ≤ ρ := by
    rw [← Multiset.sum_erase hρ]
    have h : ((T p).roots.erase ρ).sum ≤ 0 := by
      simpa using Multiset.sum_le_card_nsmul _ 0 fun x hx =>
        hpf.roots_nonpos x (Multiset.mem_of_mem_erase hx)
    linarith
  -- Input roots in `[-1, 0]`: `∑ roots ≥ -(k + 1)`.
  have hpsum : -((k : ℝ) + 1) ≤ p.roots.sum := by
    have h := Multiset.card_nsmul_le_sum (s := p.roots) (a := (-1 : ℝ)) fun x hx =>
      (hp.mem_of_mem_roots hx).1
    rw [← hp.splits.natDegree_eq_card_roots, hk] at h
    simpa using h
  have hB := hβ (k + 1) (by lia) (hk ▸ hpN)
  rw [scalingBound, Nat.add_sub_cancel, div_le_iff₀ (hpos _ (hk ▸ hpN))] at hB
  have hk0 : 0 ≤ diagEntry T k := (hpos k (by lia)).le
  have hl0 : 0 < diagEntry T (k + 1) * p.leadingCoeff := mul_pos (hpos _ (hk ▸ hpN)) hlead
  have key : (ρ + β) * (diagEntry T (k + 1) * p.leadingCoeff) =
      (ρ - (T p).roots.sum) * (diagEntry T (k + 1) * p.leadingCoeff) +
      (((k : ℝ) + 1) + p.roots.sum) * (diagEntry T k * p.leadingCoeff) +
      (β * diagEntry T (k + 1) - ((T (X ^ (k + 1))).coeff k +
        ((k + 1 : ℕ) : ℝ) * diagEntry T k)) * p.leadingCoeff := by
    push_cast
    linear_combination hVq - hqk - diagEntry T k * hVp
  have hnn : 0 ≤ (ρ + β) * (diagEntry T (k + 1) * p.leadingCoeff) := by
    rw [key]
    have h1 := mul_nonneg (sub_nonneg.2 hρsum) hl0.le
    have h2 := mul_nonneg (by linarith : 0 ≤ ((k : ℝ) + 1) + p.roots.sum)
      (mul_nonneg hk0 hlead.le)
    have h3 := mul_nonneg (sub_nonneg.2 hB) (le_of_lt hlead)
    linarith
  have := (mul_nonneg_iff_of_pos_right hl0).1 hnn
  linarith

/-- **Constructive scaling preserves the root window.** Under the hypotheses of
`isRealRootedIn_Icc_apply` and `0 < c`, the dilated operator `U f (x) = (T f) (c x)` sends
polynomials of degree at most `N` rooted in `[-1, 0]` to polynomials rooted in
`[-β / c, 0]`. -/
theorem mapsRealRootedIn_dilateOutput (hT : IsTriangularOperator T) {N : ℕ}
    (hpos : ∀ n ≤ N, 0 < diagEntry T n)
    (hPF : ∀ p : ℝ[X], p.natDegree ≤ N → HasPosLeadingCoeff p →
      IsRealRootedIn (Set.Icc (-1) 0) p → IsPFPolynomial (T p))
    {β : ℝ} (hβ : ∀ n, 1 ≤ n → n ≤ N → scalingBound T n ≤ β) {c : ℝ} (hc : 0 < c) :
    MapsRealRootedIn (RealRooted.dilateOutput T c) N (Set.Icc (-1) 0) (Set.Icc (-β / c) 0) := by
  intro p hpN hp
  right
  have hT' : IsRealRootedIn (Set.Icc (-β) 0) (T p) := by
    rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.2 hp.ne_zero) with hneg | hpos'
    · have h := hT.isRealRootedIn_Icc_apply hpos hPF hβ (p := -p) (by rwa [natDegree_neg])
        (by simpa [HasPosLeadingCoeff] using hneg) (isRealRootedIn_neg_iff.2 hp)
      rwa [map_neg, isRealRootedIn_neg_iff] at h
    · exact hT.isRealRootedIn_Icc_apply hpos hPF hβ hpN hpos' hp
  rw [dilateOutput_apply]
  simpa using hT'.comp_C_mul_X_add_C_Icc_of_pos 0 hc

/-- **Constructive scaling theorem.** Suppose `λ_n > 0` for `n ≤ N` and `T` sends every
positive-leading polynomial of degree at most `N` rooted in `[-1, 0]` to a Pólya-frequency
polynomial.  Let `0 ≤ β` bound `B_n = (a_{n-1,n} + n λ_{n-1}) / λ_n` for `1 ≤ n ≤ N`, and let
`c > β`.  Then for every `n ≤ N` the operator `U f (x) = (T f) (c x)` has a unique monic
degree-`n` eigenpolynomial `E_n` for its eigenvalue `c ^ n λ_n` (these eigenvalues increase
strictly), and `E_n` is rooted in `[-β / c, 0] ⊆ [-1, 0]`. -/
theorem triangularEigenpoly_dilateOutput_spec (hT : IsTriangularOperator T)
    {N : ℕ} (hpos : ∀ n ≤ N, 0 < diagEntry T n)
    (hPF : ∀ p : ℝ[X], p.natDegree ≤ N → HasPosLeadingCoeff p →
      IsRealRootedIn (Set.Icc (-1) 0) p → IsPFPolynomial (T p))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ n, 1 ≤ n → n ≤ N → scalingBound T n ≤ β) {c : ℝ}
    (hc : β < c) {n : ℕ} (hn : n ≤ N) :
    (∀ j < n, diagEntry (RealRooted.dilateOutput T c) j <
      diagEntry (RealRooted.dilateOutput T c) n) ∧
    (triangularEigenpoly (RealRooted.dilateOutput T c) n).Monic ∧
    (triangularEigenpoly (RealRooted.dilateOutput T c) n).natDegree = n ∧
    RealRooted.dilateOutput T c (triangularEigenpoly (RealRooted.dilateOutput T c) n) =
      (c ^ n * diagEntry T n) • triangularEigenpoly (RealRooted.dilateOutput T c) n ∧
    IsRealRootedIn (Set.Icc (-β / c) 0)
      (triangularEigenpoly (RealRooted.dilateOutput T c) n) := by
  have hc0 : 0 < c := hβ0.trans_lt hc
  have hU := hT.dilateOutput c
  have hmono : ∀ m ≤ N, ∀ j < m, diagEntry (RealRooted.dilateOutput T c) j <
      diagEntry (RealRooted.dilateOutput T c) m := by
    intro m
    induction m with
    | zero => intro _ j hj; lia
    | succ m ih =>
      intro hm j hj
      have hstep := diagEntry_dilateOutput_lt_succ hpos hPF hβ hc0 hc hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (ih (by lia) j hj).trans hstep
      · exact hstep
  have hUpos : 0 < diagEntry (RealRooted.dilateOutput T c) n := by
    rw [diagEntry_dilateOutput]
    exact mul_pos (pow_pos hc0 n) (hpos n hn)
  have hdom : ∀ j < n, |diagEntry (RealRooted.dilateOutput T c) j| <
      |diagEntry (RealRooted.dilateOutput T c) n| := by
    intro j hj
    have hjpos : 0 < diagEntry (RealRooted.dilateOutput T c) j := by
      rw [diagEntry_dilateOutput]
      exact mul_pos (pow_pos hc0 j) (hpos j (by lia))
    rw [abs_of_pos hjpos, abs_of_pos hUpos]
    exact hmono n hn j hj
  have hdist : ∀ j < n, diagEntry (RealRooted.dilateOutput T c) j ≠
      diagEntry (RealRooted.dilateOutput T c) n := fun j hj => (hmono n hn j hj).ne
  have hβc : β / c ≤ 1 := (div_le_one hc0).2 hc.le
  have hsub : Set.Icc (-β / c) 0 ⊆ Set.Icc (-1) 0 := Set.Icc_subset_Icc (by
    rw [neg_div]
    linarith) le_rfl
  refine ⟨hmono n hn, hU.monic_triangularEigenpoly hdist, hU.natDegree_triangularEigenpoly hdist,
    by rw [hU.apply_triangularEigenpoly hdist, diagEntry_dilateOutput], ?_⟩
  refine hU.isRealRootedIn_triangularEigenpoly hUpos.ne' hdom isClosed_Icc (r := 0)
    ⟨by rw [neg_div, neg_nonpos]; positivity, le_rfl⟩ ?_
  exact ((hT.mapsRealRootedIn_dilateOutput hpos hPF hβ hc0).of_le hn).mono_left hsub

end IsTriangularOperator

/-! ### Unitriangular rigidity -/

private theorem abs_coeff_linearMap_apply_le (V : ℝ[X] →ₗ[ℝ] ℝ[X]) {n : ℕ} {M : ℝ}
    {g : ℝ[X]} (hg : g.degree < ↑(n + 1)) (hM : ∀ i, |g.coeff i| ≤ M) (j : ℕ) :
    |(V g).coeff j| ≤ ∑ i ∈ Finset.range (n + 1), M * |(V (X ^ i)).coeff j| := by
  rw [coeff_linearMap_apply_eq_sum V hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM i) (abs_nonneg _)

private theorem eq_zero_of_forall_abs_nsmul_le {x B : ℝ} (h : ∀ k : ℕ, |(k : ℝ) * x| ≤ B) :
    x = 0 := by
  by_contra hx
  have hx' : 0 < |x| := abs_pos.2 hx
  obtain ⟨k, hk⟩ := exists_nat_gt (B / |x|)
  have h1 := h k
  rw [abs_mul, Nat.abs_cast, ← le_div_iff₀ hx'] at h1
  linarith

namespace IsTriangularOperator

variable {T : ℝ[X] →ₗ[ℝ] ℝ[X]}

/-- **Bounded orbits of a unitriangular operator are fixed.** If `T` is triangular with
`λ_j = 1` for `j ≤ n`, and the coefficients of the iterates `T ^ k f` of some `f` of degree
at most `n` are bounded uniformly in `k`, then `T f = f`.  Writing `T = 1 + U` with `U`
nilpotent, take the last nonzero `U ^ (l + 1) f`; then `T ^ k (U ^ l f) = U ^ l f + k U ^ (l + 1) f`
grows linearly in `k`. -/
theorem apply_eq_self_of_bounded (hT : IsTriangularOperator T) {n : ℕ}
    (hdiag : ∀ j ≤ n, diagEntry T j = 1) {f : ℝ[X]} (hf : f.degree < ↑(n + 1)) {M : ℝ}
    (hM : ∀ k i, |((T ^ k) f).coeff i| ≤ M) : T f = f := by
  set U : Module.End ℝ ℝ[X] := T - 1 with hU
  have hTU : ∀ p, T p = p + U p := fun p => by simp [hU]
  have hUdeg : ∀ d ≤ n, ∀ p : ℝ[X], p.degree < ↑(d + 1) → (U p).degree < d := by
    intro d hd p hp
    refine degree_lt_of_degree_lt_succ_of_coeff ((degree_sub_le _ _).trans_lt
      (max_lt (hT.degree_apply_lt hp) (by simpa using hp))) ?_
    rw [hU, LinearMap.sub_apply, coeff_sub, hT.coeff_apply_of_degree_lt_succ hp, hdiag d hd,
      one_mul]
    simp
  have hUpow : ∀ i ≤ n + 1, ((U ^ i) f).degree < ↑(n + 1 - i) := by
    intro i hi
    induction i with
    | zero => simpa using hf
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, show n + 1 - (i + 1) = n - i by lia]
      exact hUdeg (n - i) (by lia) _
        (by rw [show n - i + 1 = n + 1 - i by lia]; exact ih (by lia))
  have hex : ∃ i, (U ^ (i + 1)) f = 0 :=
    ⟨n, eq_zero_of_degree_lt_zero (by simpa using hUpow (n + 1) le_rfl)⟩
  classical
  by_contra hne
  have hm : (U ^ (Nat.find hex + 1)) f = 0 := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, zero_add, pow_one, hU, LinearMap.sub_apply, sub_eq_zero] at hm
    exact hne (by simpa using hm)
  obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := ⟨Nat.find hex - 1, by lia⟩
  have hUl : (U ^ (l + 1)) f ≠ 0 := Nat.find_min hex (by lia : l < Nat.find hex)
  have hUh : U ((U ^ l) f) = (U ^ (l + 1)) f := by rw [pow_succ', mul_apply_eq_comp]
  have hUUh : U ((U ^ (l + 1)) f) = 0 := by rw [← mul_apply_eq_comp, ← pow_succ', ← hl, hm]
  have hTk : ∀ k : ℕ, (T ^ k) ((U ^ l) f) = (U ^ l) f + (k : ℝ) • (U ^ (l + 1)) f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hTU, hTU ((U ^ (l + 1)) f), hUh,
        hUUh, add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  have hcomm : Commute T U := (Commute.refl T).sub_right (Commute.one_right T)
  have hfk : ∀ k, (T ^ k) ((U ^ l) f) = (U ^ l) ((T ^ k) f) := fun k => by
    rw [← mul_apply_eq_comp, (hcomm.pow_pow k l).eq, mul_apply_eq_comp]
  refine hUl ?_
  ext j
  refine Eq.trans ?_ (coeff_zero j).symm
  refine eq_zero_of_forall_abs_nsmul_le (B := ∑ i ∈ Finset.range (n + 1),
    M * |((U ^ l) (X ^ i)).coeff j| + |((U ^ l) f).coeff j|) fun k => ?_
  have h1 := abs_coeff_linearMap_apply_le (U ^ l) (hT.degree_pow_apply_lt hf k) (hM k) j
  rw [← hfk, hTk, coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h1
  have h2 : |(k : ℝ) * ((U ^ (l + 1)) f).coeff j| ≤
      |((U ^ l) f).coeff j + k * ((U ^ (l + 1)) f).coeff j| + |((U ^ l) f).coeff j| := by
    have h := abs_add_le (((U ^ l) f).coeff j + k * ((U ^ (l + 1)) f).coeff j)
      (-((U ^ l) f).coeff j)
    rwa [show ((U ^ l) f).coeff j + k * ((U ^ (l + 1)) f).coeff j + -((U ^ l) f).coeff j =
      k * ((U ^ (l + 1)) f).coeff j by ring, abs_neg] at h
  linarith

/-- **Unitriangular rigidity.** A triangular operator with `λ_j = 1` for `j ≤ n` which sends
polynomials of degree at most `n` rooted in a nonempty bounded set `S` to `0` or to
polynomials rooted in `S` is the identity on polynomials of degree at most `n`: the orbit of
`(X - r) ^ m`, `r ∈ S`, consists of monic `S`-rooted polynomials, hence is bounded. -/
theorem eq_self_of_mapsRealRootedIn_bounded (hT : IsTriangularOperator T) {n : ℕ}
    (hdiag : ∀ j ≤ n, diagEntry T j = 1) {S : Set ℝ} (hS : Bornology.IsBounded S) {r : ℝ}
    (hr : r ∈ S) (hmaps : MapsRealRootedIn T n S S) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    T p = p := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  have hfix : ∀ m ≤ n, T ((X - C r) ^ m) = (X - C r) ^ m := by
    intro m hm
    have hfm : ((X - C r) ^ m).Monic := (monic_X_sub_C r).pow m
    have hfn : ((X - C r) ^ m).natDegree = m := by simp
    have hf' : ((X - C r) ^ m).degree < ↑(m + 1) := degree_lt_succ_of_natDegree_le hfn.le
    have hf'' : ((X - C r) ^ m).degree < ↑(n + 1) :=
      degree_lt_succ_of_natDegree_le (hfn.le.trans hm)
    have hdegk : ∀ k, ((T ^ k) ((X - C r) ^ m)).natDegree ≤ m := fun k =>
      natDegree_le_of_degree_lt_succ (hT.degree_pow_apply_lt hf' k)
    have hf1 : ((X - C r) ^ m).coeff m = 1 := by
      have h := hfm.coeff_natDegree
      rwa [hfn] at h
    have hcoeffk : ∀ k, ((T ^ k) ((X - C r) ^ m)).coeff m = 1 := fun k => by
      rw [hT.coeff_pow_apply_of_degree_lt_succ hf' k, hdiag m hm, one_pow, one_mul, hf1]
    have hmonk : ∀ k, ((T ^ k) ((X - C r) ^ m)).Monic := fun k => by
      have hdk : ((T ^ k) ((X - C r) ^ m)).natDegree = m :=
        le_antisymm (hdegk k) (le_natDegree_of_ne_zero (by rw [hcoeffk k]; exact one_ne_zero))
      rw [Monic, leadingCoeff, hdk, hcoeffk k]
    have hroot : ∀ k, IsRealRootedIn S ((T ^ k) ((X - C r) ^ m)) := by
      intro k
      induction k with
      | zero => simpa using (IsRealRootedIn.X_sub_C hr).pow m
      | succ k ih =>
        have hk := hmaps _ ((hdegk k).trans hm) ih
        rw [pow_succ', mul_apply_eq_comp]
        exact hk.resolve_left (by
          rw [← mul_apply_eq_comp, ← pow_succ']
          exact (hmonk (k + 1)).ne_zero)
    refine hT.apply_eq_self_of_bounded hdiag hf''
      (M := max R 1 ^ n * n.choose (n / 2)) fun k i => ?_
    have h := coeff_bdd_of_roots_le (RingHom.id ℝ) (hmonk k) (by simpa using (hroot k).splits)
      ((hdegk k).trans hm) (B := R) (fun z hz => hR z ((hroot k).mem_of_mem_roots
        (by simpa using hz))) i
    simpa [Real.norm_eq_abs] using h
  conv_lhs => rw [← sum_taylor_eq p r]
  conv_rhs => rw [← sum_taylor_eq p r]
  simp only [Polynomial.sum, map_sum, C_mul', map_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hfix i ((le_natDegree_of_mem_supp i hi).trans ((natDegree_taylor p r).trans_le hp))]

end IsTriangularOperator

end RealRooted
