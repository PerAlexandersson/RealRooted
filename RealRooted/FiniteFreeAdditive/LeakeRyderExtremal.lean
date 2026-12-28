module

public import RealRooted.FiniteFreeAdditive
public import RealRooted.FiniteFreeAdditive.LeakeRyderLargestRoot
public import Mathlib.Topology.Instances.Real.Lemmas
import RealRooted.FiniteFreeAdditive.LeakeRyderContinuity
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.Linear
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Extremal tools for Leake--Ryder submodularity

This module collects the algebraic and topological tools for the extremal proof of
Leake--Ryder, *On the Further Structure of the Finite Free Convolutions*, arXiv:1811.06382v1,
Theorem 1.10 (RealRooted issue #2362).

* Convolution with `(X - C c) ^ n` is translation by `c`, and the largest root moves along.
* Differentiation commutes with finite-free additive convolution, and an input of degree at
  most `n - 1` lowers the ambient degree, at the cost of differentiating the other input.
* Monic split polynomials are parametrized by root vectors in `Fin n → ℝ`. Coefficients and
  largest roots are continuous in the root vector, and a continuous defect on a compact cube
  of root vectors which can always be strictly increased while positive is nonpositive.
* Pinching two roots of a root vector is recorded as product identities for
  `Function.update`.
-/

public section

open Polynomial Set

namespace RealRooted

/-! ### Translations and the trivial convolution unit -/

/-- Convolution with `X ^ n` is the identity on the degree-`n` box. -/
theorem finiteFreeAdditiveConvolution_X_pow_left (n : ℕ) {r : ℝ[X]} (hr : r.natDegree ≤ n) :
    finiteFreeAdditiveConvolution n (X ^ n) r = r := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative n (X ^ n) hr,
    Finset.sum_eq_single 0]
  · have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [hfac]
  · intro i hi hi0
    have hne : n - i ≠ n := by
      have := Finset.mem_range.mp hi
      lia
    simp [coeff_X_pow, hne]
  · simp

/-- Convolution with `(X - C c) ^ n` translates the degree-`n` box by `c`. -/
theorem finiteFreeAdditiveConvolution_X_sub_C_pow_left (n : ℕ) (c : ℝ) {r : ℝ[X]}
    (hr : r.natDegree ≤ n) :
    finiteFreeAdditiveConvolution n ((X - C c) ^ n) r = r.comp (X - C c) := by
  have hpow : (X - C c) ^ n = (X ^ n).comp (X + C (-c)) := by simp [sub_eq_add_neg]
  rw [hpow, finiteFreeAdditiveConvolution_comp_X_add_C_left n r (by simp) (-c),
    finiteFreeAdditiveConvolution_X_pow_left n hr]
  simp [sub_eq_add_neg]

/-- Translating a polynomial with a real root translates its largest root. -/
theorem largestRoot_comp_X_sub_C {p : ℝ[X]} (hp : p.roots ≠ 0) (c : ℝ) :
    largestRoot (p.comp (X - C c)) = largestRoot p + c := by
  have hroots : (p.comp (X - C c)).roots = p.roots.map (· + c) := by
    rw [show X - C c = X + C (-c) by simp [sub_eq_add_neg], roots_comp_X_add_C]
    simp
  have hne : (p.comp (X - C c)).roots ≠ 0 := by simpa [hroots] using hp
  have hg := isGreatest_largestRoot hp
  refine (isGreatest_largestRoot hne).unique ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hroots]
    exact Multiset.mem_map_of_mem _ hg.1
  · intro t ht
    rw [Set.mem_ofPred_eq, hroots, Multiset.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    linarith [hg.2 hs]

/-! ### Derivatives and the ambient degree -/

/-- Differentiation commutes with convolution in the right argument. -/
theorem derivative_finiteFreeAdditiveConvolution_right (n : ℕ) (p : ℝ[X]) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) :
    derivative (finiteFreeAdditiveConvolution n p q) =
      finiteFreeAdditiveConvolution n p (derivative q) := by
  rw [finiteFreeAdditiveConvolution_eq_sum_iterate_derivative n p hq,
    finiteFreeAdditiveConvolution_eq_sum_iterate_derivative n p
      ((natDegree_derivative_le q).trans (by lia)), derivative_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative,
    Function.iterate_succ_apply]

/-- Differentiation commutes with convolution in the left argument. -/
theorem derivative_finiteFreeAdditiveConvolution_left (n : ℕ) {p : ℝ[X]} (q : ℝ[X])
    (hp : p.natDegree ≤ n) :
    derivative (finiteFreeAdditiveConvolution n p q) =
      finiteFreeAdditiveConvolution n (derivative p) q := by
  rw [finiteFreeAdditiveConvolution_comm, derivative_finiteFreeAdditiveConvolution_right n q hp,
    finiteFreeAdditiveConvolution_comm]

/-- An input of degree at most `n - 1` lowers the ambient degree by one, after differentiating
the other input and rescaling by `1 / n`. -/
theorem finiteFreeAdditiveConvolution_eq_pred {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n - 1) (q : ℝ[X]) :
    finiteFreeAdditiveConvolution n p q =
      C ((n : ℝ)⁻¹) * finiteFreeAdditiveConvolution (n - 1) p (derivative q) := by
  rw [finiteFreeAdditiveConvolution_eq_lowerDegree (Nat.sub_le n 1) hp,
    finiteFreeAdditiveDerivativeNormalization, finiteFreeAdditiveConvolution_C_mul_right,
    show n - (n - 1) = 1 by lia, Function.iterate_one]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  simp only [Nat.add_sub_cancel]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-! ### Continuity -/

/-- The largest root of a coefficient-continuous family of split polynomials of a fixed
positive degree is continuous. -/
theorem continuous_largestRoot_of_natDegree_eq {B : Type*} [TopologicalSpace B]
    {F : B → ℝ[X]} {d : ℕ} (hd : 0 < d)
    (hF : ∀ i ≤ d, Continuous fun x => (F x).coeff i)
    (hdeg : ∀ x, (F x).natDegree = d) (hs : ∀ x, (F x).Splits) :
    Continuous fun x => largestRoot (F x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => continuousAt_largestRoot hd
    (fun i hi => (hF i hi).continuousAt) (Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall hs)
  have hne : F x ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg x]; exact hd)
  rw [degree_eq_natDegree hne, hdeg x]

/-- A finite product of polynomial families with continuous coefficients has continuous
coefficients. -/
private theorem continuous_coeff_finset_prod {ι B : Type*} [TopologicalSpace B]
    (s : Finset ι) (f : ι → B → ℝ[X]) :
    (∀ i ∈ s, ∀ k, Continuous fun x => (f i x).coeff k) →
      ∀ k, Continuous fun x => (∏ i ∈ s, f i x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ k
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert a s ha ih =>
    intro hf k
    simp only [Finset.prod_insert ha, coeff_mul]
    exact continuous_finsetSum _ fun ij _ =>
      (hf a (Finset.mem_insert_self a s) ij.1).mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) ij.2)

/-- The coefficients of `∏ i, (X - C (x i))` are continuous in the root vector `x`. -/
theorem continuous_coeff_prod_X_sub_C {n : ℕ} (k : ℕ) :
    Continuous fun x : Fin n → ℝ => (∏ i, (X - C (x i))).coeff k := by
  refine continuous_coeff_finset_prod _ (fun (i : Fin n) (x : Fin n → ℝ) => X - C (x i))
    (fun i _ k => ?_) k
  simp only [coeff_sub, coeff_X, coeff_C]
  split_ifs <;> fun_prop

/-! ### Root vectors -/

/-- A monic split polynomial is the product of `X - C (x i)` over a vector `x` of its roots. -/
theorem exists_eq_prod_X_sub_C {p : ℝ[X]} (hp : p.Monic) (hs : p.Splits) :
    ∃ x : Fin p.natDegree → ℝ, p = ∏ i, (X - C (x i)) ∧ ∀ i, x i ∈ p.roots := by
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList]
    exact splits_iff_card_roots.mp hs
  refine ⟨fun i => p.roots.toList.get (i.cast hlen.symm), ?_,
    fun i => Multiset.mem_toList.mp (List.get_mem _ _)⟩
  have key := hs.eq_prod_roots_of_monic hp
  rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at key
  exact key.trans ((Fin.prod_univ_fun_getElem p.roots.toList fun r => X - C r).symm.trans
    (Fin.prod_congr' (fun j : Fin p.roots.toList.length => X - C p.roots.toList[j.1])
      hlen.symm).symm)

namespace LeakeRyder

/-- The closed cube of root vectors. -/
@[expose] def rootCube (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Icc (-R) R

/-- Membership in the root cube is a coordinatewise bound. -/
theorem mem_rootCube {n : ℕ} {R : ℝ} {x : Fin n → ℝ} :
    x ∈ rootCube n R ↔ ∀ i, x i ∈ Icc (-R) R :=
  Set.mem_univ_pi

/-- The root cube is compact. -/
theorem isCompact_rootCube (n : ℕ) (R : ℝ) : IsCompact (rootCube n R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Pinching two coordinates of a root vector to a value in `[-R, R]` stays in the cube. -/
theorem update_update_mem_rootCube {n : ℕ} {R : ℝ} {x : Fin n → ℝ} (hx : x ∈ rootCube n R)
    (i j : Fin n) {μ : ℝ} (hμ : μ ∈ Icc (-R) R) :
    Function.update (Function.update x i μ) j μ ∈ rootCube n R := by
  rw [mem_rootCube] at hx ⊢
  intro k
  simp only [Function.update_apply]
  split_ifs
  · exact hμ
  · exact hμ
  · exact hx k

/-- **Extremal principle.** A continuous function on the root cube which can be strictly
increased at every point where it is positive is nonpositive on the cube. -/
theorem nonpos_of_forall_improve {n : ℕ} {R : ℝ} (Φ : (Fin n → ℝ) → ℝ)
    (hcont : ContinuousOn Φ (rootCube n R))
    (himp : ∀ x ∈ rootCube n R, 0 < Φ x → ∃ y ∈ rootCube n R, Φ x < Φ y) :
    ∀ x ∈ rootCube n R, Φ x ≤ 0 := by
  intro x hx
  by_contra hpos
  obtain ⟨z, hz, hmax⟩ := (isCompact_rootCube n R).exists_isMaxOn ⟨x, hx⟩ hcont
  obtain ⟨y, hy, hlt⟩ :=
    himp z hz ((not_le.mp hpos).trans_le (isMaxOn_iff.mp hmax x hx))
  exact (hlt.trans_le (isMaxOn_iff.mp hmax y hy)).false

/-- Splitting off two distinct roots of a root vector. -/
theorem prod_X_sub_C_eq_pinch {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∏ k, (X - C (x k)) =
      (X - C (x i)) * (X - C (x j)) * ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (x k)) := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [mul_assoc]
  exact (Finset.mul_prod_erase _ (fun k => X - C (x k)) (Finset.mem_univ i)).symm.trans
    (congrArg (fun t => (X - C (x i)) * t)
      (Finset.mul_prod_erase _ (fun k => X - C (x k)) hj).symm)

/-- Pinching two distinct roots of a root vector to a common value `μ`. -/
theorem prod_X_sub_C_update_update {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (μ : ℝ) :
    ∏ k, (X - C (Function.update (Function.update x i μ) j μ k)) =
      (X - C μ) ^ 2 * ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (x k)) := by
  rw [prod_X_sub_C_eq_pinch _ hij, Function.update_of_ne hij, Function.update_self,
    Function.update_self, ← sq]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  rw [Function.update_of_ne hkj, Function.update_of_ne (Finset.ne_of_mem_erase hk')]

/-- A constant root vector gives a power of a single linear factor. -/
theorem prod_X_sub_C_eq_pow_of_forall_eq {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (h : ∀ i, x i = c) : ∏ k, (X - C (x k)) = (X - C c) ^ n := by
  simp [h]

end LeakeRyder

end RealRooted
