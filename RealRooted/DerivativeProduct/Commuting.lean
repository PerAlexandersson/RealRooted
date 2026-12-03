module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import RealRooted.VeroneseRecognition.ResidueOperators
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.Transforms.BrandenE.Basic
public import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.Kernel
import RealRooted.DerivativeProduct.KernelNecessity
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.RootLocation.Derivative
import RealRooted.Wronskian.Algebra
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Transforms.BrandenE.OrderedBell
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# The centralizer of the quadratic weighted derivative

The unpublished manuscript in
[RealRooted #2377](https://github.com/PerAlexandersson/RealRooted/issues/2377)
classifies finite-order polynomial differential operators commuting with
`D = x(x+1)d/dx`. We prove unique polynomial and generalized-diamond normal forms,
the falling-factorial kernel formula, and the order-independent quadratic-input
preservation criterion. All preservation statements allow zero outputs.

The centralizer proof uses endpoint evaluations and the cyclic action on monomials.
The preservation proof reuses the merged generalized-diamond kernel criterion.
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted.QuadraticDifferential

/-- The weighted derivative `D = x(x+1) d/dx`. -/
def weightedDerivative : Module.End ℝ ℝ[X] :=
  LinearMap.mulLeft ℝ (X * (X + 1)) * Polynomial.derivative

/-- The normal form with scalar part `c` and generalized-diamond kernel `v`. -/
def normalForm (c : ℝ) (v : ℝ[X]) : Module.End ℝ ℝ[X] :=
  c • LinearMap.id + LinearMap.mulLeft ℝ (X * (X + 1)) *
    derivProductLinearMap (X * (X + 1)) (betaCoeff 2) v * Polynomial.derivative

/-- Evaluation of the weighted derivative. -/
theorem weightedDerivative_apply (p : ℝ[X]) :
    weightedDerivative p = X * (X + 1) * p.derivative := rfl

/-- Evaluation of the normal form. -/
theorem normalForm_apply (c : ℝ) (v p : ℝ[X]) :
    normalForm c v p = C c * p + X * (X + 1) * betaProduct 2 v p.derivative := by
  simp only [normalForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    mul_apply_eq_comp, LinearMap.mulLeft_apply, derivProductLinearMap_apply,
    smul_eq_C_mul, betaProduct]

/-- Differentiating a weighted polynomial is generalized-diamond multiplication by `2x+1`. -/
theorem derivative_weight_mul (p : ℝ[X]) :
    (X * (X + 1) * p).derivative = betaProduct 2 (2 * X + 1) p := by
  rw [betaProduct_add_left, betaProduct_one_left,
    show (2 * X : ℝ[X]) = C 2 * X by rw [map_ofNat], betaProduct_C_mul_left,
    betaProduct_X_left]
  apply Polynomial.funext
  intro x
  norm_num [derivative_mul]
  ring

/-- Every generalized-diamond normal form commutes with the weighted derivative. -/
theorem normalForm_commute (c : ℝ) (v : ℝ[X]) :
    Commute (normalForm c v) weightedDerivative := by
  apply LinearMap.ext
  intro p
  change normalForm c v (weightedDerivative p) = weightedDerivative (normalForm c v p)
  rw [normalForm_apply, weightedDerivative_apply, weightedDerivative_apply,
    derivative_weight_mul, normalForm_apply, derivative_add, derivative_C_mul,
    derivative_weight_mul, ← betaProduct_assoc (by norm_num : (0 : ℝ) < 2),
    betaProduct_comm 2 v (2 * X + 1), betaProduct_assoc (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The value at `1` recovers the scalar part. -/
theorem normalForm_one (c : ℝ) (v : ℝ[X]) : normalForm c v 1 = C c := by
  simp [normalForm_apply, betaProduct, derivProduct_zero_right]

/-- The value at `x` recovers the kernel. -/
theorem normalForm_X (c : ℝ) (v : ℝ[X]) :
    normalForm c v X = C c * X + X * (X + 1) * v := by
  simp [normalForm_apply]

/-- The scalar part and kernel of a normal form are unique. -/
theorem normalForm_injective : Function.Injective (fun cv : ℝ × ℝ[X] => normalForm cv.1 cv.2) := by
  rintro ⟨c, u⟩ ⟨d, v⟩ h
  have hc : c = d := C_injective (by
    simpa only [normalForm_one] using congrArg (fun A : Module.End ℝ ℝ[X] => A 1) h)
  subst d
  have hv := congrArg (fun A : Module.End ℝ ℝ[X] => A X) h
  rw [normalForm_X, normalForm_X, add_right_inj] at hv
  have hw : (X * (X + 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)
  exact Prod.ext rfl (mul_left_cancel₀ hw hv)

/-- Composition of two zero-scalar normal forms is multiplication of their kernels
with the weighted derivative of the second kernel. -/
theorem normalForm_mul (u v : ℝ[X]) :
    normalForm 0 u * normalForm 0 v =
      normalForm 0 (betaProduct 2 u (X * (X + 1) * v).derivative) := by
  apply LinearMap.ext
  intro p
  simp only [mul_apply_eq_comp, normalForm_apply, map_zero, zero_mul, zero_add]
  rw [derivative_weight_mul, derivative_weight_mul]
  simp only [betaProduct_assoc (by norm_num : (0 : ℝ) < 2)]

/-- A polynomial whose every vertical translate splits has degree at most one. -/
theorem natDegree_le_one_of_forall_splits_sub_C {p : ℝ[X]}
    (h : ∀ c : ℝ, (p - C c).Splits) : p.natDegree ≤ 1 := by
  have hd : p.derivative.derivative = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero]
    by_contra he
    have hl := laguerre_form_nonneg
      (h (p.eval t - (p.derivative.eval t ^ 2 + 1) / p.derivative.derivative.eval t)) t
    simp only [derivative_sub, derivative_C, sub_zero, eval_sub, eval_C,
      sub_sub_cancel, div_mul_cancel₀ _ he] at hl
    linarith
  have := derivative_eq_zero.mp hd
  rw [natDegree_derivative] at this
  lia

/-- Quadratic-input preservation of a nonscalar normal form forces its scalar part to vanish. -/
theorem scalar_eq_zero_of_mapsRealRootedIn {c : ℝ} {v : ℝ[X]} (hv : v ≠ 0)
    (h : MapsRealRootedIn (normalForm c v) 2 univ univ) : c = 0 := by
  by_contra hc
  have htrans : ∀ t : ℝ, (normalForm c v X - C t).Splits := by
    intro t
    have hp : IsRealRootedIn univ (X - C (t / c)) :=
      IsRealRootedIn.X_sub_C (mem_univ _)
    have heq : normalForm c v (X - C (t / c)) = normalForm c v X - C t := by
      rw [map_sub, show C (t / c) = (t / c) • (1 : ℝ[X]) by rw [smul_eq_C_mul, mul_one],
        map_smul, normalForm_one, smul_eq_C_mul, ← C_mul, div_mul_cancel₀ _ hc]
    rcases h _ (by simp) hp with hz | hs
    · rw [heq] at hz
      rw [hz]
      exact Splits.zero
    · rw [heq] at hs
      exact hs.splits
  have hdeg := natDegree_le_one_of_forall_splits_sub_C htrans
  have hw : (X * (X + 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)
  have hd : (X * (X + 1) * v).natDegree = 2 + v.natDegree := by
    rw [natDegree_mul hw hv]
    congr 1
    compute_degree
    norm_num
  have hsmall : (C c * X : ℝ[X]).natDegree < (X * (X + 1) * v).natDegree := by
    rw [natDegree_C_mul hc, natDegree_X, hd]
    lia
  rw [normalForm_X, natDegree_add_eq_right_of_natDegree_lt hsmall, hd] at hdeg
  lia

/-- Kernels in `[-1,0]` give global real-rootedness preservation, allowing constant inputs
and zero outputs. -/
theorem mapsRealRootedIn_normalForm {v : ℝ[X]} (hv : IsRealRootedIn (Icc (-1) 0) v)
    (n : ℕ) : MapsRealRootedIn (normalForm 0 v) n univ univ := by
  intro p _ hp
  by_cases hd : p.derivative = 0
  · left
    simp [normalForm_apply, hd, betaProduct, derivProduct_zero_right]
  · right
    have hdp : IsRealRootedIn univ p.derivative :=
      IsRealRootedIn.univ_iff.mpr ⟨hd, hp.splits.derivative⟩
    have hprod := betaProduct_isRealRootedIn_univ (by norm_num : (0 : ℝ) < 2) hv hdp
    have hw : IsRealRootedIn univ (X * (X + 1) : ℝ[X]) :=
      (IsRealRootedIn.X (mem_univ _)).mul
        (by simpa only [sub_neg_eq_add, C_neg, C_1] using
          (IsRealRootedIn.X_sub_C (mem_univ (-1 : ℝ))))
    simpa only [normalForm_apply, map_zero, zero_mul, zero_add] using hw.mul hprod

/-- Quadratic-input preservation forces the generalized-diamond kernel into `[-1,0]`. -/
theorem isRealRootedIn_of_mapsRealRootedIn_normalForm {v : ℝ[X]} (hv : v ≠ 0)
    (h : MapsRealRootedIn (normalForm 0 v) 2 univ univ) :
    IsRealRootedIn (Icc (-1) 0) v := by
  have hw : (X * (X + 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)
  have haff (a b : ℝ) : (betaProduct 2 v (C a + C b * X)).Splits := by
    let p : ℝ[X] := X * (C a + C (b / 2) * X)
    have hder : p.derivative = C a + C b * X := by
      dsimp [p]
      apply Polynomial.funext
      intro x
      norm_num [derivative_mul]
      ring
    have hs : p.Splits := Splits.X.mul (Splits.of_natDegree_le_one (by compute_degree))
    by_cases hp : p = 0
    · have hzero : C a + C b * X = 0 := by rw [← hder, hp, derivative_zero]
      rw [hzero, betaProduct, derivProduct_zero_right]
      exact Splits.zero
    have hres : (normalForm 0 v p).Splits := by
      rcases h p (by dsimp [p]; compute_degree) (IsRealRootedIn.univ_iff.mpr ⟨hp, hs⟩)
        with hz | hs
      · rw [hz]; exact Splits.zero
      · exact hs.splits
    have hne : betaProduct 2 v (C a + C b * X) ≠ 0 := by
      apply derivProduct_ne_zero natDegree_X_mul_X_add_one_le
        (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
        (betaCoeff_zero 2) (betaCoeff_nonneg (by norm_num)) hv
      intro hz
      have := derivative_eq_zero.mp (hder.trans hz)
      have heq := eq_C_of_natDegree_eq_zero this
      have hp0 : p.eval 0 = 0 := by simp [p]
      have hc0 : p.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using hp0
      exact hp (by rw [heq, hc0, map_zero])
    simp only [normalForm_apply, map_zero, zero_mul, zero_add, hder] at hres
    exact hres.of_dvd (mul_ne_zero hw hne) (dvd_mul_left _ _)
  have hr := isRealRootedIn_of_splits_derivProduct_affine natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero 2)
    (betaCoeff_nonneg (by norm_num)) (by norm_num [betaCoeff_one]) hv haff
  rwa [setOf_eval_X_mul_X_add_one_nonpos] at hr

/-- The order-independent quadratic-input criterion for every nonscalar normal form. -/
theorem normalForm_tfae {c : ℝ} {v : ℝ[X]} (hv : v ≠ 0) :
    List.TFAE [∀ n, MapsRealRootedIn (normalForm c v) n univ univ,
      MapsRealRootedIn (normalForm c v) 2 univ univ,
      c = 0 ∧ IsRealRootedIn (Icc (-1) 0) v] := by
  tfae_have 1 → 2 := fun h => h 2
  tfae_have 2 → 3 := fun h => by
    have hc := scalar_eq_zero_of_mapsRealRootedIn hv h
    subst c
    exact ⟨rfl, isRealRootedIn_of_mapsRealRootedIn_normalForm hv h⟩
  tfae_have 3 → 1 := fun ⟨hc, hr⟩ => by
    subst c
    exact mapsRealRootedIn_normalForm hr
  tfae_finish

/-- The weighted derivative of a positive power, in monomial coordinates. -/
theorem weightedDerivative_X_pow_succ (n : ℕ) :
    weightedDerivative (X ^ (n + 1)) = C (n + 1 : ℝ) * (X ^ (n + 2) + X ^ (n + 1)) := by
  rw [weightedDerivative_apply, derivative_X_pow_succ]
  ring

/-- Commuting linear maps are determined by their values on `1` and `x`. -/
theorem eq_of_commute_of_one_X {A B : Module.End ℝ ℝ[X]}
    (hA : Commute A weightedDerivative) (hB : Commute B weightedDerivative)
    (h1 : A 1 = B 1) (hX : A X = B X) : A = B := by
  have hpow (n : ℕ) : A (X ^ n) = B (X ^ n) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [pow_zero] using h1
    | one => simpa only [pow_one] using hX
    | more n _ ih =>
      have ha := congrArg (fun T : Module.End ℝ ℝ[X] => T (X ^ (n + 1))) hA.eq
      have hb := congrArg (fun T : Module.End ℝ ℝ[X] => T (X ^ (n + 1))) hB.eq
      simp only [mul_apply_eq_comp, weightedDerivative_X_pow_succ, linearMap_C_mul,
        LinearMap.map_add, ih] at ha hb
      have hc : (C (n + 1 : ℝ) : ℝ[X]) ≠ 0 := by
        apply C_ne_zero.mpr
        positivity
      exact add_right_cancel (mul_left_cancel₀ hc (ha.trans hb.symm))
  apply LinearMap.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, linearMap_C_mul, linearMap_C_mul, hpow]

/-- A finite-order differential operator vanishes at a point on inputs with sufficiently
high multiplicity at that point. -/
theorem eval_differentialSum_pow_eq_zero (d : ℕ) (q : ℕ → ℝ[X]) (r : ℝ) {n : ℕ}
    (hn : d < n) :
    (Veronese.differentialSum d q ((X - C r) ^ n)).eval r = 0 := by
  simp only [Veronese.differentialSum, LinearMap.sum_apply, Veronese.differentialTerm_apply,
    eval_finsetSum, eval_mul, iterate_derivative_X_sub_pow, eval_smul, eval_pow,
    eval_sub, eval_X, eval_C, sub_self]
  apply Finset.sum_eq_zero
  intro i hi
  have hin : i < n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hn
  simp only [zero_pow (by lia : n - i ≠ 0), smul_zero, mul_zero]

private theorem weightedDerivative_sub_pow (r : ℝ) (hr : r * (r + 1) = 0) (n : ℕ) :
    weightedDerivative ((X - C r) ^ (n + 1)) = C (n + 1 : ℝ) *
      ((X - C r) ^ (n + 2) + C (2 * r + 1) * (X - C r) ^ (n + 1)) := by
  rw [weightedDerivative_apply, derivative_X_sub_C_pow, Nat.add_sub_cancel]
  have heq : (X * (X + 1) : ℝ[X]) =
      (X - C r) ^ 2 + C (2 * r + 1) * (X - C r) := by
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_X, eval_add, eval_one, eval_pow, eval_sub, eval_C]
    nlinarith
  rw [heq]
  push_cast
  ring

/-- A commuting finite-order differential operator acts by the same scalar at both
endpoints of the quadratic weight. -/
theorem eval_eq_mul_eval_of_commute (d : ℕ) (q : ℕ → ℝ[X])
    (hA : Commute (Veronese.differentialSum d q) weightedDerivative) {r : ℝ}
    (hr : r = 0 ∨ r = -1) (p : ℝ[X]) :
    (Veronese.differentialSum d q p).eval r =
      (Veronese.differentialSum d q 1).eval r * p.eval r := by
  let A := Veronese.differentialSum d q
  have hrw : r * (r + 1) = 0 := by rcases hr with rfl | rfl <;> norm_num
  have hs : 2 * r + 1 ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  have hrec (n : ℕ) :
      (A ((X - C r) ^ (n + 2))).eval r =
        -(2 * r + 1) * (A ((X - C r) ^ (n + 1))).eval r := by
    have he := congrArg (fun T : Module.End ℝ ℝ[X] => (T ((X - C r) ^ (n + 1))).eval r)
      hA.eq
    simp only [mul_apply_eq_comp, weightedDerivative_sub_pow r hrw,
      linearMap_C_mul, LinearMap.map_add, weightedDerivative_apply, eval_mul, eval_C,
      eval_add, eval_X, eval_one] at he
    rw [hrw, zero_mul] at he
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hz := (mul_eq_zero.mp he).resolve_left hn
    linarith
  have hpow (n : ℕ) : (A ((X - C r) ^ (n + 1))).eval r =
      (-(2 * r + 1)) ^ n * (A (X - C r)).eval r := by
    induction n with
    | zero => simp only [zero_add, pow_one, pow_zero, one_mul]
    | succ n ih => rw [show n + 1 + 1 = n + 2 by lia, hrec n, ih, pow_succ]; ring
  have hlinear : (A (X - C r)).eval r = 0 := by
    have hz := eval_differentialSum_pow_eq_zero d q r (Nat.lt_succ_self d)
    change (A ((X - C r) ^ (d + 1))).eval r = 0 at hz
    rw [hpow] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero d (neg_ne_zero.mpr hs))
  have hall (n : ℕ) : (A ((X - C r) ^ n)).eval r =
      (A 1).eval r * (((X - C r) ^ n).eval r) := by
    cases n with
    | zero => simp only [pow_zero, eval_one, mul_one]
    | succ n => simp only [hpow, hlinear, mul_zero, eval_pow, eval_sub, eval_X, eval_C,
        sub_self, zero_pow (Nat.succ_ne_zero n)]
  have hshift (f : ℝ[X]) : (A (f.comp (X - C r))).eval r =
      (A 1).eval r * (f.comp (X - C r)).eval r := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [add_comp, map_add, eval_add, hf, hg, mul_add]
    | monomial n a =>
      rw [monomial_comp, linearMap_C_mul, eval_mul, eval_C, hall, eval_mul, eval_C]
      ring
  have heq : (p.comp (X + C r)).comp (X - C r) = p := by
    rw [comp_assoc]
    simp
  have hresult := hshift (p.comp (X + C r))
  rw [heq] at hresult
  exact hresult

/-- Every finite-order polynomial differential operator commuting with `D` has a unique
scalar part and generalized-diamond kernel. -/
theorem existsUnique_normalForm_of_commute (d : ℕ) (q : ℕ → ℝ[X])
    (hA : Commute (Veronese.differentialSum d q) weightedDerivative) :
    ∃! cv : ℝ × ℝ[X], Veronese.differentialSum d q = normalForm cv.1 cv.2 := by
  let A := Veronese.differentialSum d q
  have hw : (X * (X + 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)
  have hder : (A 1).derivative = 0 := by
    have he := congrArg (fun T : Module.End ℝ ℝ[X] => T 1) hA.eq
    simp only [mul_apply_eq_comp, weightedDerivative_apply, derivative_one, mul_zero,
      map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hw
  let c := (A 1).coeff 0
  have h1 : A 1 = C c := eq_C_of_derivative_eq_zero hder
  have heval (r : ℝ) (hr : r = 0 ∨ r = -1) : (A X - C c * X).IsRoot r := by
    have h := eval_eq_mul_eval_of_commute d q hA hr X
    change (A X).eval r = (A 1).eval r * X.eval r at h
    rw [h1, eval_C, eval_X] at h
    simpa only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] using h
  have hcop : IsCoprime (X : ℝ[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hdiv : X * (X + 1) ∣ A X - C c * X := by
    apply hcop.mul_dvd
    · simpa only [C_0, sub_zero] using dvd_iff_isRoot.mpr (heval 0 (Or.inl rfl))
    · simpa only [C_neg, C_1, sub_neg_eq_add] using
        dvd_iff_isRoot.mpr (heval (-1) (Or.inr rfl))
  obtain ⟨v, hv⟩ := hdiv
  have heq : A = normalForm c v := by
    apply eq_of_commute_of_one_X hA (normalForm_commute c v)
    · rw [normalForm_one, h1]
    · rw [normalForm_X]
      linear_combination hv
  refine ⟨(c, v), heq, ?_⟩
  intro cv hcv
  exact normalForm_injective (hcv.symm.trans heq)

/-- The zero-scalar normal form is linear in its kernel. -/
theorem normalForm_zero_add (u v : ℝ[X]) :
    normalForm 0 (u + v) = normalForm 0 u + normalForm 0 v := by
  apply LinearMap.ext
  intro p
  simp only [normalForm_apply, map_zero, zero_mul, zero_add, betaProduct_add_left,
    LinearMap.add_apply, mul_add]

/-- A constant kernel gives a scalar multiple of `D`. -/
theorem normalForm_zero_C (a : ℝ) : normalForm 0 (C a) = a • weightedDerivative := by
  apply LinearMap.ext
  intro p
  simp only [normalForm_apply, map_zero, zero_mul, zero_add, betaProduct_C_left,
    LinearMap.smul_apply, smul_eq_C_mul, weightedDerivative_apply]
  ring

/-- The generalized geometric transform converts multiplication by `t` into multiplication
by `D-1` on zero-scalar normal forms. -/
theorem normalForm_betaTransform_X_mul (p : ℝ[X]) :
    normalForm 0 (betaTransform 2 (X * p)) =
      (weightedDerivative - 1) * normalForm 0 (betaTransform 2 p) := by
  have hD : normalForm 0 1 = weightedDerivative := by
    simpa only [C_1, one_smul] using normalForm_zero_C 1
  have heq : betaTransform 2 (X * p) + betaTransform 2 p =
      (X * (X + 1) * betaTransform 2 p).derivative := by
    rw [betaTransform_X_mul]
    apply Polynomial.funext
    intro x
    norm_num [derivative_mul]
    ring
  have hmul := normalForm_mul 1 (betaTransform 2 p)
  rw [hD, betaProduct_one_left, ← heq, normalForm_zero_add] at hmul
  rw [sub_mul, one_mul, hmul, add_sub_cancel_right]

/-- Every generalized-diamond normal form is a polynomial in the weighted derivative. -/
theorem exists_aeval_eq_normalForm (c : ℝ) (v : ℝ[X]) :
    ∃ F : ℝ[X], aeval weightedDerivative F = normalForm c v := by
  have htransform (p : ℝ[X]) :
      ∃ F : ℝ[X], aeval weightedDerivative F = normalForm 0 (betaTransform 2 p) := by
    induction p using Polynomial.induction_on with
    | C a =>
      refine ⟨C a * X, ?_⟩
      rw [map_mul, aeval_C, aeval_X, betaTransform_C, normalForm_zero_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    | add p q hp hq =>
      obtain ⟨F, hF⟩ := hp
      obtain ⟨G, hG⟩ := hq
      exact ⟨F + G, by rw [map_add, hF, hG, betaTransform_add, normalForm_zero_add]⟩
    | monomial n a ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨(X - 1) * F, ?_⟩
      rw [map_mul, map_sub, aeval_X, map_one, hF,
        show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring,
        normalForm_betaTransform_X_mul]
  obtain ⟨p, hp⟩ := betaTransform_surjective (by norm_num : (0 : ℝ) < 2) v
  obtain ⟨F, hF⟩ := htransform p
  refine ⟨C c + F, ?_⟩
  rw [map_add, aeval_C, hF, hp]
  apply LinearMap.ext
  intro h
  simp only [LinearMap.add_apply, Module.algebraMap_end_apply, smul_eq_C_mul,
    normalForm_apply, map_zero, zero_mul, zero_add]

/-- The polynomial centralizer theorem: a commuting finite-order differential operator
is a polynomial in `D = x(x+1)d/dx`. -/
theorem exists_aeval_of_commute (d : ℕ) (q : ℕ → ℝ[X])
    (hA : Commute (Veronese.differentialSum d q) weightedDerivative) :
    ∃ F : ℝ[X], Veronese.differentialSum d q = aeval weightedDerivative F := by
  obtain ⟨cv, hcv, _⟩ := existsUnique_normalForm_of_commute d q hA
  obtain ⟨F, hF⟩ := exists_aeval_eq_normalForm cv.1 cv.2
  exact ⟨F, hcv.trans hF.symm⟩

/-- The generalized geometric transform is injective at every positive parameter. -/
theorem betaTransform_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (betaTransform β) := by
  have hgeo (n : ℕ) : (generalizedGeometricPolynomial β n).natDegree = n ∧
      generalizedGeometricPolynomial β n ≠ 0 := by
    induction n with
    | zero => simp only [generalizedGeometricPolynomial_zero, natDegree_one, ne_eq,
        one_ne_zero, not_false_eq_true, and_self]
    | succ n ih =>
      have ht : (1 * ((generalizedGeometricPolynomial β n).natDegree : ℝ) + β) *
          (generalizedGeometricPolynomial β n).leadingCoeff ≠ 0 :=
        mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr ih.2)
      have h := natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
        (generalizedGeometricPolynomial β n) 0 1 1 0 β (by simp) ht
      have heq : (C 1 * X + C 1 * X ^ 2) *
          (generalizedGeometricPolynomial β n).derivative +
            (C 0 + C β * X) * generalizedGeometricPolynomial β n + 0 =
              generalizedGeometricPolynomial β (n + 1) := by
        rw [generalizedGeometricPolynomial_succ]
        simp only [C_1, map_zero, one_mul, zero_add, add_zero]
        ring
      rw [heq, ih.1] at h
      exact ⟨h.1, leadingCoeff_ne_zero.mp (h.2.trans_ne (by simpa only [ih.1] using ht))⟩
  exact basisTransform_injective_of_natDegree_eq (fun n => (hgeo n).1) (fun n => (hgeo n).2)

/-- Differentiating `F(D)x` gives a generalized geometric transform of `F(t+1)`. -/
theorem derivative_aeval_apply_X (F : ℝ[X]) :
    (aeval weightedDerivative F X).derivative = betaTransform 2 (F.comp (X + 1)) := by
  induction F using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul, derivative_C_mul,
      derivative_X, mul_one, C_comp, betaTransform_C]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, add_comp, betaTransform_add, hp, hq]
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, map_mul, aeval_X,
      mul_apply_eq_comp, weightedDerivative_apply, derivative_weight_mul, ih]
    conv_rhs => rw [mul_comp, X_comp]
    rw [add_mul, one_mul, betaTransform_add, betaTransform_X_mul_eq (by norm_num),
      betaProduct_add_left, betaProduct_one_left,
      show (2 * X : ℝ[X]) = C 2 * X by rw [map_ofNat], betaProduct_C_mul_left]

/-- Polynomial evaluation at `D` is faithful, so the centralizing polynomial is unique. -/
theorem aeval_weightedDerivative_injective : Function.Injective
      (aeval weightedDerivative : ℝ[X] →ₐ[ℝ] Module.End ℝ ℝ[X]) := by
  intro F G h
  have hd := congrArg (fun A : Module.End ℝ ℝ[X] => (A X).derivative) h
  rw [derivative_aeval_apply_X, derivative_aeval_apply_X] at hd
  have hcomp := betaTransform_injective (by norm_num : (0 : ℝ) < 2) hd
  have heq := congrArg (fun p : ℝ[X] => p.comp (X - 1)) hcomp
  simpa only [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X] using heq

/-- The unique-polynomial form of the finite-order centralizer theorem. -/
theorem existsUnique_aeval_of_commute (d : ℕ) (q : ℕ → ℝ[X])
    (hA : Commute (Veronese.differentialSum d q) weightedDerivative) :
    ∃! F : ℝ[X], Veronese.differentialSum d q = aeval weightedDerivative F := by
  obtain ⟨F, hF⟩ := exists_aeval_of_commute d q hA
  exact ⟨F, hF, fun G hG => aeval_weightedDerivative_injective (hG.symm.trans hF)⟩

/-- Scalar normal forms are precisely those with zero kernel. -/
theorem normalForm_eq_smul_id_iff (c d : ℝ) (v : ℝ[X]) :
    normalForm c v = d • LinearMap.id ↔ c = d ∧ v = 0 := by
  have hzero : normalForm d 0 = d • LinearMap.id := by
    apply LinearMap.ext
    intro p
    simp [normalForm_apply, betaProduct, derivProduct_zero_left, smul_eq_C_mul]
  rw [← hzero]
  constructor
  · intro h
    exact Prod.mk.inj (normalForm_injective h)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Scalar operators, including zero, preserve real-rootedness. -/
theorem mapsRealRootedIn_smul_id (c : ℝ) (n : ℕ) :
    MapsRealRootedIn (c • (LinearMap.id : Module.End ℝ ℝ[X])) n univ univ := by
  intro p _ hp
  by_cases hc : c = 0
  · left
    simp [hc]
  · right
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_C_mul] using hp.C_mul hc

/-- The complete quadratic-input criterion for nonscalar finite-order commuters. -/
theorem commuting_tfae (d : ℕ) (q : ℕ → ℝ[X])
    (hA : Commute (Veronese.differentialSum d q) weightedDerivative)
    (hnonscalar : ¬ ∃ c : ℝ, Veronese.differentialSum d q = c • LinearMap.id) :
    List.TFAE [∀ n, MapsRealRootedIn (Veronese.differentialSum d q) n univ univ,
      MapsRealRootedIn (Veronese.differentialSum d q) 2 univ univ,
      ∃ v : ℝ[X], IsRealRootedIn (Icc (-1) 0) v ∧
        Veronese.differentialSum d q = normalForm 0 v] := by
  obtain ⟨⟨c, v⟩, hcv, _⟩ := existsUnique_normalForm_of_commute d q hA
  change Veronese.differentialSum d q = normalForm c v at hcv
  have hv : v ≠ 0 := by
    intro hz
    exact hnonscalar ⟨c, hcv.trans ((normalForm_eq_smul_id_iff c c v).mpr ⟨rfl, hz⟩)⟩
  tfae_have 1 → 2 := fun h => h 2
  tfae_have 2 → 3 := fun h => by
    rw [hcv] at h
    have hc := scalar_eq_zero_of_mapsRealRootedIn hv h
    subst c
    exact ⟨v, isRealRootedIn_of_mapsRealRootedIn_normalForm hv h, hcv⟩
  tfae_have 3 → 1 := fun ⟨v, hv, heq⟩ => by
    rw [heq]
    exact mapsRealRootedIn_normalForm hv
  tfae_finish

/-- Passing zero-scalar normal forms preserve the closed interval `[-1,0]`. -/
theorem mapsRealRootedIn_normalForm_Icc {v : ℝ[X]}
    (hv : IsRealRootedIn (Icc (-1) 0) v) (n : ℕ) :
    MapsRealRootedIn (normalForm 0 v) n (Icc (-1) 0) (Icc (-1) 0) := by
  intro p _ hp
  by_cases hd : p.derivative = 0
  · left
    simp [normalForm_apply, hd, betaProduct, derivProduct_zero_right]
  · right
    have hpdeg : 1 ≤ p.natDegree := by
      have := derivative_ne_zero.mp hd
      lia
    have hdp := hp.iterate_derivative_Icc hpdeg
    change IsRealRootedIn (Icc (-1) 0) p.derivative at hdp
    have hprod := betaProduct_isRealRootedIn_Icc (by norm_num : (0 : ℝ) < 2) hv hdp
    have hw : IsRealRootedIn (Icc (-1) 0) (X * (X + 1) : ℝ[X]) :=
      (IsRealRootedIn.X (by norm_num)).mul
        (by simpa only [sub_neg_eq_add, C_neg, C_1] using
          (IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num)))
    simpa only [normalForm_apply, map_zero, zero_mul, zero_add] using hw.mul hprod

/-- Polynomial evaluation at `D` acts on constants by evaluation of the polynomial at zero. -/
theorem aeval_apply_one (F : ℝ[X]) : aeval weightedDerivative F 1 = C (F.eval 0) := by
  induction F using Polynomial.induction_on with
  | C a => simp only [aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul, mul_one, eval_C]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, eval_add, hp, hq]
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, map_mul, aeval_X,
      mul_apply_eq_comp, ih, weightedDerivative_apply, derivative_C, mul_zero,
      eval_mul, eval_X, zero_mul, map_zero]

/-- The falling-factorial transform identifies `F(D)x`, including its scalar term. -/
theorem aeval_apply_X (F : ℝ[X]) :
    aeval weightedDerivative F X = (X + 1) * brandenE F - C (F.eval 0) := by
  have hC (a : ℝ) : brandenE (C a) = C a := by
    simp only [brandenE, basisTransform_C, orderedBellPolynomial_zero, mul_one]
  induction F using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul, hC, eval_C]
    ring
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, brandenE_add, eval_add, hp, hq]
    ring
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, map_mul, aeval_X,
      mul_apply_eq_comp, ih, weightedDerivative_apply, brandenE_X_mul,
      derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_add,
      derivative_X, derivative_one, add_zero, one_mul, eval_mul, eval_X, zero_mul, map_zero]
    ring

/-- If `F(D)` has normal form `(c,v)`, then `c = F(0)` and `xv = EF-c`. This is the
exact-divisibility version of the kernel formula `v = EF/x` when `F(0)=0`. -/
theorem normalForm_kernel_eq_brandenE {F : ℝ[X]} {c : ℝ} {v : ℝ[X]}
    (hF : aeval weightedDerivative F = normalForm c v) :
    c = F.eval 0 ∧ X * v = brandenE F - C c := by
  have hc : c = F.eval 0 := by
    have h := congrArg (fun A : Module.End ℝ ℝ[X] => A 1) hF
    rw [aeval_apply_one, normalForm_one] at h
    exact (C_injective h).symm
  refine ⟨hc, ?_⟩
  have hx := congrArg (fun A : Module.End ℝ ℝ[X] => A X) hF
  rw [aeval_apply_X, normalForm_X, ← hc] at hx
  have hn : (X + 1 : ℝ[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero
  apply mul_left_cancel₀ hn
  linear_combination -hx


/-- Composition of zero-scalar commuters, expressed directly on their kernels. -/
def kernelProduct (u v : ℝ[X]) : ℝ[X] :=
  betaProduct 2 u (X * (X + 1) * v).derivative

/-- The kernel composition law is commutative. -/
theorem kernelProduct_comm (u v : ℝ[X]) : kernelProduct u v = kernelProduct v u := by
  simp only [kernelProduct, derivative_weight_mul]
  calc
    betaProduct 2 u (betaProduct 2 (2 * X + 1) v) =
        betaProduct 2 (2 * X + 1) (betaProduct 2 u v) := by
      rw [← betaProduct_assoc (by norm_num : (0 : ℝ) < 2),
        betaProduct_comm 2 u (2 * X + 1), betaProduct_assoc (by norm_num : (0 : ℝ) < 2)]
    _ = betaProduct 2 (2 * X + 1) (betaProduct 2 v u) := by rw [betaProduct_comm 2 u v]
    _ = betaProduct 2 v (betaProduct 2 (2 * X + 1) u) := by
      rw [← betaProduct_assoc (by norm_num : (0 : ℝ) < 2),
        betaProduct_comm 2 (2 * X + 1) v, betaProduct_assoc (by norm_num : (0 : ℝ) < 2)]

/-- The kernel composition law is associative. -/
theorem kernelProduct_assoc (u v z : ℝ[X]) :
    kernelProduct (kernelProduct u v) z = kernelProduct u (kernelProduct v z) := by
  have h := mul_assoc (normalForm 0 u) (normalForm 0 v) (normalForm 0 z)
  simp only [normalForm_mul] at h
  exact (Prod.mk.inj (normalForm_injective h)).2

/-- Composition preserves admissible, nonzero interval kernels. -/
theorem isRealRootedIn_kernelProduct {u v : ℝ[X]}
    (hu : IsRealRootedIn (Icc (-1) 0) u) (hv : IsRealRootedIn (Icc (-1) 0) v) :
    IsRealRootedIn (Icc (-1) 0) (kernelProduct u v) := by
  have hw : IsRealRootedIn (Icc (-1) 0) (X * (X + 1) : ℝ[X]) :=
    (IsRealRootedIn.X (by norm_num)).mul
      (by simpa only [C_neg, C_1, sub_neg_eq_add] using
        (IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num)))
  have hdeg : 1 ≤ (X * (X + 1) * v).natDegree := by
    rw [natDegree_mul hw.ne_zero hv.ne_zero, natDegree_mul X_ne_zero
      (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)]
    have hx : (X + 1 : ℝ[X]).natDegree = 1 := by simp
    rw [natDegree_X, hx]
    lia
  exact betaProduct_isRealRootedIn_Icc (by norm_num : (0 : ℝ) < 2) hu
    ((hw.mul hv).iterate_derivative_Icc hdeg)

/-- For nonzero kernels, composition raises the sum of their degrees by one. -/
theorem natDegree_kernelProduct {u v : ℝ[X]} (hu : u ≠ 0) (hv : v ≠ 0) :
    (kernelProduct u v).natDegree = u.natDegree + v.natDegree + 1 := by
  have hw : (X * (X + 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero)
  have hdeg : (X * (X + 1) * v).natDegree = 2 + v.natDegree := by
    rw [natDegree_mul hw hv]
    congr 1
    compute_degree
    norm_num
  have hd : (X * (X + 1) * v).derivative ≠ 0 :=
    derivative_ne_zero.mpr (by rw [hdeg]; lia)
  rw [kernelProduct, betaProduct, natDegree_derivProduct natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero 2)
    (betaCoeff_nonneg (by norm_num)) hu hd, natDegree_derivative, hdeg]
  lia

/-- The kernel algebra has no polynomial identity element. -/
theorem not_exists_kernelProduct_one : ¬ ∃ e : ℝ[X], ∀ v, kernelProduct e v = v := by
  rintro ⟨e, he⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    have h := he 1
    simp [kernelProduct, betaProduct, derivProduct_zero_left] at h
  have hdeg := congrArg natDegree (he 1)
  rw [natDegree_kernelProduct he0 one_ne_zero, natDegree_one] at hdeg
  lia

/-- At parameter two the generalized-diamond coefficient is `1/(j!(j+1)!)`. -/
theorem betaCoeff_two (j : ℕ) :
    betaCoeff 2 j = 1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
  have h (n : ℕ) : (ascPochhammer ℝ n).eval 2 = ((n + 1).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]
      push_cast
      ring
  rw [betaCoeff, h]

/-- The normal-ordered differential expansion of the zero-scalar normal form. -/
theorem normalForm_zero_apply_eq_sum (v p : ℝ[X]) :
    normalForm 0 v p = ∑ j ∈ Finset.range (v.natDegree + 1),
      C (1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) *
        (X * (X + 1)) ^ (j + 1) * (derivative^[j]) v * (derivative^[j + 1]) p := by
  rw [normalForm_apply, map_zero, zero_mul, zero_add, betaProduct, derivProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [betaCoeff_two, Function.iterate_succ_apply, pow_succ]
  ring

/-- The centralizer is exactly the polynomial algebra generated by `D`. -/
theorem commute_iff_existsUnique_aeval (d : ℕ) (q : ℕ → ℝ[X]) :
    Commute (Veronese.differentialSum d q) weightedDerivative ↔
      ∃! F : ℝ[X], Veronese.differentialSum d q = aeval weightedDerivative F := by
  refine ⟨existsUnique_aeval_of_commute d q, ?_⟩
  rintro ⟨F, hF, _⟩
  rw [hF]
  have h := (Commute.all F (X : ℝ[X])).map (aeval weightedDerivative)
  simpa only [aeval_X] using h

/-- The normal form is a finite-order polynomial-coefficient differential operator, with
explicit normal coefficients. -/
theorem normalForm_eq_differentialSum (c : ℝ) (v : ℝ[X]) :
    normalForm c v = Veronese.differentialSum (v.natDegree + 1)
      (fun j => if j = 0 then C c else
        C (betaCoeff 2 (j - 1)) * (X * (X + 1)) ^ j * (derivative^[j - 1]) v) := by
  apply LinearMap.ext
  intro p
  simp only [Veronese.differentialSum, LinearMap.sum_apply, Veronese.differentialTerm_apply]
  rw [Finset.sum_range_succ']
  simp only [ite_true, Function.iterate_zero, id_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ite_false, Nat.add_sub_cancel]
  rw [normalForm_apply, betaProduct, derivProduct, Finset.mul_sum, add_comm _ (C c * p)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.iterate_succ_apply, pow_succ]
  ring

/-- The order-zero coefficient is the value of a differential operator at `1`. -/
theorem differentialSum_apply_one (d : ℕ) (q : ℕ → ℝ[X]) :
    Veronese.differentialSum d q 1 = q 0 := by
  simp only [Veronese.differentialSum, LinearMap.sum_apply, Veronese.differentialTerm_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [iterate_derivative_one (Nat.pos_of_ne_zero hj), mul_zero]
  · simp

/-- The value at `x` extracts the first two normal coefficients. -/
theorem differentialSum_apply_X (d : ℕ) (q : ℕ → ℝ[X]) :
    Veronese.differentialSum (d + 1) q X = q 0 * X + q 1 := by
  have hz (j : ℕ) : (derivative^[j + 2]) (X : ℝ[X]) = 0 :=
    iterate_derivative_X (by lia)
  simp only [Veronese.differentialSum, LinearMap.sum_apply, Veronese.differentialTerm_apply]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [show ∀ j : ℕ, j + 1 + 1 = j + 2 from fun _ => rfl, hz, mul_zero,
    Finset.sum_const_zero, zero_add, Function.iterate_one, derivative_X, mul_one,
    Function.iterate_zero, id_eq]
  ring

/-- In normal order the scalar is `q₀` and the kernel satisfies the exact division
identity `q₁ = x(x+1)v`. -/
theorem normalForm_coefficients {d : ℕ} {q : ℕ → ℝ[X]} {c : ℝ} {v : ℝ[X]}
    (h : Veronese.differentialSum (d + 1) q = normalForm c v) :
    q 0 = C c ∧ q 1 = X * (X + 1) * v := by
  have h0 := congrArg (fun A : Module.End ℝ ℝ[X] => A 1) h
  rw [differentialSum_apply_one, normalForm_one] at h0
  refine ⟨h0, ?_⟩
  have h1 := congrArg (fun A : Module.End ℝ ℝ[X] => A X) h
  rw [differentialSum_apply_X, normalForm_X, h0] at h1
  exact add_left_cancel h1

end RealRooted.QuadraticDifferential
