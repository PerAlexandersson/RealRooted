module

public import RealRooted.Interlacing.QuadraticDifferentialOrbit
public import RealRooted.SimpleRoots
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import RealRooted.Wronskian.WeakForward
import RealRooted.Interlacing.RemainderCertificate
import RealRooted.Interlacing.Euclid
import RealRooted.OperatorMatrix.Directed
import RealRooted.OperatorInterlacingUpgrade.RootOrder
import RealRooted.Derivative.Algebra
import RealRooted.Linear

/-!
# Interlacing for quadratic PF operators

We specialize the monomial-chain upgrade to the normalized quadratic differential operator
of RealRooted issue #2108. The constant-start orbit consequently has weak adjacent interlacing.
The argument follows Sections 3 and 5 of the unpublished manuscript
`orbit-interlacing-propagation.md`, linked from that issue. `StrictInterl` here allows shared
and repeated roots.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The normalized quadratic operator preserves coefficientwise nonnegativity. -/
theorem HasNonnegCoeffs.rhoGammaOperator {p : ℝ[X]} (hp : HasNonnegCoeffs p)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    HasNonnegCoeffs (rhoGammaOperator ρ γ p) := by
  rw [rhoGammaOperator_eq, mul_assoc]
  exact ((hp.derivative.derivative.X_mul.add
    (hasNonnegCoeffs_C_mul hρ hp.derivative.X_mul)).add hp.X_mul).add
      (hasNonnegCoeffs_C_mul hγ hp)

/-- A nonzero nonnegative-coefficient input has nonzero image under the normalized operator. -/
theorem rhoGammaOperator_ne_zero {p : ℝ[X]} (hp : HasNonnegCoeffs p) (hp0 : p ≠ 0)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) : rhoGammaOperator ρ γ p ≠ 0 := by
  rw [rhoGammaOperator_eq, mul_assoc]
  rw [add_comm]
  apply add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
  · exact hasNonnegCoeffs_C_mul hγ hp
  · exact (hp.derivative.derivative.X_mul.add
      (hasNonnegCoeffs_C_mul hρ hp.derivative.X_mul)).add hp.X_mul
  · exact add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
      (hp.derivative.derivative.X_mul.add
        (hasNonnegCoeffs_C_mul hρ hp.derivative.X_mul)) hp.X_mul
      (mul_ne_zero X_ne_zero hp0)

/-- The image of a positive-degree monomial has a quadratic residual factor. -/
theorem rhoGammaOperator_X_pow_succ (ρ γ : ℝ) (n : ℕ) :
    rhoGammaOperator ρ γ (X ^ (n + 1)) =
      X ^ n * (X ^ 2 + C (ρ * (n + 1) + γ) * X + C ((n + 1 : ℝ) * n)) := by
  cases n with
  | zero =>
      simp only [zero_add, pow_one, rhoGammaOperator_eq, derivative_X, derivative_one,
        mul_zero, mul_one, pow_zero, CharP.cast_eq_zero, map_add, map_zero, add_zero,
        one_mul]
      ring
  | succ n =>
      rw [rhoGammaOperator_eq]
      simp only [derivative_X_pow_succ, derivative_C_mul]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
      simp only [pow_succ]
      ring

/-- Consecutive monomial images interlace for `ρ ≥ 2` and `γ ≥ 0`. -/
theorem strictInterl_rhoGammaOperator_X_pow {ρ γ : ℝ} (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (n : ℕ) : StrictInterl (rhoGammaOperator ρ γ (X ^ n))
      (rhoGammaOperator ρ γ (X ^ (n + 1))) := by
  have hρpos : 0 < ρ := by linarith
  rcases n with _ | _ | n
  · by_cases hγ0 : γ = 0
    · subst γ
      have h := (interlaces_one_linear (p := X + C ρ)
        (natDegree_X_add_C ρ)).toStrictInterl.mul_both_of_splits
          isRealRooted_X.2 X_ne_zero
      convert h using 1
      · simp only [pow_zero, rhoGammaOperator_eq, derivative_one,
          mul_zero, add_zero, mul_one, zero_add, map_zero]
      · simp only [zero_add, pow_one, rhoGammaOperator_eq, derivative_X, derivative_one,
          mul_zero, mul_one, map_zero, zero_mul, add_zero]
        ring
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
      have hbase := strictInterl_linear_of_remainder
        (a := 1) (b := γ) (p := 1) (d := ρ) (β := -ρ * γ)
        zero_lt_one zero_lt_one
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hρpos) hγpos)
      convert hbase using 1
      · simp only [pow_zero, rhoGammaOperator_eq, derivative_one, derivative_zero,
          mul_zero, add_zero, mul_one, zero_add, map_one, one_mul]
      · simp only [zero_add, pow_one, rhoGammaOperator_eq, derivative_X, derivative_one,
          mul_zero, mul_one, map_one, one_mul, neg_mul, map_neg, C_mul]
        ring
  · rw [rhoGammaOperator_X_pow_succ ρ γ 0, rhoGammaOperator_X_pow_succ ρ γ 1]
    have hbase := strictInterl_linear_of_remainder
        (a := 1) (b := ρ + γ) (p := 1) (d := ρ) (β := 2 - ρ * (ρ + γ))
        zero_lt_one zero_lt_one (by nlinarith [mul_nonneg hρpos.le hγ])
    have hmul := hbase.mul_both_of_splits isRealRooted_X.2 X_ne_zero
    convert hmul using 1
    · simp only [pow_zero, CharP.cast_eq_zero, zero_add, mul_one, C_add, mul_zero,
        map_zero, add_zero, one_mul, map_one]
      ring
    · simp only [pow_one, Nat.cast_one, C_add, C_mul, map_one, mul_one, one_mul,
        map_sub, map_ofNat, mul_eq_mul_left_iff, X_ne_zero, or_false]
      ring
  · rw [rhoGammaOperator_X_pow_succ ρ γ (n + 1),
      rhoGammaOperator_X_pow_succ ρ γ (n + 2)]
    let k : ℝ := n + 2
    let b := ρ * k + γ
    let c := k * (k - 1)
    let α := 2 * k - ρ * b
    let β := -ρ * c
    have hk : 2 ≤ k := by
      dsimp only [k]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hc : 0 < c := mul_pos (by linarith) (by linarith)
    have hsq : 4 ≤ ρ ^ 2 := by nlinarith
    have hα : α < 0 := by
      dsimp only [α, b]
      nlinarith [mul_nonneg hρpos.le hγ,
        mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ k by linarith)]
    have hcert : β ^ 2 - b * α * β + c * α ^ 2 < 0 := by
      have hid : β ^ 2 - b * α * β + c * α ^ 2 =
          c * (k ^ 2 * (4 - ρ ^ 2) - k * ρ ^ 2 - 2 * k * ρ * γ) := by
        dsimp only [β, c, b, α]; ring
      rw [hid]
      apply mul_neg_of_pos_of_neg hc
      have hterm : k ^ 2 * (4 - ρ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (by linarith)
      have hlast : 0 ≤ 2 * k * ρ * γ := by positivity
      have hmiddle : 0 < k * ρ ^ 2 := mul_pos (by linarith) (by nlinarith)
      linarith
    have hbase := strictInterl_quadratic_of_remainder
        (a := 1) (b := b) (c := c) (p := 1) (d := ρ) (α := α) (β := β)
        zero_lt_one zero_lt_one hα (by simpa only [one_mul] using hcert)
    have hmul := hbase.mul_both_of_splits (isRealRooted_X.2.pow (n + 1))
      (pow_ne_zero _ X_ne_zero)
    convert hmul using 1
    · simp only [pow_succ, pow_zero, one_mul, Nat.cast_add, Nat.cast_one, C_add,
        C_mul, map_natCast, map_one, map_ofNat, C_sub, mul_eq_mul_left_iff,
        mul_eq_zero, pow_eq_zero_iff', X_ne_zero, ne_eq, false_and, or_self,
        or_false, b, k, c]
      ring
    · simp only [pow_succ, pow_zero, one_mul, Nat.cast_add, Nat.cast_ofNat, C_add,
        C_mul, map_natCast, map_ofNat, map_one, C_sub, neg_mul, C_neg, b, k, c, α, β]
      ring

/-- The normalized quadratic operator is a real linear map. -/
@[expose] def rhoGammaLinearMap (ρ γ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := rhoGammaOperator ρ γ
  map_add' p q := by
    simp only [rhoGammaOperator_eq, derivative_add, mul_add]
    ring
  map_smul' a p := by
    simp only [smul_eq_C_mul, rhoGammaOperator_eq, derivative_mul, derivative_C,
      zero_mul, zero_add, Real.ringHom_apply, smul_add]
    ring

/-- The normalized operator preserves proper position in the PF cone. -/
theorem StrictInterl.rhoGammaOperator {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g)
    {ρ γ : ℝ} (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) :
    StrictInterl (rhoGammaOperator ρ γ f) (rhoGammaOperator ρ γ g) := by
  have hρ0 : 0 ≤ ρ := by linarith
  exact strictInterl_map_of_monomialChain (T := rhoGammaLinearMap ρ γ)
    (D := g.natDegree) hfg hf hg le_rfl
    (fun {_} hp => hp.rhoGammaOperator hρ0 hγ)
    (fun {_} hp hp0 _ => ⟨rhoGammaOperator_ne_zero hp.hasNonnegCoeffs hp0 hρ0 hγ,
      (hp.rhoGammaOperator_of_two_le hρ hγ).splits⟩)
    (fun n _ => strictInterl_rhoGammaOperator_X_pow hρ hγ n)

/-- Every constant-start orbit row is PF in the sufficient parameter region. -/
theorem IsQuadraticDifferentialOrbit.isPFPolynomial {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (n : ℕ) : IsPFPolynomial (P n) := by
  induction n with
  | zero => rw [hP.1]; exact IsPFPolynomial.one
  | succ n ih => rw [hP.2]; exact ih.rhoGammaOperator_of_two_le hρ hγ

/-- Consecutive constant-start orbit rows weakly interlace, including `γ = 0`. -/
theorem IsQuadraticDifferentialOrbit.strictInterl {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (n : ℕ) : StrictInterl (P n) (P (n + 1)) := by
  induction n with
  | zero =>
      rw [hP.1]
      exact (interlaces_one_linear (p := P 1)
        (hP.monic_and_natDegree_eq 1).2).toStrictInterl
  | succ n ih =>
      rw [hP.2 n, hP.2 (n + 1)]
      exact ih.rhoGammaOperator (hP.isPFPolynomial hρ hγ n).hasNonnegCoeffs
        (hP.isPFPolynomial hρ hγ (n + 1)).hasNonnegCoeffs hρ hγ

/-- The weak orbit relation has degree gap one, hence also satisfies `Interlaces`. -/
theorem IsQuadraticDifferentialOrbit.interlaces {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (n : ℕ) : Interlaces (P n) (P (n + 1)) := by
  exact (hP.strictInterl hρ hγ n).toInterlaces (by
    rw [(hP.monic_and_natDegree_eq n).2, (hP.monic_and_natDegree_eq (n + 1)).2])

/-- The factorization parameters of the normalized quadratic operator are positive. -/
private theorem exists_pos_quadraticPFOperator {ρ γ : ℝ} (hρ : 2 ≤ ρ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ p, rhoGammaOperator ρ γ p = quadraticPFOperator a b γ p := by
  let s := Real.sqrt (ρ ^ 2 - 4)
  have hs : s ^ 2 = ρ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsρ : s < ρ := by nlinarith
  refine ⟨(ρ + s) / 2, (ρ - s) / 2, by positivity, by positivity, ?_⟩
  intro p
  have hid (a b : ℝ) : quadraticPFOperator a b γ p =
      X * p.derivative.derivative + C (a + b) * X * p.derivative +
        C (a * b) * X * p + C γ * p := by
    rw [quadraticPFOperator_eq]
    simp only [affineDerivative, derivative_mul, derivative_C,
      zero_mul, zero_add, map_add, map_mul]
    ring
  have hprod : (ρ + s) / 2 * ((ρ - s) / 2) = 1 := by nlinarith
  have hsum : (ρ + s) / 2 + (ρ - s) / 2 = ρ := by ring
  rw [rhoGammaOperator_eq, hid, hsum, hprod, map_one, one_mul]

/-- A positive affine derivative has no common root with a simple input. -/
private theorem affineDerivative_no_common_root {p : ℝ[X]} (hp : HasSimpleRoots p)
    (a : ℝ) : ∀ r : ℝ, ¬ ((affineDerivative a p).IsRoot r ∧ p.IsRoot r) := by
  rintro r ⟨hg, hr⟩
  have hd := hp.eval_derivative_ne_zero hr
  have he : p.eval r = 0 := hr
  simp only [Polynomial.IsRoot.def, affineDerivative, eval_add, eval_mul, eval_C, he,
    mul_zero, add_zero] at hg
  exact hd hg

/-- The common-interlacer construction preserves simple strictly negative roots. -/
theorem IsPFPolynomial.hasSimpleRoots_quadraticPFOperator {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hs : HasSimpleRoots p) (hp0 : 0 < p.coeff 0)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasSimpleRoots (quadraticPFOperator a b c p) := by
  let g := affineDerivative a p
  have hgp := hp.interl_affineDerivative_self ha.le
  have hgpf : IsPFPolynomial g := hp.affineDerivative_of_nonneg ha.le
  have hg0 : g ≠ 0 := by
    apply add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero hp.derivative.hasNonnegCoeffs
      (hasNonnegCoeffs_C_mul ha.le hp.hasNonnegCoeffs)
    exact mul_ne_zero (C_ne_zero.mpr ha.ne') hs.ne_zero
  have hgstrict : StrictInterl g p := hgp.toStrictInterl_of_ne hg0 hs.ne_zero
  have hgsimple : HasSimpleRoots g :=
    (hgstrict.hasSimpleRoots_of_no_common_root (affineDerivative_no_common_root hs a)).1
  have hhpf := hgpf.affineDerivative_of_nonneg hb.le
  have hhg := hgpf.interl_affineDerivative_self hb.le
  have hgXh : Interl g (X * affineDerivative b g) :=
    (interl_iff_interl_X_mul hhpf hgpf).mp hhg
  have hgout : Interl g (quadraticPFOperator a b c p) := by
    rw [quadraticPFOperator_eq]
    exact interl_add_right_of_common_left_of_nonneg hgXh
      (hgp.C_mul_right_of_nonneg hc.le) hhpf.X_mul.hasNonnegCoeffs
      (hasNonnegCoeffs_C_mul hc.le hp.hasNonnegCoeffs)
  have hout0 : quadraticPFOperator a b c p ≠ 0 := by
    have hdeg := natDegree_quadraticPFOperator (c := c) hs.ne_zero ha hb
    intro hz
    rw [hz, natDegree_zero] at hdeg
    lia
  have hgoutstrict := hgout.toStrictInterl_of_ne hg0 hout0
  apply (hgoutstrict.hasSimpleRoots_of_no_common_root ?_).2
  rintro r ⟨hgr, hout⟩
  have hrle : r ≤ 0 := hgpf.roots_nonpos r ((mem_roots hg0).mpr hgr)
  have hgzero : 0 < g.eval 0 := by
    simp only [g, affineDerivative, eval_add, eval_mul, eval_C,
      ← coeff_zero_eq_eval_zero]
    exact add_pos_of_nonneg_of_pos (hp.derivative.hasNonnegCoeffs 0) (mul_pos ha hp0)
  have hrneg : r < 0 := lt_of_le_of_ne hrle (by
    intro hr0
    subst r
    exact hgzero.ne' hgr)
  have hgval : g.eval r = 0 := hgr
  have hder := hgsimple.eval_derivative_ne_zero hgr
  have hw := wronskian_eval_nonneg_of_strictInterl
    (hp.hasNonnegCoeffs.pos_leadingCoeff hs.ne_zero)
    (hgpf.hasNonnegCoeffs.pos_leadingCoeff hg0) hgstrict r
  have hsign : p.eval r * g.derivative.eval r ≤ 0 := by
    simpa only [wronskian, eval_sub, eval_mul, hgval, zero_mul, zero_sub, neg_nonneg, mul_comm]
      using hw
  have heout : r * g.derivative.eval r + c * p.eval r = 0 := by
    rw [quadraticPFOperator_eq] at hout
    change (X * affineDerivative b g + C c * p).IsRoot r at hout
    simpa only [Polynomial.IsRoot.def, eval_add, eval_mul, eval_X, eval_C,
      affineDerivative, hgval, mul_zero, add_zero] using hout
  have hnegative : r * g.derivative.eval r ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hrneg (sq_pos_of_ne_zero hder)
  have hmul := congrArg (fun z : ℝ => z * g.derivative.eval r) heout
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le hsign]

/-- Positive `γ` preserves simplicity of PF inputs with positive constant coefficient. -/
theorem IsPFPolynomial.hasSimpleRoots_rhoGammaOperator {p : ℝ[X]}
    (hp : IsPFPolynomial p) (hs : HasSimpleRoots p) (hp0 : 0 < p.coeff 0)
    {ρ γ : ℝ} (hρ : 2 ≤ ρ) (hγ : 0 < γ) :
    HasSimpleRoots (rhoGammaOperator ρ γ p) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pos_quadraticPFOperator (γ := γ) hρ
  rw [hab]
  exact hp.hasSimpleRoots_quadraticPFOperator hs hp0 ha hb hγ

/-- The constant coefficient of a constant-start orbit is `γ ^ n`. -/
theorem IsQuadraticDifferentialOrbit.coeff_zero {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) : (P n).coeff 0 = γ ^ n := by
  induction n with
  | zero => simp only [hP.1, AddMonoidAlgebra.coeff_one_zero, pow_zero]
  | succ n ih =>
      simp only [hP.2 n, rhoGammaOperator_eq, coeff_zero_eq_eval_zero,
        eval_add, eval_mul, eval_X, eval_C, zero_mul, mul_zero, add_zero, zero_add]
      rw [← coeff_zero_eq_eval_zero, ih, pow_succ]
      ring

/-- Every constant-start row has simple roots for `ρ ≥ 2` and `γ > 0`. -/
theorem IsQuadraticDifferentialOrbit.hasSimpleRoots {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 < γ)
    (n : ℕ) : HasSimpleRoots (P n) := by
  induction n with
  | zero => rw [hP.1]; exact hasSimpleRoots_of_natDegree_le_one one_ne_zero (by simp)
  | succ n ih =>
      rw [hP.2 n]
      exact (hP.isPFPolynomial hρ hγ.le n).hasSimpleRoots_rhoGammaOperator ih
        (by rw [hP.coeff_zero n]; positivity) hρ hγ

/-- Every root of a positive-parameter constant-start orbit is strictly negative. -/
theorem IsQuadraticDifferentialOrbit.isRoot_neg {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 < γ)
    (n : ℕ) {r : ℝ} (hr : (P n).IsRoot r) : r < 0 := by
  have hmono := (hP.monic_and_natDegree_eq n).1
  have hrle := (hP.isPFPolynomial hρ hγ.le n).roots_nonpos r ((mem_roots hmono.ne_zero).mpr hr)
  apply lt_of_le_of_ne hrle
  intro hr0
  subst r
  have hp0 : 0 < (P n).coeff 0 := by rw [hP.coeff_zero n]; positivity
  exact hp0.ne' (by simpa only [coeff_zero_eq_eval_zero] using (Polynomial.IsRoot.def.mp hr))

/-- The canonical constant-start orbit, used to vary the constant parameter. -/
@[expose] def quadraticDifferentialOrbit (ρ γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => rhoGammaOperator ρ γ (quadraticDifferentialOrbit ρ γ n)

/-- The canonical sequence satisfies the constant-start orbit equations. -/
theorem isQuadraticDifferentialOrbit (ρ γ : ℝ) :
    IsQuadraticDifferentialOrbit (quadraticDifferentialOrbit ρ γ) ρ γ := by
  exact ⟨rfl, fun _ => rfl⟩

/-- The orbit equations uniquely determine every row. -/
theorem IsQuadraticDifferentialOrbit.eq {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) :
    P n = quadraticDifferentialOrbit ρ γ n := by
  induction n with
  | zero => exact hP.1
  | succ n ih => rw [hP.2, ih]; rfl

private theorem rhoGammaOperator_eq_add_smul (ρ γ : ℝ) (p : ℝ[X]) :
    rhoGammaOperator ρ γ p = rhoGammaLinearMap ρ 0 p + γ • p := by
  change rhoGammaOperator ρ γ p = rhoGammaOperator ρ 0 p + γ • p
  simp only [rhoGammaOperator_eq, smul_eq_C_mul, map_zero, zero_mul, add_zero]

/-- Differentiation in `γ` gives the Appell identity after every real linear functional. -/
theorem hasDerivAt_quadraticDifferentialOrbit (ρ γ : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt (fun t => L (quadraticDifferentialOrbit ρ t n))
      ((n : ℝ) * L (quadraticDifferentialOrbit ρ γ (n - 1))) γ := by
  induction n generalizing L with
  | zero => simpa only [quadraticDifferentialOrbit, Nat.cast_zero, zero_mul] using
      hasDerivAt_const γ (L 1)
  | succ n ih =>
      have h := (ih (L.comp (rhoGammaLinearMap ρ 0))).add
        ((hasDerivAt_id γ).mul (ih L))
      have hfun : (fun t => L (quadraticDifferentialOrbit ρ t (n + 1))) =
          (fun t => L (rhoGammaLinearMap ρ 0 (quadraticDifferentialOrbit ρ t n)) +
            t * L (quadraticDifferentialOrbit ρ t n)) := by
        funext t
        rw [quadraticDifferentialOrbit, rhoGammaOperator_eq_add_smul, map_add, map_smul]
        rfl
      rw [hfun]
      apply h.congr_deriv
      simp only [LinearMap.comp_apply, Nat.cast_add, Nat.cast_one, id_eq, one_mul,
        Nat.add_sub_cancel]
      cases n with
      | zero => simp
      | succ n =>
          simp only [Nat.add_sub_cancel, quadraticDifferentialOrbit,
            rhoGammaOperator_eq_add_smul, map_add, map_smul, Nat.cast_add,
            Nat.cast_one, smul_eq_mul]
          ring

/-- In an Appell parameter family, weak interlacing throughout the positive parameter interval
and simple roots force adjacent rows to have no common real root. The proof differentiates the
nonnegative Wronskian at a contact and descends to the constant row. -/
theorem no_common_root_of_appell_parameter
    {P : ℕ → ℝ → ℝ[X]} (hzero : ∀ t, P 0 t = 1)
    (hpos : ∀ t, 0 < t → ∀ n, HasPosLeadingCoeff (P n t))
    (hinterl : ∀ t, 0 < t → ∀ n, StrictInterl (P n t) (P (n + 1) t))
    (hsimple : ∀ t, 0 < t → ∀ n, HasSimpleRoots (P n t))
    (hderiv : ∀ n t r, HasDerivAt (fun s => (P (n + 1) s).eval r)
      ((n + 1 : ℝ) * (P n t).eval r) t)
    (hderiv' : ∀ n t r, HasDerivAt (fun s => (P (n + 1) s).derivative.eval r)
      ((n + 1 : ℝ) * (P n t).derivative.eval r) t)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (r : ℝ) :
    ¬ ((P n t).IsRoot r ∧ (P (n + 1) t).IsRoot r) := by
  induction n with
  | zero =>
      simp only [hzero, Polynomial.IsRoot.def, eval_one, one_ne_zero, zero_add,
        false_and, not_false_eq_true]
  | succ n ih =>
      rintro ⟨hp, hq⟩
      let W : ℝ → ℝ := fun s =>
        (P (n + 1) s).eval r * (P (n + 2) s).derivative.eval r -
          (P (n + 1) s).derivative.eval r * (P (n + 2) s).eval r
      have hW : W t = 0 := by
        simp only [W, Polynomial.IsRoot.def.mp hp, Polynomial.IsRoot.def.mp hq,
          zero_mul, mul_zero, sub_zero]
      have hmin : IsLocalMin W t := by
        apply Filter.Eventually.mono (Ioi_mem_nhds ht)
        intro s hs
        rw [hW]
        simpa only [W, wronskian, eval_sub, eval_mul] using
          wronskian_eval_nonneg_of_strictInterl (hpos s hs (n + 2))
            (hpos s hs (n + 1)) (hinterl s hs (n + 1)) r
      have hD := ((hderiv n t r).mul (hderiv' (n + 1) t r)).sub
        ((hderiv' n t r).mul (hderiv (n + 1) t r))
      have hz := hmin.hasDerivAt_eq_zero hD
      have hne := (hsimple t ht (n + 2)).eval_derivative_ne_zero hq
      have hpval : (P (n + 1) t).eval r = 0 := hp
      have hqval : (P (n + 2) t).eval r = 0 := hq
      simp only [hpval, hqval, zero_mul, mul_zero, add_zero, sub_zero] at hz
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hprev : (P n t).eval r = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)).resolve_left hn
      exact ih ⟨hprev, hp⟩

/-- Positive-parameter constant-start orbit rows have no common root with their successor. -/
theorem IsQuadraticDifferentialOrbit.no_common_root {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 < γ)
    (n : ℕ) (r : ℝ) : ¬ ((P n).IsRoot r ∧ (P (n + 1)).IsRoot r) := by
  rw [hP.eq n, hP.eq (n + 1)]
  apply no_common_root_of_appell_parameter
    (P := fun n t => quadraticDifferentialOrbit ρ t n)
    (fun _ => rfl) (fun t _ k =>
      hasPosLeadingCoeff_of_monic
        ((isQuadraticDifferentialOrbit ρ t).monic_and_natDegree_eq k).1)
    (fun t ht k => (isQuadraticDifferentialOrbit ρ t).strictInterl hρ ht.le k)
    (fun t ht k => (isQuadraticDifferentialOrbit ρ t).hasSimpleRoots hρ ht k)
    (fun k t r => by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        AlgHom.toLinearMap_apply, aeval_def, Algebra.algebraMap_self, eval₂_id] using
        hasDerivAt_quadraticDifferentialOrbit ρ t (aeval r).toLinearMap (k + 1))
    (fun k t r => by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_def, Algebra.algebraMap_self,
        eval₂_id] using
        hasDerivAt_quadraticDifferentialOrbit ρ t
          ((aeval r).toLinearMap.comp derivative) (k + 1)) hγ n r

/-- Consecutive positive-parameter constant-start orbit rows are coprime. Together with their
interlacing and simplicity, this gives genuine strict separation. -/
theorem IsQuadraticDifferentialOrbit.isCoprime {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 < γ)
    (n : ℕ) : IsCoprime (P n) (P (n + 1)) := by
  exact (hP.strictInterl hρ hγ.le n).isCoprime_iff_no_common_root.mpr
    (hP.no_common_root hρ hγ n)

/-- The `ρ = 2`, `γ = 1` normalization associated with A271705 has simple negative roots
and genuine separation between adjacent rows, at every rank. -/
theorem quadraticDifferentialOrbit_two_one (n : ℕ) :
    Interlaces (quadraticDifferentialOrbit 2 1 n) (quadraticDifferentialOrbit 2 1 (n + 1)) ∧
      HasSimpleRoots (quadraticDifferentialOrbit 2 1 n) ∧
      (∀ r, (quadraticDifferentialOrbit 2 1 n).IsRoot r → r < 0) ∧
      IsCoprime (quadraticDifferentialOrbit 2 1 n) (quadraticDifferentialOrbit 2 1 (n + 1)) := by
  have hP := isQuadraticDifferentialOrbit 2 1
  exact ⟨hP.interlaces le_rfl zero_le_one n,
    hP.hasSimpleRoots le_rfl zero_lt_one n,
    fun _ hr => hP.isRoot_neg le_rfl zero_lt_one n hr,
    hP.isCoprime le_rfl zero_lt_one n⟩

end RealRooted
