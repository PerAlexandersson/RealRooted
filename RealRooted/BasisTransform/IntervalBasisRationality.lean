module

public import RealRooted.BasisTransform.IntervalBasisMaps
public import Mathlib.FieldTheory.RatFunc.Basic
import RealRooted.DerivativeRecurrence.Degree
import RealRooted.MaWang.EndpointRecurrence
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Rationality necessity for normalized affine endpoint families

For the normalized endpoint recurrence
`P₀ = 1`, `(n + 1) P_{n+1} = (a x + b - d n) P_n + x (x + 1) P_n'` with `a > 0`
and arbitrary real `b`, `d`, we prove that an eventual pure-lag recurrence over
`ℝ(x)` (equivalently, a rational generating function over `ℝ(x)`) forces
`d ≠ 0` and `a ∈ ℤ_{>0}`.  Combined with the interval trichotomy this gives the
necessity half of Theorem 2 in RealRooted issue #2192: inside the confined class,
`d = ±1/r` and `a` is a positive integer.

The proof does not need the closed form of the generating function.  A
polynomial relation over `ℝ[x]` survives two specializations which only use the
recurrence itself:

* evaluation at `x = 0` and `x = -1`, giving the sequences with generating
  functions `(1 + d t)^{b/d}` and `(1 + d t)^{(b-a)/d}`; for `d = 0` these are
  `exp (b t)` and `exp ((b - a) t)`, and one of them is not rational since `a ≠ 0`;
* the top coefficients `[x^n] P_n = a (a+1) ⋯ (a+n-1) / n!`, with generating
  function `(1 - t)^{-a}`, which is rational only for integral `a`.

Both numerical facts follow from the polynomial identity
`(1 - β t) (V N' - V' N) = α V N` satisfied by any rational solution `N / V` of
`(1 - β t) F' = α F`, by comparing top coefficients (`β = 0`) or the orders of
vanishing at `t = 1` (`β = 1`).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ## Rational sequences and specializations -/

/-- A sequence is annihilated, after finitely many coefficients, by a nonzero
polynomial in the series variable. -/
private def EventuallyAnnihilated {R : Type*} [CommRing R] (c : ℕ → R) : Prop :=
  ∃ V : R[X], V ≠ 0 ∧ ∃ M : ℕ, ∀ m, M ≤ m →
    PowerSeries.coeff m ((V : PowerSeries R) * PowerSeries.mk c) = 0

/-- Clearing denominators turns a rational generating function over `ℝ(x)`
into a polynomial relation over `ℝ[x]`. -/
private lemma eventuallyAnnihilated_of_ratFunc {P : ℕ → ℝ[X]} (D N : (RatFunc ℝ)[X])
    (hD : D ≠ 0)
    (hgen : (D : PowerSeries (RatFunc ℝ)) *
        PowerSeries.mk (fun n => algebraMap ℝ[X] (RatFunc ℝ) (P n)) = N) :
    EventuallyAnnihilated P := by
  obtain ⟨b, -, hW⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℝ[X]) D
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℝ[X]) D,
    (IsLocalization.integerNormalization_eq_zero_iff (M := nonZeroDivisors ℝ[X]) le_rfl
      D).not.mpr hD, N.natDegree + 1, fun m hm => ?_⟩
  have hN : PowerSeries.coeff m (N : PowerSeries (RatFunc ℝ)) = 0 := by
    rw [Polynomial.coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (by lia)
  rw [← hgen, PowerSeries.coeff_mul] at hN
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at hN
  apply IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  have hcoeff : ∀ i, algebraMap ℝ[X] (RatFunc ℝ)
      ((IsLocalization.integerNormalization (nonZeroDivisors ℝ[X]) D).coeff i) =
        algebraMap ℝ[X] (RatFunc ℝ) b * D.coeff i := fun i => by
    rw [← Polynomial.coeff_map, hW, Algebra.smul_def, Polynomial.algebraMap_apply, coeff_C_mul]
  simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk, map_sum,
    map_mul, map_zero, hcoeff, mul_assoc, ← Finset.mul_sum, hN, mul_zero]

/-- A polynomial relation over `ℝ[x]` specializes to a nontrivial relation for
the values at any point `c`, after dividing out the largest power of `x - c`. -/
private lemma eventuallyAnnihilated_eval {P : ℕ → ℝ[X]} (hP : EventuallyAnnihilated P)
    (c : ℝ) : EventuallyAnnihilated (fun n => (P n).eval c) := by
  obtain ⟨W, hW, M, hM⟩ := hP
  suffices h : ∀ k (W : (ℝ[X])[X]), W.leadingCoeff.natDegree = k → W ≠ 0 →
      (∀ m, M ≤ m →
        PowerSeries.coeff m ((W : PowerSeries ℝ[X]) * PowerSeries.mk P) = 0) →
      EventuallyAnnihilated (fun n => (P n).eval c) from h _ W rfl hW hM
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hk hW hM
  by_cases hmap : W.map (evalRingHom c) = 0
  · have hdvd : C (X - C c) ∣ W := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      rw [dvd_iff_isRoot, IsRoot, ← coe_evalRingHom, ← Polynomial.coeff_map, hmap,
        coeff_zero]
    obtain ⟨W₂, rfl⟩ := hdvd
    have hW₂ : W₂ ≠ 0 := right_ne_zero_of_mul hW
    refine ih _ ?_ W₂ rfl hW₂ fun m hm => ?_
    · rw [← hk, leadingCoeff_mul, leadingCoeff_C,
        natDegree_mul (X_sub_C_ne_zero c) (leadingCoeff_ne_zero.2 hW₂), natDegree_X_sub_C]
      lia
    · have h := hM m hm
      rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, PowerSeries.coeff_C_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (X_sub_C_ne_zero c)
  · refine ⟨W.map (evalRingHom c), hmap, M, fun m hm => ?_⟩
    have h := congrArg (eval c) (hM m hm)
    simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk,
      eval_finsetSum, eval_mul, eval_zero] at h
    simpa only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk,
      Polynomial.coeff_map, coe_evalRingHom] using h

/-- A polynomial relation over `ℝ[x]` for rows of degree at most `n` gives a
nontrivial relation for the coefficients `[x^n] P_n`. -/
private lemma eventuallyAnnihilated_coeff_self {P : ℕ → ℝ[X]}
    (hP : EventuallyAnnihilated P) (hdeg : ∀ n, (P n).natDegree ≤ n) :
    EventuallyAnnihilated (fun n => (P n).coeff n) := by
  classical
  obtain ⟨W, hW, M, hM⟩ := hP
  obtain ⟨e, he⟩ : ∃ e, e = W.support.sup (fun j => (W.coeff j).natDegree +
      (W.natDegree - j)) := ⟨_, rfl⟩
  have hle : ∀ j ∈ W.support, (W.coeff j).natDegree + (W.natDegree - j) ≤ e :=
    fun j hj => he ▸ Finset.le_sup (f := fun j => (W.coeff j).natDegree +
      (W.natDegree - j)) hj
  obtain ⟨V, hV⟩ : ∃ V : ℝ[X], ∀ j, V.coeff j =
      (W.coeff j).coeff (e + j - W.natDegree) := by
    refine ⟨∑ j ∈ W.support, monomial j ((W.coeff j).coeff (e + j - W.natDegree)),
      fun j => ?_⟩
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · exact coeff_monomial_same _ _
    · exact fun i _ hij => coeff_monomial_of_ne _ (Ne.symm hij)
    · intro hj
      rw [coeff_monomial_same, notMem_support_iff.1 hj, coeff_zero]
  have key : ∀ m, (PowerSeries.coeff m ((W : PowerSeries ℝ[X]) *
      PowerSeries.mk P)).coeff (e + m - W.natDegree) =
        PowerSeries.coeff m ((V : PowerSeries ℝ) *
          PowerSeries.mk fun n => (P n).coeff n) := by
    intro m
    simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk,
      finsetSum_coeff]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hV]
    by_cases hj : p.1 ∈ W.support
    · have h₁ := hle p.1 hj
      have h₂ := le_natDegree_of_mem_supp p.1 hj
      rw [show e + m - W.natDegree = (e + p.1 - W.natDegree) + p.2 by lia]
      exact coeff_mul_add_eq_of_natDegree_le (by lia) (hdeg p.2)
    · rw [notMem_support_iff.1 hj]
      simp
  obtain ⟨j₀, hj₀, hj₀e⟩ := Finset.exists_mem_eq_sup W.support (support_nonempty.2 hW)
    (fun j => (W.coeff j).natDegree + (W.natDegree - j))
  have he₀ : e = (W.coeff j₀).natDegree + (W.natDegree - j₀) := he.trans hj₀e
  have hj₀le := le_natDegree_of_mem_supp j₀ hj₀
  refine ⟨V, fun hV0 => ?_, M, fun m hm => by rw [← key, hM m hm, coeff_zero]⟩
  have h := hV j₀
  rw [hV0, coeff_zero, show e + j₀ - W.natDegree = (W.coeff j₀).natDegree by lia] at h
  exact mem_support_iff.1 hj₀ (leadingCoeff_eq_zero.1 h.symm)

/-! ## Rational solutions of first-order equations -/

/-- A rational solution `N / V` of `(1 - β t) F' = α F` gives a polynomial
identity between `V` and `N`. -/
private lemma firstOrder_polynomial_identity {c : ℕ → ℝ} {α β : ℝ} (hc0 : c 0 ≠ 0)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) = (α + β * n) * c n)
    (h : EventuallyAnnihilated c) :
    ∃ V N : ℝ[X], V ≠ 0 ∧ N ≠ 0 ∧
      (1 - C β * X) * (V * derivative N - derivative V * N) = C α * V * N := by
  obtain ⟨V, hV, M, hM⟩ := h
  set F := PowerSeries.mk c with hFdef
  set N := PowerSeries.trunc M ((V : PowerSeries ℝ) * F)
  have hVF : (V : PowerSeries ℝ) * F = N := by
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    · exact hM m (not_lt.1 hm)
  have hF : ((1 - C β * X : ℝ[X]) : PowerSeries ℝ) * PowerSeries.derivative (R := ℝ) F =
      ((C α : ℝ[X]) : PowerSeries ℝ) * F := by
    ext n
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, hFdef, PowerSeries.coeff_mk]
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul]
      linear_combination hrec 0
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      have h := hrec (n + 1)
      push_cast at h ⊢
      linear_combination h
  refine ⟨V, N, hV, fun hN0 => ?_, ?_⟩
  · rw [hN0, Polynomial.coe_zero] at hVF
    rcases mul_eq_zero.1 hVF with h | h
    · exact hV (Polynomial.coe_eq_zero_iff.1 h)
    · exact hc0 (by simpa [hFdef] using congrArg (PowerSeries.coeff 0) h)
  · rw [← Polynomial.coe_inj]
    have hd := congrArg (PowerSeries.derivative (R := ℝ)) hVF
    rw [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe,
      smul_eq_mul, smul_eq_mul] at hd
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one] at hF ⊢
    linear_combination
      (-((1 - ((C β : ℝ[X]) : PowerSeries ℝ) * ((X : ℝ[X]) : PowerSeries ℝ)) *
        (V : PowerSeries ℝ))) * hd +
      ((1 - ((C β : ℝ[X]) : PowerSeries ℝ) * ((X : ℝ[X]) : PowerSeries ℝ)) *
        ((derivative V : ℝ[X]) : PowerSeries ℝ) +
        ((C α : ℝ[X]) : PowerSeries ℝ) * (V : PowerSeries ℝ)) * hVF +
      (V : PowerSeries ℝ) * (V : PowerSeries ℝ) * hF

/-- The top coefficient of `p * q'` in degree `deg p + deg q` vanishes. -/
private lemma coeff_mul_derivative_natDegree_add (p q : ℝ[X]) :
    (p * derivative q).coeff (p.natDegree + q.natDegree) = 0 := by
  by_cases hq : q.natDegree = 0
  · rw [derivative_of_natDegree_zero hq, mul_zero, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
      (Nat.add_lt_add_left (natDegree_derivative_lt hq) _))

/-- The exponential sequence `α^n / n!` with `α ≠ 0` has no rational generating
function. -/
private lemma not_eventuallyAnnihilated_exp {c : ℕ → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hc0 : c 0 ≠ 0) (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) = α * c n) :
    ¬ EventuallyAnnihilated c := by
  intro h
  obtain ⟨V, N, hV, hN, hid⟩ := firstOrder_polynomial_identity (β := 0) hc0
    (fun n => by rw [zero_mul, add_zero]; exact hrec n) h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (V.natDegree + N.natDegree)) hid
  have h₁ := coeff_mul_derivative_natDegree_add V N
  have h₂ : (derivative V * N).coeff (V.natDegree + N.natDegree) = 0 := by
    rw [mul_comm, add_comm]
    exact coeff_mul_derivative_natDegree_add N V
  simp only [map_zero, zero_mul, sub_zero, one_mul, coeff_sub, h₁, h₂, mul_assoc,
    coeff_C_mul, coeff_mul_degree_add_degree] at hcoeff
  exact mul_ne_zero hα (mul_ne_zero (leadingCoeff_ne_zero.2 hV)
    (leadingCoeff_ne_zero.2 hN)) hcoeff.symm

/-- Multiplying the derivative of `(x - c)^k f` by `x - c` keeps the factor
`(x - c)^k`. -/
private lemma X_sub_C_mul_derivative_pow_mul (c : ℝ) (k : ℕ) (f : ℝ[X]) :
    (X - C c) * derivative ((X - C c) ^ k * f) =
      (X - C c) ^ k * ((k : ℝ[X]) * f + (X - C c) * derivative f) := by
  rw [derivative_mul, derivative_X_sub_C_pow, C_eq_natCast]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    ring

/-- The sequence `a (a+1) ⋯ (a+n-1) / n!`, with generating function
`(1 - t)^{-α}`, is rational only when `α` is an integer; for `α > 0` it is a
positive integer. -/
private lemma eq_natCast_of_eventuallyAnnihilated_binomial {c : ℕ → ℝ} {α : ℝ}
    (hα : 0 < α) (hc0 : c 0 ≠ 0)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) = (α + n) * c n)
    (h : EventuallyAnnihilated c) : ∃ k : ℕ, 0 < k ∧ α = k := by
  obtain ⟨V, N, hV, hN, hid⟩ := firstOrder_polynomial_identity (β := 1) hc0
    (fun n => by rw [one_mul]; exact hrec n) h
  obtain ⟨V₁, hV₁, hV₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd V hV 1
  obtain ⟨N₁, hN₁, hN₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd N hN 1
  have hv : V₁.eval 1 ≠ 0 := fun h => hV₁d (dvd_iff_isRoot.2 h)
  have hn : N₁.eval 1 ≠ 0 := fun h => hN₁d (dvd_iff_isRoot.2 h)
  generalize V.rootMultiplicity 1 = p at hV₁
  generalize N.rootMultiplicity 1 = q at hN₁
  subst hV₁ hN₁
  have hdV := X_sub_C_mul_derivative_pow_mul 1 p V₁
  have hdN := X_sub_C_mul_derivative_pow_mul 1 q N₁
  simp only [map_one] at hid hdV hdN
  have hu : (X - 1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have key : ((X - 1 : ℝ[X]) ^ p * (X - 1) ^ q) *
      (((p : ℝ[X]) - (q : ℝ[X]) - C α) * V₁ * N₁ -
        (X - 1) * (V₁ * derivative N₁ - derivative V₁ * N₁)) = 0 := by
    linear_combination hid + (X - 1 : ℝ[X]) ^ p * V₁ * hdN - (X - 1 : ℝ[X]) ^ q * N₁ * hdV
  have hbr := (mul_eq_zero.1 key).resolve_left
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu))
  have hev : ((p : ℝ) - q - α) * V₁.eval 1 * N₁.eval 1 = 0 := by
    have := congrArg (eval 1) hbr
    simp only [eval_sub, eval_mul, eval_natCast, eval_C, eval_X, eval_one, sub_self,
      zero_mul, sub_zero, eval_zero] at this
    exact this
  have hpq : (p : ℝ) - q - α = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hev).resolve_right hn)).resolve_right hv
  have hqp : q < p := by exact_mod_cast (show (q : ℝ) < p by linarith)
  exact ⟨p - q, Nat.sub_pos_of_lt hqp, by rw [Nat.cast_sub hqp.le]; linarith⟩

/-! ## The normalized affine endpoint recurrence -/

/-- Natural degree of the endpoint quadratic `X (X + c)`; copied from
`RealRooted.MaWang.EndpointMultiplicity`. -/
private lemma natDegree_endpointQuadratic_le (c : ℝ) :
    (X * (X + C c) : ℝ[X]).natDegree ≤ 2 := by
  calc
    (X * (X + C c) : ℝ[X]).natDegree ≤ X.natDegree + (X + C c).natDegree :=
      natDegree_mul_le
    _ ≤ 1 + 1 := Nat.add_le_add (by simp)
      (natDegree_add_le_of_degree_le (by simp) (by rw [natDegree_C]; simp))
    _ = 2 := by simp

/-- Coefficient of the endpoint step one degree above the input; copied from
`RealRooted.MaWang.EndpointMultiplicity`. -/
private lemma endpointStep_coeff_succ (c a b : ℝ) (p : ℝ[X]) :
    (MaWang.endpointStep c a b p).coeff (p.natDegree + 1) =
      (a + p.natDegree) * p.leadingCoeff := by
  have h0 := coeff_mul_iterate_derivative_of_natDegree_le (d := 1) (j := 0) (D := p.natDegree)
    (natDegree_linear_le (a := a) (b := b)) le_rfl
  have h1 := coeff_mul_iterate_derivative_of_natDegree_le (d := 1) (j := 1) (D := p.natDegree)
    (natDegree_endpointQuadratic_le c) le_rfl
  simp only [Function.iterate_zero, id_eq, Nat.descFactorial_zero, Nat.cast_one, mul_one,
    Function.iterate_one, Nat.descFactorial_one] at h0 h1
  rw [MaWang.endpointStep, coeff_add, h0, h1, leadingCoeff]
  simp
  ring

/-- Evaluation of the unit-window endpoint step at `-1`. -/
private lemma endpointStep_one_eval_neg_one (a β : ℝ) (p : ℝ[X]) :
    (MaWang.endpointStep 1 a β p).eval (-1) = (β - a) * p.eval (-1) := by
  simp only [MaWang.endpointStep, map_one, eval_add, eval_mul, eval_C, eval_X, eval_one]
  ring

section Sequence

variable {P : ℕ → ℝ[X]} {a b d : ℝ}

/-- Rows of the normalized affine endpoint recurrence have degree `n` and positive
leading coefficient. -/
private lemma affineEndpoint_natDegree (ha : 0 < a)
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n))
    (hzero : P 0 = 1) (n : ℕ) :
    (P n).natDegree = n ∧ HasPosLeadingCoeff (P n) := by
  induction n with
  | zero => simp [hzero, HasPosLeadingCoeff]
  | succ n ih =>
    obtain ⟨hdeg, hpos⟩ := MaWang.endpointStep_natDegree_eq_and_leadingCoeff_pos
      (c := 1) (b := b - d * n) ha ih.2
    rw [hrec n, natDegree_C_mul (by positivity), hdeg, ih.1]
    exact ⟨rfl, hasPosLeadingCoeff_C_mul (by positivity) hpos⟩

/-- The top coefficients satisfy `(n + 1) ℓ_{n+1} = (a + n) ℓ_n`. -/
private lemma affineEndpoint_coeff_self_succ (ha : 0 < a)
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n))
    (hzero : P 0 = 1) (n : ℕ) :
    ((n : ℝ) + 1) * (P (n + 1)).coeff (n + 1) = (a + n) * (P n).coeff n := by
  have hdeg := (affineEndpoint_natDegree ha hrec hzero n).1
  have h := endpointStep_coeff_succ 1 a (b - d * n) (P n)
  rw [hdeg] at h
  rw [hrec n, coeff_C_mul, h, leadingCoeff, hdeg, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Values at `x = 0` satisfy `(n + 1) P_{n+1}(0) = (b - d n) P_n(0)`. -/
private lemma affineEndpoint_eval_zero_succ
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n)) (n : ℕ) :
    ((n : ℝ) + 1) * (P (n + 1)).eval 0 = (b - d * n) * (P n).eval 0 := by
  rw [hrec n, eval_mul, eval_C, MaWang.endpointStep_eval_zero, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Values at `x = -1` satisfy `(n + 1) P_{n+1}(-1) = (b - d n - a) P_n(-1)`. -/
private lemma affineEndpoint_eval_neg_one_succ
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n)) (n : ℕ) :
    ((n : ℝ) + 1) * (P (n + 1)).eval (-1) = (b - d * n - a) * (P n).eval (-1) := by
  rw [hrec n, eval_mul, eval_C, endpointStep_one_eval_neg_one, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Rationality over `ℝ[x]` forces `d ≠ 0` and a positive integral `a`. -/
private theorem affineEndpoint_parameters_of_annihilated (ha : 0 < a)
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n))
    (hzero : P 0 = 1) (h : EventuallyAnnihilated P) :
    d ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ a = k := by
  refine ⟨fun hd => ?_, eq_natCast_of_eventuallyAnnihilated_binomial ha (by simp [hzero])
    (affineEndpoint_coeff_self_succ ha hrec hzero)
    (eventuallyAnnihilated_coeff_self h fun n =>
      (affineEndpoint_natDegree ha hrec hzero n).1.le)⟩
  subst hd
  rcases eq_or_ne b 0 with hb | hb
  · refine not_eventuallyAnnihilated_exp (α := b - a) (by linarith) (by simp [hzero])
      (fun n => ?_) (eventuallyAnnihilated_eval h (-1))
    simpa using affineEndpoint_eval_neg_one_succ hrec n
  · refine not_eventuallyAnnihilated_exp hb (by simp [hzero]) (fun n => ?_)
      (eventuallyAnnihilated_eval h 0)
    simpa using affineEndpoint_eval_zero_succ hrec n

/-- **Rationality necessity** (issue #2192, Theorem 2, necessity, arbitrary real
`a > 0`, `b`, `d`).  If the rows of the normalized affine endpoint recurrence have
a rational generating function over `ℝ(x)`, then `d ≠ 0` and `a` is a positive
integer. -/
theorem normalizedAffineEndpoint_rational_parameters (ha : 0 < a)
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n))
    (hzero : P 0 = 1) (D N : (RatFunc ℝ)[X]) (hD : D ≠ 0)
    (hgen : (D : PowerSeries (RatFunc ℝ)) *
        PowerSeries.mk (fun n => algebraMap ℝ[X] (RatFunc ℝ) (P n)) = N) :
    d ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ a = k :=
  affineEndpoint_parameters_of_annihilated ha hrec hzero
    (eventuallyAnnihilated_of_ratFunc D N hD hgen)

/-- **Pure-lag necessity** (issue #2192, Theorem 2, necessity).  If the rows of
the normalized affine endpoint recurrence satisfy an eventual homogeneous
pure-lag recurrence with coefficients in `ℝ(x)`, then `d ≠ 0` and `a` is a
positive integer.  No root-location hypothesis is needed. -/
theorem normalizedAffineEndpoint_pureLag_parameters (ha : 0 < a)
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n))
    (hzero : P 0 = 1) {n₀ m : ℕ} (hm : 0 < m) (Q : (RatFunc ℝ)[X])
    (hQ0 : Q.coeff 0 = 1) (hQdeg : Q.natDegree ≤ m)
    (hlag : ∀ n, algebraMap ℝ[X] (RatFunc ℝ) (P (n₀ + n + m)) =
      -∑ j ∈ Finset.range m, Q.coeff (j + 1) *
        algebraMap ℝ[X] (RatFunc ℝ) (P (n₀ + n + m - (j + 1)))) :
    d ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ a = k := by
  obtain ⟨N, -, hgen⟩ :=
    EndpointRecurrence.exists_natDegree_lt_and_mul_generatingSeries_eq_of_pureLag
      (fun n => algebraMap ℝ[X] (RatFunc ℝ) (P n)) Q m n₀ hm hQ0 hQdeg hlag
  exact normalizedAffineEndpoint_rational_parameters ha hrec hzero Q N
    (fun hQ => by simp [hQ] at hQ0) hgen

/-- **Pure-lag classification** (issue #2192, Theorem 2 with Theorem 1).  If every
row lies in `[-1, 0]` and the rows satisfy an eventual pure-lag recurrence over
`ℝ(x)`, then `a = k` is a positive integer and `d = ±1/r` with the matching
integrality of `b` or `a - b`. -/
theorem normalizedAffineEndpoint_pureLag_classification (ha : 0 < a)
    (hrec : ∀ n, P (n + 1) = C (((n : ℝ) + 1)⁻¹) *
      MaWang.endpointStep 1 a (b - d * n) (P n))
    (hzero : P 0 = 1) (hall : ∀ n r, r ∈ (P n).roots → r ∈ Set.Icc (-1 : ℝ) 0)
    {n₀ m : ℕ} (hm : 0 < m) (Q : (RatFunc ℝ)[X])
    (hQ0 : Q.coeff 0 = 1) (hQdeg : Q.natDegree ≤ m)
    (hlag : ∀ n, algebraMap ℝ[X] (RatFunc ℝ) (P (n₀ + n + m)) =
      -∑ j ∈ Finset.range m, Q.coeff (j + 1) *
        algebraMap ℝ[X] (RatFunc ℝ) (P (n₀ + n + m - (j + 1)))) :
    0 ≤ b ∧ b ≤ a ∧ ∃ k r s : ℕ, 0 < k ∧ 0 < r ∧ a = k ∧
      ((d = 1 / (r : ℝ) ∧ b = (s : ℝ) / r) ∨
        (d = -(1 / (r : ℝ)) ∧ a - b = (s : ℝ) / r)) := by
  obtain ⟨hd, k, hk, hak⟩ :=
    normalizedAffineEndpoint_pureLag_parameters ha hrec hzero hm Q hQ0 hQdeg hlag
  obtain ⟨hb0, hba, htri⟩ :=
    normalizedAffineEndpointSequence_parameter_trichotomy ha hrec hzero hall
  refine ⟨hb0, hba, ?_⟩
  rcases htri with h | ⟨r, s, hr, h₁, h₂⟩ | ⟨r, s, hr, h₁, h₂⟩
  · exact absurd h hd
  · exact ⟨k, r, s, hk, hr, hak, Or.inl ⟨h₁, h₂⟩⟩
  · exact ⟨k, r, s, hk, hr, hak, Or.inr ⟨h₁, h₂⟩⟩

end Sequence

end RealRooted
