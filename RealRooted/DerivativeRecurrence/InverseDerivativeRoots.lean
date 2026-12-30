module

public import RealRooted.DerivativeRecurrence.InverseDerivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.ComputeDegree
import RealRooted.RootCounting.BoundarySign

/-!
# Exact positive root counts for inverse-derivative recurrences

This module continues `RealRooted.DerivativeRecurrence.InverseDerivative` (RealRooted issue
#2736, Sections 2 and 3).  There, Rolle's theorem gives at least `m - 1` distinct positive roots
of the numerator `T_m = num θ a lam (m - 1)`.  Here the boundary-sign root count
`RealRooted.RootCounting.card_aroots_re_pos_of_boundary_sign`, applied to
`W_m = T_m / h^{m+1}` with `d = m - 1`, turns the boundary certificate

`(-1)^m Im (T_m(ir) / h(ir)^{m+1}) > 0` for all `r > 0`

into the exact root location: `T_m` has exactly `m - 1` zeros in the open right half-plane,
counted with multiplicity; they are the positive Rolle roots, all simple; every other zero lies
strictly in the left half-plane.  With the certificates for `m` and `m + 1`, the positive zeros of
`T_m` and `T_{m+1}` strictly interlace.

The remaining hypotheses of the boundary-sign lemma are verified here for all parameters:
`h = ∏ⱼ (1 + λⱼ v)` has negative real roots, the relative degree is `2 (m - 1) - 2`, the leading
coefficients are positive and `(-1)^{m-1} T_m(0) > 0`.

As in `InverseDerivative`, the Lean index is shifted by one: `num θ a lam n = T_{n+1}`.

## Main results

* `card_aroots_num_re_pos_of_cert`: under the certificate, `T_{n+1}` has exactly `n` zeros with
  positive real part, counted with multiplicity, and none on the imaginary axis.
* `exists_pos_roots_num_of_cert`: under the certificate, the zeros of `T_{n+1}` with nonnegative
  real part are `n` simple positive zeros; all other zeros have negative real part.
* `num_pos_roots_strictInterlace_of_cert`: under the certificates for `T_{n+1}` and `T_{n+2}`,
  their positive zeros are simple and strictly interlace, `w i < z i < w (i + 1)`.
* `boundaryCert_zero`, `aroots_num_zero_re_neg`: the certificate holds for `T₁`, so every
  zero of `T₁` has negative real part.

The certificate for every `m` under the window `1 - θ/2 ≤ λⱼ² ≤ 2/θ` is
`boundaryCert_of_window` in `DerivativeRecurrence/InverseDerivativeCert.lean`, which also
states the unconditional root count and interlacing.
-/

@[expose] public section

open Polynomial Complex

noncomputable section

namespace RealRooted.InverseDerivative

variable {k : ℕ}

-- Copied from `RealRooted.DerivativeRecurrence.InverseDerivative` (private there).
private lemma natDegree_linear_le (c : ℝ) : (1 + C c * X).natDegree ≤ 1 := by
  compute_degree

-- Copied from `RealRooted.DerivativeRecurrence.InverseDerivative` (private there).
private lemma natDegree_poleProd_le (lam : Fin k → ℝ) : (poleProd lam).natDegree ≤ k := by
  unfold poleProd
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ natDegree_linear_le (lam j)

-- Copied from `RealRooted.DerivativeRecurrence.InverseDerivative` (private there).
private lemma coeff_poleProd (lam : Fin k → ℝ) : (poleProd lam).coeff k = ∏ j, lam j := by
  have h := coeff_prod_of_natDegree_le (s := Finset.univ) (fun j ↦ 1 + C (lam j) * X) 1
    fun j _ ↦ natDegree_linear_le (lam j)
  simpa [poleProd, coeff_one, coeff_C_mul_X] using h

-- Copied from `RealRooted.DerivativeRecurrence.InverseDerivative` (private there).
private lemma natDegree_poleProd {lam : Fin k → ℝ} (hlam : ∀ j, 0 < lam j) :
    (poleProd lam).natDegree = k :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_poleProd_le lam)
    (by rw [coeff_poleProd]; exact (Finset.prod_pos fun j _ ↦ hlam j).ne')

/-- The constant term alternates in sign: `(-1)^n T_{n+1}(0) > 0`, since
`T_{m+1}(0) = -(mθ + 1) θ T_m(0)` and `T₁(0) = ∑ⱼ aⱼ λⱼ`. -/
theorem neg_one_pow_mul_eval_zero_num_pos {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k)
    (hθ : 0 < θ) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (n : ℕ) :
    0 < (-1) ^ n * (num θ a lam n).eval 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, num, seed, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_prod, eval_add, eval_one, eval_X, mul_zero, add_zero, Finset.prod_const_one, one_pow,
      mul_one]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (ha j) (hlam j))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  | succ n ih =>
    have h0 : (num θ a lam (n + 1)).eval 0 = -((((n : ℝ) + 1) * θ + 1) * θ) *
        (num θ a lam n).eval 0 := by
      simp only [num, quadA, poleProd, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow,
        eval_prod, eval_one, mul_zero, zero_mul, add_zero, Finset.prod_const_one]
      ring
    have hc : 0 < (((n : ℝ) + 1) * θ + 1) * θ := by positivity
    rw [h0, pow_succ]
    nlinarith

/-- The complex zeros of `h ^ e` are the negative reals `-1 / λⱼ`. -/
private lemma aroots_poleProd_pow_re_neg {lam : Fin k → ℝ} (hlam : ∀ j, 0 < lam j) (e : ℕ) :
    ∀ z ∈ (poleProd lam ^ e).aroots ℂ, z.re < 0 := by
  intro z hz
  have hroot := (mem_aroots.mp hz).2
  rw [map_pow] at hroot
  replace hroot := (pow_eq_zero_iff'.mp hroot).1
  simp only [poleProd, map_prod, map_add, map_one, map_mul, aeval_C, aeval_X,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hroot
  obtain ⟨j, hj⟩ := hroot
  have hre := congrArg Complex.re hj
  have him := congrArg Complex.im hj
  simp only [add_re, one_re, mul_re, Complex.coe_algebraMap, ofReal_re, ofReal_im, zero_mul,
    sub_zero, zero_re, add_im, one_im, mul_im, zero_add, zero_im] at hre him
  nlinarith [hlam j]

/-- The hypotheses of the boundary-sign root count, other than the certificate, hold for
`W_{n+1} = T_{n+1} / h^{n+2}` with `d = n`. -/
private lemma boundary_hyps {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ) (hθ2 : θ < 2)
    (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (n : ℕ) :
    (num θ a lam n).natDegree + 2 = (poleProd lam ^ (n + 2)).natDegree + 2 * n ∧
      0 < (num θ a lam n).leadingCoeff * (poleProd lam ^ (n + 2)).leadingCoeff ∧
      0 < (-1) ^ n * ((num θ a lam n).eval 0 / (poleProd lam ^ (n + 2)).eval 0) := by
  obtain ⟨hdeg, hlc⟩ := num_natDegree_and_leadingCoeff_pos hk hθ2 ha hlam n
  have hh0 : (poleProd lam).eval 0 = 1 := by simp [poleProd, eval_prod]
  refine ⟨?_, mul_pos hlc ?_, ?_⟩
  · rw [hdeg, natDegree_pow, natDegree_poleProd hlam]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simp only [Nat.zero_add, Nat.add_sub_cancel]
    ring
  · rw [leadingCoeff_pow, leadingCoeff, natDegree_poleProd hlam, coeff_poleProd]
    exact pow_pos (Finset.prod_pos fun j _ ↦ hlam j) _
  · rw [eval_pow, hh0, one_pow, div_one]
    exact neg_one_pow_mul_eval_zero_num_pos hk hθ ha hlam n

/-- The boundary certificate of issue #2736 for `T_{n+1} = num θ a lam n`:
`(-1)^{n+1} Im (T_{n+1}(ir) / h(ir)^{n+2}) > 0` for every `r > 0`. -/
def BoundaryCert (θ : ℝ) (a lam : Fin k → ℝ) (n : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → 0 < (-1) ^ (n + 1) *
    (aeval (I * r) (num θ a lam n) / aeval (I * r) (poleProd lam ^ (n + 2))).im

/-- **Right half-plane root count** (issue #2736, Sections 2 and 3): under the boundary
certificate, `T_{n+1}` has exactly `n` complex zeros with positive real part, counted with
multiplicity, and no zero on the imaginary axis. -/
theorem card_aroots_num_re_pos_of_cert {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) {n : ℕ}
    (hcert : BoundaryCert θ a lam n) :
    Multiset.card (((num θ a lam n).aroots ℂ).filter fun z ↦ 0 < z.re) = n ∧
      ∀ z ∈ (num θ a lam n).aroots ℂ, z.re ≠ 0 := by
  obtain ⟨hdeg, hlead, h0⟩ := boundary_hyps hk hθ hθ2 ha hlam n
  exact RootCounting.card_aroots_re_pos_of_boundary_sign
    (aroots_poleProd_pow_re_neg hlam (n + 2)) hdeg hlead h0 hcert

private lemma aeval_ofReal_eq (P : ℝ[X]) (x : ℝ) : aeval (x : ℂ) P = ((P.eval x : ℝ) : ℂ) := by
  have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x P
  rwa [Complex.coe_algebraMap] at h

/-- If a real polynomial has exactly `n` zeros with positive real part and `z` lists `n`
distinct positive real zeros, then these are all of them, each simple. -/
private lemma filter_aroots_eq_of_card {P : ℝ[X]} {n : ℕ} (hP : P ≠ 0)
    (hcard : Multiset.card ((P.aroots ℂ).filter fun w ↦ 0 < w.re) = n) {z : Fin n → ℝ}
    (hz : StrictMono z) (hpos : ∀ i, 0 < z i) (hroot : ∀ i, P.IsRoot (z i)) :
    (P.aroots ℂ).filter (fun w ↦ 0 < w.re) = Finset.univ.val.map fun i ↦ (z i : ℂ) := by
  have hnd : (Finset.univ.val.map fun i ↦ (z i : ℂ)).Nodup :=
    Finset.univ.nodup.map fun i j h ↦ hz.injective (Complex.ofReal_injective h)
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).mpr fun w hw ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hw
    refine Multiset.mem_filter.mpr ⟨mem_aroots.mpr ⟨hP, ?_⟩, by simpa using hpos i⟩
    rw [aeval_ofReal_eq, (hroot i).eq_zero, Complex.ofReal_zero]
  · rw [hcard, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

private lemma rootMultiplicity_eq_one_of_filter {P : ℝ[X]} {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) (hpos : ∀ i, 0 < z i)
    (hF : (P.aroots ℂ).filter (fun w ↦ 0 < w.re) = Finset.univ.val.map fun i ↦ (z i : ℂ))
    (i : Fin n) : P.rootMultiplicity (z i) = 1 := by
  classical
  have hnd : (Finset.univ.val.map fun i ↦ (z i : ℂ)).Nodup :=
    Finset.univ.nodup.map fun i j h ↦ hz.injective (Complex.ofReal_injective h)
  have hcount : (P.aroots ℂ).count (z i : ℂ) = 1 := by
    rw [← Multiset.count_filter_of_pos (p := fun w : ℂ ↦ 0 < w.re) (by simpa using hpos i), hF]
    exact Multiset.count_eq_one_of_mem hnd
      (Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩)
  rw [aroots_def, count_roots, ← Complex.coe_algebraMap,
    ← eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective] at hcount
  exact hcount

/-- Under the boundary certificate, a list of `n` distinct positive zeros of `T_{n+1}` is the
complete list of its zeros with nonnegative real part; these zeros are simple and all other
zeros have negative real part. -/
private lemma num_roots_of_cert_of_list {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) {n : ℕ}
    (hcert : BoundaryCert θ a lam n) {z : Fin n → ℝ} (hz : StrictMono z) (hpos : ∀ i, 0 < z i)
    (hroot : ∀ i, (num θ a lam n).IsRoot (z i)) :
    (∀ i, (num θ a lam n).rootMultiplicity (z i) = 1) ∧
      ∀ w ∈ (num θ a lam n).aroots ℂ, w.re < 0 ∨ ∃ i, w = z i := by
  obtain ⟨hcard, haxis⟩ := card_aroots_num_re_pos_of_cert hk hθ hθ2 ha hlam hcert
  have hP : num θ a lam n ≠ 0 :=
    leadingCoeff_ne_zero.mp (num_natDegree_and_leadingCoeff_pos hk hθ2 ha hlam n).2.ne'
  have hF := filter_aroots_eq_of_card hP hcard hz hpos hroot
  refine ⟨rootMultiplicity_eq_one_of_filter hz hpos hF, fun w hw ↦ ?_⟩
  rcases lt_or_gt_of_ne (haxis w hw) with hneg | hre
  · exact Or.inl hneg
  · have hmem : w ∈ (Finset.univ.val.map fun i ↦ (z i : ℂ)) :=
      hF ▸ Multiset.mem_filter.mpr ⟨hw, hre⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hmem
    exact Or.inr ⟨i, rfl⟩

/-- **Exact root location** (issue #2736, Section 2, target theorem): under the boundary
certificate, `T_{n+1} = num θ a lam n` has `n` positive zeros `z 0 < ⋯ < z (n - 1)`, all
simple, and every other complex zero has negative real part.  In particular `T_{n+1}` has
exactly `n` zeros in the open right half-plane, counted with multiplicity. -/
theorem exists_pos_roots_num_of_cert {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) {n : ℕ}
    (hcert : BoundaryCert θ a lam n) :
    ∃ z : Fin n → ℝ, StrictMono z ∧
      (∀ i, 0 < z i ∧ (num θ a lam n).rootMultiplicity (z i) = 1) ∧
      ∀ w ∈ (num θ a lam n).aroots ℂ, w.re < 0 ∨ ∃ i, w = z i := by
  obtain ⟨z, hz, hzr⟩ := exists_pos_roots_num hk hθ hθ2 ha hlam n
  obtain ⟨hmult, hloc⟩ := num_roots_of_cert_of_list hk hθ hθ2 ha hlam hcert hz
    (fun i ↦ (hzr i).1) fun i ↦ (hzr i).2
  exact ⟨z, hz, fun i ↦ ⟨(hzr i).1, hmult i⟩, hloc⟩

/-- A complete list of the zeros with positive real part also lists all positive real zeros. -/
private lemma isRoot_iff_of_loc {P : ℝ[X]} (hP : P ≠ 0) {n : ℕ} {z : Fin n → ℝ}
    (hroot : ∀ i, P.IsRoot (z i)) (hloc : ∀ w ∈ P.aroots ℂ, w.re < 0 ∨ ∃ i, w = z i) {x : ℝ}
    (hx : 0 < x) : P.IsRoot x ↔ ∃ i, z i = x := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hroot i⟩
  have hmem : (x : ℂ) ∈ P.aroots ℂ :=
    mem_aroots.mpr ⟨hP, by rw [aeval_ofReal_eq, h.eq_zero, Complex.ofReal_zero]⟩
  rcases hloc _ hmem with hneg | ⟨i, hi⟩
  · simp only [ofReal_re] at hneg
    linarith
  · exact ⟨i, (Complex.ofReal_injective hi).symm⟩

/-- **Strict interlacing** (issue #2736, Section 2, target theorem): under the boundary
certificates for `T_{n+1}` and `T_{n+2}`, their positive zeros `z : Fin n → ℝ` and
`w : Fin (n + 1) → ℝ` are complete lists of simple zeros, and they strictly interlace:
`w i < z i < w (i + 1)`. -/
theorem num_pos_roots_strictInterlace_of_cert {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k)
    (hθ : 0 < θ) (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) {n : ℕ}
    (hcert : BoundaryCert θ a lam n) (hcert' : BoundaryCert θ a lam (n + 1)) :
    ∃ z : Fin n → ℝ, ∃ w : Fin (n + 1) → ℝ, StrictMono z ∧ StrictMono w ∧
      (∀ i, 0 < z i ∧ (num θ a lam n).rootMultiplicity (z i) = 1) ∧
      (∀ j, 0 < w j ∧ (num θ a lam (n + 1)).rootMultiplicity (w j) = 1) ∧
      (∀ x, 0 < x → ((num θ a lam n).IsRoot x ↔ ∃ i, z i = x)) ∧
      (∀ x, 0 < x → ((num θ a lam (n + 1)).IsRoot x ↔ ∃ j, w j = x)) ∧
      ∀ i, w i.castSucc < z i ∧ z i < w i.succ := by
  obtain ⟨z, hz, hzr⟩ := exists_pos_roots_num hk hθ hθ2 ha hlam n
  obtain ⟨w, hw, hwr, hint⟩ := exists_interlacing_pos_roots_num_succ hk hθ hθ2 ha hlam z hz
    (fun i ↦ (hzr i).1) fun i ↦ (hzr i).2
  obtain ⟨hzm, hzl⟩ := num_roots_of_cert_of_list hk hθ hθ2 ha hlam hcert hz
    (fun i ↦ (hzr i).1) fun i ↦ (hzr i).2
  obtain ⟨hwm, hwl⟩ := num_roots_of_cert_of_list hk hθ hθ2 ha hlam hcert' hw
    (fun j ↦ (hwr j).1) fun j ↦ (hwr j).2
  have hP : ∀ m, num θ a lam m ≠ 0 := fun m ↦
    leadingCoeff_ne_zero.mp (num_natDegree_and_leadingCoeff_pos hk hθ2 ha hlam m).2.ne'
  exact ⟨z, w, hz, hw, fun i ↦ ⟨(hzr i).1, hzm i⟩, fun j ↦ ⟨(hwr j).1, hwm j⟩,
    fun x hx ↦ isRoot_iff_of_loc (hP n) (fun i ↦ (hzr i).2) hzl hx,
    fun x hx ↦ isRoot_iff_of_loc (hP (n + 1)) (fun j ↦ (hwr j).2) hwl hx, hint⟩

private lemma neg_im_div_sq_pos {c b r : ℝ} (hc : 0 < c) (hb : 0 < b) (hr : 0 < r) :
    0 < -((c : ℂ) / (1 + (b : ℂ) * (I * r)) ^ 2).im := by
  have hsq : (1 + (b : ℂ) * (I * r)) ^ 2 =
      ((1 - (b * r) ^ 2 : ℝ) : ℂ) + ((2 * b * r : ℝ) : ℂ) * I := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hsq, Complex.div_im]
  simp only [ofReal_im, zero_mul, ofReal_re, add_im, mul_im, I_re, mul_zero, I_im, mul_one,
    zero_add, add_re, mul_re, sub_zero, normSq_apply, add_zero, zero_div, zero_sub, neg_neg]
  have hden : 0 < (1 - (b * r) ^ 2) * (1 - (b * r) ^ 2) + 2 * b * r * (2 * b * r) := by
    nlinarith [mul_pos hb hr, mul_self_nonneg (1 - (b * r) ^ 2)]
  exact div_pos (by positivity) hden

/-- The boundary certificate holds for `T₁` (the case `m = 1` of issue #2736):
`Im (T₁(ir) / h(ir)²) = Im ∑ⱼ aⱼ λⱼ / (1 + iλⱼ r)² < 0` for `r > 0`. -/
theorem boundaryCert_zero {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (ha : ∀ j, 0 < a j)
    (hlam : ∀ j, 0 < lam j) : BoundaryCert θ a lam 0 := by
  intro r hr
  have hu : ∀ j, 1 + (lam j : ℂ) * (I * r) ≠ 0 := fun j h ↦ by
    have := congrArg Complex.re h
    simp at this
  have hsum : aeval (I * r) (num θ a lam 0) / aeval (I * r) (poleProd lam ^ (0 + 2)) =
      ∑ j, ((a j * lam j : ℝ) : ℂ) / (1 + (lam j : ℂ) * (I * r)) ^ 2 := by
    simp only [num, seed, poleProd, map_sum, map_mul, map_pow, map_prod, map_add, map_one,
      aeval_C, aeval_X, Complex.coe_algebraMap, zero_add]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hP : ∏ l ∈ Finset.univ.erase j, (1 + (lam l : ℂ) * (I * r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ hu l
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 hP), Complex.ofReal_mul]
  rw [hsum, Complex.im_sum, zero_add, pow_one, neg_one_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos (fun j _ ↦ neg_im_div_sq_pos (mul_pos (ha j) (hlam j)) (hlam j) hr)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)

/-- **The case `m = 1`** (issue #2736): every complex zero of `T₁ = num θ a lam 0` has negative
real part. -/
theorem aroots_num_zero_re_neg {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) :
    ∀ z ∈ (num θ a lam 0).aroots ℂ, z.re < 0 := by
  obtain ⟨z, -, -, hloc⟩ := exists_pos_roots_num_of_cert hk hθ hθ2 ha hlam
    (boundaryCert_zero (θ := θ) hk ha hlam)
  intro w hw
  rcases hloc w hw with h | ⟨i, -⟩
  · exact h
  · exact i.elim0

end RealRooted.InverseDerivative
