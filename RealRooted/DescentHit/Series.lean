module

public import RealRooted.DescentHit.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Graphical descent `q`-hit polynomials: the series identities

We show that the truncation in `numerator` loses nothing (`coe_numerator`), derive the
insertion recurrence `numerator_cons` for `q ≠ 1` and `q = 1`, and record the basic symmetries:
order independence (`numerator_perm`), the zero-shift reindexing (`numerator_eq_X_mul`) and the
`q ↔ q⁻¹` symmetry (`numerator_inv`).
-/

public section

open Polynomial

namespace RealRooted.DescentHit

/-! ### Polynomial substitutions and the `q`-Pochhammer symbol -/

/-- Substituting `a t` for `t` in a polynomial is rescaling the power series. -/
theorem coe_comp_C_mul_X (p : ℝ[X]) (a : ℝ) :
    ((p.comp (C a * X) : ℝ[X]) : PowerSeries ℝ) = PowerSeries.rescale a (p : PowerSeries ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [add_comp, hp, hr]
  | monomial n c =>
    ext k
    simp only [PowerSeries.coeff_rescale, Polynomial.coeff_coe, ← C_mul_X_pow_eq_monomial,
      mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk
      ring
    · simp

/-- Peeling off the last factor of the `q`-Pochhammer symbol. -/
theorem qPochhammer_succ (q : ℝ) (k : ℕ) :
    qPochhammer q (k + 1) = qPochhammer q k * (1 - C (q ^ k) * X) :=
  Finset.prod_range_succ _ _

/-- Peeling off the first factor of the `q`-Pochhammer symbol: `(t; q)_{k+1} = (1-t)(qt; q)_k`. -/
theorem qPochhammer_succ' (q : ℝ) (k : ℕ) :
    qPochhammer q (k + 1) = (1 - X) * (qPochhammer q k).comp (C q * X) := by
  rw [qPochhammer, Finset.prod_range_succ', mul_comm, qPochhammer, prod_comp]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, pow_succ, C_mul]
    ring

/-- At `q = 1` the `q`-Pochhammer symbol is a power of `1 - t`. -/
theorem qPochhammer_one (k : ℕ) : qPochhammer 1 k = (1 - X) ^ k := by
  simp [qPochhammer]

/-! ### The hit series -/

/-- The hit series does not depend on the order of the shifts. -/
theorem hitSeries_perm (q : ℝ) {D₁ D₂ : List ℕ} (h : D₁.Perm D₂) :
    hitSeries q D₁ = hitSeries q D₂ := by
  ext m
  simp only [hitSeries, PowerSeries.coeff_mk]
  exact (h.map _).prod_eq

/-- The hit series recursion for `q ≠ 1`, using `(q - 1)[m + h]_q = q^h q^m - 1`. -/
theorem hitSeries_cons_mul (q : ℝ) (h : ℕ) (D : List ℕ) :
    PowerSeries.C (q - 1) * hitSeries q (h :: D) =
      PowerSeries.C (q ^ h) * PowerSeries.rescale q (hitSeries q D) - hitSeries q D := by
  ext m
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  simp only [hitSeries, PowerSeries.coeff_mk, List.map_cons, List.prod_cons]
  rw [← mul_assoc, mul_comm (q - 1), geom_sum_mul, pow_add]
  ring

open PowerSeries in
/-- The hit series recursion for `q = 1`, using the derivative `d⁄dX`. -/
theorem hitSeries_one_cons (h : ℕ) (D : List ℕ) :
    hitSeries 1 (h :: D) =
      PowerSeries.C (h : ℝ) * hitSeries 1 D + PowerSeries.X * d⁄dX (hitSeries 1 D) := by
  ext m
  rcases m with _ | m
  · simp [hitSeries]
  · rw [map_add, coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul]
    simp only [hitSeries, coeff_mk, List.map_cons, List.prod_cons, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring

/-- If some shift is zero, the hit series is `t` times the hit series with all shifts raised. -/
theorem hitSeries_eq_X_mul (q : ℝ) {D : List ℕ} (h0 : 0 ∈ D) :
    hitSeries q D = PowerSeries.X * hitSeries q (D.map (· + 1)) := by
  ext m
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_X_mul, hitSeries, PowerSeries.coeff_mk]
    exact List.prod_eq_zero (List.mem_map.2 ⟨0, h0, by simp⟩)
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [hitSeries, PowerSeries.coeff_mk, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    congr 2
    lia

/-! ### The insertion step -/

private theorem natDegree_insertPoly_le' {q : ℝ} {n h : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    (insertPoly q (n + 1) h P).natDegree ≤ n + 1 := by
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have hCX : (C q * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  unfold insertPoly
  split_ifs with hq
  · have hL : (C (h : ℝ) * (1 - X) + C ((n + 1 : ℕ) : ℝ) * X).natDegree ≤ 1 := by
      compute_degree
    have hD : (X * (1 - X) * derivative P).natDegree ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
      · simp [derivative_of_natDegree_zero h0]
      · have hX2 : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by compute_degree
        refine (natDegree_mul_le_of_le hX2 (natDegree_derivative_le P)).trans ?_
        lia
    refine natDegree_add_le_of_degree_le ?_ hD
    exact (natDegree_mul_le_of_le hL hP).trans (by lia)
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · have hc : (P.comp (C q * X)).natDegree ≤ n :=
        natDegree_comp_le.trans (by nlinarith)
      have hA : (C (q ^ h) * (1 - X) : ℝ[X]).natDegree ≤ 1 := by compute_degree
      exact (natDegree_mul_le_of_le hA hc).trans (by lia)
    · have hB : (1 - C (q ^ (n + 1)) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      exact (natDegree_mul_le_of_le hB hP).trans (by lia)

private theorem coe_insert_ne_one {q : ℝ} (hq : q ≠ 1) {n h : ℕ} {P : ℝ[X]}
    {H H' : PowerSeries ℝ} (hP : (P : PowerSeries ℝ) = qPochhammer q (n + 1) * H)
    (hH' : PowerSeries.C (q - 1) * H' =
      PowerSeries.C (q ^ h) * PowerSeries.rescale q H - H) :
    (qPochhammer q (n + 1 + 1) : PowerSeries ℝ) * H' = (insertPoly q (n + 1) h P : ℝ[X]) := by
  have hq1 : (q - 1) ≠ 0 := sub_ne_zero.2 hq
  have hC : PowerSeries.C (q - 1) ≠ 0 := fun h0 =>
    hq1 (PowerSeries.C_injective (by rw [h0, map_zero]))
  have e1 : (qPochhammer q (n + 1 + 1) : PowerSeries ℝ) * PowerSeries.rescale q H =
      (1 - PowerSeries.X) * ((P.comp (C q * X) : ℝ[X]) : PowerSeries ℝ) := by
    rw [qPochhammer_succ' q (n + 1), coe_mul, coe_comp_C_mul_X, coe_comp_C_mul_X, hP, map_mul,
      mul_assoc]
    simp
  have e2 : (qPochhammer q (n + 1 + 1) : PowerSeries ℝ) * H =
      (1 - PowerSeries.C (q ^ (n + 1)) * PowerSeries.X) * (P : PowerSeries ℝ) := by
    rw [qPochhammer_succ q (n + 1), hP]
    push_cast
    ring
  refine mul_left_cancel₀ hC ?_
  have hinv : PowerSeries.C (q - 1) * PowerSeries.C (q - 1)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq1, map_one]
  simp only [insertPoly, hq, ↓reduceIte]
  push_cast
  linear_combination (qPochhammer q (n + 1 + 1) : PowerSeries ℝ) * hH' +
    PowerSeries.C (q ^ h) * e1 - e2 -
    (PowerSeries.C (q ^ h) * (1 - PowerSeries.X) * ((P.comp (C q * X) : ℝ[X]) : PowerSeries ℝ) -
      (1 - PowerSeries.C (q ^ (n + 1)) * PowerSeries.X) * (P : PowerSeries ℝ)) * hinv

private theorem derivative_one_sub_X_pow (n : ℕ) :
    derivative ((1 - X : ℝ[X]) ^ (n + 1)) = -(C ((n : ℝ) + 1) * (1 - X) ^ n) := by
  simp [derivative_pow]

open PowerSeries in
private theorem coe_insert_one {n h : ℕ} {P : ℝ[X]} {H : PowerSeries ℝ}
    (hP : (P : PowerSeries ℝ) = qPochhammer 1 (n + 1) * H) :
    (qPochhammer 1 (n + 1 + 1) : PowerSeries ℝ) *
        (PowerSeries.C (h : ℝ) * H + PowerSeries.X * d⁄dX H) =
      ((insertPoly 1 (n + 1) h P : ℝ[X]) : PowerSeries ℝ) := by
  rw [qPochhammer_one] at hP
  have hd : ((Polynomial.derivative P : ℝ[X]) : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ (n + 1) * d⁄dX H -
        PowerSeries.C ((n : ℝ) + 1) * (1 - PowerSeries.X) ^ n * H := by
    rw [← PowerSeries.derivative_coe, hP, Derivation.leibniz, PowerSeries.derivative_coe,
      derivative_one_sub_X_pow]
    simp only [smul_eq_mul, coe_neg, coe_mul, coe_C, coe_pow, coe_sub, coe_one, coe_X]
    ring
  simp only [insertPoly, ↓reduceIte, qPochhammer_one]
  push_cast
  rw [hd, hP]
  push_cast
  simp only [map_add, map_natCast, map_one]
  ring

/-! ### The main identities -/

private theorem coe_insertPoly_numerator (q : ℝ) (h : ℕ) {D : List ℕ}
    (ih : (numerator q D : PowerSeries ℝ) = qPochhammer q (D.length + 1) * hitSeries q D) :
    (qPochhammer q (D.length + 1 + 1) : PowerSeries ℝ) * hitSeries q (h :: D) =
      (insertPoly q (D.length + 1) h (numerator q D) : ℝ[X]) := by
  by_cases hq : q = 1
  · subst hq
    rw [hitSeries_one_cons]
    exact coe_insert_one ih
  · exact coe_insert_ne_one hq ih (hitSeries_cons_mul q h D)

private theorem numerator_cons_of_coe (q : ℝ) (h : ℕ) {D : List ℕ}
    (ih : (numerator q D : PowerSeries ℝ) = qPochhammer q (D.length + 1) * hitSeries q D) :
    numerator q (h :: D) = insertPoly q (D.length + 1) h (numerator q D) := by
  have hdeg : (numerator q D).natDegree ≤ D.length :=
    Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ _)
  rw [numerator, List.length_cons, coe_insertPoly_numerator q h ih]
  exact PowerSeries.trunc_coe_eq_self (Nat.lt_succ_iff.2 (natDegree_insertPoly_le' hdeg))

/-- The truncation in `numerator` loses nothing: `P_D = (t; q)_{|D|+1} · hitSeries q D`
exactly as power series. -/
theorem coe_numerator (q : ℝ) (D : List ℕ) :
    ((numerator q D : ℝ[X]) : PowerSeries ℝ) =
      (qPochhammer q (D.length + 1) : PowerSeries ℝ) * hitSeries q D := by
  induction D with
  | nil =>
    have hH : hitSeries q [] = PowerSeries.mk 1 := by
      ext
      simp [hitSeries]
    have hQ : (qPochhammer q 1 : PowerSeries ℝ) = 1 - PowerSeries.X := by
      simp [qPochhammer]
    rw [numerator, List.length_nil, zero_add, hH, hQ, mul_comm,
      PowerSeries.mk_one_mul_one_sub_eq_one, PowerSeries.trunc_one, coe_one]
  | cons h D ih =>
    rw [numerator_cons_of_coe q h ih, List.length_cons]
    exact (coe_insertPoly_numerator q h ih).symm

/-- The insertion recurrence: prepending a shift `h` to a list `D` acts on numerators by
`insertPoly q (|D| + 1) h`, both for `q ≠ 1` and for `q = 1`. -/
theorem numerator_cons (q : ℝ) (h : ℕ) (D : List ℕ) :
    numerator q (h :: D) = insertPoly q (D.length + 1) h (numerator q D) :=
  numerator_cons_of_coe q h (coe_numerator q D)

/-- The empty list of shifts has numerator `1`. -/
theorem numerator_nil (q : ℝ) : numerator q [] = 1 := by
  have hH : hitSeries q [] = PowerSeries.mk 1 := by
    ext
    simp [hitSeries]
  have hQ : (qPochhammer q 1 : PowerSeries ℝ) = 1 - PowerSeries.X := by
    simp [qPochhammer]
  apply coe_injective
  rw [coe_numerator, coe_one, List.length_nil, zero_add, mul_comm, hH, hQ,
    PowerSeries.mk_one_mul_one_sub_eq_one]

/-- The numerator does not depend on the order of the shifts. -/
theorem numerator_perm (q : ℝ) {D₁ D₂ : List ℕ} (h : D₁.Perm D₂) :
    numerator q D₁ = numerator q D₂ := by
  rw [numerator, numerator, h.length_eq, hitSeries_perm q h]

/-- If some shift is zero, then reindexing the sum by `m ↦ m + 1` raises every shift by one and
factors out `t`: `P_D = t · P_{D + 1}`. -/
theorem numerator_eq_X_mul (q : ℝ) {D : List ℕ} (h0 : 0 ∈ D) :
    numerator q D = X * numerator q (D.map (· + 1)) := by
  apply coe_injective
  rw [coe_numerator, coe_mul, coe_numerator, List.length_map, hitSeries_eq_X_mul q h0, coe_X]
  ring

/-! ### The `q ↔ q⁻¹` symmetry -/

private theorem geom_sum_inv_mul_pow {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    (∑ i ∈ Finset.range k, q⁻¹ ^ i) * q ^ k = q * ∑ i ∈ Finset.range k, q ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hk : (∑ i ∈ Finset.range k, q⁻¹ ^ (i + 1)) * q ^ (k + 1) =
        (∑ i ∈ Finset.range k, q⁻¹ ^ i) * q ^ k := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ q⁻¹, pow_succ q]
      field_simp
    rw [add_mul, hk, ih]
    ring

private theorem prod_geom_inv {q : ℝ} (hq : q ≠ 0) (m : ℕ) (D : List ℕ) :
    q ^ D.sum * q ^ (D.length * m) *
        (D.map fun a => ∑ i ∈ Finset.range (m + a), q⁻¹ ^ i).prod =
      q ^ D.length * (D.map fun a => ∑ i ∈ Finset.range (m + a), q ^ i).prod := by
  induction D with
  | nil => simp
  | cons a D ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.prod_cons]
    linear_combination
      (q ^ D.sum * q ^ (D.length * m) *
        (D.map fun a => ∑ i ∈ Finset.range (m + a), q⁻¹ ^ i).prod) *
        geom_sum_inv_mul_pow hq (m + a) +
      (q * ∑ i ∈ Finset.range (m + a), q ^ i) * ih

/-- The hit series at `q⁻¹`: `[k]_{q⁻¹} = q^{1-k} [k]_q` coefficientwise. -/
theorem hitSeries_inv {q : ℝ} (hq : q ≠ 0) (D : List ℕ) :
    PowerSeries.C (q ^ D.sum) * hitSeries q⁻¹ D = PowerSeries.C (q ^ D.length) *
      PowerSeries.rescale (q ^ D.length)⁻¹ (hitSeries q D) := by
  ext m
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  simp only [hitSeries, PowerSeries.coeff_mk]
  have h := prod_geom_inv hq m D
  have hI : (q ^ (D.length * m))⁻¹ * q ^ (D.length * m) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ hq)
  rw [inv_pow, ← pow_mul]
  linear_combination (q ^ (D.length * m))⁻¹ * h -
    (q ^ D.sum * (D.map fun a => ∑ i ∈ Finset.range (m + a), q⁻¹ ^ i).prod) * hI

/-- `(t; q⁻¹)_{N+1} = (q^{-N} t; q)_{N+1}`, by reflecting the product. -/
theorem qPochhammer_inv {q : ℝ} (hq : q ≠ 0) (N : ℕ) :
    qPochhammer q⁻¹ (N + 1) = (qPochhammer q (N + 1)).comp (C (q ^ N)⁻¹ * X) := by
  rw [qPochhammer, qPochhammer, prod_comp, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hpow : q ^ N = q ^ (N - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hjN]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
    Nat.add_sub_cancel]
  congr 3
  rw [hpow, inv_pow]
  field_simp

/-- The `q ↔ q⁻¹` symmetry `P_D(t; q⁻¹) = q^{|D| - ∑ D} P_D(q^{-|D|} t; q)`, written without
negative exponents. The dilation depends only on `q` and the length of `D`. -/
theorem numerator_inv {q : ℝ} (hq : q ≠ 0) (D : List ℕ) :
    C (q ^ D.sum) * numerator q⁻¹ D =
      C (q ^ D.length) * (numerator q D).comp (C (q ^ D.length)⁻¹ * X) := by
  apply coe_injective
  rw [coe_mul, coe_numerator, coe_C, coe_mul, coe_C, coe_comp_C_mul_X, coe_numerator,
    qPochhammer_inv hq, coe_comp_C_mul_X, map_mul, mul_left_comm, hitSeries_inv hq]
  ring

end RealRooted.DescentHit
