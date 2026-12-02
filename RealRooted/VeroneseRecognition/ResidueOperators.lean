module

public import RealRooted.VeroneseRecognition.ResidueCoordinates
import Mathlib.Tactic

/-!
# Scalar operators in Veronese coordinates

We prove the multiplication centralizer and differential commutator recognition
criteria from RealRooted issue #2116. The coordinate convention is the section
vector `(V₀ p, …, Vᵣ₋₁ p)`. The commutator is `[L,C] = LC - CL`.
The differential criterion is valid for every linear operator, hence in particular
for finite matrix differential operators. It is the usual polynomial differential
operator criterion, expressed in residue coordinates.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Veronese

variable {K : Type*} [Field K]

/-- The commutator with a fixed linear operator, with the variable operator on the left. -/
def commutator {V : Type*} [AddCommGroup V] [Module K V]
    (C : Module.End K V) : Module.End K (Module.End K V) where
  toFun L := L * C - C * L
  map_add' L M := by noncomm_ring
  map_smul' c L := by simp only [smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply]

/-- The commutator as a difference in the endomorphism ring. -/
theorem commutator_def {V : Type*} [AddCommGroup V] [Module K V]
    (C L : Module.End K V) : commutator C L = L * C - C * L := rfl

/-- Application of the commutator. -/
@[simp] theorem commutator_apply {V : Type*} [AddCommGroup V] [Module K V]
    (C L : Module.End K V) (v : V) :
    commutator C L v = L (C v) - C (L v) := rfl

/-- An operator commuting with multiplication by `X` is multiplication by its value at one. -/
theorem eq_mulLeft_of_commutator_eq_zero (L : Module.End K K[X])
    (h : commutator (LinearMap.mulLeft K X) L = 0) :
    L = LinearMap.mulLeft K (L 1) := by
  have hX (p : K[X]) : L (X * p) = X * L p := by
    have hp := congrArg (fun T : Module.End K K[X] => T p) h
    exact sub_eq_zero.mp hp
  apply LinearMap.ext
  intro p
  change L p = L 1 * p
  induction p using Polynomial.induction_on with
  | C a =>
      have hc := L.map_smul a (1 : K[X])
      simpa only [smul_eq_C_mul, mul_one, one_mul, mul_comm] using hc
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, mul_comm (C a * X ^ n) X, hX, ih]
      ring

/-- A scalar differential monomial, with coefficient on the left. -/
def differentialTerm (a : K[X]) (n : ℕ) : Module.End K K[X] :=
  LinearMap.mulLeft K a * (Polynomial.derivative : Module.End K K[X]) ^ n

/-- A differential monomial acts by an iterated derivative. -/
@[simp] theorem differentialTerm_apply (a p : K[X]) (n : ℕ) :
    differentialTerm a n p = a * (Polynomial.derivative^[n] p) := by
  simp only [differentialTerm, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    pow_apply_eq_iterate]

/-- Commutation with `X` lowers a positive differential monomial by one order. -/
theorem commutator_differentialTerm_succ (a : K[X]) (n : ℕ) :
    commutator (LinearMap.mulLeft K X) (differentialTerm a (n + 1)) =
      (n + 1 : K) • differentialTerm a n := by
  apply LinearMap.ext
  intro p
  simp only [commutator_apply, LinearMap.mulLeft_apply, differentialTerm_apply,
    LinearMap.smul_apply, smul_eq_C_mul]
  rw [mul_comm X p, Polynomial.iterate_derivative_mul_X]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  simp only [map_add, map_natCast, map_one]
  ring

/-- A multiplication operator has zero commutator with `X`. -/
@[simp] theorem commutator_differentialTerm_zero (a : K[X]) :
    commutator (LinearMap.mulLeft K X) (differentialTerm a 0) = 0 := by
  apply LinearMap.ext
  intro p
  simp only [commutator_apply, LinearMap.mulLeft_apply, differentialTerm_apply,
    Function.iterate_zero, id_eq, LinearMap.zero_apply]
  ring

/-- Coefficient scaling is compatible with differential monomials. -/
theorem differentialTerm_smul (c : K) (a : K[X]) (n : ℕ) :
    differentialTerm (c • a) n = c • differentialTerm a n := by
  apply LinearMap.ext
  intro p
  simp only [differentialTerm_apply, LinearMap.smul_apply, smul_mul_assoc]

/-- A polynomial coefficient differential operator of order at most `d`. -/
def differentialSum (d : ℕ) (a : ℕ → K[X]) : Module.End K K[X] :=
  ∑ i ∈ Finset.range (d + 1), differentialTerm (a i) i

/-- Increasing the order bound appends the highest differential monomial. -/
theorem differentialSum_succ (d : ℕ) (a : ℕ → K[X]) :
    differentialSum (d + 1) a =
      differentialSum d a + differentialTerm (a (d + 1)) (d + 1) := by
  exact Finset.sum_range_succ (fun i => differentialTerm (a i) i) (d + 1)

/-- The commutator of an integrated differential sum is the original sum. -/
theorem commutator_sum_primitive [CharZero K] (d : ℕ) (a : ℕ → K[X]) :
    commutator (LinearMap.mulLeft K X)
        (∑ i ∈ Finset.range (d + 1),
          differentialTerm ((i + 1 : K)⁻¹ • a i) (i + 1)) = differentialSum d a := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [commutator_differentialTerm_succ, differentialTerm_smul, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero i), one_smul]

/-- A sufficiently long commutator kills a differential monomial. -/
theorem iterate_commutator_differentialTerm (a : K[X]) (n k : ℕ) (h : n < k) :
    (commutator (LinearMap.mulLeft K X))^[k] (differentialTerm a n) = 0 := by
  induction n generalizing k with
  | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : k ≠ 0)
      rw [Function.iterate_succ_apply, commutator_differentialTerm_zero]
      exact iterate_map_zero _ _
  | succ n ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : k ≠ 0)
      rw [Function.iterate_succ_apply, commutator_differentialTerm_succ]
      rw [← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate, ih k (by lia), smul_zero]

/-- An order bound on a differential sum gives the iterated commutator identity. -/
theorem iterate_commutator_differentialSum (d : ℕ) (a : ℕ → K[X]) :
    (commutator (LinearMap.mulLeft K X))^[d + 1] (differentialSum d a) = 0 := by
  rw [differentialSum, ← pow_apply_eq_iterate, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [pow_apply_eq_iterate]
  exact iterate_commutator_differentialTerm _ _ _ (Finset.mem_range.mp hi)

/-- The commutator criterion reconstructs a polynomial coefficient differential operator.
No finite order assumption on the input linear operator is needed. -/
theorem iterate_commutator_eq_zero_iff [CharZero K] (L : Module.End K K[X]) (d : ℕ) :
    (commutator (LinearMap.mulLeft K X))^[d + 1] L = 0 ↔
      ∃ a : ℕ → K[X], L = differentialSum d a := by
  constructor
  · induction d generalizing L with
    | zero =>
        intro h
        refine ⟨fun _ => L 1, ?_⟩
        simpa only [differentialSum, Nat.zero_add, Finset.sum_range_one, differentialTerm, pow_zero,
          mul_one] using eq_mulLeft_of_commutator_eq_zero (K := K) L h
    | succ d ih =>
        intro h
        have hδ : (commutator (LinearMap.mulLeft K X))^[d + 1]
            (commutator (LinearMap.mulLeft K X) L) = 0 := by
          rw [← Function.iterate_succ_apply]
          exact h
        obtain ⟨a, ha⟩ := ih _ hδ
        let Q := ∑ i ∈ Finset.range (d + 1),
          differentialTerm ((i + 1 : K)⁻¹ • a i) (i + 1)
        have hQ : commutator (LinearMap.mulLeft K X) Q = differentialSum d a :=
          commutator_sum_primitive d a
        have hzero : commutator (LinearMap.mulLeft K X) (L - Q) = 0 := by
          rw [map_sub, ha, hQ, sub_self]
        have hmul := eq_mulLeft_of_commutator_eq_zero (K := K) (L - Q) hzero
        refine ⟨fun i => if i = 0 then (L - Q) 1 else (i : K)⁻¹ • a (i - 1), ?_⟩
        have hsum : differentialSum (d + 1)
            (fun i => if i = 0 then (L - Q) 1 else (i : K)⁻¹ • a (i - 1)) =
            LinearMap.mulLeft K ((L - Q) 1) + Q := by
          rw [differentialSum, Finset.sum_range_succ']
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, differentialTerm,
            pow_zero, mul_one]
          exact add_comm _ _
        rw [hsum, ← hmul, sub_add_cancel]
  · rintro ⟨a, rfl⟩
    exact iterate_commutator_differentialSum d a

/-- The top iterated commutator extracts the leading differential coefficient with a factorial. -/
theorem iterate_commutator_differentialTerm_self (a : K[X]) (n : ℕ) :
    (commutator (LinearMap.mulLeft K X))^[n] (differentialTerm a n) =
      (n.factorial : K) • differentialTerm a 0 := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_smul]
  | succ n ih =>
      rw [Function.iterate_succ_apply, commutator_differentialTerm_succ,
        ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate, ih, smul_smul,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- The `d`th commutator of an order-`d` sum extracts its coefficient of `D ^ d`. -/
theorem iterate_commutator_differentialSum_top (d : ℕ) (a : ℕ → K[X]) :
    (commutator (LinearMap.mulLeft K X))^[d] (differentialSum d a) =
      (d.factorial : K) • differentialTerm (a d) 0 := by
  rw [differentialSum, Finset.sum_range_succ, ← pow_apply_eq_iterate, map_add, map_sum]
  have hz : ∑ i ∈ Finset.range d,
      (commutator (LinearMap.mulLeft K X) ^ d) (differentialTerm (a i) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [pow_apply_eq_iterate]
    exact iterate_commutator_differentialTerm _ _ _ (Finset.mem_range.mp hi)
  rw [hz, zero_add, pow_apply_eq_iterate, iterate_commutator_differentialTerm_self]

/-- Equal differential sums have equal highest coefficients in characteristic zero. -/
theorem differentialSum_top_eq [CharZero K] (d : ℕ) (a b : ℕ → K[X])
    (h : differentialSum d a = differentialSum d b) : a d = b d := by
  have ht := congrArg (fun T =>
    ((commutator (LinearMap.mulLeft K X))^[d] T) 1) h
  rw [iterate_commutator_differentialSum_top,
    iterate_commutator_differentialSum_top] at ht
  simp only [LinearMap.smul_apply, differentialTerm_apply, Function.iterate_zero,
    id_eq, mul_one] at ht
  have hinv := congrArg (fun p : K[X] => (d.factorial : K)⁻¹ • p) ht
  simpa only [smul_smul, inv_mul_cancel₀
    (by exact_mod_cast Nat.factorial_ne_zero d : (d.factorial : K) ≠ 0), one_smul] using hinv

/-- Polynomial coefficients of differential operators are unique in characteristic zero. -/
theorem differentialSum_coefficients_eq [CharZero K] (d : ℕ) (a b : ℕ → K[X])
    (h : differentialSum d a = differentialSum d b) : ∀ i ≤ d, a i = b i := by
  induction d generalizing a b with
  | zero =>
      intro i hi
      simpa only [Nat.eq_zero_of_le_zero hi] using differentialSum_top_eq 0 a b h
  | succ d ih =>
      intro i hi
      have htop := differentialSum_top_eq (d + 1) a b h
      by_cases hid : i = d + 1
      · simpa only [hid] using htop
      · have hlow : differentialSum d a = differentialSum d b := by
          rw [differentialSum_succ, differentialSum_succ, htop] at h
          exact add_right_cancel h
        exact ih a b hlow i (by lia)

/-- The Weyl commutation identity in the scalar polynomial representation. -/
theorem commutator_derivative :
    commutator (LinearMap.mulLeft K X) (Polynomial.derivative : Module.End K K[X]) = 1 := by
  apply LinearMap.ext
  intro p
  simp only [commutator_apply, LinearMap.mulLeft_apply, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, add_sub_cancel_right, one_apply_eq_self]

/-- The first-order test recovers both coefficients directly from the operator. -/
theorem commutator_commutator_eq_zero_iff (L : Module.End K K[X]) :
    commutator (LinearMap.mulLeft K X) (commutator (LinearMap.mulLeft K X) L) = 0 ↔
      L = LinearMap.mulLeft K (L 1) +
        differentialTerm ((commutator (LinearMap.mulLeft K X) L) 1) 1 := by
  constructor
  · intro h
    let B := (commutator (LinearMap.mulLeft K X) L) 1
    have hB : commutator (LinearMap.mulLeft K X) L = LinearMap.mulLeft K B := by
      dsimp only [B]
      generalize he : commutator (LinearMap.mulLeft K X) L = M at h ⊢
      exact eq_mulLeft_of_commutator_eq_zero (K := K) M h
    have hz : commutator (LinearMap.mulLeft K X) (L - differentialTerm B 1) = 0 := by
      rw [map_sub, commutator_differentialTerm_succ B 0]
      simpa only [Nat.cast_zero, zero_add, one_smul, differentialTerm, pow_zero,
        mul_one, sub_eq_zero] using hB
    have hA := eq_mulLeft_of_commutator_eq_zero (K := K) (L - differentialTerm B 1) hz
    have hone : (L - differentialTerm B 1) 1 = L 1 := by
      simp only [LinearMap.sub_apply, differentialTerm_apply, Function.iterate_one,
        derivative_one, mul_zero, sub_zero]
    rw [hone] at hA
    exact (sub_eq_iff_eq_add).mp hA
  · intro h
    have hδ : commutator (LinearMap.mulLeft K X) L =
        differentialTerm ((commutator (LinearMap.mulLeft K X) L) 1) 0 := by
      conv_lhs => rw [h, map_add]
      change commutator (LinearMap.mulLeft K X) (differentialTerm (L 1) 0) + _ = _
      rw [commutator_differentialTerm_zero, zero_add, commutator_differentialTerm_succ]
      simp only [Nat.cast_zero, zero_add, one_smul]
    rw [hδ, commutator_differentialTerm_zero]

/-- Conjugation intertwines scalar and residue commutators. -/
theorem residueConj_commutator {r : ℕ} (hr : 0 < r) (L : Module.End K K[X]) :
    residueConj hr (commutator (LinearMap.mulLeft K X) L) =
      commutator (residueShift hr) (residueConj hr L) := by
  rw [commutator_def, commutator_def, map_sub, map_mul, map_mul]
  rfl

/-- Conjugation also intertwines every iterated commutator. -/
theorem residueConj_iterate_commutator {r : ℕ} (hr : 0 < r)
    (L : Module.End K K[X]) (n : ℕ) :
    residueConj hr ((commutator (LinearMap.mulLeft K X))^[n] L) =
      (commutator (residueShift hr))^[n] (residueConj hr L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', residueConj_commutator, ih,
        Function.iterate_succ_apply']

/-- A residue operator commuting with the cyclic shift is a unique scalar multiplier. -/
theorem commutator_residueShift_eq_zero_iff {r : ℕ} (hr : 0 < r)
    (L : Module.End K (Fin r → K[X])) :
    commutator (residueShift hr) L = 0 ↔
      ∃! p : K[X], L = matrixOperator (veroneseMulMatrix r p) := by
  constructor
  · intro h
    let T := (residueConj hr).symm L
    have hT : commutator (LinearMap.mulLeft K X) T = 0 := by
      apply (residueConj hr).injective
      rw [residueConj_commutator, RingEquiv.apply_symm_apply, h, map_zero]
    have heq := eq_mulLeft_of_commutator_eq_zero (K := K) T hT
    refine ⟨T 1, ?_, ?_⟩
    · change L = matrixOperator (veroneseMulMatrix r (T 1))
      rw [← residueConj_mulLeft hr, ← heq, RingEquiv.apply_symm_apply]
    · intro p hp
      have heq' : T = LinearMap.mulLeft K p := by
        apply (residueConj hr).injective
        rw [RingEquiv.apply_symm_apply, residueConj_mulLeft, hp]
      simp only [heq', LinearMap.mulLeft_apply, mul_one]
  · rintro ⟨p, rfl, _⟩
    rw [← residueConj_mulLeft hr, ← residueConj_commutator]
    have hz : commutator (LinearMap.mulLeft K X) (LinearMap.mulLeft K p) = 0 := by
      apply LinearMap.ext
      intro q
      simp only [commutator_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
      ring
    rw [hz, map_zero]

/-- The multiplication centralizer criterion for polynomial matrices. -/
theorem matrix_commute_iff_existsUnique {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin r) (Fin r) K[X]) :
    M * veroneseMulMatrix r X = veroneseMulMatrix r X * M ↔
      ∃! p : K[X], M = veroneseMulMatrix r p := by
  have hcomm : (M * veroneseMulMatrix r X = veroneseMulMatrix r X * M) ↔
      commutator (residueShift hr) (matrixOperator M) = 0 := by
    rw [residueShift_eq_matrixOperator]
    change _ ↔ matrixOperator M * matrixOperator (veroneseMulMatrix r X) -
      matrixOperator (veroneseMulMatrix r X) * matrixOperator M = 0
    rw [sub_eq_zero]
    rw [← matrixOperator_mul, ← matrixOperator_mul, matrixOperator_injective.eq_iff]
  rw [hcomm, commutator_residueShift_eq_zero_iff hr]
  constructor
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, matrixOperator_injective hp, fun q hq => hu q (congrArg matrixOperator hq)⟩
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, congrArg matrixOperator hp, fun q hq => hu q (matrixOperator_injective hq)⟩

/-- The reconstructed scalar multiplier is the recomposition of the first matrix column. -/
theorem eq_recompose_first_column {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin r) (Fin r) K[X]) {p : K[X]}
    (h : M = veroneseMulMatrix r p) :
    p = veroneseRecompose r (fun i => M i ⟨0, hr⟩) := by
  rw [h]
  simpa only [veroneseMulMatrix, pow_zero, mul_one] using
    (veroneseRecompose_veroneseSection hr p).symm

/-- The residue differential operator satisfies the Weyl commutation identity `[D,C] = I`. -/
theorem commutator_residueDerivative {r : ℕ} (hr : 0 < r) :
    commutator (residueShift hr) (residueDerivative (K := K) hr) = 1 := by
  rw [residueDerivative, ← residueConj_commutator, commutator_derivative, map_one]

/-- A normal form for a scalar differential operator in residue coordinates. -/
def residueDifferentialSum {r : ℕ} (hr : 0 < r) (d : ℕ) (a : ℕ → K[X]) :
    Module.End K (Fin r → K[X]) :=
  ∑ i ∈ Finset.range (d + 1),
    matrixOperator (veroneseMulMatrix r (a i)) * residueDerivative hr ^ i

/-- Differential normal forms transport exactly into residue coordinates. -/
theorem residueConj_differentialSum {r : ℕ} (hr : 0 < r) (d : ℕ) (a : ℕ → K[X]) :
    residueConj hr (differentialSum d a) = residueDifferentialSum hr d a := by
  simp only [differentialSum, residueDifferentialSum, map_sum, differentialTerm,
    map_mul, map_pow, residueConj_mulLeft, residueDerivative]

/-- The complete differential commutator criterion in residue coordinates. It applies
in particular to every finite polynomial matrix differential operator, with no extra
hypothesis about its displayed matrix derivative order. -/
theorem iterate_commutator_residueShift_eq_zero_iff [CharZero K] {r : ℕ} (hr : 0 < r)
    (L : Module.End K (Fin r → K[X])) (d : ℕ) :
    (commutator (residueShift hr))^[d + 1] L = 0 ↔
      ∃ a : ℕ → K[X], L = residueDifferentialSum hr d a := by
  have h := iterate_commutator_eq_zero_iff ((residueConj hr).symm L) d
  constructor
  · intro hz
    have hs : (commutator (LinearMap.mulLeft K X))^[d + 1]
        ((residueConj hr).symm L) = 0 := by
      apply (residueConj hr).injective
      rw [residueConj_iterate_commutator, RingEquiv.apply_symm_apply, hz, map_zero]
    obtain ⟨a, ha⟩ := h.mp hs
    refine ⟨a, ?_⟩
    rw [← residueConj_differentialSum, ← ha, RingEquiv.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    rw [← residueConj_differentialSum, ← residueConj_iterate_commutator,
      iterate_commutator_differentialSum, map_zero]

/-- Recognition of a displayed finite matrix differential operator, with arbitrary matrix
order `q` and requested scalar order `d`. The criterion is an exact operator identity. -/
theorem matrixDifferentialSum_eq_scalar_iff [CharZero K] {r : ℕ} (hr : 0 < r)
    (q d : ℕ) (A : ℕ → Matrix (Fin r) (Fin r) K[X]) :
    (∃ a : ℕ → K[X], matrixDifferentialSum q A = residueDifferentialSum hr d a) ↔
      (commutator (residueShift hr))^[d + 1] (matrixDifferentialSum q A) = 0 := by
  exact (iterate_commutator_residueShift_eq_zero_iff hr (matrixDifferentialSum q A) d).symm

/-- Differential coefficients in residue coordinates are unique up to the stated order. -/
theorem residueDifferentialSum_coefficients_eq [CharZero K] {r : ℕ} (hr : 0 < r)
    (d : ℕ) (a b : ℕ → K[X]) (h : residueDifferentialSum hr d a =
      residueDifferentialSum hr d b) : ∀ i ≤ d, a i = b i := by
  apply differentialSum_coefficients_eq d a b
  apply (residueConj hr).injective
  simpa only [residueConj_differentialSum] using h

/-- First-order residue recognition recovers `B(C) = [L,C]` and `A(C) = L - B(C)D`. -/
theorem commutator_residueShift_first_order_iff {r : ℕ} (hr : 0 < r)
    (L : Module.End K (Fin r → K[X])) :
    commutator (residueShift hr) (commutator (residueShift hr) L) = 0 ↔
      ∃ A B : K[X], L = matrixOperator (veroneseMulMatrix r A) +
        matrixOperator (veroneseMulMatrix r B) * residueDerivative hr ∧
        commutator (residueShift hr) L = matrixOperator (veroneseMulMatrix r B) := by
  constructor
  · intro hz
    let T := (residueConj hr).symm L
    have hs : commutator (LinearMap.mulLeft K X)
        (commutator (LinearMap.mulLeft K X) T) = 0 := by
      apply (residueConj hr).injective
      rw [residueConj_commutator, residueConj_commutator,
        RingEquiv.apply_symm_apply, hz, map_zero]
    have hconj : residueConj hr T = L := (residueConj hr).apply_symm_apply L
    have hT := (commutator_commutator_eq_zero_iff T).mp hs
    refine ⟨T 1, (commutator (LinearMap.mulLeft K X) T) 1, ?_, ?_⟩
    · have h := congrArg (residueConj hr) hT
      simpa only [hconj, map_add, differentialTerm, map_mul,
        map_pow, pow_one, residueConj_mulLeft, residueDerivative] using h
    · have h : commutator (LinearMap.mulLeft K X) T =
          LinearMap.mulLeft K ((commutator (LinearMap.mulLeft K X) T) 1) := by
        generalize he : commutator (LinearMap.mulLeft K X) T = M at hs ⊢
        exact eq_mulLeft_of_commutator_eq_zero (K := K) M hs
      have hc := congrArg (residueConj hr) h
      simpa only [residueConj_commutator, hconj, residueConj_mulLeft] using hc
  · rintro ⟨A, B, _, hB⟩
    rw [hB]
    exact (commutator_residueShift_eq_zero_iff hr _).mpr ⟨B, rfl, fun p hp => by
      have hm := matrixOperator_injective hp
      have hp0 := eq_recompose_first_column hr (veroneseMulMatrix r B) hm
      have hB0 := eq_recompose_first_column hr (veroneseMulMatrix r B) rfl
      exact hp0.trans hB0.symm⟩

end RealRooted.Veronese
