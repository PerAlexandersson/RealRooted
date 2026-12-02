/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Iterated Laurent series and ordered constant terms

`IteratedLaurentSeries R n` is `R((z₁))⋯((zₙ))`, with the last variable outermost.
The constant term extracts the outermost coefficient first and is an additive map,
not a ring homomorphism. Coefficient-ring maps commute with ordered extraction.
This supplies the fixed-order setting of Liu--Zhang, arXiv:2609.15201v3,
Section 5, in particular the constant term used in Theorem 5.6 and Proposition 5.7.
-/

@[expose] public section

noncomputable section

universe u

/-- The field and its structure at each stage of the iterated Laurent construction. -/
abbrev iteratedLaurentField (K : Type u) [Field K] : ℕ → Σ L : Type u, Field L
  | 0 => ⟨K, inferInstance⟩
  | n + 1 =>
    let L := iteratedLaurentField K n
    letI := L.2
    ⟨LaurentSeries L.1, inferInstance⟩

/-- The Laurent field with `n` variables, with the last variable outermost. -/
abbrev IteratedLaurentSeries (K : Type u) [Field K] (n : ℕ) : Type u :=
  (iteratedLaurentField K n).1

namespace IteratedLaurentSeries

variable {R S : Type*}

instance instField [Field R] (n : ℕ) : Field (IteratedLaurentSeries R n) :=
  (iteratedLaurentField R n).2

/-- Include the coefficient ring as constant series at every level. -/
def C [Field R] : (n : ℕ) → R →+* IteratedLaurentSeries R n
  | 0 => RingHom.id R
  | n + 1 => HahnSeries.C.comp (C n)

/-- Extract the coefficient of zero at each level, starting at the outermost variable. -/
def constantTerm [Field R] : (n : ℕ) → IteratedLaurentSeries R n →+ R
  | 0 => AddMonoidHom.id R
  | n + 1 => (constantTerm n).comp (HahnSeries.coeff.addMonoidHom 0)

/-- A coefficient-ring homomorphism acts coefficientwise at every level. -/
def map [Field R] [Field S] (f : R →+* S) :
    (n : ℕ) → IteratedLaurentSeries R n →+* IteratedLaurentSeries S n
  | 0 => f
  | n + 1 => HahnSeries.mapRingHom (map f n)

/-- The variables of the tower, indexed in increasing order from innermost to outermost. -/
def X [Field R] : (n : ℕ) → Fin n → IteratedLaurentSeries R n
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.lastCases (HahnSeries.single 1 1) (fun j => HahnSeries.C (X n j)) i

/-- Ordered extraction on a successor tower starts with its outermost coefficient. -/
theorem constantTerm_succ [Field R] (n : ℕ)
    (f : LaurentSeries (IteratedLaurentSeries R n)) :
    constantTerm (n + 1) f = constantTerm n (f.coeff 0) := rfl

/-- Including a constant introduces no dependence on the outermost variable. -/
theorem C_succ [Field R] (n : ℕ) (r : R) :
    C (n + 1) r = HahnSeries.C (C n r) := rfl

/-- The final coordinate is the monomial of exponent one in the outermost variable. -/
@[simp] theorem X_last [Field R] (n : ℕ) :
    X (R := R) (n + 1) (Fin.last n) = HahnSeries.single 1 1 :=
  Fin.lastCases_last

/-- Earlier coordinates are constants in the outermost variable. -/
@[simp] theorem X_castSucc [Field R] (n : ℕ) (i : Fin n) :
    X (R := R) (n + 1) i.castSucc = HahnSeries.C (X n i) :=
  Fin.lastCases_castSucc _

/-- Ordered extraction is a left inverse to inclusion of constants. -/
@[simp] theorem constantTerm_C [Field R] (n : ℕ) (r : R) :
    constantTerm n (C n r) = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change constantTerm n ((HahnSeries.C (Γ := ℤ) (C n r)).coeff 0) = r
    simpa only [HahnSeries.C_apply, HahnSeries.coeff_single_same] using ih

/-- Constants can be pulled out on the left of the ordered constant term. -/
theorem constantTerm_C_mul [Field R] (n : ℕ) (r : R)
    (f : IteratedLaurentSeries R n) :
    constantTerm n (C n r * f) = r * constantTerm n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let g : LaurentSeries (IteratedLaurentSeries R n) := f
    change constantTerm n ((HahnSeries.C (Γ := ℤ) (C n r) * g).coeff 0) =
      r * constantTerm n (g.coeff 0)
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    exact ih (g.coeff 0)

/-- Constants can be pulled out on the right of the ordered constant term. -/
theorem constantTerm_mul_C [Field R] (n : ℕ)
    (f : IteratedLaurentSeries R n) (r : R) :
    constantTerm n (f * C n r) = constantTerm n f * r := by
  rw [mul_comm, constantTerm_C_mul, mul_comm]

/-- Coefficient-ring maps preserve constant inclusions. -/
@[simp] theorem map_C [Field R] [Field S] (f : R →+* S) (n : ℕ) (r : R) :
    map f n (C n r) = C n (f r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change HahnSeries.mapRingHom (Γ := ℤ) (map f n) (HahnSeries.C (C n r)) =
      HahnSeries.C (C n (f r))
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C, ih]

/-- Coefficient-ring maps preserve each coordinate of the fixed tower. -/
@[simp] theorem map_X [Field R] [Field S] (f : R →+* S)
    (n : ℕ) (i : Fin n) : map f n (X n i) = X n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [X_last]
      ext e
      change (HahnSeries.mapRingHom (Γ := ℤ) (map f n)
        (HahnSeries.single 1 1)).coeff e = (HahnSeries.single 1 1).coeff e
      by_cases h : e = 1 <;>
        simp only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single, h,
          ite_true, ite_false, map_one, map_zero]
    · simp only [X_castSucc]
      change HahnSeries.mapRingHom (Γ := ℤ) (map f n) (HahnSeries.C (X n j)) =
        HahnSeries.C (X n j)
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C, ih]

/-- Ordered extraction commutes with coefficient-ring maps. -/
theorem constantTerm_map [Field R] [Field S] (f : R →+* S) (n : ℕ)
    (g : IteratedLaurentSeries R n) :
    constantTerm n (map f n g) = f (constantTerm n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change constantTerm n ((HahnSeries.mapRingHom (Γ := ℤ) (map f n) g).coeff 0) =
      f (constantTerm n (g.coeff 0))
    rw [HahnSeries.coeff_mapRingHom]
    exact ih (g.coeff 0)

/-- Distinct coordinates remain distinct in the fixed iterated Laurent field. -/
theorem X_injective [Field R] (n : ℕ) :
    Function.Injective (X (R := R) n) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i j h
    revert h
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun b h => ?_) j
      have hc := congrArg (fun g : LaurentSeries (IteratedLaurentSeries R n) =>
        g.coeff 1) h
      simp only [X_last, X_castSucc, HahnSeries.C_apply,
        HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne one_ne_zero] at hc
      exact (one_ne_zero hc).elim
    · refine Fin.lastCases (fun h => ?_) (fun b h => ?_) j
      · have hc := congrArg (fun g : LaurentSeries (IteratedLaurentSeries R n) =>
          g.coeff 1) h
        simp only [X_last, X_castSucc, HahnSeries.C_apply,
          HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne one_ne_zero] at hc
        exact (zero_ne_one hc).elim
      · rw [X_castSucc, X_castSucc] at h
        exact congrArg Fin.castSucc (ih (HahnSeries.C_injective h))

/-- Every factor of the Vandermonde in distinct Laurent coordinates is nonzero. -/
theorem X_sub_X_ne_zero [Field R] {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    X (R := R) n i - X n j ≠ 0 :=
  sub_ne_zero.mpr fun heq => h (X_injective n heq)

/-- A single outer Laurent monomial contributes exactly when its exponent is zero. -/
theorem constantTerm_single [Field R] (n : ℕ) (d : ℤ)
    (a : IteratedLaurentSeries R n) :
    constantTerm (n + 1) (HahnSeries.single d a) =
      if d = 0 then constantTerm n a else 0 := by
  change constantTerm n ((HahnSeries.single d a).coeff 0) = _
  by_cases h : d = 0
  · subst d
    simp only [HahnSeries.coeff_single_same, ite_true]
  · simp only [HahnSeries.coeff_single_of_ne (Ne.symm h), map_zero, h, ite_false]

/-- The outer Euler derivative has zero ordered constant term. This is the
coefficient-level integration-by-parts identity, with no convergence assumption. -/
theorem constantTerm_single_mul_derivative [Field R] (n : ℕ)
    (f : LaurentSeries (IteratedLaurentSeries R n)) :
    constantTerm (n + 1) (HahnSeries.single 1 1 *
      LaurentSeries.derivative (IteratedLaurentSeries R n) f) = 0 := by
  change constantTerm n ((HahnSeries.single (1 : ℤ) 1 *
    LaurentSeries.derivative (IteratedLaurentSeries R n) f).coeff 0) = 0
  simp only [HahnSeries.coeff_single_mul, one_mul, zero_sub,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Nat.cast_one, neg_add_cancel, Ring.choose_one_right, zero_smul, map_zero]

/-- The constant term of `z² ∂²f` also vanishes in the fixed Laurent order. -/
theorem constantTerm_single_mul_derivative_derivative [Field R] (n : ℕ)
    (f : LaurentSeries (IteratedLaurentSeries R n)) :
    constantTerm (n + 1) (HahnSeries.single 2 1 *
      LaurentSeries.derivative (IteratedLaurentSeries R n)
        (LaurentSeries.derivative (IteratedLaurentSeries R n) f)) = 0 := by
  change constantTerm n ((HahnSeries.single (2 : ℤ) 1 *
    LaurentSeries.derivative (IteratedLaurentSeries R n)
      (LaurentSeries.derivative (IteratedLaurentSeries R n) f)).coeff 0) = 0
  simp only [HahnSeries.coeff_single_mul, one_mul, zero_sub,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, Nat.cast_one]
  norm_num

end IteratedLaurentSeries
