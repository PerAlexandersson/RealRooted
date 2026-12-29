/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Euler derivations on iterated Laurent series

On `LaurentSeries A` we define the Euler operator `z d/dz`, which multiplies the
coefficient of `z^d` by `d`, and the coefficientwise extension of an additive map of `A`;
both satisfy the Leibniz rule. Iterating them gives, for every variable `zᵢ` of the fixed
tower `K((z₁))⋯((zₙ))`, the Euler derivation `θᵢ = zᵢ ∂/∂zᵢ` (`eulerDeriv`), and lifts a
derivation of `K` to the whole tower (`liftDeriv`).

The ordered constant term kills every `θᵢ` (`constantTerm_eulerDeriv`): this is the
integration-by-parts identity of Liu--Zhang, arXiv:2609.15201v3, proof of Lemma 5.4,
in every variable rather than only the outermost one. Lifted derivations commute with
the constant term, and `θᵢ` acts on polynomial evaluations as `zᵢ ∂/∂zᵢ`.
These are the derivatives used for Lemmas 5.3–5.4 (RealRooted issue #2017).
-/

@[expose] public section

noncomputable section

namespace LaurentSeries

variable {A : Type*} [CommRing A]

private theorem support_mono_of_zero {f g : LaurentSeries A}
    (h : ∀ d, f.coeff d = 0 → g.coeff d = 0) : g.support ⊆ f.support :=
  fun d hd => fun h0 => hd (h d h0)

/-- The Euler operator `z d/dz` on Laurent series, as an additive map. -/
def eulerOp : LaurentSeries A →+ LaurentSeries A where
  toFun f :=
    { coeff d := d • f.coeff d
      isPWO_support' := f.isPWO_support.mono fun d hd h0 => hd (by
        change d • f.coeff d = 0
        rw [h0, smul_zero]) }
  map_zero' := by
    ext d
    change d • (0 : LaurentSeries A).coeff d = 0
    rw [HahnSeries.coeff_zero, smul_zero]
  map_add' f g := by
    ext d
    change d • (f + g).coeff d = d • f.coeff d + d • g.coeff d
    rw [HahnSeries.coeff_add, smul_add]

/-- The Euler operator multiplies the coefficient of `z^d` by `d`. -/
@[simp] theorem coeff_eulerOp (f : LaurentSeries A) (d : ℤ) :
    (eulerOp f).coeff d = d • f.coeff d := rfl

private theorem support_eulerOp_subset (f : LaurentSeries A) :
    (eulerOp f).support ⊆ f.support :=
  support_mono_of_zero fun d h => by rw [coeff_eulerOp, h, smul_zero]

/-- The Leibniz rule for the Euler operator. -/
theorem eulerOp_mul (f g : LaurentSeries A) :
    eulerOp (f * g) = f * eulerOp g + g * eulerOp f := by
  ext d
  rw [HahnSeries.coeff_add, mul_comm g,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_eulerOp_subset g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_eulerOp_subset f),
    ← Finset.sum_add_distrib, coeff_eulerOp, HahnSeries.coeff_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← (Finset.mem_antidiagonal.mp hij).2.2, coeff_eulerOp, coeff_eulerOp]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- The Euler operator of a monomial. -/
theorem eulerOp_single (d : ℤ) (a : A) :
    eulerOp (HahnSeries.single d a : LaurentSeries A) = HahnSeries.single d (d • a) := by
  ext e
  rw [coeff_eulerOp]
  by_cases h : e = d
  · subst h
    simp only [HahnSeries.coeff_single_same]
  · simp only [HahnSeries.coeff_single_of_ne h, smul_zero]

/-- Constants have zero Euler derivative. -/
theorem eulerOp_C (a : A) : eulerOp (HahnSeries.C a : LaurentSeries A) = 0 := by
  rw [HahnSeries.C_apply, eulerOp_single, zero_smul, HahnSeries.single_eq_zero]

/-- An additive map of the coefficients, applied to every coefficient. -/
def mapCoeff (D : A →+ A) : LaurentSeries A →+ LaurentSeries A where
  toFun f :=
    { coeff d := D (f.coeff d)
      isPWO_support' := f.isPWO_support.mono fun d hd h0 => hd (by
        change D (f.coeff d) = 0
        rw [h0, map_zero]) }
  map_zero' := by
    ext d
    change D ((0 : LaurentSeries A).coeff d) = 0
    rw [HahnSeries.coeff_zero, map_zero]
  map_add' f g := by
    ext d
    change D ((f + g).coeff d) = D (f.coeff d) + D (g.coeff d)
    rw [HahnSeries.coeff_add, map_add]

/-- `mapCoeff D` applies `D` to every coefficient. -/
@[simp] theorem coeff_mapCoeff (D : A →+ A) (f : LaurentSeries A) (d : ℤ) :
    (mapCoeff D f).coeff d = D (f.coeff d) := rfl

private theorem support_mapCoeff_subset (D : A →+ A) (f : LaurentSeries A) :
    (mapCoeff D f).support ⊆ f.support :=
  support_mono_of_zero fun d h => by rw [coeff_mapCoeff, h, map_zero]

/-- If `D` satisfies the Leibniz rule, then so does `mapCoeff D`. -/
theorem mapCoeff_mul (D : A →+ A) (hD : ∀ a b, D (a * b) = a * D b + b * D a)
    (f g : LaurentSeries A) :
    mapCoeff D (f * g) = f * mapCoeff D g + g * mapCoeff D f := by
  ext d
  rw [HahnSeries.coeff_add, mul_comm g,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_mapCoeff_subset D g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_mapCoeff_subset D f),
    ← Finset.sum_add_distrib, coeff_mapCoeff, HahnSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [hD, coeff_mapCoeff, coeff_mapCoeff, mul_comm (g.coeff ij.2)]

/-- The coefficientwise image of a monomial. -/
theorem mapCoeff_single (D : A →+ A) (d : ℤ) (a : A) :
    mapCoeff D (HahnSeries.single d a : LaurentSeries A) = HahnSeries.single d (D a) := by
  ext e
  rw [coeff_mapCoeff]
  by_cases h : e = d
  · subst h
    simp only [HahnSeries.coeff_single_same]
  · simp only [HahnSeries.coeff_single_of_ne h, map_zero]

/-- The coefficientwise image of a constant. -/
theorem mapCoeff_C (D : A →+ A) (a : A) :
    mapCoeff D (HahnSeries.C a : LaurentSeries A) = HahnSeries.C (D a) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, mapCoeff_single]

end LaurentSeries

namespace IteratedLaurentSeries

variable {K : Type*} [Field K]

/-- The additive map underlying the Euler derivation `θᵢ`. -/
def eulerOp : (n : ℕ) → Fin n → (IteratedLaurentSeries K n →+ IteratedLaurentSeries K n)
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.lastCases LaurentSeries.eulerOp
      (fun j => LaurentSeries.mapCoeff (eulerOp n j)) i

/-- The additive map underlying a lifted derivation. -/
def liftOp (D : K →+ K) : (n : ℕ) → (IteratedLaurentSeries K n →+ IteratedLaurentSeries K n)
  | 0 => D
  | n + 1 => LaurentSeries.mapCoeff (liftOp D n)

/-- `eulerOp` in the outermost variable. -/
theorem eulerOp_last (n : ℕ) :
    eulerOp (K := K) (n + 1) (Fin.last n) = LaurentSeries.eulerOp :=
  Fin.lastCases_last

/-- `eulerOp` in an inner variable acts coefficientwise. -/
theorem eulerOp_castSucc (n : ℕ) (j : Fin n) :
    eulerOp (K := K) (n + 1) j.castSucc = LaurentSeries.mapCoeff (eulerOp n j) :=
  Fin.lastCases_castSucc _

/-- The Leibniz rule for `eulerOp`. -/
theorem eulerOp_mul (n : ℕ) (i : Fin n) (f g : IteratedLaurentSeries K n) :
    eulerOp n i (f * g) = f * eulerOp n i g + g * eulerOp n i f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [eulerOp_last]
      exact LaurentSeries.eulerOp_mul (A := IteratedLaurentSeries K n) f g
    · rw [eulerOp_castSucc]
      exact LaurentSeries.mapCoeff_mul (A := IteratedLaurentSeries K n) _ (ih j) f g

/-- The Leibniz rule for `liftOp`. -/
theorem liftOp_mul (D : K →+ K) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (n : ℕ)
    (f g : IteratedLaurentSeries K n) :
    liftOp D n (f * g) = f * liftOp D n g + g * liftOp D n f := by
  induction n with
  | zero => exact hD f g
  | succ n ih => exact LaurentSeries.mapCoeff_mul (A := IteratedLaurentSeries K n) _ ih f g

/-- The Euler derivation `θᵢ = zᵢ ∂/∂zᵢ` of the fixed tower `K((z₁))⋯((zₙ))`. -/
def eulerDeriv (n : ℕ) (i : Fin n) :
    Derivation ℤ (IteratedLaurentSeries K n) (IteratedLaurentSeries K n) :=
  Derivation.mk' (eulerOp n i).toIntLinearMap fun f g => by
    rw [smul_eq_mul, smul_eq_mul]
    exact eulerOp_mul n i f g

/-- A derivation of `K`, applied coefficientwise at every level of the tower. -/
def liftDeriv (D : Derivation ℤ K K) (n : ℕ) :
    Derivation ℤ (IteratedLaurentSeries K n) (IteratedLaurentSeries K n) :=
  Derivation.mk' (liftOp D.toAddMonoidHom n).toIntLinearMap fun f g => by
    rw [smul_eq_mul, smul_eq_mul]
    refine liftOp_mul D.toAddMonoidHom (fun a b => ?_) n f g
    have h := D.leibniz a b
    rw [smul_eq_mul, smul_eq_mul] at h
    exact h

/-- `eulerDeriv` unfolds to its underlying additive map. -/
theorem eulerDeriv_apply (n : ℕ) (i : Fin n) (f : IteratedLaurentSeries K n) :
    eulerDeriv n i f = eulerOp n i f := rfl

/-- `liftDeriv` unfolds to its underlying additive map. -/
theorem liftDeriv_apply (D : Derivation ℤ K K) (n : ℕ) (f : IteratedLaurentSeries K n) :
    liftDeriv D n f = liftOp D.toAddMonoidHom n f := rfl

/-- The ordered constant term of an Euler derivative vanishes. -/
@[simp] theorem constantTerm_eulerDeriv (n : ℕ) (i : Fin n) (f : IteratedLaurentSeries K n) :
    constantTerm n (eulerDeriv n i f) = 0 := by
  rw [eulerDeriv_apply]
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [eulerOp_last]
      change constantTerm n ((LaurentSeries.eulerOp
        (f : LaurentSeries (IteratedLaurentSeries K n))).coeff 0) = 0
      rw [LaurentSeries.coeff_eulerOp, zero_smul, map_zero]
    · rw [eulerOp_castSucc]
      change constantTerm n ((LaurentSeries.mapCoeff (eulerOp n j)
        (f : LaurentSeries (IteratedLaurentSeries K n))).coeff 0) = 0
      rw [LaurentSeries.coeff_mapCoeff]
      exact ih j _

/-- Lifted derivations commute with the ordered constant term. -/
theorem constantTerm_liftDeriv (D : Derivation ℤ K K) (n : ℕ) (f : IteratedLaurentSeries K n) :
    constantTerm n (liftDeriv D n f) = D (constantTerm n f) := by
  rw [liftDeriv_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    change constantTerm n ((LaurentSeries.mapCoeff (liftOp D.toAddMonoidHom n)
      (f : LaurentSeries (IteratedLaurentSeries K n))).coeff 0) = D (constantTerm n
        ((f : LaurentSeries (IteratedLaurentSeries K n)).coeff 0))
    rw [LaurentSeries.coeff_mapCoeff]
    exact ih _

private theorem eulerOp_C (n : ℕ) (i : Fin n) (c : K) : eulerOp n i (C n c) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [C_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [eulerOp_last]
      exact LaurentSeries.eulerOp_C _
    · rw [eulerOp_castSucc]
      change LaurentSeries.mapCoeff (eulerOp n j) (HahnSeries.C (C n c)) = 0
      rw [LaurentSeries.mapCoeff_C, ih, HahnSeries.C_zero]

/-- Euler derivations kill constants. -/
@[simp] theorem eulerDeriv_C (n : ℕ) (i : Fin n) (c : K) : eulerDeriv n i (C n c) = 0 :=
  eulerOp_C n i c

private theorem eulerOp_X (n : ℕ) (i j : Fin n) :
    eulerOp n i (X (R := K) n j) = if i = j then X n j else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · rw [eulerOp_last, X_last]
      simp only [↓reduceIte]
      change LaurentSeries.eulerOp (HahnSeries.single (1 : ℤ) (1 : IteratedLaurentSeries
        K n)) = HahnSeries.single 1 1
      rw [LaurentSeries.eulerOp_single, one_smul]
    · rw [eulerOp_last, X_castSucc]
      simp only [(Fin.castSucc_ne_last b).symm, ↓reduceIte]
      exact LaurentSeries.eulerOp_C _
    · rw [eulerOp_castSucc, X_last]
      simp only [Fin.castSucc_ne_last a, ↓reduceIte]
      change LaurentSeries.mapCoeff (eulerOp n a) (HahnSeries.single (1 : ℤ)
        (1 : IteratedLaurentSeries K n)) = 0
      rw [LaurentSeries.mapCoeff_single, ← eulerDeriv_apply, Derivation.map_one_eq_zero,
        HahnSeries.single_eq_zero]
    · rw [eulerOp_castSucc, X_castSucc]
      change LaurentSeries.mapCoeff (eulerOp n a) (HahnSeries.C (X n b)) = _
      rw [LaurentSeries.mapCoeff_C, ih]
      simp only [Fin.castSucc_inj]
      split_ifs
      · rfl
      · exact HahnSeries.C_zero

/-- `θᵢ zⱼ = δᵢⱼ zⱼ`. -/
theorem eulerDeriv_X (n : ℕ) (i j : Fin n) :
    eulerDeriv n i (X (R := K) n j) = if i = j then X n j else 0 :=
  eulerOp_X n i j

/-- Lifted derivations act on constants through the coefficient field. -/
@[simp] theorem liftDeriv_C (D : Derivation ℤ K K) (n : ℕ) (c : K) :
    liftDeriv D n (C n c) = C n (D c) := by
  rw [liftDeriv_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [C_succ, C_succ]
    change LaurentSeries.mapCoeff (liftOp D.toAddMonoidHom n) (HahnSeries.C (C n c)) = _
    rw [LaurentSeries.mapCoeff_C, ih]

/-- Lifted derivations kill the tower variables. -/
@[simp] theorem liftDeriv_X (D : Derivation ℤ K K) (n : ℕ) (j : Fin n) :
    liftDeriv D n (X n j) = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [liftDeriv_apply]
    refine Fin.lastCases ?_ (fun b => ?_) j
    · rw [X_last]
      change LaurentSeries.mapCoeff (liftOp D.toAddMonoidHom n) (HahnSeries.single (1 : ℤ)
        (1 : IteratedLaurentSeries K n)) = 0
      rw [LaurentSeries.mapCoeff_single, ← liftDeriv_apply, Derivation.map_one_eq_zero,
        HahnSeries.single_eq_zero]
    · rw [X_castSucc]
      change LaurentSeries.mapCoeff (liftOp D.toAddMonoidHom n) (HahnSeries.C (X n b)) = 0
      rw [LaurentSeries.mapCoeff_C, ← liftDeriv_apply, ih, HahnSeries.C_zero]

/-- The tower variables have zero constant term. -/
@[simp] theorem constantTerm_X (n : ℕ) (i : Fin n) : constantTerm n (X (R := K) n i) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [X_last, constantTerm_single]
      simp only [one_ne_zero, ↓reduceIte]
    · rw [X_castSucc, HahnSeries.C_apply, constantTerm_single]
      simp only [↓reduceIte, ih]

/-- On a polynomial evaluated at the tower variables, `θᵢ` acts as `zᵢ ∂/∂zᵢ`. -/
theorem eulerDeriv_eval₂ (n : ℕ) (i : Fin n) (P : MvPolynomial (Fin n) K) :
    eulerDeriv n i (P.eval₂ (C n) (X n)) =
      X n i * (MvPolynomial.pderiv i P).eval₂ (C n) (X n) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, eulerDeriv_C, MvPolynomial.pderiv_C,
      MvPolynomial.eval₂_zero, mul_zero]
  | add P Q hP hQ => simp only [MvPolynomial.eval₂_add, map_add, hP, hQ, mul_add]
  | mul_X P j hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Derivation.leibniz, smul_eq_mul, hP,
      eulerDeriv_X, MvPolynomial.eval₂_add]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, MvPolynomial.pderiv_X_self, MvPolynomial.eval₂_one]
      ring
    · simp only [h, ↓reduceIte, MvPolynomial.pderiv_X_of_ne (Ne.symm h),
        MvPolynomial.eval₂_zero]
      ring

end IteratedLaurentSeries
