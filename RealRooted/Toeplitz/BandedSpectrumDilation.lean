/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Toeplitz.BandedSchur
public import Mathlib.Algebra.Polynomial.Expand
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Toeplitz sections with periodically supported coefficients

The symbol `b(z^d)` separates into residue classes of row indices. One of its
blocks has size `n / d` and is a Toeplitz section of `b`. Consequently each zero
of that smaller characteristic polynomial is a zero of the full section.
This is the matrix step in removing common divisors of band exponents in the
general-band Schmidt--Spitzer program, RealRooted issue #2529.

The full spectral target is P. Schmidt and F. Spitzer, *The Toeplitz matrices
of an arbitrary Laurent polynomial*, Math. Scand. 8 (1960), 15–38,
Theorem 1 (p. 20). The results here are preparatory or restricted as stated.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology Metric

namespace RealRooted.Toeplitz

/-- Coefficients of a Laurent symbol after substituting `z^d` for `z`. -/
def dilatedSymbol {R : Type*} [Zero R] (b : ℤ → R) (d : ℕ) (k : ℤ) : R :=
  if (d : ℤ) ∣ k then b (k / d) else 0

/-- The residue class `n % d` in `Fin n` contains exactly `n / d` indices. -/
private def residueClassEquiv (n d : ℕ) (hd : 0 < d) :
    Fin (n / d) ≃ {i : Fin n // i.val % d = n % d} where
  toFun j := ⟨⟨d * j.val + n % d, by
    have hlt := Nat.mul_lt_mul_of_pos_left j.isLt hd
    have he := Nat.div_add_mod n d
    lia⟩, by simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]⟩
  invFun i := ⟨i.val.val / d, by
    have he := Nat.div_add_mod i.val.val d
    have hn := Nat.div_add_mod n d
    have hm : d * (i.val.val / d) < d * (n / d) := by
      rw [i.property] at he
      lia
    exact (Nat.mul_lt_mul_left hd).mp hm⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_div hd, Nat.mul_div_right _ hd, Nat.div_eq_of_lt (Nat.mod_lt n hd)]
    simp only [Nat.mul_mod_right, Nat.mod_mod, zero_add,
      not_le_of_gt (Nat.mod_lt n hd), ite_false, add_zero]
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    have he := Nat.div_add_mod i.val.val d
    simpa only [i.property] using he

/-- Distinct residue classes do not interact in a dilated Laurent section. -/
theorem blockTriangular_laurentSection_dilatedSymbol {R : Type*} [Zero R]
    (b : ℤ → R) (d n : ℕ) :
    (laurentSection (dilatedSymbol b d) n).BlockTriangular (fun i => i.val % d) := by
  intro i j hij
  change (if (d : ℤ) ∣ (i.val : ℤ) - j.val then
    b (((i.val : ℤ) - j.val) / d) else 0) = 0
  rw [ite_eq_right]
  intro hdiv
  have he : (i.val : ℤ) % d = (j.val : ℤ) % d :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
  have he' : i.val % d = j.val % d := by exact_mod_cast he
  exact (ne_of_lt hij) he'.symm

/-- A residue block of the dilated section is the original section of size `n / d`. -/
private theorem charpoly_residueClass {R : Type*} [CommRing R]
    (b : ℤ → R) (n d : ℕ) (hd : 0 < d) :
    ((laurentSection (dilatedSymbol b d) n).toSquareBlock
      (fun i => i.val % d) (n % d)).charpoly =
        (laurentSection b (n / d)).charpoly := by
  let e := residueClassEquiv n d hd
  have he : Matrix.reindex e.symm e.symm
      ((laurentSection (dilatedSymbol b d) n).toSquareBlock
        (fun i => i.val % d) (n % d)) = laurentSection b (n / d) := by
    ext i j
    change dilatedSymbol b d
      (((d * i.val + n % d : ℕ) : ℤ) - ((d * j.val + n % d : ℕ) : ℤ)) =
        b ((i.val : ℤ) - j.val)
    have heq : (((d * i.val + n % d : ℕ) : ℤ) -
        ((d * j.val + n % d : ℕ) : ℤ)) = (d : ℤ) * ((i.val : ℤ) - j.val) := by
      push_cast
      ring
    rw [heq, dilatedSymbol, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hd.ne')]
  rw [← he, Matrix.charpoly_reindex]

/-- The smaller Toeplitz characteristic polynomial divides that of the dilated
section. The assumption `d ≤ n` ensures that the displayed residue class occurs. -/
theorem charpoly_laurentSection_dvd_dilatedSymbol {R : Type*} [CommRing R]
    (b : ℤ → R) {d n : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (laurentSection b (n / d)).charpoly ∣
      (laurentSection (dilatedSymbol b d) n).charpoly := by
  rw [(blockTriangular_laurentSection_dilatedSymbol b d n).charpoly]
  have hmem : n % d ∈ image (fun i : Fin n => i.val % d) univ := by
    refine mem_image.mpr ⟨⟨n % d, (Nat.mod_lt n hd).trans_le hn⟩, mem_univ _, ?_⟩
    exact Nat.mod_eq_of_lt (Nat.mod_lt n hd)
  have hdiv := dvd_prod_of_mem (fun a =>
    ((laurentSection (dilatedSymbol b d) n).toSquareBlock
      (fun i => i.val % d) a).charpoly) hmem
  rwa [charpoly_residueClass b n d hd] at hdiv

/-- Expanding the polynomial and multiplying the negative bandwidth performs
periodic dilation of the associated Laurent symbol. -/
theorem bandedSymbol_expand {R : Type*} [CommRing R] (Q : R[X]) (r : ℕ)
    {d : ℕ} (hd : 0 < d) :
    bandedSymbol (Polynomial.expand R d Q) (d * r) = dilatedSymbol (bandedSymbol Q r) d := by
  funext k
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases hk : (d : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hk
    have hdiv : ((d : ℤ) * j) / d = j := Int.mul_ediv_cancel_left j hd'.ne'
    have hlt : (d : ℤ) * j < -((d * r : ℕ) : ℤ) ↔ j < -(r : ℤ) := by
      rw [Nat.cast_mul, ← mul_neg, mul_lt_mul_iff_right₀ hd']
    simp only [dilatedSymbol, dvd_mul_right, ite_true, hdiv, bandedSymbol, hlt]
    split_ifs with hj
    · rfl
    · have hindex : ((d : ℤ) * j + ((d * r : ℕ) : ℤ)).toNat =
          (j + r).toNat * d := by
        rw [Nat.cast_mul, ← mul_add, Int.toNat_mul (Int.natCast_nonneg d) (by lia),
          Int.toNat_natCast, mul_comm]
      rw [hindex, coeff_expand_mul hd]
  · simp only [dilatedSymbol, hk, ite_false, bandedSymbol]
    split_ifs with hlt
    · rfl
    · rw [coeff_expand hd]
      have hn : 0 ≤ k + ((d * r : ℕ) : ℤ) := by lia
      have hnd : ¬d ∣ (k + ((d * r : ℕ) : ℤ)).toNat := by
        intro h
        have he : (d : ℤ) ∣ k + ((d * r : ℕ) : ℤ) := by
          simpa only [Int.toNat_of_nonneg hn] using
            (Int.natCast_dvd_natCast.mpr h)
        exact hk ((dvd_add_left (by exact_mod_cast (dvd_mul_right d r))).mp he)
      simp only [hnd, ite_false]

/-- Liminf zero limits persist under periodic dilation of a Laurent symbol.
The smaller blocks tend to infinity through all section sizes. -/
theorem isLimitOfZeros_dilatedSymbol (b : ℤ → ℂ) {d : ℕ} (hd : 0 < d) {t₀ : ℂ}
    (hlim : Complex.IsLimitOfZeros (fun n t => (laurentSection b n).charpoly.eval t) t₀) :
    Complex.IsLimitOfZeros
      (fun n t => (laurentSection (dilatedSymbol b d) n).charpoly.eval t) t₀ := by
  intro δ hδ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim δ hδ)
  filter_upwards [eventually_ge_atTop (d * max M 1)] with n hn
  have hdn : d ≤ n := calc
    d = d * 1 := (mul_one d).symm
    _ ≤ d * max M 1 := Nat.mul_le_mul_left d (le_max_right M 1)
    _ ≤ n := hn
  have hMn : M ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa only [Nat.mul_comm] using
      (Nat.mul_le_mul_left d (le_max_left M 1)).trans hn)
  obtain ⟨t, ht, he⟩ := hM (n / d) hMn
  obtain ⟨q, hq⟩ := charpoly_laurentSection_dvd_dilatedSymbol b hd hdn
  refine ⟨t, ht, ?_⟩
  change (laurentSection b (n / d)).charpoly.eval t = 0 at he
  rw [hq, eval_mul, he, zero_mul]

/-- Polynomial expansion preserves zero limits after scaling the negative
bandwidth by the same positive integer. -/
theorem isLimitOfZeros_bandedSymbol_expand (Q : ℂ[X]) (r : ℕ) {d : ℕ} (hd : 0 < d)
    {t₀ : ℂ} (hlim : Complex.IsLimitOfZeros
      (fun n t => (laurentSection (bandedSymbol Q r) n).charpoly.eval t) t₀) :
    Complex.IsLimitOfZeros
      (fun n t =>
        (laurentSection (bandedSymbol (Polynomial.expand ℂ d Q) (d * r)) n).charpoly.eval t)
      t₀ := by
  rw [bandedSymbol_expand Q r hd]
  exact isLimitOfZeros_dilatedSymbol (bandedSymbol Q r) hd hlim

end RealRooted.Toeplitz
