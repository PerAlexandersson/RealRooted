module

public import RealRooted.DerivativeProduct.OrderedBellEmpirical
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.Touchard
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.DerivativeProduct.PoissonPowerRootSums
import RealRooted.DerivativeProduct.PoissonPowerTransforms
import RealRooted.DerivativeProduct.RootDistance
import RealRooted.DerivativeProduct.RootSums
import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
import Mathlib.Tactic

/-!
# Wasserstein contraction for rescaled Poisson powers

This is the Poisson analogue of the diamond-power estimate of RealRooted issue #2367. For
equal-degree kernels `g` and `h` rooted in `(-∞, 0]` and `n ≥ 1`, the rescaled Poisson powers
`g^{#n}(n x)` and `h^{#n}(n x)` satisfy
`W₁(μ_{g^{#n}(n x)}, μ_{h^{#n}(n x)}) ≤ W₁(μ_g, μ_h) / n`.
The finite Poisson distance bound gives `d₁(g^{#n}, h^{#n}) ≤ n d₁(g, h)`, the substitution
`x ↦ n x` divides every root by `n`, and the output degree is `n deg g`.

Since `X^{#m}` is the Touchard polynomial `T_m`, the Poisson powers of `T_d` are `T_{nd}`. Taking
`h = T_d` compares the rescaled Poisson powers of every degree-`d` kernel with `T_{nd}(n x)`.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- Substituting `a X` with `a > 0` divides the ordered root distance by `a`. -/
theorem rootDistance_comp_C_mul_X {a : ℝ} (ha : 0 < a) (f g : ℝ[X]) :
    rootDistance (f.comp (C a * X)) (g.comp (C a * X)) = a⁻¹ * rootDistance f g := by
  have hr (p : ℝ[X]) : (p.comp (C a * X)).roots = p.roots.map (a⁻¹ * ·) := by
    simpa using Polynomial.roots_comp_C_mul_X_add_C p a 0 (isUnit_iff_ne_zero.2 ha.ne')
  have hs (p : ℝ[X]) : ((p.comp (C a * X)).roots.sort (· ≤ ·)) =
      (p.roots.sort (· ≤ ·)).map (a⁻¹ * ·) := by
    rw [hr, ← Multiset.map_sort (f := (a⁻¹ * ·)) (r := (· ≤ ·)) (r' := (· ≤ ·))]
    intro x _ y _
    exact (mul_le_mul_iff_right₀ (inv_pos.2 ha)).symm
  unfold rootDistance
  rw [hs, hs, List.zipWith_map]
  simp only [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ha)]
  generalize f.roots.sort (· ≤ ·) = xs
  generalize g.roots.sort (· ≤ ·) = ys
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · simp
    · simp only [List.zipWith_cons_cons, List.sum_cons, ih, mul_add]

namespace Poisson

private theorem starCPow_eq_list (g : ℝ[X]) (n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n =
      poissonProductList (List.replicate n g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivProductPow_succ, ih, List.replicate_succ]; rfl

private theorem forall₂_replicate {g h : ℝ[X]} (hd : g.natDegree = h.natDegree) (n : ℕ) :
    List.Forall₂ (fun f h => f.natDegree = h.natDegree) (List.replicate n g)
      (List.replicate n h) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons hd ih

/-- Poisson powers of equal-degree nonpositive-rooted kernels satisfy
`d₁(g^{#n}, h^{#n}) ≤ n d₁(g, h)`. -/
theorem rootDistance_starCPow_le {g h : ℝ[X]} (hg : IsRealRootedIn (Iic 0) g)
    (hh : IsRealRootedIn (Iic 0) h) (hd : g.natDegree = h.natDegree) (n : ℕ) :
    rootDistance (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n)
        (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) h n) ≤
      n * rootDistance g h := by
  rw [starCPow_eq_list, starCPow_eq_list]
  have h := rootDistance_poissonProductList_le (forall₂_replicate hd n)
    (fun _ hf => (List.eq_of_mem_replicate hf) ▸ hg)
    (fun _ hf => (List.eq_of_mem_replicate hf) ▸ hh)
  simpa only [List.zipWith_replicate', List.sum_replicate, nsmul_eq_mul] using h

/-- **Poisson analogue of the diamond-power contraction** (RealRooted issue #2367). For
equal positive-degree kernels rooted in `(-∞, 0]` and `n ≥ 1`, the empirical root measures of
the rescaled Poisson powers `g^{#n}(n x)` and `h^{#n}(n x)` are within `W₁(μ_g, μ_h) / n`. -/
theorem wasserstein_starCPow_comp_le {g h : ℝ[X]} {n : ℕ} (hg : IsRealRootedIn (Iic 0) g)
    (hh : IsRealRootedIn (Iic 0) h) (hd : g.natDegree = h.natDegree)
    (hpos : g.natDegree ≠ 0) (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure
        ((derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).comp (C (n : ℝ) * X)))
      (empiricalRootMeasure
        ((derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) h n).comp
          (C (n : ℝ) * X)))).toReal ≤
      (1 / (n : ℝ)) *
        (TauCeti.wassersteinEDist 1 (empiricalRootMeasure g) (empiricalRootMeasure h)).toReal := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hdR : (0 : ℝ) < g.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hpos
  have hlin : (C (n : ℝ) * X).natDegree = 1 := natDegree_C_mul_X _ hnR.ne'
  have hsc {p : ℝ[X]} (hp : IsRealRootedIn (Iic 0) p) :
      (p.comp (C (n : ℝ) * X)).Splits ∧
        (p.comp (C (n : ℝ) * X)).natDegree = p.natDegree := by
    have h := hp.comp_C_mul_X_add_C 0 hnR.ne'
    rw [map_zero, add_zero] at h
    exact ⟨h.splits, by rw [natDegree_comp, hlin, mul_one]⟩
  have hgP := hsc (isRealRootedIn_starCPow hg n)
  have hhP := hsc (isRealRootedIn_starCPow hh n)
  have hdeg := natDegree_starCPow hg.ne_zero n
  have hdeg' := natDegree_starCPow hh.ne_zero n
  rw [wassersteinEDist_empiricalRootMeasure_toReal hgP.1 hhP.1
      (by rw [hgP.2, hhP.2, hdeg, hdeg', hd]) (by rw [hgP.2, hdeg]; exact Nat.mul_ne_zero hn hpos),
    wassersteinEDist_empiricalRootMeasure_toReal hg.splits hh.splits hd hpos,
    rootDistance_comp_C_mul_X hnR, hgP.2, hdeg, Nat.cast_mul]
  have hle := rootDistance_starCPow_le hg hh hd n
  rw [div_le_iff₀ (by positivity)]
  calc (n : ℝ)⁻¹ * rootDistance _ _ ≤ (n : ℝ)⁻¹ * (n * rootDistance g h) := by gcongr
    _ = 1 / n * (rootDistance g h / g.natDegree) * (n * g.natDegree) := by
      field_simp

private theorem derivProductPow_X_eq_touchard (m : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) X m = touchard m := by
  have h := starCPowMap_affine_eq_touchard 0 1 (X ^ m)
  simp only [map_zero, map_one, zero_add, one_mul, X_pow_comp,
    basisTransform_X_pow] at h
  rw [← h, derivProductPowMap_X_pow]

private theorem derivProductPow_mul_starC (g : ℝ[X]) (m n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g (m * n) =
      derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ))
        (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, add_comm, derivProductPow_add (by simp) (fun f g h => starC_assoc 1 f g h),
      ih, derivProductPow_succ]

/-- Poisson powers of Touchard polynomials are Touchard polynomials: `T_d^{#n} = T_{nd}`. -/
theorem derivProductPow_touchard (d n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (touchard d) n =
      touchard (n * d) := by
  rw [← derivProductPow_X_eq_touchard, ← derivProductPow_mul_starC, mul_comm,
    derivProductPow_X_eq_touchard]

/-- Touchard polynomials are rooted in `(-∞, 0]`, being the Poisson powers of `X`. -/
theorem isRealRootedIn_touchard (d : ℕ) : IsRealRootedIn (Iic 0) (touchard d) := by
  rw [← derivProductPow_X_eq_touchard]
  exact isRealRootedIn_starCPow ⟨X_ne_zero, Splits.X, fun r hr => by simp_all⟩ d

private theorem natDegree_touchard_eq (d : ℕ) : (touchard d).natDegree = d := by
  rw [← derivProductPow_X_eq_touchard, natDegree_starCPow X_ne_zero, natDegree_X, mul_one]

/-- **Touchard comparison** (RealRooted issue #2367). For a positive-degree kernel `g` rooted
in `(-∞, 0]` and `n ≥ 1`, the empirical roots of `g^{#n}(n x)` are within
`W₁(μ_g, μ_{T_d}) / n` of those of `T_{nd}(n x)`, where `d = deg g`. -/
theorem wasserstein_starCPow_comp_touchard_le {g : ℝ[X]} {n : ℕ}
    (hg : IsRealRootedIn (Iic 0) g) (hpos : g.natDegree ≠ 0) (hn : n ≠ 0) :
    (TauCeti.wassersteinEDist 1
      (empiricalRootMeasure
        ((derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n).comp (C (n : ℝ) * X)))
      (empiricalRootMeasure
        ((touchard (n * g.natDegree)).comp (C (n : ℝ) * X)))).toReal ≤
      (1 / (n : ℝ)) * (TauCeti.wassersteinEDist 1 (empiricalRootMeasure g)
        (empiricalRootMeasure (touchard g.natDegree))).toReal := by
  rw [← derivProductPow_touchard]
  exact wasserstein_starCPow_comp_le hg (isRealRootedIn_touchard _)
    (natDegree_touchard_eq _).symm hpos hn

end Poisson

end RealRooted
