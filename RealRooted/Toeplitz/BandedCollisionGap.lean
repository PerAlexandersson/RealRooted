/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import RealRooted.Toeplitz.WidomFormula
public import Mathlib.Analysis.Complex.Basic
import RealRooted.Toeplitz.BandedCollision
import RealRooted.Toeplitz.BandedCollisionRoots
import RealRooted.Toeplitz.BandedDominance
import RealRooted.Toeplitz.BandedLimits
import RealRooted.Toeplitz.BandedRoots
import RealRooted.Toeplitz.HessenbergCollisions
import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

/-!
# Upper exclusion at root-collision parameters of general bands

At a parameter where inverse roots of a general banded symbol collide, the Widom
coefficients of individual subsets may blow up. The coefficient of a subset `I`
nevertheless has the closed form `∏ i ∈ I, α i ^ s / ∏ i ∈ I, ∏ j ∉ I, (α i - α j)`,
in which only cross differences occur. When `I` is separated in modulus from its
complement, this extends analytically across the collision. After the local power
substitution `t = t₀ + u ^ N!`, the normalized characteristic polynomials are analytic
in `u`, tend to `1` uniformly on a small circle, and hence, by the maximum modulus
principle, stay close to `1` on the whole disc.

This removes the simple-root hypothesis from the general-band upper inclusion of
P. Schmidt and F. Spitzer, *The Toeplitz matrices of an arbitrary Laurent polynomial*,
Math. Scand. 8 (1960), 15–38, Theorem 1 (p. 20); see RealRooted issue #2529.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology Metric

namespace RealRooted.Toeplitz

private theorem det_desc_eq_prod {K : Type*} [Field K] {N : ℕ} (x : Fin N → K) :
    (Matrix.of fun i j : Fin N => x i ^ (N - 1 - j.val)).det =
      ∏ i, ∏ j ∈ Ioi i, (x i - x j) := by
  have he : (Matrix.of fun i j : Fin N => x i ^ (N - 1 - j.val)) =
      Matrix.projVandermonde 1 x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.projVandermonde_apply, Pi.one_apply, one_pow, one_mul,
      Fin.val_rev]
    congr 1
    lia
  rw [he, Matrix.det_projVandermonde]
  simp

private theorem prod_Ioi_eq_prod_ite {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → Fin n → K) :
    ∏ i, ∏ j ∈ Ioi i, f i j = ∏ i, ∏ j, if i < j then f i j else 1 := by
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter, filter_lt_eq_Ioi]

private theorem prod_Ioi_sub_add {K : Type*} [CommRing K] {r s : ℕ}
    (x : Fin (r + s) → K) :
    ∏ i, ∏ j ∈ Ioi i, (x i - x j) =
      (∏ i : Fin r, ∏ j ∈ Ioi i, (x (Fin.castAdd s i) - x (Fin.castAdd s j))) *
      (∏ i : Fin r, ∏ j : Fin s, (x (Fin.castAdd s i) - x (Fin.natAdd r j))) *
      ∏ i : Fin s, ∏ j ∈ Ioi i, (x (Fin.natAdd r i) - x (Fin.natAdd r j)) := by
  simp only [prod_Ioi_eq_prod_ite, Fin.prod_univ_add, prod_mul_distrib]
  have h1 (i : Fin r) (j : Fin s) : Fin.castAdd s i < Fin.natAdd r j := by
    rw [Fin.lt_def]; simp; lia
  have h2 (i : Fin r) (j : Fin s) : ¬ Fin.natAdd r j < Fin.castAdd s i := by
    rw [Fin.lt_def]; simp; lia
  have h3 (i j : Fin r) : Fin.castAdd s i < Fin.castAdd s j ↔ i < j := by
    simp only [Fin.lt_def, Fin.val_castAdd]
  simp [h1, h2, h3, Fin.natAdd_lt_natAdd_iff]
  ring

private theorem widomCoefficient_castAdd {K : Type*} [Field K] {r s : ℕ}
    (v : Fin (r + s) → K) (hinj : Function.Injective v) :
    widomCoefficient r v (univ.filter fun i : Fin (r + s) => i.val < r) =
      (∏ i : Fin r, v (Fin.castAdd s i) ^ s) /
        ∏ i : Fin r, ∏ j : Fin s, (v (Fin.castAdd s i) - v (Fin.natAdd r j)) := by
  let M : Matrix (Fin (r + s)) (Fin (r + s)) K := Matrix.of fun i j =>
    if (j.val < r ↔ i ∈ univ.filter fun i : Fin (r + s) => i.val < r) then
      v i ^ (r + s - 1 - j.val) else 0
  let A : Matrix (Fin r) (Fin r) K := Matrix.of fun i j =>
    v (Fin.castAdd s i) ^ s * v (Fin.castAdd s i) ^ (r - 1 - j.val)
  let D : Matrix (Fin s) (Fin s) K := Matrix.of fun i j =>
    v (Fin.natAdd r i) ^ (s - 1 - j.val)
  have hblock : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A 0 0 D := by
    refine Matrix.ext fun i j => ?_
    have h1 (j : Fin r) : r + s - 1 - j.val = s + (r - 1 - j.val) := by lia
    have h2 (j : ℕ) : r + s - 1 - (r + j) = s - 1 - j := by lia
    cases i <;> cases j <;> simp [M, A, D, h1, h2, pow_add]
  have hA : A.det = (∏ i : Fin r, v (Fin.castAdd s i) ^ s) *
      ∏ i : Fin r, ∏ j ∈ Ioi i, (v (Fin.castAdd s i) - v (Fin.castAdd s j)) := by
    rw [show A.det = _ from Matrix.det_mul_column (fun i => v (Fin.castAdd s i) ^ s)
      (Matrix.of fun i j : Fin r => v (Fin.castAdd s i) ^ (r - 1 - j.val)), det_desc_eq_prod]
  have hD : D.det = ∏ i : Fin s, ∏ j ∈ Ioi i, (v (Fin.natAdd r i) - v (Fin.natAdd r j)) :=
    det_desc_eq_prod _
  have hr0 := det_vandermonde_desc_ne_zero _ (hinj.comp (Fin.castAdd_injective r s))
  have hs0 := det_vandermonde_desc_ne_zero _ (hinj.comp (Fin.natAdd_injective s r))
  rw [det_desc_eq_prod] at hr0 hs0
  have hM : M.det = A.det * D.det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblock, Matrix.det_fromBlocks_zero₂₁]
  rw [widomCoefficient, show (Matrix.of fun i j : Fin (r + s) =>
      if (j.val < r ↔ i ∈ univ.filter fun i : Fin (r + s) => i.val < r) then
        v i ^ (r + s - 1 - j.val) else 0) = M from rfl, hM, hA, hD, det_desc_eq_prod,
    prod_Ioi_sub_add]
  simp only [Function.comp_apply] at hr0 hs0
  field_simp

private theorem widomCoefficient_comp_perm {K : Type*} [Field K] {N r : ℕ}
    (α : Fin N → K) (σ : Equiv.Perm (Fin N)) (I I' : Finset (Fin N))
    (hI : ∀ i, i ∈ I' ↔ σ i ∈ I) :
    widomCoefficient r (α ∘ σ) I' = widomCoefficient r α I := by
  have h1 : (Matrix.of fun i j : Fin N =>
      if (j.val < r ↔ i ∈ I') then (α ∘ σ) i ^ (N - 1 - j.val) else 0) =
      (Matrix.of fun i j : Fin N =>
        if (j.val < r ↔ i ∈ I) then α i ^ (N - 1 - j.val) else 0).submatrix σ id := by
    ext i j
    simp [hI]
  have h2 : (Matrix.of fun i j : Fin N => (α ∘ σ) i ^ (N - 1 - j.val)) =
      (Matrix.of fun i j : Fin N => α i ^ (N - 1 - j.val)).submatrix σ id := by
    ext i j
    simp
  have hσ : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [widomCoefficient, widomCoefficient, h1, h2, Matrix.det_permute, Matrix.det_permute]
  exact mul_div_mul_left _ _ hσ

/-- Closed form of the Widom coefficient for a distinct root alphabet: only cross differences
between the chosen subset and its complement remain. -/
theorem widomCoefficient_eq_div_prod_sub {K : Type*} [Field K] {r s : ℕ}
    (α : Fin (r + s) → K) (hinj : Function.Injective α) (I : Finset (Fin (r + s)))
    (hI : I.card = r) :
    widomCoefficient r α I = (∏ i ∈ I, α i ^ s) / ∏ i ∈ I, ∏ j ∈ Iᶜ, (α i - α j) := by
  classical
  have hc : Fintype.card {i : Fin (r + s) // i ∉ I} = s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI]
    lia
  let eI : Fin r ≃ {i : Fin (r + s) // i ∈ I} :=
    Fintype.equivOfCardEq (by simpa using hI.symm)
  let eC : Fin s ≃ {i : Fin (r + s) // i ∉ I} :=
    Fintype.equivOfCardEq (by simpa using hc.symm)
  let σ : Equiv.Perm (Fin (r + s)) := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr eI eC).trans (Equiv.sumCompl (fun i => i ∈ I)))
  have hσI (i : Fin r) : σ (Fin.castAdd s i) = eI i := by simp [σ]
  have hσC (j : Fin s) : σ (Fin.natAdd r j) = eC j := by simp [σ]
  have hmem : ∀ i, i ∈ (univ.filter fun i : Fin (r + s) => i.val < r) ↔ σ i ∈ I := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simp [hσI, (eI i).property]
    · simp [hσC, (eC j).property]
  rw [← widomCoefficient_comp_perm α σ I _ hmem,
    widomCoefficient_castAdd _ (hinj.comp σ.injective)]
  simp only [Function.comp_apply, hσI, hσC]
  congr 1
  · rw [Equiv.prod_comp eI (fun x => α x ^ s), prod_coe_sort I (fun i => α i ^ s)]
  · rw [Equiv.prod_comp eI (fun x => ∏ j : Fin s, (α x - α (eC j))),
      prod_coe_sort I (fun i => ∏ j : Fin s, (α i - α (eC j)))]
    refine prod_congr rfl fun i _ => ?_
    rw [Equiv.prod_comp eC (fun y => α i - α y),
      prod_subtype Iᶜ (fun j => mem_compl) (fun j => α i - α j)]

/-- Maximum-modulus form of dominance: if analytic functions agree on a circle with an
exponential sum whose dominant term has an analytic nonvanishing extension of its
coefficient and base to the disc, then they are eventually zero-free on the closed disc. -/
private theorem eventually_ne_zero_of_sphere_dominant {κ : Type*} (S : Finset κ)
    (A B : κ → ℂ → ℂ) (I : κ) (hI : I ∈ S) (P : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ n, AnalyticOnNhd ℂ (P n) (closedBall 0 ρ))
    (hG : AnalyticOnNhd ℂ G (closedBall 0 ρ)) (hG0 : ∀ u ∈ closedBall 0 ρ, G u ≠ 0)
    (hBI : AnalyticOnNhd ℂ (B I) (closedBall 0 ρ))
    (hB0 : ∀ u ∈ closedBall 0 ρ, B I u ≠ 0)
    (hA : ∀ J ∈ S, ∀ u ∈ sphere 0 ρ, ContinuousAt (A J) u)
    (hB : ∀ J ∈ S, ∀ u ∈ sphere 0 ρ, ContinuousAt (B J) u)
    (hlt : ∀ J ∈ S, J ≠ I → ∀ u ∈ sphere 0 ρ, ‖B J u‖ < ‖B I u‖)
    (hAI : ∀ u ∈ sphere 0 ρ, A I u = G u)
    (hsum : ∀ n, ∀ u ∈ sphere 0 ρ, P n u = ∑ J ∈ S, A J u * B J u ^ n) :
    ∀ᶠ n in atTop, ∀ u ∈ closedBall 0 ρ, P n u ≠ 0 := by
  classical
  have hsc (u : ℂ) (hu : u ∈ sphere 0 ρ) : u ∈ closedBall 0 ρ := sphere_subset_closedBall hu
  let T (n : ℕ) (u : ℂ) := ∑ J ∈ S.erase I, A J u / G u * (B J u / B I u) ^ n
  have hT : TendstoUniformlyOn T (fun _ => 0) atTop (sphere 0 ρ) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere 0 ρ)]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    obtain ⟨r, hr, h⟩ := Complex.exists_ball_tendstoUniformlyOn_sum_mul_pow_zero (S.erase I)
      (fun J u => A J u / G u) (fun J u => B J u / B I u) (z₀ := x)
      (fun J hJ => (hA J (mem_of_mem_erase hJ) x hx).div (hG x (hsc x hx)).continuousAt
        (hG0 x (hsc x hx)))
      (fun J hJ => (hB J (mem_of_mem_erase hJ) x hx).div (hB I hI x hx) (hB0 x (hsc x hx)))
      (fun J hJ => by
        rw [norm_div, div_lt_one (norm_pos_iff.2 (hB0 x (hsc x hx)))]
        exact hlt J (mem_of_mem_erase hJ) (ne_of_mem_erase hJ) x hx)
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), h⟩
  let H (n : ℕ) (u : ℂ) := P n u / (G u * B I u ^ n) - 1
  have hH (n : ℕ) : AnalyticOnNhd ℂ (H n) (closedBall 0 ρ) := fun u hu =>
    ((hP n u hu).div ((hG u hu).mul ((hBI u hu).pow n))
      (mul_ne_zero (hG0 u hu) (pow_ne_zero _ (hB0 u hu)))).sub analyticAt_const
  have hHT (n : ℕ) : Set.EqOn (T n) (H n) (sphere 0 ρ) := fun u hu => by
    have hGu := hG0 u (hsc u hu)
    have hBu := hB0 u (hsc u hu)
    simp only [H, T, hsum n u hu, ← add_sum_erase S _ hI, hAI u hu]
    rw [add_div, div_self (mul_ne_zero hGu (pow_ne_zero _ hBu)), add_sub_cancel_left, sum_div]
    refine sum_congr rfl fun J _ => ?_
    rw [div_pow]
    field_simp
  have hHc := tendstoUniformlyOn_closedBall_of_sphere hρ hH
    (hT.congr (Eventually.of_forall hHT))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hHc 1 one_pos] with n hn u hu hz
  have h := hn u hu
  simp only [H, hz, zero_div, zero_sub, dist_zero_left, norm_neg, norm_one] at h
  exact lt_irrefl 1 h

/-- The roots at the collision center are a relabelling of the sorted roots, so the strict
central gap selects an `r`-subset of labels that is strictly separated in modulus. -/
private theorem exists_separated_subset {r s : ℕ} (hs : 0 < s)
    (z w : Fin (r + s) → ℂ)
    (hzw : (∏ i, (X - C (z i)) : ℂ[X]) = ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖) :
    ∃ I : Finset (Fin (r + s)), I.card = r ∧ ∀ i ∈ I, ∀ j ∉ I, ‖z i‖ < ‖z j‖ := by
  classical
  let p : ℂ → Prop := fun x => ‖x‖ ≤ ‖w ⟨r - 1, by lia⟩‖
  have hroots : (univ.val.map z) = univ.val.map w := by
    have h := congrArg roots hzw
    simpa [roots_prod, prod_ne_zero_iff, X_sub_C_ne_zero, Multiset.bind_singleton] using h
  have hw : (univ.filter fun k => p (w k)) = largestRootSubset r s := by
    ext k
    rw [mem_largestRootSubset, mem_filter]
    simp only [mem_univ, true_and, p]
    constructor
    · intro hk
      by_contra hlt
      exact (hgap.trans_le (hmono (Fin.le_def.2 (by simp only; lia)))).not_ge hk
    · exact fun hk => hmono (Fin.le_def.2 (by simp only; lia))
  refine ⟨univ.filter fun i => p (z i), ?_, fun i hi j hj => ?_⟩
  · have h1 : (univ.filter fun i => p (z i)).card = Multiset.countP p (univ.val.map z) :=
      (Multiset.countP_map z univ.val p).symm
    have h2 : (univ.filter fun i => p (w i)).card = Multiset.countP p (univ.val.map w) :=
      (Multiset.countP_map w univ.val p).symm
    rw [h1, hroots, ← h2, hw, card_largestRootSubset]
  · simp only [mem_filter, mem_univ, true_and, p, not_le] at hi hj
    exact hi.trans_lt hj

/-- A strict central modulus gap excludes late zeros near any parameter of a general band,
including root-collision parameters. -/
theorem eventually_ne_zero_bandedSymbol_of_central_gap {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0)
    (t₀ : ℂ) (w : Fin (r + s) → ℂ)
    (hf : Q - C t₀ * X ^ r = C Q.leadingCoeff * ∏ i, (X - C (w i)))
    (hmono : Monotone fun i => ‖w i‖)
    (hgap : ‖w ⟨r - 1, by lia⟩‖ < ‖w ⟨r, by lia⟩‖) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ ball t₀ δ,
      (laurentSection (bandedSymbol Q r) n).charpoly.eval t ≠ 0 := by
  classical
  have hrs : r < r + s := by lia
  set m := (r + s).factorial
  have hm0 : 0 < m := Nat.factorial_pos _
  have ha : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun he => hQ (by simp [he])
  obtain ⟨ρ, hρ, z, hza, hzf, hzj⟩ := exists_ball_banded_roots_powerSubstitution Q hN hr hrs hQ t₀
  have hzn (u : ℂ) (hu : u ∈ ball 0 ρ) (i : Fin (r + s)) : z i u ≠ 0 :=
    banded_root_ne_zero_of_eval Q hr.ne' hQ
      (eval_banded_root_of_factorization Q _ _ (fun i => z i u) (hzf u hu) i)
  let α (i : Fin (r + s)) (u : ℂ) : ℂ := -(z i u)⁻¹
  have hαa (i : Fin (r + s)) : AnalyticOnNhd ℂ (α i) (ball 0 ρ) := fun u hu =>
    ((hza i u hu).inv (hzn u hu i)).neg
  have hαn (u : ℂ) (hu : u ∈ ball 0 ρ) (i : Fin (r + s)) : α i u ≠ 0 :=
    neg_ne_zero.2 (inv_ne_zero (hzn u hu i))
  have hαf (u : ℂ) (hu : u ∈ ball 0 ρ) :
      Q - C (t₀ + u ^ m) * X ^ r = C (Q.coeff 0) * ∏ i, (1 + C (α i u) * X) := by
    simpa [α, coeff_X_pow, Ne.symm hr.ne'] using eq_prod_one_add_of_factorization
      (Q - C (t₀ + u ^ m) * X ^ r) Q.leadingCoeff (fun i => z i u) (hzn u hu) (hzf u hu)
  have hαinj (u : ℂ) (hu : u ∈ ball 0 ρ) (hu0 : u ≠ 0) : Function.Injective (α · u) :=
    fun i j hij => hzj u hu hu0 (inv_injective (neg_injective hij))
  -- the separated subset at the center
  have h0 := hzf 0 (mem_ball_self hρ)
  rw [zero_pow hm0.ne', add_zero, hf] at h0
  obtain ⟨I, hIcard, hsepz⟩ := exists_separated_subset hs (fun i => z i 0) w
    (mul_left_cancel₀ (C_ne_zero.2 ha) h0).symm hmono hgap
  have hsep0 (i : Fin (r + s)) (hi : i ∈ I) (j : Fin (r + s)) (hj : j ∉ I) :
      ‖α j 0‖ < ‖α i 0‖ := by
    simp only [α, norm_neg, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.2 (hzn 0 (mem_ball_self hρ) i)) (hsepz i hi j hj)
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i j, i ∈ I → j ∉ I → ‖α j u‖ < ‖α i u‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i ∈ I ∧ j ∉ I
    · filter_upwards [((hαa j 0 (mem_ball_self hρ)).continuousAt.norm).eventually_lt
        (hαa i 0 (mem_ball_self hρ)).continuousAt.norm (hsep0 i h.1 j h.2)]
        with u hu _ _ using hu
    · exact Eventually.of_forall fun u hi hj => absurd ⟨hi, hj⟩ h
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hev
  set ρ' := min ρ ε / 2 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hsubρ (u : ℂ) (hu : u ∈ closedBall 0 ρ') : u ∈ ball 0 ρ :=
    closedBall_subset_ball (by rw [hρ']; linarith [min_le_left ρ ε, lt_min hρ hε]) hu
  have hsep (u : ℂ) (hu : u ∈ closedBall 0 ρ') (i : Fin (r + s)) (hi : i ∈ I)
      (j : Fin (r + s)) (hj : j ∉ I) : ‖α j u‖ < ‖α i u‖ :=
    hεsub (closedBall_subset_ball (by rw [hρ']; linarith [min_le_right ρ ε, lt_min hρ hε]) hu)
      i j hi hj
  have hsph (u : ℂ) (hu : u ∈ sphere 0 ρ') : u ∈ closedBall 0 ρ' := sphere_subset_closedBall hu
  have hsph0 (u : ℂ) (hu : u ∈ sphere 0 ρ') : u ≠ 0 := by
    rintro rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hu
    exact hρ'0.ne hu
  have hcross (u : ℂ) (hu : u ∈ closedBall 0 ρ') :
      ∏ i ∈ I, ∏ j ∈ Iᶜ, (α i u - α j u) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun he =>
      (hsep u hu i hi j (mem_compl.1 hj)).ne (by rw [he])
  have hfin := eventually_ne_zero_of_sphere_dominant ((univ : Finset (Fin (r + s))).powersetCard r)
    (fun J u => widomCoefficient r (α · u) J) (fun J u => -Q.coeff 0 * ∏ i ∈ J, α i u) I
    (mem_powersetCard.2 ⟨subset_univ _, hIcard⟩)
    (fun n u => (laurentSection (bandedSymbol Q r) n).charpoly.eval (t₀ + u ^ m))
    (fun u => (∏ i ∈ I, α i u ^ s) / ∏ i ∈ I, ∏ j ∈ Iᶜ, (α i u - α j u)) hρ'0
    (fun n u _ => (AnalyticOnNhd.eval_polynomial _ _ trivial).comp
      (analyticAt_const.add (analyticAt_id.pow m)))
    (fun u hu => (Finset.analyticAt_fun_prod _ fun i _ =>
        (hαa i u (hsubρ u hu)).pow s).div
      (Finset.analyticAt_fun_prod _ fun i _ => Finset.analyticAt_fun_prod _ fun j _ =>
        (hαa i u (hsubρ u hu)).sub (hαa j u (hsubρ u hu))) (hcross u hu))
    (fun u hu => div_ne_zero (prod_ne_zero_iff.2 fun i _ =>
      pow_ne_zero _ (hαn u (hsubρ u hu) i)) (hcross u hu))
    (fun u hu => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      hαa i u (hsubρ u hu)))
    (fun u hu => mul_ne_zero (neg_ne_zero.2 hQ)
      (prod_ne_zero_iff.2 fun i _ => hαn u (hsubρ u hu) i))
    (fun J _ u hu => continuousAt_widomCoefficient r α
      (fun i => (hαa i u (hsubρ u (hsph u hu))).continuousAt)
      (hαinj u (hsubρ u (hsph u hu)) (hsph0 u hu)) J)
    (fun J _ u hu => (analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      hαa i u (hsubρ u (hsph u hu)))).continuousAt)
    (fun J hJ hne u hu => by
      simp only [norm_mul]
      exact mul_lt_mul_of_pos_left (norm_prod_lt_of_subset_separated (α · u) (subset_univ J)
        ((mem_powersetCard.1 hJ).2.trans hIcard.symm) hne
        (fun i _ => hαn u (hsubρ u (hsph u hu)) i)
        (fun i hi j _ hj => hsep u (hsph u hu) i hi j hj))
        (norm_pos_iff.2 (neg_ne_zero.2 hQ)))
    (fun u hu => widomCoefficient_eq_div_prod_sub (α · u)
      (hαinj u (hsubρ u (hsph u hu)) (hsph0 u hu)) I hIcard)
    (fun n u hu => eval_charpoly_bandedSymbol_eq_sum Q hrs.le (t₀ + u ^ m) (Q.coeff 0) (α · u)
      (hαinj u (hsubρ u (hsph u hu)) (hsph0 u hu)) (hαf u (hsubρ u (hsph u hu))) n)
  refine ⟨ρ' ^ m, by positivity, ?_⟩
  filter_upwards [hfin] with n hn t ht
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (t - t₀) hm0
  have hum : ‖u‖ < ρ' := by
    refine lt_of_pow_lt_pow_left₀ m hρ'0.le ?_
    rw [← norm_pow, hu, ← dist_eq_norm]
    exact ht
  simpa only [hu, add_sub_cancel] using hn u (mem_closedBall_zero_iff.2 hum.le)

end RealRooted.Toeplitz
