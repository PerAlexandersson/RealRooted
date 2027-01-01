module

public import RealRooted.IntervalPreservers.OptimalDirections
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

/-!
# Moving the extreme output zero

We solve the real two by two system explicitly. No simplicity of the
output zero is needed in this step of `t:main`, §3. The argument is carried
out for a real-linear operator with complex outputs and a real objective
(`lem:moveZero`); the real operator case is the specialization to a complexified
operator and one output coefficient.
-/

open Polynomial Set RealRooted Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The determinant of the real columns represented by two complex numbers. -/
@[expose] def realDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- A real combination of two complex numbers vanishes when both coordinates do. -/
private theorem ofReal_mul_add_ofReal_mul_eq_zero {a b : ℂ} {x y : ℝ}
    (h₁ : x * a.re + y * b.re = 0) (h₂ : x * a.im + y * b.im = 0) :
    (x : ℂ) * a + (y : ℂ) * b = 0 :=
  Complex.ext (by simpa using h₁) (by simpa using h₂)

theorem det_ne_zero_of_injective (a b : ℂ)
    (hinj : ∀ x y : ℝ, (x : ℂ) * a + (y : ℂ) * b = 0 → x = 0 ∧ y = 0) :
    realDet a b ≠ 0 := by
  intro hd
  rw [realDet, sub_eq_zero] at hd
  obtain ⟨-, ha⟩ := hinj b.re (-a.re) (ofReal_mul_add_ofReal_mul_eq_zero (by ring) (by linarith))
  obtain ⟨-, ha'⟩ := hinj b.im (-a.im) (ofReal_mul_add_ofReal_mul_eq_zero (by linarith) (by ring))
  have ha0 : a = 0 := Complex.ext (neg_eq_zero.mp ha) (neg_eq_zero.mp ha')
  exact one_ne_zero (hinj 1 0 (by simp [ha0])).1

/-- The first explicit inverse coefficient for the real evaluation system. -/
@[expose] def solveFirst (a b c : ℂ) : ℝ :=
  (c.re * b.im - c.im * b.re) / realDet a b

/-- The second explicit inverse coefficient for the real evaluation system. -/
@[expose] def solveSecond (a b c : ℂ) : ℝ :=
  (a.re * c.im - a.im * c.re) / realDet a b

/-- The determinant formula solves both real equations (`t:main`). -/
theorem solve_real_system (a b c : ℂ) (hd : realDet a b ≠ 0) :
    (solveFirst a b c : ℂ) * a + (solveSecond a b c : ℂ) * b = c := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  · dsimp [solveFirst, solveSecond]
    field_simp
    dsimp [realDet]
    ring
  · dsimp [solveFirst, solveSecond]
    field_simp
    dsimp [realDet]
    ring

/-- When the lower factor has degree two and evaluation is injective,
every sufficiently nearby complex number is an output zero of a surviving
monic interval-rooted input of the same degree (`lem:moveZero`). -/
theorem move_complex_output_zero {n : ℕ} (U : ℝ[X] →ₗ[ℝ] ℂ[X])
    (L : ℝ[X] →ₗ[ℝ] ℝ) (p q g : ℝ[X]) (z : ℂ)
    (hdeg : p.natDegree = n) (heq : p = q * g)
    (hqm : q.Monic) (hqr : IsRealRootedIn (Icc (0 : ℝ) 1) q)
    (hgm : g.Monic) (hgr : IsRealRootedIn (Ioo (0 : ℝ) 1) g)
    (hgs : HasSimpleRoots g) (hgdeg : g.natDegree = 2)
    (hz : (U p).IsRoot z) (hL : 0 < L p)
    (hinj : Function.Injective (complexFactorEvaluation U q z g.natDegree)) :
    ∀ᶠ ζ in 𝓝 z, ∃ a : ℝ[X], a.Monic ∧ a.natDegree = n ∧
      IsRealRootedIn (Icc (0 : ℝ) 1) a ∧ 0 < L a ∧
      (U a).IsRoot ζ := by
  let A : ℂ → ℂ := fun ζ => (U q).eval ζ
  let B : ℂ → ℂ := fun ζ => (U (q * X)).eval ζ
  let C' : ℂ → ℂ := fun ζ => -(U p).eval ζ
  have hA : Continuous A := Polynomial.continuous _
  have hB : Continuous B := Polynomial.continuous _
  have hC : Continuous C' := (Polynomial.continuous _).neg
  have hdet : realDet (A z) (B z) ≠ 0 := by
    apply det_ne_zero_of_injective
    intro x y hxy
    let h : degreeLT ℝ g.natDegree := ⟨C x + C y * X, by
      rw [mem_degreeLT, hgdeg]
      apply (degree_add_le _ _).trans_lt
      apply max_lt
      · exact degree_C_le.trans_lt (by norm_num)
      · calc
          (C y * X : ℝ[X]).degree ≤ (C y).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
          _ < 2 := by norm_num⟩
    have heval : complexFactorEvaluation U q z g.natDegree h = 0 := by
      change (U (q * (C x + C y * X))).eval z = 0
      have heq' : q * (C x + C y * X) = x • q + y • (q * X) := by
        simp only [smul_eq_C_mul]
        ring
      rw [heq', map_add, map_smul, map_smul, eval_add, eval_smul, eval_smul]
      exact hxy
    have hh : h = 0 := hinj (by simpa using heval)
    have hv : (h : ℝ[X]) = 0 := congrArg Subtype.val hh
    constructor
    · simpa [h] using congrArg (fun p : ℝ[X] => p.coeff 0) hv
    · simpa [h] using congrArg (fun p : ℝ[X] => p.coeff 1) hv
  let α : ℂ → ℝ := fun ζ => solveFirst (A ζ) (B ζ) (C' ζ)
  let β : ℂ → ℝ := fun ζ => solveSecond (A ζ) (B ζ) (C' ζ)
  have hdetcont : Continuous (fun ζ => realDet (A ζ) (B ζ)) := by
    dsimp [realDet]
    fun_prop
  have hα : ContinuousAt α z := by
    apply ContinuousAt.div _ hdetcont.continuousAt hdet
    exact (((Complex.continuous_re.comp hC).mul (Complex.continuous_im.comp hB)).sub
      ((Complex.continuous_im.comp hC).mul (Complex.continuous_re.comp hB))).continuousAt
  have hβ : ContinuousAt β z := by
    apply ContinuousAt.div _ hdetcont.continuousAt hdet
    exact (((Complex.continuous_re.comp hA).mul (Complex.continuous_im.comp hC)).sub
      ((Complex.continuous_im.comp hA).mul (Complex.continuous_re.comp hC))).continuousAt
  have hCz : C' z = 0 := by change -(U p).eval z = 0; rw [hz, neg_zero]
  have hαz : α z = 0 := by simp [α, solveFirst, hCz]
  have hβz : β z = 0 := by simp [β, solveSecond, hCz]
  let G : ℂ → ℝ[X] := fun ζ => g + (C (α ζ) + C (β ζ) * X)
  have hGcoeff (k : ℕ) : ContinuousAt (fun ζ => (G ζ).coeff k) z := by
    simp only [G, coeff_add, coeff_C, coeff_C_mul_X]
    split_ifs <;> fun_prop
  have hGz : G z = g := by simp [G, hαz, hβz]
  have hpertdeg (ζ : ℂ) : (C (α ζ) + C (β ζ) * X).natDegree < g.natDegree := by
    rw [hgdeg]
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · simp
    · exact natDegree_mul_le.trans_lt (by simp)
  have hGdeg (ζ : ℂ) : (G ζ).natDegree = g.natDegree := by
    change (g + (C (α ζ) + C (β ζ) * X)).natDegree = g.natDegree
    exact natDegree_add_eq_left_of_natDegree_lt (hpertdeg ζ)
  have hGmonic (ζ : ℂ) : (G ζ).Monic := by
    change (g + (C (α ζ) + C (β ζ) * X)).Monic
    exact hgm.add_of_left (degree_lt_degree (hpertdeg ζ))
  have hnear := eventually_rooted_interior_of_continuous_coeff G z g.natDegree
    (Eventually.of_forall fun ζ => (hGdeg ζ).le) (by rw [hGz])
    (by rw [hGz]; exact hgm) (by rw [hGz]; exact hgr)
    (by rw [hGz]; exact hgs) hGcoeff
  let P : ℂ → ℝ[X] := fun ζ => q * G ζ
  have hPform (ζ : ℂ) : P ζ = p + α ζ • q + β ζ • (q * X) := by
    dsimp [P, G]
    rw [heq]
    simp only [smul_eq_C_mul]
    ring
  have hmasscont : ContinuousAt (fun ζ => L (P ζ)) z := by
    simp only [hPform, map_add, map_smul, smul_eq_mul]
    fun_prop
  have hPz : P z = p := by simp [P, hGz, heq]
  have hmass := (tendsto_order.mp hmasscont).1 0 (by simpa only [hPz] using hL)
  have hdetnear : ∀ᶠ ζ in 𝓝 z, realDet (A ζ) (B ζ) ≠ 0 :=
    hdetcont.continuousAt.eventually_ne hdet
  filter_upwards [hnear, hmass, hdetnear] with ζ hζ hmassζ hdetζ
  refine ⟨P ζ, hqm.mul (hGmonic ζ), ?_,
    hqr.mul (hζ.mono fun _ hx => ⟨hx.1.le, hx.2.le⟩), hmassζ, ?_⟩
  · dsimp only [P]
    rw [natDegree_mul hqm.ne_zero (hGmonic ζ).ne_zero, hGdeg,
      ← natDegree_mul hqm.ne_zero hgm.ne_zero, ← heq, hdeg]
  · have hsol := solve_real_system (A ζ) (B ζ) (C' ζ) hdetζ
    change (α ζ : ℂ) * A ζ + (β ζ : ℂ) * B ζ = C' ζ at hsol
    change (U (P ζ)).eval ζ = 0
    simp only [hPform, map_add, map_smul, eval_add, eval_smul]
    change (U p).eval ζ + α ζ • A ζ + β ζ • B ζ = 0
    simp only [Algebra.smul_def]
    change (U p).eval ζ +
      (α ζ : ℂ) * A ζ + (β ζ : ℂ) * B ζ = 0
    rw [add_assoc, hsol]
    simp [C']

/-- When the lower factor has degree two and evaluation is injective,
every sufficiently nearby complex number is an output zero of a surviving
monic interval-rooted input of the same degree (`t:main`, AlexanderssonFormalizations issue 284). -/
theorem move_output_zero {n d : ℕ} (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (p q g : ℝ[X]) (z : ℂ)
    (hdeg : p.natDegree = n) (heq : p = q * g)
    (hqm : q.Monic) (hqr : IsRealRootedIn (Icc (0 : ℝ) 1) q)
    (hgm : g.Monic) (hgr : IsRealRootedIn (Ioo (0 : ℝ) 1) g)
    (hgs : HasSimpleRoots g) (hgdeg : g.natDegree = 2)
    (hz : (complexify (S p)).IsRoot z) (hL : 0 < (S p).coeff d)
    (hinj : Function.Injective (factorEvaluation S q z g.natDegree)) :
    ∀ᶠ ζ in 𝓝 z, ∃ a : ℝ[X], a.Monic ∧ a.natDegree = n ∧
      IsRealRootedIn (Icc (0 : ℝ) 1) a ∧ 0 < (S a).coeff d ∧
      (complexify (S a)).IsRoot ζ :=
  move_complex_output_zero (complexify ∘ₗ S) (lcoeff ℝ d ∘ₗ S) p q g z hdeg heq hqm hqr hgm hgr
    hgs hgdeg hz hL hinj

end

end

end RealRooted.IntervalPreservers
