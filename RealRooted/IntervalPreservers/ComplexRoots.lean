module

public import RealRooted.IntervalPreservers.RankOne
public import RealRooted.IntervalPreservers.RealInputs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

/-!
# Real monic parts of admissible complex polynomials

We supply the root-factorization and coefficient bounds used before `l:sign`
in §2 of the interval-preserver manuscript (Alexandersson–Brändén–Shapiro Problem 1.1).
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- Mapping the coefficients of an input product maps its roots (`e:bern`). -/
theorem input_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (u : List K) :
    (input u).map f = input (u.map f) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

/-- An admissible nonzero complex polynomial has a real monic part rooted in
the target (`l:sign`). -/
theorem Admissible.exists_real_monic {J : Set ℝ} {p : ℂ[X]}
    (hp : Admissible J p) (hp0 : p ≠ 0) :
    ∃ q : ℝ[X], q.Monic ∧ RealRooted.IsRealRootedIn J q ∧
      p = p.leadingCoeff • q.map Complex.ofRealHom := by
  have hr := hp.resolve_left hp0
  let u := p.roots.toList.map Complex.re
  have hu : ∀ a ∈ u, a ∈ J := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, hrJ, hzr⟩ := hr z ((mem_roots hp0).mp (by simpa using hz))
    simpa [← hzr] using hrJ
  have hmap : u.map Complex.ofRealHom = p.roots.toList := by
    dsimp only [u]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id p.roots.toList]
    apply List.map_congr_left
    intro z hz
    obtain ⟨r, _, rfl⟩ := hr z ((mem_roots hp0).mp (by simpa using hz))
    simp
  refine ⟨input u, input_monic u, input_rooted J u hu, ?_⟩
  rw [input_map, hmap]
  simpa [input, smul_eq_C_mul] using (IsAlgClosed.splits p).eq_prod_roots

/-- The monic part has real coefficients (`l:sign`). -/
theorem Admissible.monic_coeff_im {J : Set ℝ} {p : ℂ[X]}
    (hp : Admissible J p) (hp0 : p ≠ 0) (k : ℕ) :
    ((p.leadingCoeff⁻¹ • p).coeff k).im = 0 := by
  obtain ⟨q, _, _, hq⟩ := hp.exists_real_monic hp0
  have heq : p.leadingCoeff⁻¹ • p = q.map Complex.ofRealHom := by
    calc
      _ = p.leadingCoeff⁻¹ • (p.leadingCoeff • q.map Complex.ofRealHom) :=
        congrArg (fun r : ℂ[X] => p.leadingCoeff⁻¹ • r) hq
      _ = q.map Complex.ofRealHom := by
        rw [smul_smul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0), one_smul]
  rw [heq]
  simp

/-- Bounded roots give a uniform bound on every coefficient of a monic part,
including polynomials whose actual degrees are smaller than `D` (`l:sign`). -/
theorem Admissible.norm_coeff_le {J : Set ℝ} {p : ℂ[X]} (hp : Admissible J p)
    (D : ℕ) (hD : p.natDegree ≤ D) (B : ℝ) (hB : ∀ x ∈ J, ‖(x : ℂ)‖ ≤ B)
    (k : ℕ) :
    ‖p.coeff k‖ ≤ ‖p.leadingCoeff‖ * (max B 1 ^ D * D.choose (D / 2)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  let q := p.leadingCoeff⁻¹ • p
  have hq : q.Monic := by
    rw [show q = p * C p.leadingCoeff⁻¹ by simp [q, smul_eq_C_mul, mul_comm]]
    exact monic_mul_leadingCoeff_inv hp0
  have hqD : q.natDegree ≤ D := (natDegree_smul_le _ _).trans hD
  have hroots : ∀ z ∈ (q.map (RingHom.id ℂ)).roots, ‖z‖ ≤ B := by
    intro z hz
    have hq0 : q ≠ 0 := hq.ne_zero
    have hz' : q.IsRoot z := (mem_roots hq0).mp (by simpa using hz)
    have hzroot : p.IsRoot z := by
      simpa [q, Polynomial.IsRoot, eval_smul, leadingCoeff_ne_zero.mpr hp0] using hz'
    obtain ⟨x, hx, rfl⟩ := (hp.resolve_left hp0) z hzroot
    exact hB x hx
  have hbound := coeff_bdd_of_roots_le (RingHom.id ℂ) hq
    (by simpa using IsAlgClosed.splits q) hqD hroots k
  have hcoeff : p.coeff k = p.leadingCoeff * q.coeff k := by
    simp [q, leadingCoeff_ne_zero.mpr hp0]
  rw [hcoeff, norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hbound) (norm_nonneg _)

end

end

end RealRooted.IntervalPreservers
