module

public import RealRooted.IntervalPreservers.EndpointPenalty
import RealRooted.IntervalPreservers.InputMoments

/-!
# The squared-distance defect on the zero-penalty face

We prove the geometric assertion used before `e:separator` in the proof
of `t:sharp`, §4 of the interval-preserver manuscript. The endpoint factors leave
exactly the free roots, and the defect is their squared distance from `t`.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The root-moment defect `F` in the proof of `t:sharp`. -/
@[expose] def separationDefect (j m : ℕ) (t : ℝ) (u : List ℝ) : ℝ :=
  (u.map fun x => x ^ 2).sum - j - 2 * t * (u.sum - j) + m * t ^ 2

private theorem sum_sq_sub (u : List ℝ) (t : ℝ) :
    (u.map fun x => (x - t) ^ 2).sum =
      (u.map fun x => x ^ 2).sum - 2 * t * u.sum + u.length * t ^ 2 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- With zero endpoint penalty, the input has the required endpoint factors
and an interval-rooted monic residual of degree `m` (`t:sharp`). -/
theorem exists_residual_input_of_penalty_zero (u : List ℝ)
    (hu : ∀ x ∈ u, x ∈ Icc (0 : ℝ) 1) (i j m : ℕ)
    (hlen : i + j + m = u.length)
    (hH : endpointPenalty u.length j m (input u) = 0) :
    ∃ v : List ℝ, v.length = m ∧ (∀ x ∈ v, x ∈ Icc (0 : ℝ) 1) ∧
      input u = X ^ i * (X - 1) ^ j * input v := by
  obtain ⟨g, hg⟩ := endpoint_factors_dvd_of_penalty_zero u hu i j m hlen hH
  have hEm : (X ^ i * (X - 1) ^ j : ℝ[X]).Monic := by
    have h1 : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
    exact (monic_X_pow i).mul (h1.pow j)
  have hgm : g.Monic := hEm.of_mul_monic_left (hg ▸ input_monic u)
  have hgr : IsRealRootedIn (Icc (0 : ℝ) 1) g := by
    have h := input_rooted _ u hu
    rw [hg] at h
    exact (IsRealRootedIn.mul_iff.mp h).2
  have hEdeg : (X ^ i * (X - 1) ^ j : ℝ[X]).natDegree = i + j := by
    have h := test_natDegree (K := ℝ) i j 0 0
    simpa using h
  have hgdeg : g.natDegree = m := by
    have h := congrArg natDegree hg
    rw [input_natDegree, natDegree_mul hEm.ne_zero hgm.ne_zero, hEdeg] at h
    lia
  obtain ⟨v, hlenv, hv, heqv⟩ := exists_input_of_monic _ g hgr hgm
  exact ⟨v, hlenv.trans hgdeg, hv, hg.trans (congrArg (fun q => X ^ i * (X - 1) ^ j * q) heqv)⟩

/-- On the zero-penalty face the defect is a sum of squares. Its zero
therefore identifies the missed test exactly (`t:sharp`). -/
theorem separationDefect_on_zero_penalty (u : List ℝ)
    (hu : ∀ x ∈ u, x ∈ Icc (0 : ℝ) 1) (i j m : ℕ) (t : ℝ)
    (hlen : i + j + m = u.length)
    (hH : endpointPenalty u.length j m (input u) = 0) :
    0 ≤ separationDefect j m t u ∧
      (separationDefect j m t u = 0 →
        input u = X ^ i * (X - 1) ^ j * (X - C t) ^ m) := by
  obtain ⟨v, hvlen, _, heq⟩ := exists_residual_input_of_penalty_zero u hu i j m hlen hH
  let w := List.replicate i (0 : ℝ) ++ List.replicate j (1 : ℝ) ++ v
  have hw : input w = X ^ i * (X - 1) ^ j * input v := by
    simp [w, input, List.map_append, List.prod_append, mul_assoc]
  have hpoly : input u = input w := heq.trans hw.symm
  have hsum : u.sum = (j : ℝ) + v.sum := by
    have h := congrArg (fun p : ℝ[X] => p.roots.sum) hpoly
    simpa [input_roots, w] using h
  have hsum2 : (u.map fun x => x ^ 2).sum = (j : ℝ) + (v.map fun x => x ^ 2).sum := by
    have h := congrArg (fun p : ℝ[X] => (p.roots.map fun x => x ^ 2).sum) hpoly
    simpa [input_roots, w] using h
  have hF : separationDefect j m t u = (v.map fun x => (x - t) ^ 2).sum := by
    rw [separationDefect, hsum, hsum2, sum_sq_sub, hvlen]
    ring
  have hnn : 0 ≤ (v.map fun x => (x - t) ^ 2).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  refine ⟨by rwa [hF], ?_⟩
  intro hzero
  have hv := input_eq_power_of_sum_sq_zero v t (hF.symm.trans hzero)
  rw [heq, hv, hvlen]

end

end

end RealRooted.IntervalPreservers
