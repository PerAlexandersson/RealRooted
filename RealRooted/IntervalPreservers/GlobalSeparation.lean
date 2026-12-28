module

public import RealRooted.IntervalPreservers.AllDegreeExtension
import RealRooted.IntervalPreservers.InputMoments

/-!
# A separating operator on all input degrees

We combine the fixed-degree separator with its stable-column extension
for `t:sharp`, §4 of the interval-preserver manuscript. The same operator passes
every other input degree and has rank at most three.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The simple interior quadratic used for higher-degree columns (`t:sharp`). -/
@[expose] def extensionQuadratic : ℝ[X] := input [(1 / 3 : ℝ), 2 / 3]

theorem extensionQuadratic_data : extensionQuadratic.Monic ∧
    extensionQuadratic.natDegree = 2 ∧
    IsRealRootedIn (Ioo (0 : ℝ) 1) extensionQuadratic ∧ HasSimpleRoots extensionQuadratic := by
  have hm : extensionQuadratic.Monic := input_monic _
  have hd : extensionQuadratic.natDegree = 2 := by
    change (input [(1 / 3 : ℝ), 2 / 3]).natDegree = 2
    rw [input_natDegree]
    rfl
  refine ⟨hm, hd, ?_, ?_⟩
  · apply input_rooted
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · apply HasSimpleRoots.of_roots_nodup hm.ne_zero
    rw [extensionQuadratic, input_roots]
    norm_num

/-- A missed test of degree at least two has a single rank-three separator
passing all other degrees as well as the prescribed closed family in the
missed degree (`t:sharp`, all-degree assertion and filtration assertion). -/
theorem exists_global_interval_separator (n i j m : ℕ) (hn : 1 ≤ n)
    (hlen : i + j + m = n) (t : ℝ)
    (K : Set (Fin (n + 1) → ℝ)) (hK : IsClosed K)
    (hmiss : (fun k : Fin (n + 1) =>
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) ∉ K) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], Module.rank ℝ S.range ≤ 3 ∧
      (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (2 ≤ n → ∀ p : ℝ[X], (S p).natDegree ≤ p.natDegree) ∧
      (∀ u : Fin n → ℝ, (∀ k, u k ∈ Icc (0 : ℝ) 1) → tupleCoefficients n u ∈ K →
        IsRealRootedIn (Icc (0 : ℝ) 1) (S (tupleInput u))) ∧
      (∀ p : ℝ[X], p.Monic → p.natDegree ≠ n → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        S p = 0 ∨ IsRealRootedIn (Icc (0 : ℝ) 1) (S p)) ∧
      ¬ (S (X ^ i * (X - 1) ^ j * (X - C t) ^ m)).Splits := by
  obtain ⟨T, _, hTdeg, hTfilt, hTpass, hTlow, hTbad⟩ :=
    exists_compressed_separator n i j m hn hlen t K hK hmiss
  obtain ⟨hQm, hQd, hQr, hQs⟩ := extensionQuadratic_data
  obtain ⟨S, hSdeg, hSeq, hShigh⟩ :=
    exists_all_degree_extension n T hTdeg extensionQuadratic hQm hQd hQr hQs
  refine ⟨S, rank_le_three_of_degree_le_two S hSdeg, hSdeg, ?_, ?_, ?_, ?_⟩
  · intro hn2 p
    by_cases hp : p.natDegree ≤ n
    · rw [hSeq p hp]
      exact hTfilt hn2 p
    · exact (hSdeg p).trans (by lia)
  · intro u hu hKu
    rw [hSeq _ (by simp)]
    exact hTpass u hu hKu
  · intro p hpm hpn hpr
    rcases lt_or_gt_of_ne hpn with hlow | hhigh
    · rw [hSeq p hlow.le]
      exact hTlow p hpm hlow hpr
    · exact Or.inr ((hShigh p hpm hhigh hpr).mono (fun _ hx => ⟨hx.1.le, hx.2.le⟩))
  · rw [hSeq _ (by rw [test_natDegree, hlen])]
    exact hTbad

/-- An affine output substitution transports the target unit interval to
any nondegenerate real segment (`t:sharp`). -/
theorem rooted_target_rescale (a b : ℝ) (hab : a < b) {p : ℝ[X]}
    (hp : IsRealRootedIn (Icc (0 : ℝ) 1) p) :
    IsRealRootedIn (Icc a b)
      (affineOutput (b - a)⁻¹ (-a / (b - a)) p) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have h := hp.comp_C_mul_X_add_C (-a / (b - a)) (inv_ne_zero hd.ne')
  apply h.mono
  intro x hx
  change 0 ≤ (b - a)⁻¹ * x + -a / (b - a) ∧
    (b - a)⁻¹ * x + -a / (b - a) ≤ 1 at hx
  have heq : (b - a)⁻¹ * x + -a / (b - a) = (x - a) / (b - a) := by
    field_simp
    ring
  rw [heq] at hx
  have h0 := mul_nonneg hx.1 hd.le
  have h1 := mul_le_mul_of_nonneg_right hx.2 hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at h0 h1
  constructor <;> linarith

/-- A compact real target containing a nondegenerate segment admits the
same rank-three separator, passing all other degrees (`t:sharp`, `n≥2`). -/
theorem exists_global_separator_in (n i j m : ℕ) (hn : 1 ≤ n)
    (hlen : i + j + m = n) (t : ℝ) (J : Set ℝ)
    (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J)
    (K : Set (Fin (n + 1) → ℝ)) (hK : IsClosed K)
    (hmiss : (fun k : Fin (n + 1) =>
      (X ^ i * (X - 1) ^ j * (X - C t) ^ m : ℝ[X]).coeff k) ∉ K) :
    ∃ S : ℝ[X] →ₗ[ℝ] ℝ[X], Module.rank ℝ S.range ≤ 3 ∧
      (∀ p : ℝ[X], (S p).natDegree ≤ 2) ∧
      (2 ≤ n → ∀ p : ℝ[X], (S p).natDegree ≤ p.natDegree) ∧
      (∀ u : Fin n → ℝ, (∀ k, u k ∈ Icc (0 : ℝ) 1) → tupleCoefficients n u ∈ K →
        IsRealRootedIn J (S (tupleInput u))) ∧
      (∀ p : ℝ[X], p.Monic → p.natDegree ≠ n → IsRealRootedIn (Icc (0 : ℝ) 1) p →
        S p = 0 ∨ IsRealRootedIn J (S p)) ∧
      ¬ (S (X ^ i * (X - 1) ^ j * (X - C t) ^ m)).Splits := by
  obtain ⟨T, _, hTdeg, hTfilt, hTpass, hTother, hTbad⟩ :=
    exists_global_interval_separator n i j m hn hlen t K hK hmiss
  let S := (affineOutput (b - a)⁻¹ (-a / (b - a))).comp T
  have hS (p : ℝ[X]) : S p = affineOutput (b - a)⁻¹ (-a / (b - a)) (T p) := rfl
  have hSdeg (p : ℝ[X]) : (S p).natDegree ≤ (T p).natDegree :=
    affineOutput_degree_le _ _ _
  have hdeg (p : ℝ[X]) : (S p).natDegree ≤ 2 := (hSdeg p).trans (hTdeg p)
  refine ⟨S, rank_le_three_of_degree_le_two S hdeg, hdeg,
    (fun hn2 p => (hSdeg p).trans (hTfilt hn2 p)), ?_, ?_, ?_⟩
  · intro u hu hKu
    exact (rooted_target_rescale a b hab (hTpass u hu hKu)).mono hJ
  · intro p hpm hpn hpr
    rcases hTother p hpm hpn hpr with hzero | hr
    · left
      rw [hS, hzero, map_zero]
    · exact Or.inr ((rooted_target_rescale a b hab hr).mono hJ)
  · exact not_splits_comp_affine hTbad (b - a)⁻¹ (-a / (b - a))
      (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hab)))

end

end

end RealRooted.IntervalPreservers
