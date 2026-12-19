module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorRealRoots
public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorLimit
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The exact eventual nonreal pair

The real sign grid gives degree minus two distinct real roots. A nonreal
root and its conjugate exhaust the remaining degree. Combined with the
zero-limit theorem, this is the excluded-region root count in issue #2687.
-/

public section

open Polynomial Filter Topology Metric

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- One upper-half-plane root exhausts the nonreal roots; every complex root is simple. -/
theorem nonreal_pair_of_root {s u v : ℝ} (hs : 0 < s) (hv : v ≠ s) (n : ℕ)
    {z : ℂ} (hzim : 0 < z.im)
    (hz : aeval z (polynomial s u v (n + 2)) = 0) :
    let p := (polynomial s u v (n + 2)).map (algebraMap ℝ ℂ)
    p.roots.Nodup ∧
      p.roots.filter (fun w => w.im ≠ 0) = {z, starRingEnd ℂ z} := by
  classical
  intro p
  let q := polynomial s u v (n + 2)
  let S := q.roots.toFinset.image (fun r : ℝ => (r : ℂ))
  let T := insert z (insert (starRingEnd ℂ z) S)
  have hq := isMonicOfDegree s u v (n + 2)
  have real (w : ℂ) (hw : w ∈ S) : w.im = 0 := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    exact Complex.ofReal_im r
  have hcS : starRingEnd ℂ z ∉ S := fun h ↦
    (neg_ne_zero.mpr hzim.ne') ((Complex.conj_im z).symm.trans (real _ h))
  have hzT : z ∉ insert (starRingEnd ℂ z) S := by
    intro h
    rcases Finset.mem_insert.mp h with he | hw
    · have hi := congrArg Complex.im he
      rw [Complex.conj_im] at hi
      linarith
    · exact hzim.ne' (real _ hw)
  have hcard : p.natDegree ≤ T.card := by
    have hScard : S.card = q.roots.toFinset.card :=
      Finset.card_image_of_injective _ Complex.ofReal_injective
    dsimp only [T, p]
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hq.natDegree_eq,
      Finset.card_insert_of_notMem hzT, Finset.card_insert_of_notMem hcS, hScard]
    exact Nat.add_le_add_right (le_card_real_roots hs hv u n) 2
  have heq : p.roots = T.val := by
    refine p.roots_eq_of_natDegree_le_card_of_ne_zero ?_ hcard (hq.monic.map _).ne_zero
    intro w hw
    simp only [T, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · rw [eval_map_algebraMap, hz]
    · rw [eval_map_algebraMap, Polynomial.aeval_conj, hz, map_zero]
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
      exact ((mem_roots hq.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)).map
        (algebraMap ℝ ℂ)
  have hS : S.val.filter (fun w => w.im ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun w hw h ↦ h (real w hw)
  rw [heq]
  refine ⟨T.nodup, ?_⟩
  unfold T
  rw [Finset.insert_val_of_notMem hzT, Finset.insert_val_of_notMem hcS]
  simp [hzim.ne', Complex.conj_im, hS]

/-- Every sufficiently late excluded-region row has exactly one nonreal conjugate
pair and all its complex roots are simple. -/
theorem eventually_nonreal_pair {s u v : ℝ} (hs : 0 < s) (hv : s < v)
    (hD : u ^ 2 < 4 * v) :
    ∀ᶠ n in atTop, ∃ z : ℂ, 0 < z.im ∧
      let p := (polynomial s u v n).map (algebraMap ℝ ℂ)
      p.roots.Nodup ∧
        p.roots.filter (fun w => w.im ≠ 0) = {z, starRingEnd ℂ z} := by
  obtain ⟨w, hw, hsmall, hroot, him, _⟩ := exists_exterior_numerator_root hs hv hD
  have hlim := isLimitOfZeros_image_of_numerator_root hw hsmall hroot
    (ne_of_gt (hs.trans hv))
  have hnear : ∀ᶠ z in 𝓝 (w + s / w), 0 < z.im :=
    (Complex.continuous_im.continuousAt).eventually (lt_mem_nhds him)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [hlim δ hδ, eventually_ge_atTop 2] with n hn hn2
  obtain ⟨z, hzball, hz⟩ := hn
  refine ⟨z, hball hzball, ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn2
  have hnm : n = m + 2 := by lia
  rw [hnm] at hz ⊢
  exact nonreal_pair_of_root hs (ne_of_gt hv) m (hball hzball) hz

private theorem upper_root_eq {s u v : ℝ} {n : ℕ} {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im)
    (hp : ((polynomial s u v n).map (algebraMap ℝ ℂ)).roots.filter
      (fun r => r.im ≠ 0) = {z, starRingEnd ℂ z})
    (hroot : aeval w (polynomial s u v n) = 0) : w = z := by
  have hne := (isMonicOfDegree s u v n).monic.map (algebraMap ℝ ℂ) |>.ne_zero
  have hmem := (mem_roots hne).2
    (show ((polynomial s u v n).map (algebraMap ℝ ℂ)).IsRoot w from by
      simpa only [Polynomial.IsRoot.def, aeval_def, eval₂_eq_eval_map] using hroot)
  have he : w ∈ ((polynomial s u v n).map (algebraMap ℝ ℂ)).roots.filter
      (fun r => r.im ≠ 0) := Multiset.mem_filter.2 ⟨hmem, hw.ne'⟩
  rw [hp] at he
  have heq : w = z ∨ w = starRingEnd ℂ z := by simpa using he
  rcases heq with heq | heq
  · exact heq
  · rw [heq, Complex.conj_im] at hw
    linarith

/-- The unique upper and lower nonreal zeros can be selected as sequences
converging to the two exact limits in the excluded-region statement. -/
theorem exists_nonreal_roots_tendsto {s u v : ℝ} (hs : 0 < s) (hv : s < v)
    (hD : u ^ 2 < 4 * v) :
    ∃ z : ℕ → ℂ,
      Tendsto z atTop (𝓝 ((-u / 2 * (1 + s / v) : ℝ) +
        ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I)) ∧
      Tendsto (fun n => starRingEnd ℂ (z n)) atTop
        (𝓝 ((-u / 2 * (1 + s / v) : ℝ) -
          ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I)) ∧
      ∀ᶠ n in atTop, 0 < (z n).im ∧
        ((polynomial s u v n).map (algebraMap ℝ ℂ)).roots.filter
          (fun w => w.im ≠ 0) = {z n, starRingEnd ℂ (z n)} := by
  classical
  let P : ℕ → ℂ → Prop := fun n z => 0 < z.im ∧
    ((polynomial s u v n).map (algebraMap ℝ ℂ)).roots.filter
      (fun w => w.im ≠ 0) = {z, starRingEnd ℂ z}
  let z : ℕ → ℂ := fun n => if h : ∃ w, P n w then Classical.choose h else 0
  have hgood : ∀ᶠ n in atTop, P n (z n) := by
    filter_upwards [eventually_nonreal_pair hs hv hD] with n hn
    obtain ⟨w, hw, _, hpair⟩ := hn
    have he : ∃ w, P n w := ⟨w, hw, hpair⟩
    simp only [z, dite_eq_left he]
    exact Classical.choose_spec he
  let ζ : ℂ := (-u / 2 * (1 + s / v) : ℝ) +
    ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I
  have hζ : 0 < ζ.im := by
    obtain ⟨w, _, _, _, him, hJ⟩ := exists_exterior_numerator_root hs hv hD
    have he : w + s / w = ζ := hJ
    rwa [← he]
  have htend : Tendsto z atTop (𝓝 ζ) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hnear : ∀ᶠ w in 𝓝 ζ, 0 < w.im :=
      Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hζ)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    filter_upwards [hgood, isLimitOfZeros_upper hs hv hD (min ε δ) (lt_min hε hδ)]
      with n hn hzero
    obtain ⟨w, hwball, hwzero⟩ := hzero
    have hwpos := hball (ball_subset_ball (min_le_right ε δ) hwball)
    have he := upper_root_eq hn.1 hwpos hn.2 hwzero
    rw [← he]
    exact ball_subset_ball (min_le_left ε δ) hwball
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp htend
  have he : starRingEnd ℂ ζ =
      ((-u / 2 * (1 + s / v) : ℝ) -
        ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I) := by
    simp [ζ, sub_eq_add_neg, map_ofNat]
  rw [he] at hconj
  exact ⟨z, htend, hconj, hgood⟩

end RealRooted.QuadraticNumerator
