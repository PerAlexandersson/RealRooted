module

public import RealRooted.IntervalPreservers.ComplexTargets

/-!
# Lemma 2.2 for bounded complex operators

We export both parts of `lem:moveZero` in the original bounded-input
API. The first preserves the prescribed zero exactly. The second keeps
nonzero outputs throughout a complex neighborhood, without assuming
the output zero is simple.
-/

open Polynomial RealRooted Set Filter
open scoped Topology

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- A monic complex input rooted in the real source interval is the
complexification of a monic real input (`lem:moveZero`). -/
theorem exists_real_source_input (p : ℂ[X]) (hpm : p.Monic)
    (hpr : ∀ z : ℂ, p.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1) :
    ∃ q : ℝ[X], q.Monic ∧ IsRealRootedIn (Icc (0 : ℝ) 1) q ∧
      p = complexify q ∧ q.natDegree = p.natDegree := by
  obtain ⟨q, hqm, hqr, heq⟩ :=
    (show Admissible (Icc (0 : ℝ) 1) p from Or.inr hpr).exists_real_monic hpm.ne_zero
  have hpq : p = complexify q := by
    simpa only [hpm.leadingCoeff, one_smul, complexify, LinearMap.coe_mk,
      AddHom.coe_mk] using heq
  refine ⟨q, hqm, hqr, hpq, ?_⟩
  rw [hpq]
  change q.natDegree = (q.map Complex.ofRealHom).natDegree
  simp only [natDegree_map]

/-- The prescribed zero is realized by the four-factor family and a
nonzero output of the same original operator (`lem:moveZero`, part i). -/
theorem prescribed_zero_two_values (n : ℕ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (p : degreeLT ℂ (n + 1))
    (hpm : p.val.Monic) (hpd : p.val.natDegree = n)
    (hpr : ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1)
    (z : ℂ) (hne : T p ≠ 0) (hz : (T p).IsRoot z) :
    ∃ a b i j : ℕ, a + b + i + j = n ∧
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        let q := X ^ a * (X - 1) ^ b * (X - C (s : ℂ)) ^ i * (X - C (t : ℂ)) ^ j
        extend n T q ≠ 0 ∧ (extend n T q).IsRoot z := by
  obtain ⟨q, hqm, hqr, hpq, hqd⟩ := exists_real_source_input p.val hpm hpr
  have hUq : realInputRestriction n T q = T p := by
    change extend n T (complexify q) = T p
    rw [← hpq, extend_coe]
  obtain ⟨r, hrm, hrd, hrr, hrne, hrz, hrcard⟩ :=
    exists_complex_zero_two_interior n (realInputRestriction n T) q hqm (hqd.trans hpd) hqr z
      (by rwa [hUq]) (by rwa [hUq])
  obtain ⟨a, b, i, j, hsum, s, hs, t, ht, heq⟩ :=
    eq_twoValue_of_interior_card_le_two r hrr hrm hrcard
  refine ⟨a, b, i, j, hsum.trans hrd, s, hs, t, ht, ?_⟩
  have heqc : complexify r = X ^ a * (X - 1) ^ b *
      (X - C (s : ℂ)) ^ i * (X - C (t : ℂ)) ^ j := by rw [heq]; simp [complexify]
  change extend n T (complexify r) ≠ 0 at hrne
  change (extend n T (complexify r)).IsRoot z at hrz
  exact heqc ▸ And.intro hrne hrz

/-- Failure to realize the prescribed zero with one interior value is
stated directly on the original test family (`lem:moveZero`, part ii). -/
@[expose] def NoOneValueRealization (n : ℕ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (z : ℂ) : Prop :=
  ∀ a b i : ℕ, a + b + i = n → ∀ t ∈ Icc (0 : ℝ) 1,
    let q := X ^ a * (X - 1) ^ b * (X - C (t : ℂ)) ^ i
    extend n T q ≠ 0 → ¬(extend n T q).IsRoot z

/-- Every nearby complex point is realized by a nonzero output on the
same monic exact-degree class when one interior value does not suffice
(`lem:moveZero`, part ii). -/
theorem prescribed_zero_neighborhood (n : ℕ)
    (T : degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X]) (p : degreeLT ℂ (n + 1))
    (hpm : p.val.Monic) (hpd : p.val.natDegree = n)
    (hpr : ∀ z : ℂ, p.val.IsRoot z → z ∈ Complex.ofReal '' Icc (0 : ℝ) 1)
    (z : ℂ) (hne : T p ≠ 0) (hz : (T p).IsRoot z)
    (hno : NoOneValueRealization n T z) :
    ∀ᶠ ζ in 𝓝 z, ∃ a : degreeLT ℂ (n + 1), a.val.Monic ∧ a.val.natDegree = n ∧
      (∀ w : ℂ, a.val.IsRoot w → w ∈ Complex.ofReal '' Icc (0 : ℝ) 1) ∧
      T a ≠ 0 ∧ (T a).IsRoot ζ := by
  obtain ⟨q, hqm, hqr, hpq, hqd⟩ := exists_real_source_input p.val hpm hpr
  have hUq : realInputRestriction n T q = T p := by
    change extend n T (complexify q) = T p
    rw [← hpq, extend_coe]
  have hnone (a : ℝ[X]) (ham : a.Monic) (had : a.natDegree = n)
      (har : IsRealRootedIn (Icc (0 : ℝ) 1) a) (ha0 : realInputRestriction n T a ≠ 0)
      (haz : (realInputRestriction n T a).IsRoot z) : ¬ (interiorRoots a).card ≤ 1 := by
    intro hcard
    obtain ⟨i, j, m, hsum, t, ht, heq⟩ := eq_test_of_interior_card_le_one a har ham hcard
    have heqc : complexify a = X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m := by
      rw [heq]
      simp [complexify]
    apply hno i j m (hsum.trans had) t ht
    · change extend n T (complexify a) ≠ 0 at ha0
      exact heqc ▸ ha0
    · change (extend n T (complexify a)).IsRoot z at haz
      exact heqc ▸ haz
  filter_upwards [eventually_complex_zero_realized n (realInputRestriction n T) q hqm
    (hqd.trans hpd) hqr z (by rwa [hUq]) (by rwa [hUq]) hnone] with ζ hζ
  obtain ⟨a, ham, had, har, ha0, haz⟩ := hζ
  let b : degreeLT ℂ (n + 1) := ⟨complexify a, by
    rw [mem_degreeLT]
    change (a.map Complex.ofRealHom).degree < (n + 1 : ℕ)
    rw [degree_map_eq_of_injective Complex.ofRealHom.injective]
    exact degree_le_natDegree.trans_lt (by rw [had]; exact_mod_cast Nat.lt_succ_self n)⟩
  have hbm : b.val.Monic := ham.map Complex.ofRealHom
  have hbd : b.val.natDegree = n := by
    change (a.map Complex.ofRealHom).natDegree = n
    rw [natDegree_map, had]
  have hbroot := (admissible_complexify_iff (Icc (0 : ℝ) 1) a).mpr (Or.inr har)
  have hUb : realInputRestriction n T a = T b := extend_coe n T b
  exact ⟨b, hbm, hbd, hbroot.resolve_left hbm.ne_zero, hUb ▸ ha0, hUb ▸ haz⟩

end

end

end RealRooted.IntervalPreservers
