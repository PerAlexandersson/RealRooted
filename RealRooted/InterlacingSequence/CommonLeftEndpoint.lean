module

public import RealRooted.CommonInterleaver.RootDesc
public import RealRooted.PFPolynomial
import Mathlib.Tactic

/-!
# Adjacent chains with a common left endpoint

We prove the degree-band window squeeze requested by
[issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990).
A common nonzero left interleaver of the two ends of an adjacent chain supplies the missing
endpoint comparison. The existing chain theorem then supplies every comparison in the window.
We use the canonical descending-root characterization, including multiplicities and empty lists.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Along a consecutive nonzero interlacing chain, degrees and descending roots increase. -/
theorem natDegree_rootSeqDesc_mono_of_consecutive
    (F : ℕ → ℝ[X]) {a b : ℕ}
    (hcons : ∀ k, a ≤ k → k < b → StrictInterl (F k) (F (k + 1)))
    {i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) :
    (F i).natDegree ≤ (F j).natDegree ∧
      ∀ l, l < (F i).natDegree →
        (rootSeqDesc (F i)).getD l 0 ≤ (rootSeqDesc (F j)).getD l 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by lia⟩
  clear hij
  induction d with
  | zero => exact ⟨le_rfl, fun _ _ => le_rfl⟩
  | succ d ih =>
      have hp := ih (by lia)
      have hs := strictInterl_iff_rootSeqDesc.mp (hcons (i + d) (by lia) (by lia))
      refine ⟨hp.1.trans (by rcases hs.2.2.1 with h | h <;> lia), ?_⟩
      intro l hl
      exact (hp.2 l hl).trans (hs.2.2.2.1 l (by lia))

/-- A common nonzero left interleaver of the ends of an adjacent chain forces all pairs in
that chain to be ordered, and precedes every member of the chain. -/
theorem strictInterl_chain_of_common_left_endpoints
    (F : ℕ → ℝ[X]) {a b : ℕ} (hab : a ≤ b) {h : ℝ[X]}
    (hcons : ∀ k, a ≤ k → k < b → StrictInterl (F k) (F (k + 1)))
    (hleft : StrictInterl h (F a)) (hright : StrictInterl h (F b)) :
    (∀ i j, a ≤ i → i ≤ j → j ≤ b → StrictInterl (F i) (F j)) ∧
      ∀ i, a ≤ i → i ≤ b → StrictInterl h (F i) := by
  have hl := strictInterl_iff_rootSeqDesc.mp hleft
  have hr := strictInterl_iff_rootSeqDesc.mp hright
  have hext : StrictInterl (F a) (F b) := by
    have hm := natDegree_rootSeqDesc_mono_of_consecutive F hcons le_rfl hab le_rfl
    refine strictInterl_iff_rootSeqDesc.mpr
      ⟨hleft.2.1, hright.2.1, by rcases hl.2.2.1 with h | h <;>
        rcases hr.2.2.1 with h | h <;> lia, hm.2, ?_⟩
    intro l _ hlb
    have hlh : l < h.natDegree := by
      rcases hr.2.2.1 with hd | hd <;> lia
    exact (hr.2.2.2.2 l hlh hlb).trans (hl.2.2.2.1 l hlh)
  have hpairs := strictInterl_chain_of_consecutive_of_endpoint F a b hcons hext
  refine ⟨hpairs, ?_⟩
  intro i hai hib
  have hai' := natDegree_rootSeqDesc_mono_of_consecutive F hcons le_rfl hai hib
  have hib' := natDegree_rootSeqDesc_mono_of_consecutive F hcons hai hib le_rfl
  have hia := hpairs a i le_rfl hai hib
  refine strictInterl_iff_rootSeqDesc.mpr
    ⟨hleft.1, hia.2.1, by rcases hl.2.2.1 with h | h <;>
      rcases hr.2.2.1 with h | h <;> lia, ?_, ?_⟩
  · intro l hlh
    have hla : l < (F a).natDegree := by
      rcases hl.2.2.1 with hd | hd <;> lia
    exact (hl.2.2.2.1 l hlh).trans (hai'.2 l hla)
  · intro l hlh hli
    exact (hib'.2 (l + 1) hli).trans (hr.2.2.2.2 l hlh (by lia))

/-- Zero-aware window squeeze for nonzero PF rows. If the common anchor vanishes, its
endpoint degree must be zero; without this condition a zero anchor carries no root bounds. -/
theorem interl_chain_of_common_left_endpoints
    (F : ℕ → ℝ[X]) {a b : ℕ} (hab : a ≤ b) {h : ℝ[X]}
    (hrows : ∀ i, a ≤ i → i ≤ b → F i ≠ 0 ∧ IsPFPolynomial (F i))
    (hcons : ∀ k, a ≤ k → k < b → Interl (F k) (F (k + 1)))
    (hleft : Interl h (F a)) (hright : Interl h (F b))
    (hzero : h = 0 → (F b).natDegree = 0) :
    (∀ i j, a ≤ i → i ≤ j → j ≤ b → Interl (F i) (F j)) ∧
      ∀ i, a ≤ i → i ≤ b → Interl h (F i) := by
  have hstrict : ∀ k, a ≤ k → k < b → StrictInterl (F k) (F (k + 1)) := by
    intro k hak hkb
    exact (hcons k hak hkb).toStrictInterl_of_ne
      (hrows k hak (by lia)).1 (hrows (k + 1) (by lia) (by lia)).1
  by_cases hh : h = 0
  · refine ⟨?_, fun i _ _ => by rw [hh]; exact interl_zero_left _⟩
    intro i j hai hij hjb
    have hmi := natDegree_rootSeqDesc_mono_of_consecutive F hstrict hai (by lia) le_rfl
    have hmj := natDegree_rootSeqDesc_mono_of_consecutive F hstrict (by lia) hjb le_rfl
    have hi0 : (F i).natDegree = 0 := by have := hzero hh; lia
    have hj0 : (F j).natDegree = 0 := by have := hzero hh; lia
    have hi := hrows i hai (by lia)
    have hj := hrows j (by lia) hjb
    exact (strictInterl_iff_rootSeqDesc.mpr
      ⟨⟨hi.1, hi.2.splits⟩, ⟨hj.1, hj.2.splits⟩,
        Or.inl (by lia), by simp [hi0], by simp [hi0]⟩).toInterl
  · have hs := strictInterl_chain_of_common_left_endpoints F hab hstrict
      (hleft.toStrictInterl_of_ne hh (hrows a le_rfl hab).1)
      (hright.toStrictInterl_of_ne hh (hrows b hab le_rfl).1)
    exact ⟨fun i j hai hij hjb => (hs.1 i j hai hij hjb).toInterl,
      fun i hai hib => (hs.2 i hai hib).toInterl⟩

end RealRooted
