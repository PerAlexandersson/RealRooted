module

public import RealRooted.SimpleRoots
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Selected-branch root crossing

This module formalizes the reusable crossing theorem of RealRooted issue #2736.

Let `r 0 < r 1 < ⋯ < r (d - 1)` be continuous *selected branches* of real roots of an
auxiliary family `F x t` on a parameter interval `[a, b]`; the remaining auxiliary roots are
unrestricted.  Let `σ` be a continuous *slice* and let `p` be a nonzero polynomial with
`natDegree p ≤ d` and `p.eval t = c t * F (σ t) t`.  If every selected branch lies above the
slice at `a` and below it at `b`, then

* each branch meets the slice at exactly one parameter `τ i ∈ (a, b)`,
* the crossing parameters are strictly increasing in `i`,
* `p` has degree exactly `d`, splits, has simple roots, and its roots are the `τ i`.

No monotonicity of the branches in `t` is required.  The reversed crossing direction gives
strictly decreasing crossing parameters.  For two families with `d` and `d + 1` selected
branches, pointwise strict auxiliary interlacing transfers to strict interlacing of the crossing
parameters, i.e. of the roots of the specialized polynomials.

## Main results

* `RealRooted.selected_branch_crossing_of_isRoot`: abstract form, with the specialization
  only assumed to vanish at crossings.
* `RealRooted.selected_branch_crossing`: the issue's statement, with `p = c · F(σ, ·)`.
* `RealRooted.selected_branch_crossing_rev`: the reversed crossing direction.
* `RealRooted.selected_branch_crossing_interlace`: transfer of strict interlacing.
* `RealRooted.selected_branch_crossing_interlace_rev`: the same in the reversed direction.

The `_of_isRoot` variants only assume that the specialization vanishes at every crossing.
Weakly ordered branches, with roots counted with multiplicity, are treated in
`RealRooted.SelectedBranchMultiplicity`.
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

/-- A continuous function negative at `b` with a unique zero `μ` on `[a, b]` is positive only
before `μ`. -/
private lemma lt_of_pos_of_unique_zero {f : ℝ → ℝ} {a b μ t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hb : f b < 0)
    (huniq : ∀ s ∈ Icc a b, f s = 0 → s = μ) (ht : t ∈ Icc a b) (hpos : 0 < f t) :
    t < μ := by
  by_contra! h
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo' ht.2 (hf.mono (Icc_subset_Icc_left ht.1))
    ⟨hb, hpos⟩
  have := huniq s ⟨ht.1.trans hs.1.le, hs.2.le⟩ hfs
  linarith [hs.1]

/-- A continuous function positive at `a` with a unique zero `μ` on `[a, b]` is negative only
after `μ`. -/
private lemma lt_of_neg_of_unique_zero {f : ℝ → ℝ} {a b μ t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a)
    (huniq : ∀ s ∈ Icc a b, f s = 0 → s = μ) (ht : t ∈ Icc a b) (hneg : f t < 0) :
    μ < t := by
  by_contra! h
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo' ht.1 (hf.mono (Icc_subset_Icc_right ht.2))
    ⟨hneg, ha⟩
  have := huniq s ⟨hs.1.le, hs.2.le.trans ht.2⟩ hfs
  linarith [hs.2]

/-- **Selected-branch crossing theorem**, abstract form (issue #2736, Section 1).

Continuous, pointwise strictly ordered branches `r i` that all start above the continuous slice
`σ` at `a` and end below it at `b` cross it at strictly increasing parameters `τ i ∈ (a, b)`.
If a nonzero polynomial of degree at most `d` vanishes at every crossing, then each branch
crosses exactly once, and the polynomial has degree `d`, splits, has simple roots, and its roots
are exactly the crossing parameters. -/
theorem selected_branch_crossing_of_isRoot {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, StrictMono fun i ↦ r i t)
    (ha : ∀ i, σ a < r i a) (hb : ∀ i, r i b < σ b)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (hroot : ∀ i, ∀ t ∈ Ioo a b, σ t = r i t → p.IsRoot t) :
    ∃ τ : Fin d → ℝ, StrictMono τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ HasSimpleRoots p ∧
      p.roots = Multiset.map τ Finset.univ.val := by
  classical
  have hcross : ∀ i, ∃ t ∈ Ioo a b, r i t - σ t = 0 := fun i ↦
    intermediate_value_Ioo' (f := fun t ↦ r i t - σ t) hab.le ((hr i).sub hσ)
      ⟨sub_neg.mpr (hb i), sub_pos.mpr (ha i)⟩
  choose τ hτI hτ using hcross
  have hτσ : ∀ i, σ (τ i) = r i (τ i) := fun i ↦ by linarith [hτ i]
  have hinj : Function.Injective τ := by
    intro i j hij
    apply (hord (τ i) (hτI i)).injective
    have h := hτσ j
    rw [← hij] at h
    exact (hτσ i).symm.trans h
  set Z : Finset ℝ := Finset.univ.map ⟨τ, hinj⟩ with hZ
  have hZval : Z.val = Multiset.map τ Finset.univ.val := by simp [Z, Finset.map_val]
  have hZcard : Z.card = d := by simp [Z]
  have hZsub : Z.val ⊆ p.roots := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_val.mp ht)
    exact (mem_roots hp).mpr (hroot i _ (hτI i) (hτσ i))
  have hdeg_eq : p.natDegree = d :=
    le_antisymm hdeg (hZcard ▸ card_le_degree_of_subset_roots hZsub)
  have hZroots : Z.val = p.roots :=
    Multiset.eq_of_le_of_card_le (Finset.val_le_iff_val_subset.mpr hZsub)
      (by rw [Finset.card_val, hZcard, ← hdeg_eq]; exact card_roots' p)
  have hmemZ : ∀ t, p.IsRoot t → ∃ i, τ i = t := by
    intro t ht
    have h : t ∈ Z.val := hZroots ▸ (mem_roots hp).mpr ht
    simpa [Z] using h
  have huniq : ∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i := by
    intro i t ht he
    have htI : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith [ha i]),
        lt_of_le_of_ne ht.2 (by rintro rfl; linarith [hb i])⟩
    obtain ⟨j, rfl⟩ := hmemZ t (hroot i t htI he)
    exact congrArg τ ((hord _ htI).injective (he.symm.trans (hτσ j))).symm
  have hside : ∀ i, ∀ t ∈ Icc a b, σ t < r i t → t < τ i := fun i t ht h ↦
    lt_of_pos_of_unique_zero (f := fun s ↦ r i s - σ s) ((hr i).sub hσ)
      (by linarith [hb i]) (fun s hs h0 ↦ huniq i s hs (sub_eq_zero.mp h0).symm) ht
      (by linarith)
  have hnodup : p.roots.Nodup := hZroots ▸ Z.nodup
  refine ⟨τ, fun i j hij ↦ hside j (τ i) (Ioo_subset_Icc_self (hτI i)) ?_,
    fun i ↦ ⟨hτI i, hτσ i⟩, huniq, hdeg_eq, ?_, fun t ht ↦ ?_, hZroots ▸ hZval⟩
  · rw [hτσ i]
    exact hord (τ i) (hτI i) hij
  · rw [splits_iff_card_roots, ← hZroots, Finset.card_val, hZcard, hdeg_eq]
  · rw [← count_roots]
    exact Multiset.count_eq_one_of_mem hnodup ((mem_roots hp).mpr ht)

/-- **Selected-branch crossing theorem** (issue #2736, Section 1).

Let `r 0 < ⋯ < r (d - 1)` be continuous selected branches of real roots of an auxiliary family
`F x t` on `[a, b]`, let `σ` be a continuous slice, and let `p` be a nonzero polynomial of
degree at most `d` with `p.eval t = c t * F (σ t) t` on `(a, b)`.  If every branch lies above
the slice at `a` and below it at `b`, then each branch crosses the slice exactly once, at
strictly increasing parameters `τ i ∈ (a, b)`, and `p` has degree `d`, splits, has simple roots,
and has exactly the roots `τ i`. -/
theorem selected_branch_crossing {d : ℕ} {p : ℝ[X]} {F : ℝ → ℝ → ℝ} {c σ : ℝ → ℝ}
    {r : Fin d → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, StrictMono fun i ↦ r i t)
    (hF : ∀ i, ∀ t ∈ Ioo a b, F (r i t) t = 0)
    (hpF : ∀ t ∈ Ioo a b, p.eval t = c t * F (σ t) t)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (ha : ∀ i, σ a < r i a) (hb : ∀ i, r i b < σ b) :
    ∃ τ : Fin d → ℝ, StrictMono τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ HasSimpleRoots p ∧
      p.roots = Multiset.map τ Finset.univ.val :=
  selected_branch_crossing_of_isRoot hab hr hσ hord ha hb hp hdeg fun i t ht he ↦ by
    rw [IsRoot.def, hpF t ht, he, hF i t ht, mul_zero]

/-- Reversed direction: branches below the slice at `a` and above it at `b`, in the abstract
form.  The crossing parameters are then strictly decreasing in the branch index. -/
theorem selected_branch_crossing_of_isRoot_rev {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, StrictMono fun i ↦ r i t)
    (ha : ∀ i, r i a < σ a) (hb : ∀ i, σ b < r i b)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (hroot : ∀ i, ∀ t ∈ Ioo a b, σ t = r i t → p.IsRoot t) :
    ∃ τ : Fin d → ℝ, StrictAnti τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ HasSimpleRoots p ∧
      p.roots = Multiset.map τ Finset.univ.val := by
  obtain ⟨τ, hmono, hτ, huniq, hdeg_eq, hsplit, hsimple, hroots⟩ :=
    selected_branch_crossing_of_isRoot (r := fun i t ↦ -r i.rev t) (σ := fun t ↦ -σ t) hab
      (fun i ↦ (hr i.rev).neg) hσ.neg
      (fun t ht i j hij ↦ neg_lt_neg (hord t ht (Fin.rev_lt_rev.mpr hij)))
      (fun i ↦ neg_lt_neg (ha i.rev)) (fun i ↦ neg_lt_neg (hb i.rev)) hp hdeg
      (fun i t ht he ↦ hroot i.rev t ht (neg_inj.mp he))
  refine ⟨fun i ↦ τ i.rev, fun i j hij ↦ hmono (Fin.rev_lt_rev.mpr hij), fun i ↦ ?_,
    fun i t ht he ↦ huniq i.rev t ht (by simp [he]), hdeg_eq, hsplit, hsimple, ?_⟩
  · obtain ⟨hI, he⟩ := hτ i.rev
    exact ⟨hI, by simpa using he⟩
  · conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    rw [hroots]
    congr 1
    funext i
    simp

/-- Reversed direction of `selected_branch_crossing`: branches below the slice at `a` and above
it at `b`.  The crossing parameters are then strictly decreasing in the branch index. -/
theorem selected_branch_crossing_rev {d : ℕ} {p : ℝ[X]} {F : ℝ → ℝ → ℝ} {c σ : ℝ → ℝ}
    {r : Fin d → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, StrictMono fun i ↦ r i t)
    (hF : ∀ i, ∀ t ∈ Ioo a b, F (r i t) t = 0)
    (hpF : ∀ t ∈ Ioo a b, p.eval t = c t * F (σ t) t)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (ha : ∀ i, r i a < σ a) (hb : ∀ i, σ b < r i b) :
    ∃ τ : Fin d → ℝ, StrictAnti τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ HasSimpleRoots p ∧
      p.roots = Multiset.map τ Finset.univ.val :=
  selected_branch_crossing_of_isRoot_rev hab hr hσ hord ha hb hp hdeg fun i t ht he ↦ by
    rw [IsRoot.def, hpF t ht, he, hF i t ht, mul_zero]

/-- **Interlacing transfer**, abstract form (issue #2736, Section 1).

Two families of selected branches, `r` with `d` and `s` with `d + 1` branches, are pointwise
strictly interlaced on `(a, b)`, use the same continuous slice `σ`, and all branches cross it
downwards.  If nonzero polynomials `p` and `q` of degrees at most `d` and `d + 1` vanish at the
respective crossings, then both have exactly the predicted degrees, split, and have simple
roots, and their roots `τ` and `μ` strictly interlace: `μ i < τ i < μ (i + 1)`. -/
theorem selected_branch_crossing_interlace_of_isRoot {d : ℕ} {p q : ℝ[X]}
    {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hσ : ContinuousOn σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t < r i t ∧ r i t < s i.succ t)
    (har : ∀ i, σ a < r i a) (hbr : ∀ i, r i b < σ b)
    (has : ∀ j, σ a < s j a) (hbs : ∀ j, s j b < σ b)
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (hproot : ∀ i, ∀ t ∈ Ioo a b, σ t = r i t → p.IsRoot t)
    (hqroot : ∀ j, ∀ t ∈ Ioo a b, σ t = s j t → q.IsRoot t) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), StrictMono τ ∧ StrictMono μ ∧
      (∀ i, μ i.castSucc < τ i ∧ τ i < μ i.succ) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      HasSimpleRoots p ∧ HasSimpleRoots q ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val := by
  have hsord : ∀ t ∈ Ioo a b, StrictMono fun j ↦ s j t := fun t ht ↦
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hint t ht i).1.trans (hint t ht i).2
  have hrord : ∀ t ∈ Ioo a b, StrictMono fun i ↦ r i t := fun t ht i j hij ↦
    calc r i t < s i.succ t := (hint t ht i).2
      _ ≤ s j.castSucc t := (hsord t ht).monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < r j t := (hint t ht j).1
  obtain ⟨τ, hτmono, hτ, -, hpd, hps, hpsimp, hproots⟩ :=
    selected_branch_crossing_of_isRoot hab hr hσ hrord har hbr hp hpdeg hproot
  obtain ⟨μ, hμmono, -, hμuniq, hqd, hqs, hqsimp, hqroots⟩ :=
    selected_branch_crossing_of_isRoot hab hs hσ hsord has hbs hq hqdeg hqroot
  refine ⟨τ, μ, hτmono, hμmono, fun i ↦ ⟨?_, ?_⟩, hpd, hqd, hps, hqs, hpsimp, hqsimp,
    hproots, hqroots⟩
  · refine lt_of_neg_of_unique_zero (f := fun u ↦ s i.castSucc u - σ u) ((hs _).sub hσ)
      (sub_pos.mpr (has _)) (fun u hu h0 ↦ hμuniq _ u hu (sub_eq_zero.mp h0).symm)
      (Ioo_subset_Icc_self (hτ i).1) ?_
    rw [sub_neg, (hτ i).2]
    exact (hint _ (hτ i).1 i).1
  · refine lt_of_pos_of_unique_zero (f := fun u ↦ s i.succ u - σ u) ((hs _).sub hσ)
      (sub_neg.mpr (hbs _)) (fun u hu h0 ↦ hμuniq _ u hu (sub_eq_zero.mp h0).symm)
      (Ioo_subset_Icc_self (hτ i).1) ?_
    rw [sub_pos, (hτ i).2]
    exact (hint _ (hτ i).1 i).2

/-- **Interlacing transfer** (issue #2736, Section 1).

For auxiliary families `F` and `G` with `d` and `d + 1` selected branches that strictly
interlace pointwise, specialized along the same slice with the same (downward) crossing
direction, the specializations `p = c · F(σ, ·)` and `q = e · G(σ, ·)` have degrees `d` and
`d + 1`, simple real roots, and strictly interlacing roots `μ i < τ i < μ (i + 1)`. -/
theorem selected_branch_crossing_interlace {d : ℕ} {p q : ℝ[X]} {F G : ℝ → ℝ → ℝ}
    {c e σ : ℝ → ℝ} {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hσ : ContinuousOn σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t < r i t ∧ r i t < s i.succ t)
    (hF : ∀ i, ∀ t ∈ Ioo a b, F (r i t) t = 0) (hG : ∀ j, ∀ t ∈ Ioo a b, G (s j t) t = 0)
    (hpF : ∀ t ∈ Ioo a b, p.eval t = c t * F (σ t) t)
    (hqG : ∀ t ∈ Ioo a b, q.eval t = e t * G (σ t) t)
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (har : ∀ i, σ a < r i a) (hbr : ∀ i, r i b < σ b)
    (has : ∀ j, σ a < s j a) (hbs : ∀ j, s j b < σ b) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), StrictMono τ ∧ StrictMono μ ∧
      (∀ i, μ i.castSucc < τ i ∧ τ i < μ i.succ) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      HasSimpleRoots p ∧ HasSimpleRoots q ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val :=
  selected_branch_crossing_interlace_of_isRoot hab hr hs hσ hint har hbr has hbs hp hpdeg hq
    hqdeg (fun i t ht he ↦ by rw [IsRoot.def, hpF t ht, he, hF i t ht, mul_zero])
    (fun j t ht he ↦ by rw [IsRoot.def, hqG t ht, he, hG j t ht, mul_zero])

/-- **Interlacing transfer** in the reversed crossing direction, abstract form: all branches
cross the common slice upwards.  The crossing parameters are then strictly decreasing and
interlace as `μ (i + 1) < τ i < μ i`. -/
theorem selected_branch_crossing_interlace_of_isRoot_rev {d : ℕ} {p q : ℝ[X]}
    {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hσ : ContinuousOn σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t < r i t ∧ r i t < s i.succ t)
    (har : ∀ i, r i a < σ a) (hbr : ∀ i, σ b < r i b)
    (has : ∀ j, s j a < σ a) (hbs : ∀ j, σ b < s j b)
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (hproot : ∀ i, ∀ t ∈ Ioo a b, σ t = r i t → p.IsRoot t)
    (hqroot : ∀ j, ∀ t ∈ Ioo a b, σ t = s j t → q.IsRoot t) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), StrictAnti τ ∧ StrictAnti μ ∧
      (∀ i, μ i.succ < τ i ∧ τ i < μ i.castSucc) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      HasSimpleRoots p ∧ HasSimpleRoots q ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val := by
  obtain ⟨τ, μ, hτ, hμ, hord, hpd, hqd, hps, hqs, hpsimp, hqsimp, hproots, hqroots⟩ :=
    selected_branch_crossing_interlace_of_isRoot (r := fun i t ↦ -r i.rev t)
      (s := fun j t ↦ -s j.rev t) (σ := fun t ↦ -σ t) hab (fun i ↦ (hr i.rev).neg)
      (fun j ↦ (hs j.rev).neg) hσ.neg
      (fun t ht i ↦ by
        simp only [Fin.rev_castSucc, Fin.rev_succ, neg_lt_neg_iff]
        exact ⟨(hint t ht i.rev).2, (hint t ht i.rev).1⟩)
      (fun i ↦ neg_lt_neg (har i.rev)) (fun i ↦ neg_lt_neg (hbr i.rev))
      (fun j ↦ neg_lt_neg (has j.rev)) (fun j ↦ neg_lt_neg (hbs j.rev)) hp hpdeg hq hqdeg
      (fun i t ht he ↦ hproot i.rev t ht (neg_inj.mp he))
      (fun j t ht he ↦ hqroot j.rev t ht (neg_inj.mp he))
  refine ⟨fun i ↦ τ i.rev, fun j ↦ μ j.rev, fun i j hij ↦ hτ (Fin.rev_lt_rev.mpr hij),
    fun i j hij ↦ hμ (Fin.rev_lt_rev.mpr hij), fun i ↦ ?_, hpd, hqd, hps, hqs, hpsimp, hqsimp,
    ?_, ?_⟩
  · simpa [Fin.rev_castSucc, Fin.rev_succ, and_comm] using hord i.rev
  · conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    rw [hproots]
    congr 1
    funext i
    simp
  · conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    rw [hqroots]
    congr 1
    funext i
    simp

/-- **Interlacing transfer** in the reversed crossing direction (issue #2736, Section 1): for
specializations `p = c · F(σ, ·)` and `q = e · G(σ, ·)` whose selected branches all cross the
common slice upwards, the roots are simple and interlace as `μ (i + 1) < τ i < μ i`. -/
theorem selected_branch_crossing_interlace_rev {d : ℕ} {p q : ℝ[X]} {F G : ℝ → ℝ → ℝ}
    {c e σ : ℝ → ℝ} {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hσ : ContinuousOn σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t < r i t ∧ r i t < s i.succ t)
    (hF : ∀ i, ∀ t ∈ Ioo a b, F (r i t) t = 0) (hG : ∀ j, ∀ t ∈ Ioo a b, G (s j t) t = 0)
    (hpF : ∀ t ∈ Ioo a b, p.eval t = c t * F (σ t) t)
    (hqG : ∀ t ∈ Ioo a b, q.eval t = e t * G (σ t) t)
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (har : ∀ i, r i a < σ a) (hbr : ∀ i, σ b < r i b)
    (has : ∀ j, s j a < σ a) (hbs : ∀ j, σ b < s j b) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), StrictAnti τ ∧ StrictAnti μ ∧
      (∀ i, μ i.succ < τ i ∧ τ i < μ i.castSucc) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      HasSimpleRoots p ∧ HasSimpleRoots q ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val :=
  selected_branch_crossing_interlace_of_isRoot_rev hab hr hs hσ hint har hbr has hbs hp hpdeg
    hq hqdeg (fun i t ht he ↦ by rw [IsRoot.def, hpF t ht, he, hF i t ht, mul_zero])
    (fun j t ht he ↦ by rw [IsRoot.def, hqG t ht, he, hG j t ht, mul_zero])

end RealRooted
