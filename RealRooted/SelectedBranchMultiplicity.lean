module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
import all RealRooted.SelectedBranchCrossing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Selected-branch root crossing with multiplicities

This module formalizes the multiplicity extension of the selected-branch crossing theorem of
RealRooted issue #2736 (Section 1); the simple-branch version is
`RealRooted.SelectedBranchCrossing`.

The selected branches `r 0 ≤ r 1 ≤ ⋯ ≤ r (d - 1)` are now only weakly ordered, so several of
them may coincide.  They are the roots of the monic real-rooted selected factor
`H x t = ∏ i, (x - r i t)`, and the specialization is `p t = v t * H (σ t) t` with a bounded
prefactor `v` and a slice `σ`.  If every branch lies above the slice at `a` and below it at `b`,
then each branch meets the slice at exactly one parameter `τ i ∈ (a, b)`, the crossing parameters
are weakly increasing, and `p` has degree `d`, splits, and its roots counted with multiplicity
are the `τ i`.

At a crossing where `k` branches meet the slice, the local estimate
`H (σ t) t = O(|t - t₀|^k)` gives a root of multiplicity at least `k`
(`le_rootMultiplicity_of_abs_eval_le`).  The estimate holds when the slice and the branches are
Lipschitz.  Weak pointwise interlacing of two families with `d` and `d + 1` branches transfers to
weak interlacing `μ i ≤ τ i ≤ μ (i + 1)` of the crossing parameters, i.e. of the roots counted
with multiplicity.

## Main results

* `RealRooted.le_rootMultiplicity_of_abs_eval_le`: `|p t| ≤ M |t - t₀|^k` near `t₀` forces a
  root of multiplicity at least `k` at `t₀`.
* `RealRooted.selected_branch_crossing_mult_of_le`: abstract form, assuming that the root
  multiplicity at each parameter is at least the number of branches meeting the slice there.
* `RealRooted.selected_branch_crossing_mult`: the Lipschitz form with `p = v · H(σ, ·)`.
* `RealRooted.selected_branch_crossing_mult_interlace_of_le`,
  `RealRooted.selected_branch_crossing_mult_interlace`: transfer of weak interlacing.

The issue assumes locally `C^{1,1}` coefficients of `H`; we assume instead that the selected
branches themselves are Lipschitz, which is what the local estimate uses.
-/

public section

open Polynomial Set Filter Topology Finset

noncomputable section

namespace RealRooted

/-- **Multiplicity from a local estimate** (issue #2736, Section 1): if `|p t| ≤ M |t - t₀|^k`
for all `t ≠ t₀` near `t₀`, then `t₀` is a root of the nonzero polynomial `p` of multiplicity at
least `k`. -/
theorem le_rootMultiplicity_of_abs_eval_le {p : ℝ[X]} (hp : p ≠ 0) {t₀ M : ℝ} {k : ℕ}
    (h : ∀ᶠ t in 𝓝[≠] t₀, |p.eval t| ≤ M * |t - t₀| ^ k) : k ≤ p.rootMultiplicity t₀ := by
  by_contra! hlt
  set m := p.rootMultiplicity t₀
  set q := p /ₘ (X - C t₀) ^ m
  have hpq : (X - C t₀) ^ m * q = p := pow_mul_divByMonic_rootMultiplicity_eq p t₀
  have hq0 : q.eval t₀ ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero t₀ hp
  have hlim : Tendsto (fun t ↦ |q.eval t|) (𝓝[≠] t₀) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ abs_nonneg _) ?_
      (g := fun t ↦ M * |t - t₀| ^ (k - m)) ?_
    · filter_upwards [h, self_mem_nhdsWithin] with t ht htne
      have hpos : 0 < |t - t₀| ^ m := pow_pos (abs_pos.mpr (sub_ne_zero.mpr htne)) m
      rw [← hpq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, abs_mul, abs_pow] at ht
      have hk : |t - t₀| ^ k = |t - t₀| ^ m * |t - t₀| ^ (k - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hk] at ht
      refine le_of_mul_le_mul_left ?_ hpos
      linarith
    · have hc : Tendsto (fun t ↦ M * |t - t₀| ^ (k - m)) (𝓝 t₀)
          (𝓝 (M * |t₀ - t₀| ^ (k - m))) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs.pow _))).tendsto t₀
      rw [sub_self, abs_zero, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
  have hcont : Tendsto (fun t ↦ |q.eval t|) (𝓝[≠] t₀) (𝓝 |q.eval t₀|) :=
    (q.continuous.abs.tendsto t₀).mono_left nhdsWithin_le_nhds
  exact hq0 (abs_eq_zero.mp (tendsto_nhds_unique hcont hlim))

/-- **Selected-branch crossing with multiplicities**, abstract form (issue #2736, Section 1).

Continuous, pointwise weakly ordered branches `r i` that all start above the continuous slice
`σ` at `a` and end below it at `b` cross it.  Let `p` be a polynomial of degree at most
`d` whose root multiplicity at each `t ∈ (a, b)` is at least the number of branches meeting the
slice at `t`.  Then each branch crosses exactly once, at weakly increasing parameters
`τ i ∈ (a, b)`, and `p` has degree `d`, splits, and its roots counted with multiplicity are
exactly the `τ i`. -/
theorem selected_branch_crossing_mult_of_le {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t)
    (ha : ∀ i, σ a < r i a) (hb : ∀ i, r i b < σ b) (hdeg : p.natDegree ≤ d)
    (hmult : ∀ t ∈ Ioo a b, #{i | σ t = r i t} ≤ p.rootMultiplicity t) :
    ∃ τ : Fin d → ℝ, Monotone τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ p.roots = Multiset.map τ Finset.univ.val := by
  classical
  have hcross : ∀ i, ∃ t ∈ Ioo a b, r i t - σ t = 0 := fun i ↦
    intermediate_value_Ioo' (f := fun t ↦ r i t - σ t) hab.le ((hr i).sub hσ)
      ⟨sub_neg.mpr (hb i), sub_pos.mpr (ha i)⟩
  choose τ hτI hτ using hcross
  have hτσ : ∀ i, σ (τ i) = r i (τ i) := fun i ↦ by linarith [hτ i]
  set M : Multiset ℝ := Multiset.map τ Finset.univ.val with hM
  have hcountM : ∀ t, M.count t = #{i | τ i = t} := fun t ↦ by
    rw [hM, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ ↦ eq_comm
  have hsub : ∀ t, ({i | τ i = t} : Finset (Fin d)) ⊆ ({i | σ t = r i t} : Finset (Fin d)) := by
    intro t i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi ▸ hτσ i
  have hle : ∀ t, M.count t ≤ p.roots.count t := fun t ↦ by
    rw [hcountM, count_roots]
    by_cases ht : t ∈ Ioo a b
    · exact (Finset.card_le_card (hsub t)).trans (hmult t ht)
    · have : ({i | τ i = t} : Finset (Fin d)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ ht (hi ▸ hτI i)
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
  have hMle : M ≤ p.roots := Multiset.le_iff_count.mpr hle
  have hMcard : Multiset.card M = d := by simp [hM]
  have hdeg_eq : p.natDegree = d :=
    le_antisymm hdeg (hMcard ▸ (Multiset.card_le_card hMle).trans (card_roots' p))
  have hMroots : M = p.roots :=
    Multiset.eq_of_le_of_card_le hMle (by rw [hMcard, ← hdeg_eq]; exact card_roots' p)
  have huniq : ∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i := by
    intro i t ht he
    have htI : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith [ha i]),
        lt_of_le_of_ne ht.2 (by rintro rfl; linarith [hb i])⟩
    by_contra hne
    have hss : ({i | τ i = t} : Finset (Fin d)) ⊂ ({i | σ t = r i t} : Finset (Fin d)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub t, fun heq ↦ hne ?_⟩
      have : i ∈ ({i | σ t = r i t} : Finset (Fin d)) := by simp [he]
      rw [← heq] at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.symm
    have h1 := Finset.card_lt_card hss
    have h2 := hmult t htI
    rw [← count_roots, ← hMroots, hcountM] at h2
    lia
  have hmono : Monotone τ := by
    intro i j hij
    have hs := hord (τ i) (hτI i) hij
    simp only at hs
    rcases (hτσ i ▸ hs).lt_or_eq with hlt | heq
    · exact (lt_of_pos_of_unique_zero (f := fun s ↦ r j s - σ s) ((hr j).sub hσ)
        (by linarith [hb j]) (fun s hs h0 ↦ huniq j s hs (sub_eq_zero.mp h0).symm)
        (Ioo_subset_Icc_self (hτI i)) (by linarith)).le
    · exact (huniq j (τ i) (Ioo_subset_Icc_self (hτI i)) heq).le
  refine ⟨τ, hmono, fun i ↦ ⟨hτI i, hτσ i⟩, huniq, hdeg_eq, ?_, hMroots.symm⟩
  rw [splits_iff_card_roots, ← hMroots, hMcard, hdeg_eq]

/-- **The local estimate** (issue #2736, Section 1).  If the slice and the selected branches are
Lipschitz on `[a, b]` and the prefactor `v` is bounded, then the specialization
`p t = v t * ∏ i, (σ t - r i t)` of the selected factor `H x t = ∏ i, (x - r i t)` satisfies
`p t = O(|t - t₀|^k)` at every `t₀ ∈ (a, b)`, where `k` is the number of branches meeting the
slice at `t₀`.  Hence `t₀` is a root of multiplicity at least `k`. -/
theorem card_le_rootMultiplicity_of_lipschitz {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ v : ℝ → ℝ} {a b B : ℝ} {K L : NNReal}
    (hσ : LipschitzOnWith K σ (Icc a b)) (hr : ∀ i, LipschitzOnWith L (r i) (Icc a b))
    (hv : ∀ t ∈ Ioo a b, |v t| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * ∏ i, (σ t - r i t)) (hp : p ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) : #{i | σ t₀ = r i t₀} ≤ p.rootMultiplicity t₀ := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv t₀ ht₀)
  have hKL : 0 ≤ (K : ℝ) + L := by positivity
  have hbd : ∀ i, ∀ t ∈ Icc a b, |σ t - r i t| ≤ |σ t₀ - r i t₀| + ((K : ℝ) + L) * |t - t₀| := by
    intro i t ht
    have h1 := hσ.dist_le_mul t ht t₀ (Ioo_subset_Icc_self ht₀)
    have h2 := (hr i).dist_le_mul t₀ (Ioo_subset_Icc_self ht₀) t ht
    rw [Real.dist_eq, Real.dist_eq] at h1 h2
    rw [abs_sub_comm t₀ t] at h2
    calc |σ t - r i t| = |(σ t - σ t₀) + (σ t₀ - r i t₀) + (r i t₀ - r i t)| := by ring_nf
      _ ≤ |σ t - σ t₀| + |σ t₀ - r i t₀| + |r i t₀ - r i t| := abs_add_three _ _ _
      _ ≤ _ := by linarith
  set c : Fin d → ℝ := fun i ↦ |σ t₀ - r i t₀| + ((K : ℝ) + L) * (b - a) with hc
  refine le_rootMultiplicity_of_abs_eval_le hp
    (M := B * (((K : ℝ) + L) ^ #{i | σ t₀ = r i t₀} * ∏ i ∈ {i | ¬σ t₀ = r i t₀}, c i)) ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)] with t ht
  have hdist : |t - t₀| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [ht.2, ht₀.1],
    by linarith [ht.1, ht₀.2]⟩
  have hfac : ∀ i, |σ t - r i t| ≤
      if σ t₀ = r i t₀ then ((K : ℝ) + L) * |t - t₀| else c i := by
    intro i
    have h := hbd i t (Ioo_subset_Icc_self ht)
    split_ifs with hi
    · rwa [hi, sub_self, abs_zero, zero_add] at h
    · exact h.trans (by simp only [hc]; linarith [mul_le_mul_of_nonneg_left hdist hKL])
  rw [hpH t ht, abs_mul, Finset.abs_prod]
  calc |v t| * ∏ i, |σ t - r i t|
      ≤ B * ∏ i, (if σ t₀ = r i t₀ then ((K : ℝ) + L) * |t - t₀| else c i) :=
        mul_le_mul (hv t ht) (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hfac i)
          (Finset.prod_nonneg fun i _ ↦ abs_nonneg _) hB
    _ = _ := by
        rw [Finset.prod_ite, Finset.prod_const, mul_pow]
        ring

/-- **Selected-branch crossing with multiplicities** (issue #2736, Section 1).

Let `r 0 ≤ ⋯ ≤ r (d - 1)` be weakly ordered selected branches on `[a, b]`, the roots of the
monic selected factor `H x t = ∏ i, (x - r i t)`, and let `p` be a nonzero polynomial of degree
at most `d` with `p.eval t = v t * H (σ t) t` on `(a, b)`.  Assume that the slice `σ` and the
branches are Lipschitz on `[a, b]` and that `v` is bounded on `(a, b)`.  If every branch lies
above the slice at `a` and below it at `b`, then each branch crosses the slice exactly once, at
weakly increasing parameters `τ i ∈ (a, b)`, and `p` has degree `d`, splits, and its roots
counted with multiplicity are exactly the `τ i`. -/
theorem selected_branch_crossing_mult {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ v : ℝ → ℝ} {a b B : ℝ} {K L : NNReal} (hab : a < b)
    (hr : ∀ i, LipschitzOnWith L (r i) (Icc a b)) (hσ : LipschitzOnWith K σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t)
    (hv : ∀ t ∈ Ioo a b, |v t| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * ∏ i, (σ t - r i t))
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (ha : ∀ i, σ a < r i a) (hb : ∀ i, r i b < σ b) :
    ∃ τ : Fin d → ℝ, Monotone τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ p.roots = Multiset.map τ Finset.univ.val :=
  selected_branch_crossing_mult_of_le hab (fun i ↦ (hr i).continuousOn) hσ.continuousOn hord ha
    hb hdeg fun _ ht ↦ card_le_rootMultiplicity_of_lipschitz hσ hr hv hpH hp ht

/-- **Weak interlacing transfer with multiplicities**, abstract form (issue #2736, Section 1).

Two families of selected branches, `r` with `d` and `s` with `d + 1` branches, weakly interlace
pointwise on `(a, b)`, use the same continuous slice `σ`, and all cross it downwards.  If the
polynomials `p` and `q` of degrees at most `d` and `d + 1` have root multiplicity at least the
number of branches meeting the slice, then both have exactly the predicted degrees and split,
and their roots `τ` and `μ`, counted with multiplicity, weakly interlace:
`μ i ≤ τ i ≤ μ (i + 1)`. -/
theorem selected_branch_crossing_mult_interlace_of_le {d : ℕ} {p q : ℝ[X]}
    {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hσ : ContinuousOn σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t ≤ r i t ∧ r i t ≤ s i.succ t)
    (har : ∀ i, σ a < r i a) (hbr : ∀ i, r i b < σ b)
    (has : ∀ j, σ a < s j a) (hbs : ∀ j, s j b < σ b)
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d + 1)
    (hpmult : ∀ t ∈ Ioo a b, #{i | σ t = r i t} ≤ p.rootMultiplicity t)
    (hqmult : ∀ t ∈ Ioo a b, #{j | σ t = s j t} ≤ q.rootMultiplicity t) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), Monotone τ ∧ Monotone μ ∧
      (∀ i, μ i.castSucc ≤ τ i ∧ τ i ≤ μ i.succ) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val := by
  have hsord : ∀ t ∈ Ioo a b, Monotone fun j ↦ s j t := fun t ht ↦
    Fin.monotone_iff_le_succ.mpr fun i ↦ (hint t ht i).1.trans (hint t ht i).2
  have hrord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t := by
    intro t ht i j hij
    rcases hij.lt_or_eq with h | rfl
    · calc r i t ≤ s i.succ t := (hint t ht i).2
        _ ≤ s j.castSucc t := hsord t ht (Fin.succ_le_castSucc_iff.mpr h)
        _ ≤ r j t := (hint t ht j).1
    · exact le_rfl
  obtain ⟨τ, hτmono, hτ, -, hpd, hps, hproots⟩ :=
    selected_branch_crossing_mult_of_le hab hr hσ hrord har hbr hpdeg hpmult
  obtain ⟨μ, hμmono, -, hμuniq, hqd, hqs, hqroots⟩ :=
    selected_branch_crossing_mult_of_le hab hs hσ hsord has hbs hqdeg hqmult
  refine ⟨τ, μ, hτmono, hμmono, fun i ↦ ⟨?_, ?_⟩, hpd, hqd, hps, hqs, hproots, hqroots⟩
  · have hle : s i.castSucc (τ i) ≤ σ (τ i) := (hτ i).2 ▸ (hint _ (hτ i).1 i).1
    rcases hle.lt_or_eq with hlt | heq
    · exact (lt_of_neg_of_unique_zero (f := fun u ↦ s i.castSucc u - σ u) ((hs _).sub hσ)
        (sub_pos.mpr (has _)) (fun u hu h0 ↦ hμuniq _ u hu (sub_eq_zero.mp h0).symm)
        (Ioo_subset_Icc_self (hτ i).1) (sub_neg.mpr hlt)).le
    · exact (hμuniq _ _ (Ioo_subset_Icc_self (hτ i).1) heq.symm).ge
  · have hle : σ (τ i) ≤ s i.succ (τ i) := (hτ i).2 ▸ (hint _ (hτ i).1 i).2
    rcases hle.lt_or_eq with hlt | heq
    · exact (lt_of_pos_of_unique_zero (f := fun u ↦ s i.succ u - σ u) ((hs _).sub hσ)
        (sub_neg.mpr (hbs _)) (fun u hu h0 ↦ hμuniq _ u hu (sub_eq_zero.mp h0).symm)
        (Ioo_subset_Icc_self (hτ i).1) (sub_pos.mpr hlt)).le
    · exact (hμuniq _ _ (Ioo_subset_Icc_self (hτ i).1) heq).le

/-- **Weak interlacing transfer with multiplicities** (issue #2736, Section 1).

For selected factors `∏ i, (x - r i t)` and `∏ j, (x - s j t)` with `d` and `d + 1` weakly
interlacing Lipschitz branches, specialized along the same Lipschitz slice with the same
(downward) crossing direction and bounded prefactors, the specializations `p` and `q` have
degrees `d` and `d + 1`, split, and their roots counted with multiplicity weakly interlace:
`μ i ≤ τ i ≤ μ (i + 1)`. -/
theorem selected_branch_crossing_mult_interlace {d : ℕ} {p q : ℝ[X]}
    {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ v e : ℝ → ℝ} {a b B : ℝ}
    {K L : NNReal} (hab : a < b)
    (hr : ∀ i, LipschitzOnWith L (r i) (Icc a b)) (hs : ∀ j, LipschitzOnWith L (s j) (Icc a b))
    (hσ : LipschitzOnWith K σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t ≤ r i t ∧ r i t ≤ s i.succ t)
    (hv : ∀ t ∈ Ioo a b, |v t| ≤ B) (he : ∀ t ∈ Ioo a b, |e t| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * ∏ i, (σ t - r i t))
    (hqG : ∀ t ∈ Ioo a b, q.eval t = e t * ∏ j, (σ t - s j t))
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (har : ∀ i, σ a < r i a) (hbr : ∀ i, r i b < σ b)
    (has : ∀ j, σ a < s j a) (hbs : ∀ j, s j b < σ b) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), Monotone τ ∧ Monotone μ ∧
      (∀ i, μ i.castSucc ≤ τ i ∧ τ i ≤ μ i.succ) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val :=
  selected_branch_crossing_mult_interlace_of_le hab (fun i ↦ (hr i).continuousOn)
    (fun j ↦ (hs j).continuousOn) hσ.continuousOn hint har hbr has hbs hpdeg hqdeg
    (fun _ ht ↦ card_le_rootMultiplicity_of_lipschitz hσ hr hv hpH hp ht)
    (fun _ ht ↦ card_le_rootMultiplicity_of_lipschitz hσ hs he hqG hq ht)

end RealRooted
