module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
import RealRooted.SelectedBranchMultiplicity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colliding selected branches: reversed direction and `C^{1,1}` selected factors

This module completes the multiplicity version of the selected-branch crossing theorem of
RealRooted issue #2736 (Section 1), building on `RealRooted.SelectedBranchMultiplicity`.

First, it adds the reversed crossing direction (branches below the slice at `a` and above it at
`b`) of the multiplicity crossing and weak interlacing theorems; the crossing parameters are then
weakly decreasing.

Second, it proves the theorem in the issue's original form.  The selected factor is a monic
real-rooted family `H t = ∏ i, (X - C (r i t))` with continuous roots and locally `C^{1,1}`
coefficients, the slice is locally Lipschitz, and the prefactor in `p t = v t * H t (σ t)` is
locally bounded.  The key step is that every root of such a family satisfies a Lipschitz
estimate `|r i t - r i t₀| ≤ L |t - t₀|` at each point `t₀`, even where roots collide.  Let
`Q` be the monic polynomial whose roots are the distinct values `r i t₀`.  The nonnegative
function `Φ t = ∑ i, Q (r i t) ^ 2` is a polynomial in the coefficients of `H t` (Newton's
identities), so it has a second-order Taylor bound at `t₀`, and it vanishes at `t₀`.  Hence
`Φ t = O((t - t₀) ^ 2)`, and since each `r i t₀` is a simple root of `Q`, the estimate follows.
No local factorization of `H` (implicit function theorem) is needed.

## Main results

* `RealRooted.selected_branch_crossing_mult_of_le_rev`,
  `RealRooted.selected_branch_crossing_mult_rev`: crossing with multiplicities, reversed.
* `RealRooted.selected_branch_crossing_mult_interlace_of_le_rev`,
  `RealRooted.selected_branch_crossing_mult_interlace_rev`: weak interlacing, reversed.
* `RealRooted.exists_abs_sub_le_of_coeff_C11`: roots of a real-rooted family with `C^{1,1}`
  coefficients are Lipschitz at every point.
* `RealRooted.card_le_rootMultiplicity_of_lipschitzAt`: the pointwise local estimate
  `H (σ t) t = O(|t - t₀| ^ k)`, giving multiplicity at least `k`.
* `RealRooted.selected_branch_crossing_mult_of_C11` (and `_rev_of_C11`): the multiplicity
  crossing theorem in the issue's form.
* `RealRooted.selected_branch_crossing_mult_interlace_of_C11` (and `_rev_of_C11`): weak
  interlacing transfer in the issue's form.
-/

public section

open Polynomial Set Filter Topology Finset

noncomputable section

namespace RealRooted

/-- Reindexing the branches by `Fin.rev` and negating does not change the number of branches
meeting the slice. -/
private lemma card_neg_rev_eq {d : ℕ} (r : Fin d → ℝ → ℝ) (σ : ℝ → ℝ) (t : ℝ) :
    #{i | -σ t = -r (Fin.rev i) t} = #{i | σ t = r i t} :=
  Finset.card_nbij' Fin.rev Fin.rev (fun i hi ↦ by simpa using hi)
    (fun i hi ↦ by simpa using hi) (fun i _ ↦ Fin.rev_rev i) (fun i _ ↦ Fin.rev_rev i)

/-- Reindexing the crossing parameters by `Fin.rev` does not change the multiset of values. -/
private lemma map_rev_univ_val {d : ℕ} (τ : Fin d → ℝ) :
    Multiset.map (fun i ↦ τ (Fin.rev i)) Finset.univ.val = Multiset.map τ Finset.univ.val := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  rfl

/-- **Selected-branch crossing with multiplicities**, reversed direction, abstract form
(issue #2736, Section 1): branches below the slice at `a` and above it at `b`.  The crossing
parameters are then weakly decreasing in the branch index. -/
theorem selected_branch_crossing_mult_of_le_rev {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t)
    (ha : ∀ i, r i a < σ a) (hb : ∀ i, σ b < r i b) (hdeg : p.natDegree ≤ d)
    (hmult : ∀ t ∈ Ioo a b, #{i | σ t = r i t} ≤ p.rootMultiplicity t) :
    ∃ τ : Fin d → ℝ, Antitone τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ p.roots = Multiset.map τ Finset.univ.val := by
  obtain ⟨τ, hmono, hτ, huniq, hdeg_eq, hsplit, hroots⟩ :=
    selected_branch_crossing_mult_of_le (r := fun i t ↦ -r i.rev t) (σ := fun t ↦ -σ t) hab
      (fun i ↦ (hr i.rev).neg) hσ.neg
      (fun t ht i j hij ↦ neg_le_neg (hord t ht (Fin.rev_le_rev.mpr hij)))
      (fun i ↦ neg_lt_neg (ha i.rev)) (fun i ↦ neg_lt_neg (hb i.rev)) hdeg
      (fun t ht ↦ (card_neg_rev_eq r σ t).le.trans (hmult t ht))
  refine ⟨fun i ↦ τ i.rev, fun i j hij ↦ hmono (Fin.rev_le_rev.mpr hij), fun i ↦ ?_,
    fun i t ht he ↦ huniq i.rev t ht (by simp [he]), hdeg_eq, hsplit, ?_⟩
  · obtain ⟨hI, he⟩ := hτ i.rev
    exact ⟨hI, by simpa using he⟩
  · rw [hroots, map_rev_univ_val]

/-- **Selected-branch crossing with multiplicities**, reversed direction (issue #2736,
Section 1): the Lipschitz form of `selected_branch_crossing_mult` for branches below the slice
at `a` and above it at `b`.  The crossing parameters are weakly decreasing. -/
theorem selected_branch_crossing_mult_rev {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ v : ℝ → ℝ} {a b B : ℝ} {K L : NNReal} (hab : a < b)
    (hr : ∀ i, LipschitzOnWith L (r i) (Icc a b)) (hσ : LipschitzOnWith K σ (Icc a b))
    (hord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t)
    (hv : ∀ t ∈ Ioo a b, |v t| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * ∏ i, (σ t - r i t))
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (ha : ∀ i, r i a < σ a) (hb : ∀ i, σ b < r i b) :
    ∃ τ : Fin d → ℝ, Antitone τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ p.roots = Multiset.map τ Finset.univ.val :=
  selected_branch_crossing_mult_of_le_rev hab (fun i ↦ (hr i).continuousOn) hσ.continuousOn
    hord ha hb hdeg fun _ ht ↦ card_le_rootMultiplicity_of_lipschitz hσ hr hv hpH hp ht

/-- **Weak interlacing transfer with multiplicities**, reversed direction, abstract form
(issue #2736, Section 1): all branches cross the common slice upwards.  The crossing
parameters are then weakly decreasing and interlace as `μ (i + 1) ≤ τ i ≤ μ i`. -/
theorem selected_branch_crossing_mult_interlace_of_le_rev {d : ℕ} {p q : ℝ[X]}
    {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hσ : ContinuousOn σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t ≤ r i t ∧ r i t ≤ s i.succ t)
    (har : ∀ i, r i a < σ a) (hbr : ∀ i, σ b < r i b)
    (has : ∀ j, s j a < σ a) (hbs : ∀ j, σ b < s j b)
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d + 1)
    (hpmult : ∀ t ∈ Ioo a b, #{i | σ t = r i t} ≤ p.rootMultiplicity t)
    (hqmult : ∀ t ∈ Ioo a b, #{j | σ t = s j t} ≤ q.rootMultiplicity t) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), Antitone τ ∧ Antitone μ ∧
      (∀ i, μ i.succ ≤ τ i ∧ τ i ≤ μ i.castSucc) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val := by
  obtain ⟨τ, μ, hτ, hμ, hord, hpd, hqd, hps, hqs, hproots, hqroots⟩ :=
    selected_branch_crossing_mult_interlace_of_le (r := fun i t ↦ -r i.rev t)
      (s := fun j t ↦ -s j.rev t) (σ := fun t ↦ -σ t) hab (fun i ↦ (hr i.rev).neg)
      (fun j ↦ (hs j.rev).neg) hσ.neg
      (fun t ht i ↦ by
        simp only [Fin.rev_castSucc, Fin.rev_succ, neg_le_neg_iff]
        exact ⟨(hint t ht i.rev).2, (hint t ht i.rev).1⟩)
      (fun i ↦ neg_lt_neg (har i.rev)) (fun i ↦ neg_lt_neg (hbr i.rev))
      (fun j ↦ neg_lt_neg (has j.rev)) (fun j ↦ neg_lt_neg (hbs j.rev)) hpdeg hqdeg
      (fun t ht ↦ (card_neg_rev_eq r σ t).le.trans (hpmult t ht))
      (fun t ht ↦ (card_neg_rev_eq s σ t).le.trans (hqmult t ht))
  refine ⟨fun i ↦ τ i.rev, fun j ↦ μ j.rev, fun i j hij ↦ hτ (Fin.rev_le_rev.mpr hij),
    fun i j hij ↦ hμ (Fin.rev_le_rev.mpr hij), fun i ↦ ?_, hpd, hqd, hps, hqs, ?_, ?_⟩
  · simpa [Fin.rev_castSucc, Fin.rev_succ, and_comm] using hord i.rev
  · rw [hproots, map_rev_univ_val]
  · rw [hqroots, map_rev_univ_val]

/-- **Weak interlacing transfer with multiplicities**, reversed direction (issue #2736,
Section 1): the Lipschitz form of `selected_branch_crossing_mult_interlace` when all branches
cross the common slice upwards.  The roots, counted with multiplicity, interlace as
`μ (i + 1) ≤ τ i ≤ μ i`. -/
theorem selected_branch_crossing_mult_interlace_rev {d : ℕ} {p q : ℝ[X]}
    {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ v e : ℝ → ℝ} {a b B : ℝ}
    {K L : NNReal} (hab : a < b)
    (hr : ∀ i, LipschitzOnWith L (r i) (Icc a b)) (hs : ∀ j, LipschitzOnWith L (s j) (Icc a b))
    (hσ : LipschitzOnWith K σ (Icc a b))
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t ≤ r i t ∧ r i t ≤ s i.succ t)
    (hv : ∀ t ∈ Ioo a b, |v t| ≤ B) (he : ∀ t ∈ Ioo a b, |e t| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * ∏ i, (σ t - r i t))
    (hqG : ∀ t ∈ Ioo a b, q.eval t = e t * ∏ j, (σ t - s j t))
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (har : ∀ i, r i a < σ a) (hbr : ∀ i, σ b < r i b)
    (has : ∀ j, s j a < σ a) (hbs : ∀ j, σ b < s j b) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), Antitone τ ∧ Antitone μ ∧
      (∀ i, μ i.succ ≤ τ i ∧ τ i ≤ μ i.castSucc) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val :=
  selected_branch_crossing_mult_interlace_of_le_rev hab (fun i ↦ (hr i).continuousOn)
    (fun j ↦ (hs j).continuousOn) hσ.continuousOn hint har hbr has hbs hpdeg hqdeg
    (fun _ ht ↦ card_le_rootMultiplicity_of_lipschitz hσ hr hv hpH hp ht)
    (fun _ ht ↦ card_le_rootMultiplicity_of_lipschitz hσ hs he hqG hq ht)

/-! ### Locally `C^{1,1}` selected factors -/

/-- Second-order Taylor bound at `t₀`: `f t = a + b (t - t₀) + O((t - t₀) ^ 2)` near `t₀`. -/
private def IsTaylor2 (t₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b M : ℝ, ∀ᶠ t in 𝓝 t₀, |f t - a - b * (t - t₀)| ≤ M * (t - t₀) ^ 2

private lemma IsTaylor2.congr {t₀ : ℝ} {f g : ℝ → ℝ} (hf : IsTaylor2 t₀ f)
    (h : ∀ᶠ t in 𝓝 t₀, f t = g t) : IsTaylor2 t₀ g := by
  obtain ⟨a, b, M, hM⟩ := hf
  exact ⟨a, b, M, by filter_upwards [hM, h] with t ht hfg; rwa [← hfg]⟩

private lemma isTaylor2_const (t₀ c : ℝ) : IsTaylor2 t₀ fun _ ↦ c :=
  ⟨c, 0, 0, Eventually.of_forall fun t ↦ by simp⟩

private lemma IsTaylor2.add {t₀ : ℝ} {f g : ℝ → ℝ} (hf : IsTaylor2 t₀ f)
    (hg : IsTaylor2 t₀ g) : IsTaylor2 t₀ fun t ↦ f t + g t := by
  obtain ⟨a, b, M, hM⟩ := hf
  obtain ⟨a', b', M', hM'⟩ := hg
  refine ⟨a + a', b + b', M + M', ?_⟩
  filter_upwards [hM, hM'] with t h h'
  calc |f t + g t - (a + a') - (b + b') * (t - t₀)|
      = |(f t - a - b * (t - t₀)) + (g t - a' - b' * (t - t₀))| := by ring_nf
    _ ≤ |f t - a - b * (t - t₀)| + |g t - a' - b' * (t - t₀)| := abs_add_le _ _
    _ ≤ (M + M') * (t - t₀) ^ 2 := by rw [add_mul]; exact add_le_add h h'

private lemma IsTaylor2.mul {t₀ : ℝ} {f g : ℝ → ℝ} (hf : IsTaylor2 t₀ f)
    (hg : IsTaylor2 t₀ g) : IsTaylor2 t₀ fun t ↦ f t * g t := by
  obtain ⟨a, b, M, hM⟩ := hf
  obtain ⟨a', b', M', hM'⟩ := hg
  refine ⟨a * a', a * b' + a' * b,
    |b * b'| + (|a| + |b|) * |M'| + (|a'| + |b'|) * |M| + |M| * |M'|, ?_⟩
  filter_upwards [hM, hM', Metric.ball_mem_nhds t₀ one_pos] with t h h' ht
  set u := t - t₀ with hu_def
  set R := f t - a - b * u with hR
  set R' := g t - a' - b' * u with hR'
  have hu : |u| ≤ 1 := by
    have h'' : dist t t₀ < 1 := ht
    rw [Real.dist_eq] at h''
    exact h''.le
  have hu2 : u ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg u) hu
  have hR1 : |R| ≤ |M| * u ^ 2 := h.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg u))
  have hR1' : |R'| ≤ |M'| * u ^ 2 :=
    h'.trans (mul_le_mul_of_nonneg_right (le_abs_self M') (sq_nonneg u))
  have hlin : ∀ c e : ℝ, |c + e * u| ≤ |c| + |e| := fun c e ↦ by
    calc |c + e * u| ≤ |c| + |e| * |u| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |c| + |e| := by
        have := mul_le_mul_of_nonneg_left hu (abs_nonneg e)
        linarith
  have key : f t * g t - a * a' - (a * b' + a' * b) * u =
      b * b' * u ^ 2 + (a + b * u) * R' + (a' + b' * u) * R + R * R' := by
    simp only [hR, hR']
    ring
  have e1 : |b * b' * u ^ 2| ≤ |b * b'| * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
  have e2 : |(a + b * u) * R'| ≤ (|a| + |b|) * |M'| * u ^ 2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hlin a b) hR1' (abs_nonneg _) (by positivity)
  have e3 : |(a' + b' * u) * R| ≤ (|a'| + |b'|) * |M| * u ^ 2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hlin a' b') hR1 (abs_nonneg _) (by positivity)
  have e4 : |R * R'| ≤ |M| * |M'| * u ^ 2 := by
    rw [abs_mul, mul_assoc]
    have hR2 : |R| ≤ |M| := hR1.trans (by
      have := mul_le_mul_of_nonneg_left hu2 (abs_nonneg M)
      linarith)
    exact mul_le_mul hR2 hR1' (abs_nonneg _) (abs_nonneg _)
  rw [key]
  calc |b * b' * u ^ 2 + (a + b * u) * R' + (a' + b' * u) * R + R * R'|
      ≤ |b * b' * u ^ 2| + |(a + b * u) * R'| + |(a' + b' * u) * R| + |R * R'| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        exact abs_add_le _ _
    _ ≤ |b * b'| * u ^ 2 + (|a| + |b|) * |M'| * u ^ 2 + (|a'| + |b'|) * |M| * u ^ 2 +
        |M| * |M'| * u ^ 2 := add_le_add (add_le_add (add_le_add e1 e2) e3) e4
    _ = _ := by ring

private lemma IsTaylor2.sub {t₀ : ℝ} {f g : ℝ → ℝ} (hf : IsTaylor2 t₀ f)
    (hg : IsTaylor2 t₀ g) : IsTaylor2 t₀ fun t ↦ f t - g t :=
  (hf.add ((isTaylor2_const t₀ (-1)).mul hg)).congr
    (Eventually.of_forall fun t ↦ by ring)

private lemma IsTaylor2.sum {t₀ : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsTaylor2 t₀ (f i)) : IsTaylor2 t₀ fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTaylor2_const t₀ 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- A function with a Lipschitz derivative near `t₀` has a second-order Taylor bound there. -/
private lemma isTaylor2_of_hasDerivAt {f f' : ℝ → ℝ} {t₀ : ℝ} {K : NNReal} {U : Set ℝ}
    (hU : U ∈ 𝓝 t₀) (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (f' t) t)
    (hK : LipschitzOnWith K f' U) : IsTaylor2 t₀ f := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hf)
  refine ⟨f t₀, f' t₀, K, ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  set ρ := dist t t₀ with hρ
  have hmem : ∀ x ∈ Metric.closedBall t₀ ρ, x ∈ U ∩ {t | HasDerivAt f (f' t) t} :=
    fun x hx ↦ hball (Metric.closedBall_subset_ball ht hx)
  have hderiv : ∀ x ∈ Metric.closedBall t₀ ρ, HasDerivWithinAt (fun s ↦ f s - f' t₀ * s)
      (f' x - f' t₀) (Metric.closedBall t₀ ρ) x := fun x hx ↦ by
    have h := (hmem x hx).2.sub ((hasDerivAt_id x).const_mul (f' t₀))
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ x ∈ Metric.closedBall t₀ ρ, ‖f' x - f' t₀‖ ≤ K * ρ := fun x hx ↦ by
    have h := hK.dist_le_mul x (hmem x hx).1 t₀ (mem_of_mem_nhds hU)
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) K.2)
  have h := (convex_closedBall t₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl)
  have hρa : |t - t₀| = ρ := by rw [hρ, Real.dist_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hρa] at h
  have hρ2 : ρ * ρ = (t - t₀) ^ 2 := by rw [hρ, Real.dist_eq, ← sq, sq_abs]
  calc |f t - f t₀ - f' t₀ * (t - t₀)| = |f t - f' t₀ * t - (f t₀ - f' t₀ * t₀)| := by ring_nf
    _ ≤ K * ρ * ρ := h
    _ = K * (t - t₀) ^ 2 := by rw [mul_assoc, hρ2]

/-- A nonnegative function vanishing at `t₀` with a second-order Taylor bound is `O((t - t₀)²)`. -/
private lemma IsTaylor2.eventually_le_sq {f : ℝ → ℝ} {t₀ : ℝ} (hf : IsTaylor2 t₀ f)
    (h0 : ∀ t, 0 ≤ f t) (ht₀ : f t₀ = 0) : ∃ M, ∀ᶠ t in 𝓝 t₀, f t ≤ M * (t - t₀) ^ 2 := by
  obtain ⟨a, b, M, hM⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hM
  have ha : a = 0 := by
    have h := hball (Metric.mem_ball_self hε)
    simp only [ht₀, sub_self, mul_zero, sub_zero, zero_sub, abs_neg, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact abs_nonpos_iff.mp h
  refine ⟨2 * M, Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun t ht ↦ ?_⟩⟩
  have h1 := hball ht
  have e : 2 * t₀ - t - t₀ = -(t - t₀) := by ring
  have h2 := hball (y := 2 * t₀ - t) (by rwa [Real.dist_eq, e, abs_neg, ← Real.dist_eq])
  rw [e, neg_sq, ha] at h2
  rw [ha] at h1
  have h3 := h0 (2 * t₀ - t)
  rw [abs_le] at h1 h2
  nlinarith [h1.2, h2.2]

/-- Newton's identities, evaluated at a real vector. -/
private lemma sum_pow_eq_newton {d : ℕ} (x : Fin d → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ i, x i ^ k = (-1) ^ (k + 1) * k * (univ.val.map x).esymm k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1) ^ a.1 * (univ.val.map x).esymm a.1 * ∑ i, x i ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval x)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin d) ℝ k hk)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  exact h

/-- Vieta's formula for a product of linear factors indexed by `Fin d`. -/
private lemma esymm_eq_coeff_prod {d : ℕ} (x : Fin d → ℝ) {n : ℕ} (hn : n ≤ d) :
    (univ.val.map x).esymm n = (-1) ^ n * (∏ i, (X - C (x i))).coeff (d - n) := by
  have h := Multiset.prod_X_sub_C_coeff (univ.val.map x) (k := d - n) (by simp)
  have hprod : ∏ i, (X - C (x i)) = ((univ.val.map x).map fun t ↦ X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [hprod, h]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub_self hn]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Power sums of the roots inherit second-order Taylor bounds from the coefficients. -/
private lemma isTaylor2_sum_pow {d : ℕ} {H : ℝ → ℝ[X]} {r : Fin d → ℝ → ℝ} {t₀ : ℝ}
    (hH : ∀ᶠ t in 𝓝 t₀, H t = ∏ i, (X - C (r i t)))
    (hc : ∀ j, IsTaylor2 t₀ fun t ↦ (H t).coeff j) (m : ℕ) :
    IsTaylor2 t₀ fun t ↦ ∑ i, r i t ^ m := by
  have he : ∀ n, IsTaylor2 t₀ fun t ↦ (univ.val.map fun i ↦ r i t).esymm n := by
    intro n
    by_cases hn : n ≤ d
    · refine ((isTaylor2_const t₀ ((-1) ^ n)).mul (hc (d - n))).congr ?_
      filter_upwards [hH] with t ht
      rw [esymm_eq_coeff_prod _ hn, ht]
    · refine (isTaylor2_const t₀ 0).congr (Eventually.of_forall fun t ↦ ?_)
      rw [Multiset.esymm_of_card_lt (by simp only [Multiset.card_map, Finset.card_val,
        Finset.card_univ, Fintype.card_fin]; lia)]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using isTaylor2_const t₀ (d : ℝ)
    · refine (((isTaylor2_const t₀ ((-1) ^ (m + 1) * m)).mul (he m)).sub
        (IsTaylor2.sum {a ∈ antidiagonal m | a.1 ∈ Set.Ioo 0 m} fun (a : ℕ × ℕ) ha ↦
          ((isTaylor2_const t₀ ((-1) ^ a.1)).mul (he a.1)).mul (ih a.2 ?_))).congr
        (Eventually.of_forall fun t ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
        lia
      · exact (sum_pow_eq_newton (fun i ↦ r i t) hm).symm

/-- Sums of a fixed polynomial over the roots inherit second-order Taylor bounds. -/
private lemma isTaylor2_sum_eval {d : ℕ} {H : ℝ → ℝ[X]} {r : Fin d → ℝ → ℝ} {t₀ : ℝ}
    (hH : ∀ᶠ t in 𝓝 t₀, H t = ∏ i, (X - C (r i t)))
    (hc : ∀ j, IsTaylor2 t₀ fun t ↦ (H t).coeff j) (P : ℝ[X]) :
    IsTaylor2 t₀ fun t ↦ ∑ i, P.eval (r i t) := by
  refine (IsTaylor2.sum (range (P.natDegree + 1)) fun m _ ↦
    (isTaylor2_const t₀ (P.coeff m)).mul (isTaylor2_sum_pow hH hc m)).congr
    (Eventually.of_forall fun t ↦ ?_)
  simp only [eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_comm

/-- The roots of a monic real-rooted family whose coefficients have second-order Taylor bounds
at `t₀` satisfy a Lipschitz estimate at `t₀`. -/
private lemma branch_lipschitzAt_of_isTaylor2 {d : ℕ} {H : ℝ → ℝ[X]} {r : Fin d → ℝ → ℝ}
    {t₀ : ℝ} (hr : ∀ i, ContinuousAt (r i) t₀)
    (hH : ∀ᶠ t in 𝓝 t₀, H t = ∏ i, (X - C (r i t)))
    (hc : ∀ j, IsTaylor2 t₀ fun t ↦ (H t).coeff j) :
    ∃ L, ∀ᶠ t in 𝓝 t₀, ∀ i, |r i t - r i t₀| ≤ L * |t - t₀| := by
  classical
  set S : Finset ℝ := univ.image fun i ↦ r i t₀ with hS
  set Q : ℝ[X] := ∏ x ∈ S, (X - C x) with hQ
  have hQroot : ∀ i, Q.eval (r i t₀) = 0 := fun i ↦ by
    rw [hQ, eval_prod]
    exact Finset.prod_eq_zero (mem_image_of_mem _ (mem_univ i)) (by simp)
  obtain ⟨M, hM⟩ := (isTaylor2_sum_eval hH hc (Q ^ 2)).eventually_le_sq
    (fun t ↦ Finset.sum_nonneg fun i _ ↦ by rw [eval_pow]; positivity)
    (Finset.sum_eq_zero fun i _ ↦ by rw [eval_pow, hQroot, zero_pow two_ne_zero])
  have hi : ∀ i, ∃ L, ∀ᶠ t in 𝓝 t₀, |r i t - r i t₀| ≤ L * |t - t₀| := by
    intro i
    set x₀ := r i t₀ with hx₀_def
    have hx₀ : x₀ ∈ S := mem_image_of_mem _ (mem_univ i)
    set Q₁ : ℝ[X] := ∏ x ∈ S.erase x₀, (X - C x) with hQ₁_def
    have hQQ₁ : Q = (X - C x₀) * Q₁ := (Finset.mul_prod_erase S _ hx₀).symm
    have hQ₁ : Q₁.eval x₀ ≠ 0 := by
      rw [hQ₁_def, eval_prod, Finset.prod_ne_zero_iff]
      intro x hx
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact (Finset.ne_of_mem_erase hx).symm
    set c := |Q₁.eval x₀| / 2 with hc_def
    have hc0 : 0 < c := by
      have := abs_pos.mpr hQ₁
      positivity
    have hcont : ContinuousAt (fun t ↦ |Q₁.eval (r i t)|) t₀ :=
      continuous_abs.continuousAt.comp (Q₁.continuous.continuousAt.comp (hr i))
    have hev : ∀ᶠ t in 𝓝 t₀, c < |Q₁.eval (r i t)| :=
      hcont.eventually (lt_mem_nhds (by rw [hc_def]; linarith))
    set A := max M 0 / c ^ 2 with hA_def
    have hA0 : 0 ≤ A := by positivity
    refine ⟨A + 1, ?_⟩
    filter_upwards [hM, hev] with t ht hct
    have h1 : Q.eval (r i t) ^ 2 ≤ ∑ j, (Q ^ 2).eval (r j t) := by
      rw [← eval_pow]
      exact Finset.single_le_sum (f := fun j ↦ (Q ^ 2).eval (r j t))
        (fun j _ ↦ by rw [eval_pow]; positivity) (mem_univ i)
    have h2 : Q.eval (r i t) = (r i t - x₀) * Q₁.eval (r i t) := by
      rw [hQQ₁, eval_mul]
      simp
    have hyc : |r i t - x₀| * c ≤ |Q.eval (r i t)| := by
      rw [h2, abs_mul]
      exact mul_le_mul_of_nonneg_left hct.le (abs_nonneg _)
    have hsq : (|r i t - x₀| * c) ^ 2 ≤ max M 0 * (t - t₀) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hyc 2).trans ?_
      rw [sq_abs]
      exact h1.trans (ht.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    have hy2 : (r i t - x₀) ^ 2 ≤ A * (t - t₀) ^ 2 := by
      rw [hA_def, div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← sq_abs (r i t - x₀),
        ← mul_pow]
      exact hsq
    have hAL : A ≤ (A + 1) ^ 2 := by nlinarith
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (abs_nonneg _))
    rw [mul_pow, sq_abs]
    exact hy2.trans (mul_le_mul_of_nonneg_right hAL (sq_nonneg _))
  choose Lf hLf using hi
  refine ⟨∑ j, |Lf j|, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hLf] with t ht i
  exact (ht i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |Lf j|) (fun j _ ↦ abs_nonneg _) (mem_univ i)))
    (abs_nonneg _))

/-- **Roots of a `C^{1,1}` real-rooted family are Lipschitz at each point** (issue #2736,
Section 1).  Let `H t = ∏ i, (X - C (r i t))` near `t₀` be a monic real-rooted family whose
roots `r i` are continuous at `t₀` and whose coefficients are differentiable near `t₀` with a
Lipschitz derivative.  Then every root satisfies `|r i t - r i t₀| ≤ L |t - t₀|` near `t₀`, even
where several roots collide.

The proof uses the nonnegative function `Φ t = ∑ i, Q (r i t) ^ 2`, where `Q` is the monic
polynomial whose roots are the distinct roots at `t₀`.  It is a polynomial in the coefficients
of `H t` (Newton's identities), so it has a second-order Taylor bound at `t₀`; since it is
nonnegative and vanishes at `t₀`, it is `O((t - t₀) ^ 2)`. -/
theorem exists_abs_sub_le_of_coeff_C11 {d : ℕ} {H : ℝ → ℝ[X]} {r : Fin d → ℝ → ℝ}
    {t₀ : ℝ} (hr : ∀ i, ContinuousAt (r i) t₀)
    (hH : ∀ᶠ t in 𝓝 t₀, H t = ∏ i, (X - C (r i t)))
    (hc : ∀ j, ∃ c' : ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s ↦ (H s).coeff j) (c' t) t) ∧
      ∃ K, ∃ U ∈ 𝓝 t₀, LipschitzOnWith K c' U) :
    ∃ L, ∀ᶠ t in 𝓝 t₀, ∀ i, |r i t - r i t₀| ≤ L * |t - t₀| := by
  refine branch_lipschitzAt_of_isTaylor2 hr hH fun j ↦ ?_
  obtain ⟨c', hder, K, U, hU, hK⟩ := hc j
  exact isTaylor2_of_hasDerivAt hU hder hK

/-- **The local estimate at a collision** (issue #2736, Section 1), pointwise form.  If the slice
and the branches satisfy Lipschitz estimates at `t₀`, the prefactor is bounded near `t₀`, and
`p t = v t * ∏ i, (σ t - r i t)` near `t₀`, then `t₀` is a root of `p` of multiplicity at least
the number of branches meeting the slice at `t₀`. -/
theorem card_le_rootMultiplicity_of_lipschitzAt {d : ℕ} {p : ℝ[X]} {r : Fin d → ℝ → ℝ}
    {σ v : ℝ → ℝ} {t₀ B K L : ℝ} (hp : p ≠ 0)
    (hσ : ∀ᶠ t in 𝓝 t₀, |σ t - σ t₀| ≤ K * |t - t₀|)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ i, |r i t - r i t₀| ≤ L * |t - t₀|)
    (hv : ∀ᶠ t in 𝓝 t₀, |v t| ≤ B)
    (hpH : ∀ᶠ t in 𝓝 t₀, p.eval t = v t * ∏ i, (σ t - r i t)) :
    #{i | σ t₀ = r i t₀} ≤ p.rootMultiplicity t₀ := by
  classical
  obtain ⟨t₁, ht₁⟩ := hv.exists
  have hB : 0 ≤ B := (abs_nonneg _).trans ht₁
  set KL := |K| + |L| with hKL_def
  have hKL : 0 ≤ KL := by positivity
  have hbd : ∀ᶠ t in 𝓝 t₀, ∀ i, |σ t - r i t| ≤ |σ t₀ - r i t₀| + KL * |t - t₀| := by
    filter_upwards [hσ, hr] with t h1 h2 i
    have h3 := h2 i
    rw [abs_sub_comm] at h3
    have hK' := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg (t - t₀))
    have hL' := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg (t - t₀))
    calc |σ t - r i t| = |(σ t - σ t₀) + (σ t₀ - r i t₀) + (r i t₀ - r i t)| := by ring_nf
      _ ≤ |σ t - σ t₀| + |σ t₀ - r i t₀| + |r i t₀ - r i t| := abs_add_three _ _ _
      _ ≤ _ := by rw [hKL_def, add_mul]; linarith
  set c : Fin d → ℝ := fun i ↦ |σ t₀ - r i t₀| + KL with hc
  refine le_rootMultiplicity_of_abs_eval_le hp
    (M := B * (KL ^ #{i | σ t₀ = r i t₀} * ∏ i ∈ {i | ¬σ t₀ = r i t₀}, c i)) ?_
  filter_upwards [nhdsWithin_le_nhds (hbd.and (hv.and (hpH.and
    (Metric.ball_mem_nhds t₀ one_pos))))] with t ⟨hb, hvt, hpt, hball⟩
  have hdist : |t - t₀| ≤ 1 := by
    have h' : dist t t₀ < 1 := hball
    rw [Real.dist_eq] at h'
    exact h'.le
  have hfac : ∀ i, |σ t - r i t| ≤ if σ t₀ = r i t₀ then KL * |t - t₀| else c i := by
    intro i
    have h := hb i
    split_ifs with hi
    · rwa [hi, sub_self, abs_zero, zero_add] at h
    · exact h.trans (by simp only [hc]; linarith [mul_le_mul_of_nonneg_left hdist hKL])
  rw [hpt, abs_mul, Finset.abs_prod]
  calc |v t| * ∏ i, |σ t - r i t|
      ≤ B * ∏ i, (if σ t₀ = r i t₀ then KL * |t - t₀| else c i) :=
        mul_le_mul hvt (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hfac i)
          (Finset.prod_nonneg fun i _ ↦ abs_nonneg _) hB
    _ = _ := by
        rw [Finset.prod_ite, Finset.prod_const, mul_pow]
        ring

/-- **The local estimate for a `C^{1,1}` selected factor** (issue #2736, Section 1).  Let
`H t = ∏ i, (X - C (r i t))` on `(a, b)` be a monic real-rooted selected factor with continuous
roots and locally `C^{1,1}` coefficients, let the slice `σ` be locally Lipschitz and the
prefactor `v` locally bounded, and let `p t = v t * H t (σ t)` on `(a, b)`.  Then at every
`t₀ ∈ (a, b)` the root multiplicity of `p` is at least the number of branches meeting the slice
at `t₀`. -/
theorem card_le_rootMultiplicity_of_C11 {d : ℕ} {p : ℝ[X]} {H : ℝ → ℝ[X]}
    {r : Fin d → ℝ → ℝ} {σ v : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσL : LocallyLipschitzOn (Ioo a b) σ)
    (hH : ∀ t ∈ Ioo a b, H t = ∏ i, (X - C (r i t)))
    (hHc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (H s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hv : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |v s| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * (H t).eval (σ t)) (hp : p ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) : #{i | σ t₀ = r i t₀} ≤ p.rootMultiplicity t₀ := by
  have hU : Ioo a b ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
  have hnhds : 𝓝[Ioo a b] t₀ = 𝓝 t₀ := isOpen_Ioo.nhdsWithin_eq ht₀
  have hHev : ∀ᶠ t in 𝓝 t₀, H t = ∏ i, (X - C (r i t)) := by
    filter_upwards [hU] with t ht using hH t ht
  obtain ⟨L, hL⟩ := exists_abs_sub_le_of_coeff_C11
    (fun i ↦ (hr i).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) hHev fun j ↦ by
      obtain ⟨c', hder, hloc⟩ := hHc j
      obtain ⟨K, V, hV, hK⟩ := hloc ht₀
      rw [hnhds] at hV
      refine ⟨c', ?_, K, V, hV, hK⟩
      filter_upwards [hU] with t ht using hder t ht
  obtain ⟨K, V, hV, hK⟩ := hσL ht₀
  rw [hnhds] at hV
  obtain ⟨B, hB⟩ := hv t₀ ht₀
  refine card_le_rootMultiplicity_of_lipschitzAt hp (K := K) ?_ hL hB ?_
  · filter_upwards [hV] with t ht
    have h := hK.dist_le_mul t ht t₀ (mem_of_mem_nhds hV)
    rwa [Real.dist_eq, Real.dist_eq] at h
  · filter_upwards [hU] with t ht
    rw [hpH t ht, hH t ht, eval_prod]
    simp

/-- **Selected-branch crossing for a `C^{1,1}` selected factor** (issue #2736, Section 1, the
multiplicity version in the issue's form).

Let `H t = ∏ i, (X - C (r i t))` be a monic real-rooted selected factor on `(a, b)` whose roots
`r 0 ≤ ⋯ ≤ r (d - 1)` are continuous on `[a, b]` and whose coefficients are locally `C^{1,1}` on
`(a, b)`.  Let the slice `σ` be continuous on `[a, b]` and locally Lipschitz on `(a, b)`, let `v`
be locally bounded, and let `p` be a nonzero polynomial of degree at most `d` with
`p t = v t * H t (σ t)` on `(a, b)`.  If every branch lies above the slice at `a` and below it at
`b`, then each branch crosses the slice exactly once, at weakly increasing parameters
`τ i ∈ (a, b)`, and `p` has degree `d`, splits, and its roots counted with multiplicity are
exactly the `τ i`. -/
theorem selected_branch_crossing_mult_of_C11 {d : ℕ} {p : ℝ[X]} {H : ℝ → ℝ[X]}
    {r : Fin d → ℝ → ℝ} {σ v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hσL : LocallyLipschitzOn (Ioo a b) σ) (hord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t)
    (hH : ∀ t ∈ Ioo a b, H t = ∏ i, (X - C (r i t)))
    (hHc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (H s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hv : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |v s| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * (H t).eval (σ t))
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (ha : ∀ i, σ a < r i a) (hb : ∀ i, r i b < σ b) :
    ∃ τ : Fin d → ℝ, Monotone τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ p.roots = Multiset.map τ Finset.univ.val :=
  selected_branch_crossing_mult_of_le hab hr hσ hord ha hb hdeg fun _ ht ↦
    card_le_rootMultiplicity_of_C11 hr hσL hH hHc hv hpH hp ht

/-- **Selected-branch crossing for a `C^{1,1}` selected factor**, reversed direction (issue
#2736, Section 1): as `selected_branch_crossing_mult_of_C11`, for branches below the slice at `a`
and above it at `b`.  The crossing parameters are weakly decreasing. -/
theorem selected_branch_crossing_mult_rev_of_C11 {d : ℕ} {p : ℝ[X]} {H : ℝ → ℝ[X]}
    {r : Fin d → ℝ → ℝ} {σ v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hσL : LocallyLipschitzOn (Ioo a b) σ) (hord : ∀ t ∈ Ioo a b, Monotone fun i ↦ r i t)
    (hH : ∀ t ∈ Ioo a b, H t = ∏ i, (X - C (r i t)))
    (hHc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (H s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hv : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |v s| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * (H t).eval (σ t))
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (ha : ∀ i, r i a < σ a) (hb : ∀ i, σ b < r i b) :
    ∃ τ : Fin d → ℝ, Antitone τ ∧ (∀ i, τ i ∈ Ioo a b ∧ σ (τ i) = r i (τ i)) ∧
      (∀ i, ∀ t ∈ Icc a b, σ t = r i t → t = τ i) ∧
      p.natDegree = d ∧ p.Splits ∧ p.roots = Multiset.map τ Finset.univ.val :=
  selected_branch_crossing_mult_of_le_rev hab hr hσ hord ha hb hdeg fun _ ht ↦
    card_le_rootMultiplicity_of_C11 hr hσL hH hHc hv hpH hp ht

/-- **Weak interlacing transfer for `C^{1,1}` selected factors** (issue #2736, Section 1, in
the issue's form).  Let `H` and `G` be monic real-rooted selected factors with `d` and `d + 1`
continuous, pointwise weakly interlacing roots `r` and `s` and locally `C^{1,1}` coefficients,
specialized along the same continuous, locally Lipschitz slice with the same (downward)
crossing direction and locally bounded prefactors.  Then the specializations `p` and `q` have
degrees `d` and `d + 1`, split, and their roots counted with multiplicity weakly interlace:
`μ i ≤ τ i ≤ μ (i + 1)`. -/
theorem selected_branch_crossing_mult_interlace_of_C11 {d : ℕ} {p q : ℝ[X]}
    {H G : ℝ → ℝ[X]} {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ v e : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hr : ∀ i, ContinuousOn (r i) (Icc a b))
    (hs : ∀ j, ContinuousOn (s j) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hσL : LocallyLipschitzOn (Ioo a b) σ)
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t ≤ r i t ∧ r i t ≤ s i.succ t)
    (hH : ∀ t ∈ Ioo a b, H t = ∏ i, (X - C (r i t)))
    (hG : ∀ t ∈ Ioo a b, G t = ∏ j, (X - C (s j t)))
    (hHc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (H s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hGc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (G s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hv : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |v s| ≤ B)
    (he : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |e s| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * (H t).eval (σ t))
    (hqG : ∀ t ∈ Ioo a b, q.eval t = e t * (G t).eval (σ t))
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (har : ∀ i, σ a < r i a) (hbr : ∀ i, r i b < σ b)
    (has : ∀ j, σ a < s j a) (hbs : ∀ j, s j b < σ b) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), Monotone τ ∧ Monotone μ ∧
      (∀ i, μ i.castSucc ≤ τ i ∧ τ i ≤ μ i.succ) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val :=
  selected_branch_crossing_mult_interlace_of_le hab hr hs hσ hint har hbr has hbs hpdeg hqdeg
    (fun _ ht ↦ card_le_rootMultiplicity_of_C11 hr hσL hH hHc hv hpH hp ht)
    (fun _ ht ↦ card_le_rootMultiplicity_of_C11 hs hσL hG hGc he hqG hq ht)

/-- **Weak interlacing transfer for `C^{1,1}` selected factors**, reversed direction (issue
#2736, Section 1): as `selected_branch_crossing_mult_interlace_of_C11` when all branches cross
the common slice upwards.  The roots, counted with multiplicity, interlace as
`μ (i + 1) ≤ τ i ≤ μ i`. -/
theorem selected_branch_crossing_mult_interlace_rev_of_C11 {d : ℕ} {p q : ℝ[X]}
    {H G : ℝ → ℝ[X]} {r : Fin d → ℝ → ℝ} {s : Fin (d + 1) → ℝ → ℝ} {σ v e : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hr : ∀ i, ContinuousOn (r i) (Icc a b))
    (hs : ∀ j, ContinuousOn (s j) (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hσL : LocallyLipschitzOn (Ioo a b) σ)
    (hint : ∀ t ∈ Ioo a b, ∀ i : Fin d, s i.castSucc t ≤ r i t ∧ r i t ≤ s i.succ t)
    (hH : ∀ t ∈ Ioo a b, H t = ∏ i, (X - C (r i t)))
    (hG : ∀ t ∈ Ioo a b, G t = ∏ j, (X - C (s j t)))
    (hHc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (H s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hGc : ∀ j, ∃ c' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (G s).coeff j) (c' t) t) ∧
      LocallyLipschitzOn (Ioo a b) c')
    (hv : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |v s| ≤ B)
    (he : ∀ t ∈ Ioo a b, ∃ B, ∀ᶠ s in 𝓝 t, |e s| ≤ B)
    (hpH : ∀ t ∈ Ioo a b, p.eval t = v t * (H t).eval (σ t))
    (hqG : ∀ t ∈ Ioo a b, q.eval t = e t * (G t).eval (σ t))
    (hp : p ≠ 0) (hpdeg : p.natDegree ≤ d) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ d + 1)
    (har : ∀ i, r i a < σ a) (hbr : ∀ i, σ b < r i b)
    (has : ∀ j, s j a < σ a) (hbs : ∀ j, σ b < s j b) :
    ∃ (τ : Fin d → ℝ) (μ : Fin (d + 1) → ℝ), Antitone τ ∧ Antitone μ ∧
      (∀ i, μ i.succ ≤ τ i ∧ τ i ≤ μ i.castSucc) ∧
      p.natDegree = d ∧ q.natDegree = d + 1 ∧ p.Splits ∧ q.Splits ∧
      p.roots = Multiset.map τ Finset.univ.val ∧ q.roots = Multiset.map μ Finset.univ.val :=
  selected_branch_crossing_mult_interlace_of_le_rev hab hr hs hσ hint har hbr has hbs hpdeg
    hqdeg (fun _ ht ↦ card_le_rootMultiplicity_of_C11 hr hσL hH hHc hv hpH hp ht)
    (fun _ ht ↦ card_le_rootMultiplicity_of_C11 hs hσL hG hGc he hqG hq ht)

end RealRooted
