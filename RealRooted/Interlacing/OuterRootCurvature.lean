module

public import RealRooted.Basic.ProperPosition
import Mathlib.Tactic
import RealRooted.Bezoutian.WronskianConverse
import RealRooted.RootContinuity
import RealRooted.RootVieta

/-!
# Weighted curvature at an outer root

Let `f` and `g` be monic polynomials with `g ≪ f`, `deg f = deg g + 1`, related by the
second-order differential recurrence `f(z) = z² g''(z) + w z g'(z) + (c + z) g(z)`.  If `f` has
simple roots, the roots of `g` are negative, and `f` has a negative root `s` followed by a second
root `s' ≤ -(c - w² / 4)`, then the weighted curvature at `s` is positive:
`0 < f'(s) (w f'(s) + s f''(s))` (`curvature_bracket_pos_of_outer_root`).

The proof uses the general facts

* `StrictInterl.card_filter_roots_bounds`: under differ-by-one interlacing `f ≪ g`, every
  upward-closed set contains at least as many roots of `g` as of `f`, and at most one more;
* `mul_derivative_derivative_eval_root_of_splits` and `curvature_bracket_pos_iff_rootSum`:
  at a simple root `s` of a split polynomial, `s f''(s) = 2 f'(s) Σ_{t ≠ s} s / (s - t)`, so the
  weighted curvature is positive iff `0 < w + 2 Σ_{t ≠ s} s / (s - t)`;

and a pairing of the roots of `g` and `f` through the interlacing.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowOuterRootCurvature.lean`, with the
helpers from `ProofsOeis/Tactic/RowRootCurvatureSum.lean` and
`ProofsOeis/Tactic/RowRootCount.lean`).
-/

public section

open Polynomial RealRooted.RootVieta

noncomputable section

namespace RealRooted

/-! ### Root counting through interlacing -/

private lemma listInterlaces_countP_le {p : ℝ → Prop} [DecidablePred p]
    (hp : IsUpperSet {x | p x}) :
    ∀ {ss rs : List ℝ} {r : ℝ}, ListInterlaces ss (r :: rs) →
      ss.countP (fun x => decide (p x)) ≤ rs.countP (fun x => decide (p x))
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp [ListInterlaces] at h
  | s :: ss, r₂ :: rs, _, h => by
      rcases h with ⟨_, hs_r₂, htail⟩
      have ih := listInterlaces_countP_le hp htail
      rw [List.countP_cons, List.countP_cons]
      by_cases hps : p s
      · have hpr : p r₂ := hp hs_r₂ hps
        simp [hps, hpr]
        lia
      · by_cases hpr : p r₂ <;> simp [hps, hpr] <;> lia

private lemma listInterlaces_countP_le_succ {p : ℝ → Prop} [DecidablePred p]
    (hp : IsUpperSet {x | p x}) :
    ∀ {ss rs : List ℝ} {r : ℝ}, ListInterlaces ss (r :: rs) →
      (r :: rs).countP (fun x => decide (p x)) ≤ ss.countP (fun x => decide (p x)) + 1
  | [], [], _, _ => by
      rw [List.countP_cons]; split_ifs <;> simp
  | [], _ :: _, _, h => by simp [ListInterlaces] at h
  | _ :: _, [], _, h => by simp [ListInterlaces] at h
  | s :: ss, r₂ :: rs, r, h => by
      rcases h with ⟨hr_s, _, htail⟩
      have ih := listInterlaces_countP_le_succ hp htail
      have e1 : (r :: r₂ :: rs).countP (fun x => decide (p x)) =
          (r₂ :: rs).countP (fun x => decide (p x)) + if p r then 1 else 0 := by
        rw [List.countP_cons]; simp
      have e2 : (s :: ss).countP (fun x => decide (p x)) =
          ss.countP (fun x => decide (p x)) + if p s then 1 else 0 := by
        rw [List.countP_cons]; simp
      rw [e1, e2]
      by_cases hpr : p r
      · have hps : p s := hp hr_s hpr
        simp only [hpr, hps, ite_true]
        lia
      · by_cases hps : p s <;> simp only [hpr, hps, ite_true, ite_false] <;> lia

/-- **Root counting under differ-by-one interlacing.**  If `f ≪ g` and
`deg g = deg f + 1`, then for every upward-closed predicate `p`,
`#{r ∈ roots f | p r} ≤ #{r ∈ roots g | p r} ≤ #{r ∈ roots f | p r} + 1`.
For `p = (x < ·)` this is `BalancedArrays.rootCount_bounds_of_strictInterl`. -/
theorem StrictInterl.card_filter_roots_bounds {f g : ℝ[X]} (h : StrictInterl f g)
    (hdeg : f.natDegree + 1 = g.natDegree) {p : ℝ → Prop} [DecidablePred p]
    (hp : IsUpperSet {x | p x}) :
    (f.roots.filter p).card ≤ (g.roots.filter p).card ∧
      (g.roots.filter p).card ≤ (f.roots.filter p).card + 1 := by
  obtain ⟨⟨_, hfs⟩, ⟨_, hgs⟩, ss, rs, _, _, hss, hrs, hcase⟩ := h
  have hlen_s : ss.length = f.natDegree := by
    rw [hfs.natDegree_eq_card_roots, ← hss, Multiset.coe_card]
  have hlen_r : rs.length = g.natDegree := by
    rw [hgs.natDegree_eq_card_roots, ← hrs, Multiset.coe_card]
  have hI : ListInterlaces ss rs := by
    rcases hcase with ⟨_, hI⟩ | ⟨hl, _⟩
    · exact hI
    · lia
  have hcs : (f.roots.filter p).card = ss.countP (fun x => decide (p x)) := by
    rw [← hss, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  have hcr : (g.roots.filter p).card = rs.countP (fun x => decide (p x)) := by
    rw [← hrs, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  rw [hcs, hcr]
  cases rs with
  | nil => simp at hlen_r; lia
  | cons r rs =>
      refine ⟨le_trans (listInterlaces_countP_le hp hI) ?_,
        listInterlaces_countP_le_succ hp hI⟩
      rw [List.countP_cons]
      lia

/-! ### Inverse-gap sums and the second derivative at a root -/

/-- The inverse-gap power sum `Σ_{t ∈ τ} (a - t)⁻ᵏ`. -/
private def invGapSum (τ : Multiset ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  (τ.map (fun t => ((a - t)⁻¹) ^ k)).sum

private lemma invGapSum_zero (a : ℝ) (k : ℕ) : invGapSum 0 a k = 0 := by
  simp [invGapSum]

private lemma invGapSum_cons (t : ℝ) (τ : Multiset ℝ) (a : ℝ) (k : ℕ) :
    invGapSum (t ::ₘ τ) a k = ((a - t)⁻¹) ^ k + invGapSum τ a k := by
  simp [invGapSum]

private lemma invGapSum_two_nonneg (τ : Multiset ℝ) (a : ℝ) : 0 ≤ invGapSum τ a 2 := by
  unfold invGapSum
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hx
  positivity

/-- Logarithmic derivative of a split product at any point off its roots. -/
private lemma rootProd_eval_ne_zero_and_deriv (a : ℝ) :
    ∀ (τ : Multiset ℝ), (∀ t ∈ τ, t ≠ a) →
      (rootProd τ).eval a ≠ 0 ∧
        (rootProd τ).derivative.eval a = (rootProd τ).eval a * invGapSum τ a 1 := by
  intro τ
  induction τ using Multiset.induction with
  | empty =>
      intro _
      simp [rootProd_zero, invGapSum_zero]
  | cons t τ ih =>
      intro h
      have ht : t ≠ a := h t (Multiset.mem_cons_self t τ)
      have hτ : ∀ u ∈ τ, u ≠ a := fun u hu => h u (Multiset.mem_cons_of_mem hu)
      obtain ⟨hne, hder⟩ := ih hτ
      have hat : a - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      constructor
      · rw [rootProd_cons]
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        exact mul_ne_zero hat hne
      · rw [rootProd_cons, invGapSum_cons, derivative_mul]
        simp only [derivative_sub, derivative_X, derivative_C, sub_zero,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, one_mul]
        rw [hder]
        field_simp

/-- Second logarithmic derivative of a split product at a non-root:
`P''(a) = P(a) (L² - L₂)`. -/
private lemma rootProd_second_deriv (a : ℝ) :
    ∀ (τ : Multiset ℝ), (∀ t ∈ τ, t ≠ a) →
      (rootProd τ).derivative.derivative.eval a =
        (rootProd τ).eval a * (invGapSum τ a 1 ^ 2 - invGapSum τ a 2) := by
  intro τ
  induction τ using Multiset.induction with
  | empty =>
      intro _
      simp [rootProd_zero, invGapSum_zero]
  | cons t τ ih =>
      intro h
      have ht : t ≠ a := h t (Multiset.mem_cons_self t τ)
      have hτ : ∀ u ∈ τ, u ≠ a := fun u hu => h u (Multiset.mem_cons_of_mem hu)
      have h2 := ih hτ
      obtain ⟨_, hder⟩ := rootProd_eval_ne_zero_and_deriv a τ hτ
      have hat : a - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      rw [rootProd_cons, invGapSum_cons, invGapSum_cons]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
        eval_C, derivative_add]
      rw [h2, hder]
      field_simp
      ring

private lemma rootProd_eval_eq_zero_of_mem {a : ℝ} {τ : Multiset ℝ} (ha : a ∈ τ) :
    (rootProd τ).eval a = 0 := by
  rw [← Multiset.cons_erase ha, rootProd_cons]
  simp

private lemma eq_C_mul_X_sub_C_mul_rootProd_erase {f : ℝ[X]} (hsp : f.Splits)
    {s : ℝ} (hs : s ∈ f.roots) :
    f = C f.leadingCoeff * ((X - C s) * rootProd (f.roots.erase s)) := by
  have hr : f.roots = s ::ₘ f.roots.erase s := (Multiset.cons_erase hs).symm
  conv_lhs => rw [hsp.eq_prod_roots, hr, Multiset.map_cons, Multiset.prod_cons]
  rfl

private lemma derivative_eval_root_eq {f : ℝ[X]} (hsp : f.Splits) {s : ℝ}
    (hs : s ∈ f.roots) :
    f.derivative.eval s = f.leadingCoeff * (rootProd (f.roots.erase s)).eval s := by
  conv_lhs => rw [eq_C_mul_X_sub_C_mul_rootProd_erase hsp hs]
  simp [derivative_mul]

private lemma not_mem_erase_of_derivative_ne_zero {f : ℝ[X]} (hsp : f.Splits)
    {s : ℝ} (hs : s ∈ f.roots) (hd : f.derivative.eval s ≠ 0) :
    s ∉ f.roots.erase s := by
  intro hmem
  apply hd
  rw [derivative_eval_root_eq hsp hs, rootProd_eval_eq_zero_of_mem hmem, mul_zero]

/-- **Root-sum identity for the second derivative.**  At a simple root `s`
of a split real polynomial,
`s · f''(s) = f'(s) · 2 Σ_{t ≠ s} s / (s − t)` (sum over the other roots). -/
theorem mul_derivative_derivative_eval_root_of_splits {f : ℝ[X]} (hsp : f.Splits)
    {s : ℝ} (hs : s ∈ f.roots) (hd : f.derivative.eval s ≠ 0) :
    s * (derivative (derivative f)).eval s =
      f.derivative.eval s * (2 * ((f.roots.erase s).map (fun t => s / (s - t))).sum) := by
  set τ := f.roots.erase s with hτ
  have hnm : s ∉ τ := not_mem_erase_of_derivative_ne_zero hsp hs hd
  have hτne : ∀ t ∈ τ, t ≠ s := fun t ht hts => hnm (hts ▸ ht)
  obtain ⟨_, hder⟩ := rootProd_eval_ne_zero_and_deriv s τ hτne
  have hfd := derivative_eval_root_eq hsp hs
  rw [← hτ] at hfd
  have hf2 : (derivative (derivative f)).eval s =
      f.leadingCoeff * (2 * (rootProd τ).derivative.eval s) := by
    conv_lhs => rw [eq_C_mul_X_sub_C_mul_rootProd_erase hsp hs]
    rw [← hτ]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X,
      derivative_add, zero_mul, zero_add, sub_zero, one_mul, eval_add,
      eval_mul, eval_C, eval_sub, eval_X, sub_self]
    ring
  have hsum : (τ.map (fun t => s / (s - t))).sum = s * invGapSum τ s 1 := by
    rw [invGapSum, ← Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro t _
    rw [pow_one, div_eq_mul_inv]
  rw [hf2, hfd, hsum, hder]
  ring

/-- At a simple root `s` of a split polynomial, the weighted curvature
`f'(s) (w f'(s) + s f''(s))` is positive iff `0 < w + 2 Σ_{t ≠ s} s / (s - t)`. -/
theorem curvature_bracket_pos_iff_rootSum {f : ℝ[X]} (hsp : f.Splits) (weight : ℝ)
    {s : ℝ} (hs : s ∈ f.roots) (hd : f.derivative.eval s ≠ 0) :
    0 < f.derivative.eval s *
        (weight * f.derivative.eval s + s * (derivative (derivative f)).eval s) ↔
      0 < weight + 2 * ((f.roots.erase s).map (fun t => s / (s - t))).sum := by
  have heq : f.derivative.eval s *
        (weight * f.derivative.eval s + s * (derivative (derivative f)).eval s) =
      f.derivative.eval s ^ 2 *
        (weight + 2 * ((f.roots.erase s).map (fun t => s / (s - t))).sum) := by
    rw [mul_derivative_derivative_eval_root_of_splits hsp hs hd]
    ring
  rw [heq]
  have hsq : 0 < f.derivative.eval s ^ 2 := by positivity
  exact ⟨fun h => pos_of_mul_pos_right h hsq.le, fun h => mul_pos hsq h⟩

/-! ### Pairing roots through interlacing -/

private lemma card_filter_le_eq (c : ℝ) (M : Multiset ℝ) :
    (M.filter (c ≤ ·)).card = (M.filter (c < ·)).card + M.count c := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
      rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons]
      by_cases hac : a = c
      · subst hac
        simp [ih]
        lia
      · rcases lt_or_gt_of_ne hac with h | h
        · have h1 : ¬ c ≤ a := not_le.mpr h
          have h2 : ¬ c < a := fun h' => h1 h'.le
          simp [h1, h2, ih, Ne.symm hac]
        · have h1 : c ≤ a := h.le
          simp [h1, h, ih, Ne.symm hac]
          lia

/-- The weight `φ_s(t) = s / (s - t)`. -/
private def wt (s t : ℝ) : ℝ := s / (s - t)

private lemma wt_self (s : ℝ) : wt s s = 0 := by simp [wt]

private lemma wt_pos {s t : ℝ} (hs : s < 0) (ht : s < t) : 0 < wt s t := by
  unfold wt
  exact div_pos_of_neg_of_neg hs (by linarith)

private lemma wt_anti_above {s a b : ℝ} (hs : s < 0) (ha : s < a) (hab : a ≤ b) :
    wt s b ≤ wt s a := by
  unfold wt
  have h1 : 0 < a - s := by linarith
  have h2 : 0 < b - s := by linarith
  rw [show s / (s - b) = (-s) / (b - s) by rw [← neg_sub, div_neg, neg_div],
    show s / (s - a) = (-s) / (a - s) by rw [← neg_sub, div_neg, neg_div]]
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

private lemma wt_anti_below {s a b : ℝ} (hs : s < 0) (hb : b < s) (hab : a ≤ b) :
    wt s b ≤ wt s a := by
  unfold wt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pairing above `s`: if every right root lies above `s`, then `Σ_{ss} φ ≤ Σ_{rs} φ`. -/
private lemma pair_above {s : ℝ} (hs : s < 0) :
    ∀ {ss rs : List ℝ}, ListInterlaces ss rs → (∀ r ∈ rs, s < r) →
      (ss.map (wt s)).sum ≤ (rs.map (wt s)).sum
  | [], [], _, _ => by simp
  | [], [r], _, h => by
      simpa using (wt_pos hs (h r (by simp))).le
  | [], _ :: _ :: _, hI, _ => by simp [ListInterlaces] at hI
  | _ :: _, [], hI, _ => by simp [ListInterlaces] at hI
  | _ :: _, [_], hI, _ => by simp [ListInterlaces] at hI
  | q :: ss, r₁ :: r₂ :: rs, hI, h => by
      rcases hI with ⟨hr₁q, _, htail⟩
      have ih := pair_above hs htail (fun r hr => h r (List.mem_cons_of_mem _ hr))
      have hr₁ : s < r₁ := h r₁ (by simp)
      have hq := wt_anti_above hs hr₁ hr₁q
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      linarith

/-- Pairing through `s`: if `s` is a simple right root, no left root equals
`s`, and `t*` is below every left root above `s`, then
`Σ_{ss} φ ≤ Σ_{rs} φ + φ(t*)`. -/
private lemma pair_main {s tstar : ℝ} (hs : s < 0) (hst : s < tstar) :
    ∀ {ss rs : List ℝ}, ListInterlaces ss rs → rs.Pairwise (· ≤ ·) → rs.Nodup →
      s ∈ rs → s ∉ ss → (∀ q ∈ ss, s < q → tstar ≤ q) →
      (ss.map (wt s)).sum ≤ (rs.map (wt s)).sum + wt s tstar
  | [], [], _, _, _, hmem, _, _ => by simp at hmem
  | [], [r], _, _, _, _, _, _ => by
      have h1 := wt_pos hs hst
      simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero]
      by_cases hrs : r = s
      · subst hrs; rw [wt_self]; linarith
      · simp_all
  | [], _ :: _ :: _, hI, _, _, _, _, _ => by simp [ListInterlaces] at hI
  | _ :: _, [], hI, _, _, _, _, _ => by simp [ListInterlaces] at hI
  | _ :: _, [_], hI, _, _, _, _, _ => by simp [ListInterlaces] at hI
  | q :: ss, r₁ :: r₂ :: rs, hI, hsort, hnd, hmem, hnot, hmin => by
      rcases hI with ⟨hr₁q, hqr₂, htail⟩
      have hqs : q ≠ s := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons]
      by_cases hr₁s : r₁ = s
      · subst hr₁s
        -- the tail lies strictly above `s`
        have habove : ∀ r ∈ r₂ :: rs, r₁ < r := by
          intro r hr
          have hle : r₁ ≤ r := List.rel_of_pairwise_cons hsort hr
          have hne : r₁ ≠ r := by
            intro h
            subst h
            exact (List.nodup_cons.mp hnd).1 hr
          exact lt_of_le_of_ne hle hne
        have ih := pair_above hs htail habove
        have hq : r₁ < q := lt_of_le_of_ne hr₁q (Ne.symm hqs)
        have htq : wt r₁ q ≤ wt r₁ tstar :=
          wt_anti_above hs hst (hmin q (by simp) hq)
        simp only [List.map_cons, List.sum_cons] at ih
        rw [wt_self]
        linarith
      · have hmem' : s ∈ r₂ :: rs := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hr₁s
          · exact h
        have hr₂s : r₂ ≤ s := by
          rcases List.mem_cons.mp hmem' with h | h
          · exact h.symm ▸ le_rfl
          · exact List.rel_of_pairwise_cons hsort.of_cons h
        have hqs' : q < s := lt_of_le_of_ne (le_trans hqr₂ hr₂s) hqs
        have hq := wt_anti_below hs hqs' hr₁q
        have ih := pair_main hs hst htail hsort.of_cons (List.nodup_cons.mp hnd).2
          hmem' (fun h => hnot (List.mem_cons_of_mem _ h))
          (fun q' hq' => hmin q' (List.mem_cons_of_mem _ hq'))
        simp only [List.map_cons, List.sum_cons] at ih
        linarith

private lemma eq_rootProd_of_monic {p : ℝ[X]} (hm : p.Monic) (hsp : p.Splits) :
    p = rootProd p.roots := by
  conv_lhs => rw [hsp.eq_prod_roots]
  rw [hm.leadingCoeff, map_one, one_mul]
  rfl

/-- The log-derivative identity behind the top lemma: at a non-root `z` of a
monic split `g`, the recurrence value `z² g'' + weight z g' + (constant + z) g`
equals `g(z) (u² - weight u + constant + z - z² L₂)` with `u = -z L`. -/
private lemma rec_identity {g : ℝ[X]} (hgm : g.Monic) (hgsp : g.Splits) {z : ℝ}
    (hz : g.eval z ≠ 0) (weight constant : ℝ) :
    g.derivative.eval z = g.eval z * invGapSum g.roots z 1 ∧
    z ^ 2 * g.derivative.derivative.eval z + weight * z * g.derivative.eval z +
        (constant + z) * g.eval z =
      g.eval z * ((-z * invGapSum g.roots z 1) ^ 2 -
        weight * (-z * invGapSum g.roots z 1) + constant + z -
          z ^ 2 * invGapSum g.roots z 2) := by
  have hg := eq_rootProd_of_monic hgm hgsp
  have hne : ∀ t ∈ g.roots, t ≠ z := by
    intro t ht htz
    subst htz
    exact hz (isRoot_of_mem_roots ht).eq_zero
  obtain ⟨_, h1⟩ := rootProd_eval_ne_zero_and_deriv z g.roots hne
  have h2 := rootProd_second_deriv z g.roots hne
  rw [← hg] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  ring

/-! ### The top lemma -/

/-- For monic interlacing polynomials related by a second-order differential
recurrence, a second root below the quadratic threshold forces positive weighted
curvature at every earlier negative root. Both recurrence coefficients are arbitrary. -/
theorem curvature_bracket_pos_of_outer_root {f g : ℝ[X]} {weight constant : ℝ}
    (hfm : f.Monic) (hgm : g.Monic)
    (hI : StrictInterl g f) (hdeg : g.natDegree + 1 = f.natDegree)
    (hrec : ∀ z, f.eval z = z ^ 2 * g.derivative.derivative.eval z +
      weight * z * g.derivative.eval z + (constant + z) * g.eval z)
    (hfsimple : ∀ z, f.eval z = 0 → f.derivative.eval z ≠ 0)
    (hsign : ∀ z, f.eval z = 0 → 0 < g.eval z * f.derivative.eval z)
    (hgneg : ∀ z, g.eval z = 0 → z < 0)
    {s s' : ℝ} (hsneg : s < 0) (hs : f.eval s = 0) (hs' : f.eval s' = 0)
    (hss' : s < s') (htop : s' ≤ -(constant - weight ^ 2 / 4)) :
    0 < f.derivative.eval s *
      (weight * f.derivative.eval s + s * (derivative (derivative f)).eval s) := by
  classical
  have hf0 : f ≠ 0 := hI.2.1.1
  have hfsp : f.Splits := hI.2.1.2
  have hg0 : g ≠ 0 := hI.1.1
  have hgsp : g.Splits := hI.1.2
  set F := f.roots with hF
  set G := g.roots with hG
  have hsF : s ∈ F := (mem_roots hf0).mpr hs
  have hgs : g.eval s ≠ 0 := by
    intro h; have := hsign s hs; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hsG : s ∉ G := fun h => hgs (isRoot_of_mem_roots h).eq_zero
  have hnoCommon : ∀ z, f.eval z = 0 → g.eval z ≠ 0 := by
    intro z hz h; have := hsign z hz; rw [h, zero_mul] at this; exact lt_irrefl _ this
  -- counting through interlacing
  have hcnt := fun (p : ℝ → Prop) [DecidablePred p] (hp : IsUpperSet {x | p x}) =>
    hI.card_filter_roots_bounds hdeg hp
  -- (a) between `s` and any higher root of `f` there is a root of `g`
  have hbetween : ∀ s'' ∈ F, s < s'' → ∃ q ∈ G, s < q ∧ q ≤ s'' := by
    intro s'' hs''F hss''
    by_contra H
    push Not at H
    have e1 := card_filter_le_eq s F
    have e2 := card_filter_le_eq s G
    have e3 := card_filter_le_eq s'' F
    have c1 := (hcnt (s ≤ ·) (IsUpperSet.Ici s)).2
    have c2 := (hcnt (s'' < ·) (IsUpperSet.Ioi s'')).1
    have hcs : 0 < F.count s := Multiset.count_pos.mpr hsF
    have hcs'' : 0 < F.count s'' := Multiset.count_pos.mpr hs''F
    have hcg : G.count s = 0 := Multiset.count_eq_zero.mpr hsG
    have m1 : (F.filter (s'' ≤ ·)).card ≤ (F.filter (s < ·)).card :=
      Multiset.card_le_card (Multiset.monotone_filter_right _
        (fun b hb => lt_of_lt_of_le hss'' hb))
    have eqG : G.filter (s < ·) = G.filter (s'' < ·) :=
      Multiset.filter_congr (fun q hq =>
        ⟨fun h => H q hq h, fun h => lt_trans hss'' h⟩)
    rw [← hF, ← hG] at *
    have := congrArg Multiset.card eqG
    lia
  -- `t*`: the smallest root of `g` above `s`
  obtain ⟨q0, hq0G, hsq0, -⟩ := hbetween s' ((mem_roots hf0).mpr hs') hss'
  have hTne : ((G.filter (s < ·)).toFinset).Nonempty :=
    ⟨q0, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hq0G, hsq0⟩)⟩
  set tstar := ((G.filter (s < ·)).toFinset).min' hTne with htstar_def
  have htmem := Finset.min'_mem _ hTne
  rw [← htstar_def, Multiset.mem_toFinset, Multiset.mem_filter] at htmem
  obtain ⟨htG, hst⟩ := htmem
  have htmin : ∀ q ∈ G, s < q → tstar ≤ q := fun q hq hsq =>
    Finset.min'_le _ q (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hq, hsq⟩))
  have htg : g.eval tstar = 0 := (isRoot_of_mem_roots htG).eq_zero
  have htf : f.eval tstar ≠ 0 := fun h => hnoCommon tstar h htg
  have htF : tstar ∉ F := fun h => htf (isRoot_of_mem_roots h).eq_zero
  have htle : ∀ r ∈ F, s < r → tstar ≤ r := by
    intro r hr hsr
    obtain ⟨q, hqG, hsq, hqr⟩ := hbetween r hr hsr
    exact le_trans (htmin q hqG hsq) hqr
  have hts' : tstar ≤ s' := htle s' ((mem_roots hf0).mpr hs') hss'
  have htneg : tstar < 0 := hgneg tstar htg
  -- `t*` is a simple root of `g`
  have htsimple : tstar ∉ G.erase tstar := by
    intro hmem
    have hc2 : 2 ≤ G.count tstar := by
      have h1 : 0 < (G.erase tstar).count tstar := Multiset.count_pos.mpr hmem
      rw [Multiset.count_erase_self] at h1
      lia
    have e1 := card_filter_le_eq tstar G
    have c1 := (hcnt (s < ·) (IsUpperSet.Ioi s)).1
    have c2 := (hcnt (tstar < ·) (IsUpperSet.Ioi tstar)).2
    have eqG : G.filter (s < ·) = G.filter (tstar ≤ ·) :=
      Multiset.filter_congr (fun q hq =>
        ⟨fun h => htmin q hq h, fun h => lt_of_lt_of_le hst h⟩)
    have eqF : F.filter (s < ·) = F.filter (tstar < ·) :=
      Multiset.filter_congr (fun r hr =>
        ⟨fun h => lt_of_le_of_ne (htle r hr h) (fun he => htF (he ▸ hr)),
          fun h => lt_trans hst h⟩)
    rw [← hF, ← hG] at *
    have := congrArg Multiset.card eqG
    have := congrArg Multiset.card eqF
    lia
  -- factorizations `f = (X - s) F₁`, `g = (X - t*) R`
  set F1 := rootProd (F.erase s) with hF1
  set R := rootProd (G.erase tstar) with hR
  have hfac : f = (X - C s) * F1 := by
    have := eq_C_mul_X_sub_C_mul_rootProd_erase hfsp hsF
    rw [hfm.leadingCoeff, map_one, one_mul] at this
    exact this
  have hgac : g = (X - C tstar) * R := by
    have := eq_C_mul_X_sub_C_mul_rootProd_erase hgsp htG
    rw [hgm.leadingCoeff, map_one, one_mul] at this
    exact this
  have hfd : f.derivative.eval s = F1.eval s := by
    have := derivative_eval_root_eq hfsp hsF
    rw [hfm.leadingCoeff, one_mul] at this
    exact this
  have hgd : g.derivative.eval tstar = R.eval tstar := by
    have := derivative_eval_root_eq hgsp htG
    rw [hgm.leadingCoeff, one_mul] at this
    exact this
  have hfz : ∀ z, f.eval z = (z - s) * F1.eval z := by
    intro z; conv_lhs => rw [hfac]
    simp
  have hgz : ∀ z, g.eval z = (z - tstar) * R.eval z := by
    intro z; conv_lhs => rw [hgac]
    simp
  have hsnot : s ∉ F.erase s :=
    not_mem_erase_of_derivative_ne_zero hfsp hsF (hfsimple s hs)
  have hF1ne : ∀ z ∈ Set.Icc s tstar, F1.eval z ≠ 0 := by
    intro z hz
    refine (rootProd_eval_ne_zero_and_deriv z _ ?_).1
    intro r hr hrz
    subst hrz
    have hrF : r ∈ F := Multiset.mem_of_mem_erase hr
    have hrs : r ≠ s := fun h => hsnot (h ▸ hr)
    have hsr : s < r := lt_of_le_of_ne hz.1 (Ne.symm hrs)
    have := htle r hrF hsr
    have hrt : r = tstar := le_antisymm hz.2 this
    exact htF (hrt ▸ hrF)
  have hRne : ∀ z ∈ Set.Icc s tstar, R.eval z ≠ 0 := by
    intro z hz
    refine (rootProd_eval_ne_zero_and_deriv z _ ?_).1
    intro r hr hrz
    subst hrz
    have hrG : r ∈ G := Multiset.mem_of_mem_erase hr
    have hrt : r ≠ tstar := fun h => htsimple (h ▸ hr)
    have hrs : r ≠ s := fun h => hsG (h ▸ hrG)
    have hsr : s < r := lt_of_le_of_ne hz.1 (Ne.symm hrs)
    exact hrt (le_antisymm hz.2 (htmin r hrG hsr))
  -- Fact A: `F₁ R < 0` on `[s, t*]`, hence `f g ≥ 0` there
  have hF1Rs : F1.eval s * R.eval s < 0 := by
    have h := hsign s hs
    rw [hgz, hfd] at h
    have hst' : s - tstar < 0 := by linarith
    nlinarith
  have hF1R : ∀ z ∈ Set.Icc s tstar, F1.eval z * R.eval z < 0 := by
    intro z hz
    have h := mul_pos_of_forall_ne_zero_Icc hz.1 (F1 * R).continuous.continuousOn
      (fun w hw => by
        rw [eval_mul]
        exact mul_ne_zero (hF1ne w ⟨hw.1, le_trans hw.2 hz.2⟩)
          (hRne w ⟨hw.1, le_trans hw.2 hz.2⟩))
    rw [eval_mul, eval_mul] at h
    nlinarith
  have hfg : ∀ z ∈ Set.Icc s tstar, 0 ≤ f.eval z * g.eval z := by
    intro z hz
    rw [hfz, hgz]
    have h1 := hF1R z hz
    have h2 : 0 ≤ z - s := by linarith [hz.1]
    have h3 : z - tstar ≤ 0 := by linarith [hz.2]
    have : 0 ≤ (z - s) * (-(z - tstar)) := mul_nonneg h2 (by linarith)
    nlinarith
  -- the identity at non-roots of `g`
  have hid : ∀ z, g.eval z ≠ 0 →
      g.derivative.eval z = g.eval z * invGapSum G z 1 ∧
      f.eval z = g.eval z * ((-z * invGapSum G z 1) ^ 2 -
        weight * (-z * invGapSum G z 1) + constant + z - z ^ 2 * invGapSum G z 2) := by
    intro z hz
    obtain ⟨h1, h2⟩ := rec_identity hgm hgsp hz weight constant
    exact ⟨h1, by rw [hrec z, h2]⟩
  have hgIco : ∀ z ∈ Set.Ico s tstar, g.eval z ≠ 0 := by
    intro z hz h
    rcases eq_or_lt_of_le hz.1 with he | hlt
    · exact hgs (he ▸ h)
    · have := htmin z ((mem_roots hg0).mpr h) hlt
      linarith [hz.2]
  -- Step 1: `W = z g' + (weight/2) g` has no zero on `[s, t*)`
  have hW : ∀ z ∈ Set.Ico s tstar,
      z * g.derivative.eval z + weight / 2 * g.eval z ≠ 0 := by
    intro z hz hW0
    have hgz0 := hgIco z hz
    obtain ⟨h1, h2⟩ := hid z hgz0
    have hu : -z * invGapSum G z 1 = weight / 2 := by
      rw [h1] at hW0
      have : g.eval z * (z * invGapSum G z 1 + weight / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hgz0
      · linarith
    rw [hu] at h2
    have hL2 := invGapSum_two_nonneg G z
    have hneg : (weight / 2 : ℝ) ^ 2 - weight * (weight / 2) + constant + z -
        z ^ 2 * invGapSum G z 2 < 0 := by
      have : 0 ≤ z ^ 2 * invGapSum G z 2 := mul_nonneg (sq_nonneg z) hL2
      nlinarith [hz.2]
    have hfg' := hfg z ⟨hz.1, hz.2.le⟩
    rw [h2] at hfg'
    have hsq : 0 < g.eval z ^ 2 := by positivity
    nlinarith
  have hRW : ∀ z ∈ Set.Icc s tstar,
      (R * (X * derivative g + C (weight / 2 : ℝ) * g)).eval z ≠ 0 := by
    intro z hz
    simp only [eval_mul, eval_add, eval_X, eval_C]
    rcases eq_or_lt_of_le hz.2 with he | hlt
    · rw [he, htg, hgd, mul_zero, add_zero]
      have := hRne tstar ⟨hst.le, le_rfl⟩
      have : 0 < R.eval tstar ^ 2 := by positivity
      nlinarith
    · exact mul_ne_zero (hRne z hz) (hW z ⟨hz.1, hlt⟩)
  have hRWs : R.eval s * (s * g.derivative.eval s + weight / 2 * g.eval s) < 0 := by
    have h := mul_pos_of_forall_ne_zero_Icc hst.le
      (R * (X * derivative g + C (weight / 2 : ℝ) * g)).continuous.continuousOn hRW
    simp only [eval_mul, eval_add, eval_X, eval_C] at h
    rw [htg, hgd, mul_zero, add_zero] at h
    have hR2 : 0 < R.eval tstar ^ 2 := by
      have := hRne tstar ⟨hst.le, le_rfl⟩
      positivity
    have : R.eval tstar * (tstar * R.eval tstar) < 0 := by nlinarith
    nlinarith
  obtain ⟨hgL, hfs⟩ := hid s hgs
  set u := -s * invGapSum G s 1 with hu_def
  have hu : u < weight / 2 := by
    have h1 : 0 < (s * g.derivative.eval s + weight / 2 * g.eval s) * g.eval s := by
      have e : (s * g.derivative.eval s + weight / 2 * g.eval s) * g.eval s =
          (s - tstar) * (R.eval s * (s * g.derivative.eval s + weight / 2 * g.eval s)) := by
        linear_combination (s * g.derivative.eval s + weight / 2 * g.eval s) * hgz s
      rw [e]
      exact mul_pos_of_neg_of_neg (by linarith) hRWs
    have e2 : (s * g.derivative.eval s + weight / 2 * g.eval s) * g.eval s =
        g.eval s ^ 2 * (weight / 2 - u) := by
      rw [hgL, hu_def]; ring
    rw [e2] at h1
    by_contra hcon
    rw [not_lt] at hcon
    have : g.eval s ^ 2 * (weight / 2 - u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  -- Step 2: `v < weight/2 - u` with `v = s/(s - t*)`
  have hv : wt s tstar < weight / 2 - u := by
    rw [hs] at hfs
    have hrel : u ^ 2 - weight * u + constant + s = s ^ 2 * invGapSum G s 2 := by
      rcases mul_eq_zero.mp hfs.symm with h | h
      · exact absurd h hgs
      · linarith
    have hsplit : invGapSum G s 2 =
        ((s - tstar)⁻¹) ^ 2 + invGapSum (G.erase tstar) s 2 := by
      conv_lhs => rw [← Multiset.cons_erase htG]
      rw [invGapSum_cons]
    have hrest := invGapSum_two_nonneg (G.erase tstar) s
    have hvsq : wt s tstar ^ 2 = s ^ 2 * ((s - tstar)⁻¹) ^ 2 := by
      unfold wt; rw [div_eq_mul_inv]; ring
    have hv2 : wt s tstar ^ 2 < (weight / 2 - u) ^ 2 := by
      have h1 : s ^ 2 * ((s - tstar)⁻¹) ^ 2 ≤ s ^ 2 * invGapSum G s 2 := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
      have h2 : constant + s < weight ^ 2 / 4 := by linarith
      have h3 : (weight / 2 - u) ^ 2 = u ^ 2 - weight * u + weight ^ 2 / 4 := by ring
      rw [hvsq, h3]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hv2
  -- pairing through interlacing
  have hFnd : F.Nodup :=
    Polynomial.roots_nodup_of_splits_and_simple fun z hz hd => hfsimple z hz hd
  obtain ⟨-, -, ss, rs, -, hrs_sort, hss, hrs, hcase⟩ := hI
  have hIl : ListInterlaces ss rs := by
    rcases hcase with ⟨_, h⟩ | ⟨hl, _⟩
    · exact h
    · exfalso
      have h1 : ss.length = g.natDegree := by
        rw [hgsp.natDegree_eq_card_roots, ← hss, Multiset.coe_card]
      have h2 : rs.length = f.natDegree := by
        rw [hfsp.natDegree_eq_card_roots, ← hrs, Multiset.coe_card]
      lia
  have hssG : (↑ss : Multiset ℝ) = G := hss
  have hrsF : (↑rs : Multiset ℝ) = F := hrs
  have hpair := pair_main hsneg hst hIl hrs_sort
    (by rw [← Multiset.coe_nodup, hrs]; exact hFnd)
    (by rw [← Multiset.mem_coe, hrs]; exact hsF)
    (by rw [← Multiset.mem_coe, hss]; exact hsG)
    (fun q hq hsq => htmin q (by rw [← hssG]; exact Multiset.mem_coe.mpr hq) hsq)
  have hGsum : (ss.map (wt s)).sum = -u := by
    have : (ss.map (wt s)).sum = (G.map (wt s)).sum := by
      rw [← hssG, Multiset.map_coe, Multiset.sum_coe]
    rw [this, hu_def, invGapSum, neg_mul, neg_neg, ← Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro t _
    rw [wt, pow_one, div_eq_mul_inv]
  have hFsum : (rs.map (wt s)).sum = ((F.erase s).map (wt s)).sum := by
    have : (rs.map (wt s)).sum = (F.map (wt s)).sum := by
      rw [← hrsF, Multiset.map_coe, Multiset.sum_coe]
    rw [this]
    conv_lhs => rw [← Multiset.cons_erase hsF]
    rw [Multiset.map_cons, Multiset.sum_cons, wt_self, zero_add]
  rw [hGsum, hFsum] at hpair
  refine (curvature_bracket_pos_iff_rootSum hfsp weight hsF (hfsimple s hs)).mpr ?_
  have : ((F.erase s).map (fun t => s / (s - t))).sum = ((F.erase s).map (wt s)).sum := rfl
  rw [this]
  linarith

end RealRooted
