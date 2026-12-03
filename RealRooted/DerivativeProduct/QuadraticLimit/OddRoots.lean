module

public import Mathlib.Topology.Compactness.Compact
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.QuadraticLimit
public import RealRooted.DerivativeProduct.QuadraticLimit.Sufficiency
public import RealRooted.RootLocation.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic
import TauCeti.Topology.Algebra.Polynomial.Basic
import RealRooted.Basic.Coefficients
import RealRooted.CommonInterleaver.RootCountCombinatorics
import RealRooted.CriticalValueContinuation
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.QuadraticLimit.ThirdRow
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.SimpleRoots

/-!
# Two left exterior roots for odd sources

For `1 < c < (2+√6)/4` and compact source sets inside `(0,(c-1)²)`, every cubic
image has exactly two roots below `-1` for all sufficiently small positive parameters.
The parameter bound is uniform over the source set. Source: unpublished manuscript,
[RealRooted #2376](https://github.com/PerAlexandersson/RealRooted/issues/2376).
-/

public section

noncomputable section

open Polynomial Set Filter Topology

namespace RealRooted.QuadraticProduct

/-- The derivative of the limiting quartic has three ordered interior factors. -/
private theorem exists_derivative_row_one_factor {c : ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h1 : 1 < c) :
    ∃ a b d : ℝ, -1 < a ∧ a < b ∧ b < d ∧ d < 0 ∧
      (row (2 * c - 1) 1).derivative =
        C 24 * ((X - C a) * (X - C b) * (X - C d)) := by
  let p := (row (2 * c - 1) 1).derivative
  have h0 : c ≠ 0 := by linarith
  have hne1 : c ≠ 1 := ne_of_gt h1
  have hp := derivative_row_one_isRealRootedIn hc h0 hne1
  have hs := (row_one_hasSimpleRoots hc (by intro h; linarith)
    (by intro h; linarith)).derivative_of_splits
      (row_one_isRealRootedIn hc.le).splits (by
        rw [(row_natDegree_leadingCoeff _ _).1]; norm_num)
  have hd : p.natDegree = 3 := by
    dsimp [p]
    rw [natDegree_derivative, (row_natDegree_leadingCoeff _ _).1]
  have hlc : p.leadingCoeff = 24 := by
    rw [leadingCoeff, hd]
    rw [coeff_derivative]
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
    rw [← show (row (2 * c - 1) 1).natDegree = 4 from
      (row_natDegree_leadingCoeff _ _).1, coeff_natDegree,
      (row_natDegree_leadingCoeff _ _).2]
    norm_num
  obtain ⟨a, b, d, hL⟩ := List.length_eq_three.mp (show
      (p.roots.sort (· ≤ ·)).length = 3 by
    rw [Multiset.length_sort, ← hp.splits.natDegree_eq_card_roots, hd])
  have habd : a < b ∧ b < d := by
    have ht := hs.roots_sort_sortedLT
    change (p.roots.sort (· ≤ ·)).SortedLT at ht
    rw [hL] at ht
    have ha := (List.sortedLT_cons.mp ht).1
    have hb := (List.sortedLT_cons.mp (List.sortedLT_cons.mp ht).2).1
    exact ⟨ha b (by simp), hb d (by simp)⟩
  have hroots : p.roots = (a ::ₘ b ::ₘ d ::ₘ 0) := by
    rw [← Multiset.sort_eq p.roots (· ≤ ·), hL]
    rfl
  have hai : -1 < a := (hp.mem_of_mem_roots (by rw [hroots]; simp)).1
  have hdi : d < 0 := (hp.mem_of_mem_roots (by rw [hroots]; simp)).2
  have hfact : p = C 24 * ((X - C a) * (X - C b) * (X - C d)) := by
    have he := hp.splits.eq_prod_roots
    change p = C p.leadingCoeff * (p.roots.map fun x => X - C x).prod at he
    rw [hlc, hroots] at he
    simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, mul_assoc] using he
  exact ⟨a, b, d, hai, habd.1, habd.2, hdi, hfact⟩

/-- Three interior critical points give alternating signs for the limiting sextic. -/
private theorem exists_limit_interior_samples {c : ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h1 : 1 < c) :
    ∃ a b d : ℝ, -1 < a ∧ a < b ∧ b < d ∧ d < 0 ∧
      0 < (row (2 * c - 1) 2).eval a ∧
      (row (2 * c - 1) 2).eval b < 0 ∧
      0 < (row (2 * c - 1) 2).eval d := by
  let p := (row (2 * c - 1) 1).derivative
  let R : ℝ → ℝ := fun x => 2 * (x + c) * p.eval x + x * (x + 1) * p.derivative.eval x
  obtain ⟨a, b, d, hai, hab, hbd, hdi, hfact⟩ :=
    exists_derivative_row_one_factor hc h1
  change p = C 24 * ((X - C a) * (X - C b) * (X - C d)) at hfact
  have habd : a < b ∧ b < d := ⟨hab, hbd⟩
  have heval (x : ℝ) : (row (2 * c - 1) 2).eval x = x * (x + 1) * R x := by
    change (differential (2 * c - 1) (row (2 * c - 1) 1)).eval x = _
    norm_num [differential, R, p]
    ring
  have hsign (x : ℝ) (hx : p.eval x = 0) :
      (row (2 * c - 1) 2).eval x = (x * (x + 1)) ^ 2 * p.derivative.eval x := by
    rw [heval]
    simp only [R, hx, mul_zero, zero_add]
    ring
  have hda : 0 < p.derivative.eval a := by
    have hm : 0 < (a - b) * (a - d) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr habd.1) (by linarith [habd.1, habd.2])
    rw [hfact]
    norm_num [derivative_mul]
    nlinarith only [hm]
  have hdb : p.derivative.eval b < 0 := by
    have hm : (b - a) * (b - d) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr habd.1) (sub_neg.mpr habd.2)
    rw [hfact]
    norm_num [derivative_mul]
    nlinarith only [hm]
  have hdd : 0 < p.derivative.eval d := by
    have hm : 0 < (d - a) * (d - b) :=
      mul_pos (by linarith [habd.1, habd.2]) (sub_pos.mpr habd.2)
    rw [hfact]
    norm_num [derivative_mul]
    nlinarith only [hm]
  have hRa : 0 < (row (2 * c - 1) 2).eval a := by
    rw [hsign a (by rw [hfact]; simp)]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (by linarith [habd.1, habd.2])
      (by linarith))) hda
  have hRb : (row (2 * c - 1) 2).eval b < 0 := by
    rw [hsign b (by rw [hfact]; simp)]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero
      (by linarith [habd.2]) (by linarith [habd.1]))) hdb
  have hRd : 0 < (row (2 * c - 1) 2).eval d := by
    rw [hsign d (by rw [hfact]; simp)]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (ne_of_lt hdi) (by linarith))) hdd
  exact ⟨a, b, d, hai, hab, hbd, hdi, hRa, hRb, hRd⟩

/-- Endpoint signs extend the three interior samples on both sides. -/
private theorem exists_limit_sign_samples {c : ℝ} (hc : (2 * c - 1) ^ 2 < 3 / 2)
    (h1 : 1 < c) :
    ∃ y a b d e : ℝ, y < -1 ∧ -1 < a ∧ a < b ∧ b < d ∧ d < e ∧ e < 0 ∧
      (row (2 * c - 1) 2).eval y < 0 ∧
      0 < (row (2 * c - 1) 2).eval a ∧
      (row (2 * c - 1) 2).eval b < 0 ∧
      0 < (row (2 * c - 1) 2).eval d ∧
      (row (2 * c - 1) 2).eval e < 0 := by
  let p := (row (2 * c - 1) 1).derivative
  let R : ℝ → ℝ := fun x => 2 * (x + c) * p.eval x + x * (x + 1) * p.derivative.eval x
  obtain ⟨a, b, d, hai, hab, hbd, hdi, hRa, hRb, hRd⟩ :=
    exists_limit_interior_samples hc h1
  have habd : a < b ∧ b < d := ⟨hab, hbd⟩
  have heval (x : ℝ) : (row (2 * c - 1) 2).eval x = x * (x + 1) * R x := by
    change (differential (2 * c - 1) (row (2 * c - 1) 1)).eval x = _
    norm_num [differential, R, p]
    ring
  have hRcont : Continuous R := by dsimp [R]; fun_prop
  have hRm : R (-1) < 0 := by
    have he : R (-1) = -8 * (c - 1) ^ 3 := by
      norm_num [R, p, row_one, derivative_mul, derivative_pow]
      ring
    rw [he]
    exact mul_neg_of_neg_of_pos (by norm_num) (pow_pos (sub_pos.mpr h1) 3)
  have hR0 : 0 < R 0 := by
    have he : R 0 = 8 * c ^ 3 := by
      norm_num [R, p, row_one, derivative_mul, derivative_pow]
      ring
    rw [he]
    positivity
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp
    (hRcont.continuousAt.eventually_lt_const hRm)
  let y := -1 - ε / 2
  have hy : y < -1 := by dsimp [y]; linarith
  have hRy : R y < 0 := hnear (by
    simp only [Real.dist_eq, y]
    rw [show -1 - ε / 2 - -1 = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  obtain ⟨η, hη, hnear0⟩ := Metric.eventually_nhds_iff.mp
    (hRcont.continuousAt.eventually_const_lt hR0)
  let e := -(min η (-d)) / 2
  have hmin : 0 < min η (-d) := lt_min hη (neg_pos.mpr hdi)
  have he0 : e < 0 := by dsimp [e]; linarith
  have hde : d < e := by dsimp [e]; have := min_le_right η (-d); linarith
  have hRe : 0 < R e := hnear0 (by
    simp only [Real.dist_eq, sub_zero, e, abs_div, abs_neg,
      abs_of_pos hmin, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := min_le_left η (-d)
    linarith)
  refine ⟨y, a, b, d, e, hy, hai, habd.1, habd.2, hde, he0, ?_, hRa, hRb, hRd, ?_⟩
  · rw [heval]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hRy
  · rw [heval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos he0 (by linarith [hai, habd.1,
      habd.2, hde])) hRe

/-- The left endpoint value of a scaled cubic is the product of its source-level differences. -/
theorem scaledTriple_eval_neg_one (β c r s t : ℝ) :
    (scaledTriple β c r s t).eval (-1) =
      β ^ 2 * (((c - 1) ^ 2 - r) * ((c - 1) ^ 2 - s) * ((c - 1) ^ 2 - t)) := by
  norm_num [scaledTriple, scaledPair, kernel]
  ring

/-- The right endpoint value of a scaled cubic is the product of its source-level differences. -/
theorem scaledTriple_eval_zero (β c r s t : ℝ) :
    (scaledTriple β c r s t).eval 0 =
      β ^ 2 * ((c ^ 2 - r) * (c ^ 2 - s) * (c ^ 2 - t)) := by
  norm_num [scaledTriple, scaledPair, kernel]
  ring

private theorem eventually_forall_eval_same_sign {c x : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hx : (row (2 * c - 1) 2).eval x ≠ 0) :
    ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ K,
      0 < (scaledTriple β c z.1 z.2.1 z.2.2).eval x * (row (2 * c - 1) 2).eval x := by
  apply hK.eventually_forall_of_forall_eventually
  intro z _
  have hcont : ContinuousAt (fun u : ℝ × (ℝ × ℝ × ℝ) =>
      (scaledTriple u.1 c u.2.1 u.2.2.1 u.2.2.2).eval x) (0, z) :=
    Polynomial.continuousAt_eval (d := 6)
      (fun i _ => continuousAt_coeff_scaledTriple c z.1 z.2.1 z.2.2 i)
      (.of_forall fun _ => scaledTriple_natDegree_le _ _ _ _ _) continuousAt_const
  apply (hcont.mul_const ((row (2 * c - 1) 2).eval x)).eventually_const_lt
  change 0 < (scaledTriple 0 c z.1 z.2.1 z.2.2).eval x * _
  rw [scaledTriple_zero]
  exact mul_self_pos.mpr hx

private theorem four_le_card_roots_filter {P : ℝ[X]} (hP : P ≠ 0)
    {l a b d e u : ℝ} (hla : l < a) (hab : a < b) (hbd : b < d)
    (hde : d < e) (heu : e < u)
    (ha : 0 < P.eval a) (hb : P.eval b < 0) (hd : 0 < P.eval d)
    (he : P.eval e < 0) (hu : 0 < P.eval u) :
    4 ≤ (P.roots.filter (l < ·)).card := by
  classical
  obtain ⟨z₁, hz₁, hr₁⟩ := intermediate_value_Ioo' hab.le P.continuous.continuousOn ⟨hb, ha⟩
  obtain ⟨z₂, hz₂, hr₂⟩ := intermediate_value_Ioo hbd.le P.continuous.continuousOn ⟨hb, hd⟩
  obtain ⟨z₃, hz₃, hr₃⟩ := intermediate_value_Ioo' hde.le P.continuous.continuousOn ⟨he, hd⟩
  obtain ⟨z₄, hz₄, hr₄⟩ := intermediate_value_Ioo heu.le P.continuous.continuousOn ⟨he, hu⟩
  have h12 : z₁ < z₂ := hz₁.2.trans hz₂.1
  have h23 : z₂ < z₃ := hz₂.2.trans hz₃.1
  have h34 : z₃ < z₄ := hz₃.2.trans hz₄.1
  let m : Multiset ℝ := z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ z₄ ::ₘ 0
  have hnodup : m.Nodup := by
    simp only [m, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
      or_false, not_or, Multiset.nodup_zero, not_false_eq_true, and_true]
    exact ⟨⟨ne_of_lt h12, ne_of_lt (h12.trans h23), ne_of_lt (h12.trans (h23.trans h34))⟩,
      ⟨⟨ne_of_lt h23, ne_of_lt (h23.trans h34)⟩, ne_of_lt h34⟩⟩
  have hle : m ≤ P.roots.filter (l < ·) := by
    apply (Multiset.le_iff_subset hnodup).mpr
    intro x hx
    simp only [m, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hr₁, hla.trans hz₁.1⟩
    · exact Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hr₂, (hla.trans hab).trans hz₂.1⟩
    · exact Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hr₃,
        ((hla.trans hab).trans hbd).trans hz₃.1⟩
    · exact Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hr₄,
        (((hla.trans hab).trans hbd).trans hde).trans hz₄.1⟩
  simpa only [m, Multiset.card_cons, Multiset.card_zero] using Multiset.card_le_card hle

private theorem card_roots_filter_lt_eq_two_of_signs {P : ℝ[X]} (hs : P.Splits)
    (hlc : HasPosLeadingCoeff P) (hdeg : P.natDegree = 6)
    {y a b d e : ℝ} (hy : y < -1) (ha : -1 < a) (hab : a < b)
    (hbd : b < d) (hde : d < e) (he : e < 0)
    (hPy : P.eval y < 0) (hPm : 0 < P.eval (-1)) (hPa : 0 < P.eval a)
    (hPb : P.eval b < 0) (hPd : 0 < P.eval d) (hPe : P.eval e < 0)
    (hP0 : 0 < P.eval 0) : (P.roots.filter (· < -1)).card = 2 := by
  have hne : P ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  have hfour := four_le_card_roots_filter hne ha hab hbd hde he hPa hPb hPd hPe hP0
  have hpartition := card_roots_filter_gt_add_le_of_splits hs (-1)
  have hfilters : P.roots.filter (· ≤ -1) = P.roots.filter (· < -1) := by
    apply Multiset.filter_congr
    intro x hx
    have hxne : x ≠ -1 := by
      intro heq
      exact hPm.ne' (heq ▸ (mem_roots hne).mp hx)
    exact ⟨fun h => lt_of_le_of_ne h hxne, fun h => h.le⟩
  rw [hfilters, hdeg] at hpartition
  have htwo : (P.roots.filter (· < -1)).card ≤ 2 := by lia
  obtain ⟨z, hz, hr⟩ := intermediate_value_Ioo hy.le P.continuous.continuousOn ⟨hPy, hPm⟩
  have hzmem : z ∈ P.roots.filter (· < -1) :=
    Multiset.mem_filter.mpr ⟨(mem_roots hne).mpr hr, hz.2⟩
  have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hzmem⟩
  have heven := (hs.eval_pos_iff_even_card_roots_gt hlc hPm.ne').mp hPm
  obtain ⟨k, hk⟩ := heven
  lia

private theorem eventually_forall_scaledTriple_coeff_six_pos {c : ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) : ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ K,
      0 < (scaledTriple β c z.1 z.2.1 z.2.2).coeff 6 := by
  apply hK.eventually_forall_of_forall_eventually
  intro z _
  apply (continuousAt_coeff_scaledTriple c z.1 z.2.1 z.2.2 6).eventually_const_lt
  change 0 < (scaledTriple 0 c z.1 z.2.1 z.2.2).coeff 6
  rw [scaledTriple_zero, ← show (row (2 * c - 1) 2).natDegree = 6 from
    (row_natDegree_leadingCoeff _ _).1, coeff_natDegree,
    (row_natDegree_leadingCoeff _ _).2]
  norm_num

private theorem scaledTriple_two_exterior_roots_of_samples {β c r s t y a b d e : ℝ}
    (h1 : 1 < c) (hβ : 0 < β)
    (hr : r < (c - 1) ^ 2) (hsJ : s < (c - 1) ^ 2) (ht : t < (c - 1) ^ 2)
    (hy : y < -1) (ha : -1 < a) (hab : a < b) (hbd : b < d) (hde : d < e) (he : e < 0)
    (hPy : (row (2 * c - 1) 2).eval y < 0)
    (hPa : 0 < (row (2 * c - 1) 2).eval a)
    (hPb : (row (2 * c - 1) 2).eval b < 0)
    (hPd : 0 < (row (2 * c - 1) 2).eval d)
    (hPe : (row (2 * c - 1) 2).eval e < 0)
    (hprody : 0 < (scaledTriple β c r s t).eval y * (row (2 * c - 1) 2).eval y)
    (hproda : 0 < (scaledTriple β c r s t).eval a * (row (2 * c - 1) 2).eval a)
    (hprodb : 0 < (scaledTriple β c r s t).eval b * (row (2 * c - 1) 2).eval b)
    (hprodd : 0 < (scaledTriple β c r s t).eval d * (row (2 * c - 1) 2).eval d)
    (hprode : 0 < (scaledTriple β c r s t).eval e * (row (2 * c - 1) 2).eval e)
    (htop : 0 < (scaledTriple β c r s t).coeff 6)
    (hs : (scaledTriple β c r s t).Splits) :
    ((scaledTriple β c r s t).roots.filter (· < -1)).card = 2 := by
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero (scaledTriple_natDegree_le β c r s t)
    (ne_of_gt htop)
  apply card_roots_filter_lt_eq_two_of_signs hs
    (by change 0 < (scaledTriple β c r s t).leadingCoeff
        rw [leadingCoeff, hdeg]
        exact htop) hdeg hy ha hab hbd hde he
  · exact neg_of_mul_pos_left hprody hPy.le
  · rw [scaledTriple_eval_neg_one]
    exact mul_pos (sq_pos_of_pos hβ) (mul_pos
      (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hsJ))
      (sub_pos.mpr ht))
  · exact pos_of_mul_pos_left hproda hPa.le
  · exact neg_of_mul_pos_left hprodb hPb.le
  · exact pos_of_mul_pos_left hprodd hPd.le
  · exact neg_of_mul_pos_left hprode hPe.le
  · rw [scaledTriple_eval_zero]
    have hp (v : ℝ) (hv : v < (c - 1) ^ 2) : 0 < c ^ 2 - v := by nlinarith
    exact mul_pos (sq_pos_of_pos hβ) (mul_pos (mul_pos (hp r hr) (hp s hsJ)) (hp t ht))

private theorem eventually_two_exterior_roots_of_samples {c y a b d e : ℝ}
    (h1 : 1 < c) {J : Set ℝ} (hsub : J ⊆ Ioo 0 ((c - 1) ^ 2))
    (hy : y < -1) (ha : -1 < a) (hab : a < b) (hbd : b < d) (hde : d < e) (he : e < 0)
    (hPy : (row (2 * c - 1) 2).eval y < 0)
    (hPa : 0 < (row (2 * c - 1) 2).eval a)
    (hPb : (row (2 * c - 1) 2).eval b < 0)
    (hPd : 0 < (row (2 * c - 1) 2).eval d)
    (hPe : (row (2 * c - 1) 2).eval e < 0)
    (hsigns : ∀ᶠ β in 𝓝 (0 : ℝ), ∀ x, (x = y ∨ x = a ∨ x = b ∨ x = d ∨ x = e) →
      ∀ z ∈ J ×ˢ (J ×ˢ J),
        0 < (scaledTriple β c z.1 z.2.1 z.2.2).eval x * (row (2 * c - 1) 2).eval x)
    (htop : ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ J ×ˢ (J ×ˢ J),
      0 < (scaledTriple β c z.1 z.2.1 z.2.2).coeff 6)
    (hsplit : ∀ᶠ β in 𝓝 (0 : ℝ), ∀ z ∈ J ×ˢ (J ×ˢ J),
      (scaledTriple β c z.1 z.2.1 z.2.2).Splits) :
    ∀ᶠ β in 𝓝 (0 : ℝ), 0 < β → ∀ r ∈ J, ∀ s ∈ J, ∀ t ∈ J,
      ((scaledTriple β c r s t).roots.filter (· < -1)).card = 2 := by
  apply (hsigns.and (htop.and hsplit)).mono
  rintro β ⟨hsigns, htop, hs⟩ hβ r hr s hsJ t ht
  have hz : (r, s, t) ∈ J ×ˢ (J ×ˢ J) := ⟨hr, hsJ, ht⟩
  exact scaledTriple_two_exterior_roots_of_samples (β := β) (c := c)
    (r := r) (s := s) (t := t) (y := y) (a := a) (b := b) (d := d) (e := e) h1 hβ
    (hsub hr).2 (hsub hsJ).2 (hsub ht).2 hy ha hab hbd hde he hPy hPa hPb hPd hPe
    (hsigns y (Or.inl rfl) (r, s, t) hz) (hsigns a (Or.inr (Or.inl rfl)) (r, s, t) hz)
    (hsigns b (Or.inr (Or.inr (Or.inl rfl))) (r, s, t) hz)
    (hsigns d (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (r, s, t) hz)
    (hsigns e (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (r, s, t) hz)
    (htop (r, s, t) hz) (hs (r, s, t) hz)

private theorem eventually_scaledTriple_two_exterior_roots {c : ℝ}
    (hc : (2 * c - 1) ^ 2 < 3 / 2) (h1 : 1 < c)
    {J : Set ℝ} (hJ : IsCompact J) (hsub : J ⊆ Ioo 0 ((c - 1) ^ 2)) :
    ∀ᶠ β in 𝓝 (0 : ℝ), 0 < β → ∀ r ∈ J, ∀ s ∈ J, ∀ t ∈ J,
      ((scaledTriple β c r s t).roots.filter (· < -1)).card = 2 := by
  classical
  obtain ⟨y, a, b, d, e, hy, ha, hab, hbd, hde, he, hPy, hPa, hPb, hPd, hPe⟩ :=
    exists_limit_sign_samples hc h1
  let K := J ×ˢ (J ×ˢ J)
  have hK : IsCompact K := hJ.prod (hJ.prod hJ)
  have hy' := eventually_forall_eval_same_sign (c := c) (x := y) hK hPy.ne
  have ha' := eventually_forall_eval_same_sign (c := c) (x := a) hK hPa.ne'
  have hb' := eventually_forall_eval_same_sign (c := c) (x := b) hK hPb.ne
  have hd' := eventually_forall_eval_same_sign (c := c) (x := d) hK hPd.ne'
  have he' := eventually_forall_eval_same_sign (c := c) (x := e) hK hPe.ne
  have hsigns : ∀ᶠ β in 𝓝 (0 : ℝ),
      ∀ x, (x = y ∨ x = a ∨ x = b ∨ x = d ∨ x = e) → ∀ z ∈ K,
        0 < (scaledTriple β c z.1 z.2.1 z.2.2).eval x * (row (2 * c - 1) 2).eval x := by
    apply (hy'.and (ha'.and (hb'.and (hd'.and he')))).mono
    rintro β ⟨hy', ha', hb', hd', he'⟩ x hx z hz
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hy' z hz
    · exact ha' z hz
    · exact hb' z hz
    · exact hd' z hz
    · exact he' z hz
  have htop := eventually_forall_scaledTriple_coeff_six_pos (c := c) hK
  have hsplit := eventually_forall_scaledTriple_splits hc (by linarith) (ne_of_gt h1) hK
  exact eventually_two_exterior_roots_of_samples h1 hsub hy ha hab hbd hde he
    hPy hPa hPb hPd hPe hsigns htop hsplit

/-- In the right exterior kernel regime, one uniform parameter bound preserves every source
degree while every cubic source image has exactly two roots below `-1`, with multiplicity.
This is the odd-source obstruction to the even-source bound of one root on each side. -/
theorem odd_source_exterior_roots {c : ℝ} (h1 : 1 < c)
    (hc : c < (2 + Real.sqrt 6) / 4) {J : Set ℝ}
    (hJ : IsCompact J) (hsub : J ⊆ Ioo 0 ((c - 1) ^ 2)) :
    ∃ δ > 0, ∀ β, 0 < β → β < δ →
      (∀ p : ℝ[X], IsRealRootedIn J p →
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) (kernel c) p).Splits) ∧
      (∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree = 3 →
        ((derivProductPowMap (X * (X + 1)) (betaCoeff β) (kernel c) p).roots.filter
          (· < -1)).card = 2) := by
  have hsq : (2 * c - 1) ^ 2 < 3 / 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    have hlt : (2 * c - 1) ^ 2 < (Real.sqrt 6 / 2) ^ 2 :=
      (sq_lt_sq₀ (by linarith : 0 ≤ 2 * c - 1) (by positivity)).mpr (by linarith)
    nlinarith only [hlt, hs]
  obtain ⟨δ₁, hδ₁, hpres⟩ := smallParameterPreserving_of_sq_lt hsq
    (by linarith) (ne_of_gt h1) hJ.isBounded (fun r hr => (hsub hr).1.le)
  obtain ⟨δ₂, hδ₂, hcount⟩ := Metric.eventually_nhds_iff.mp
    (eventually_scaledTriple_two_exterior_roots hsq h1 hJ hsub)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun β hβ hsmall =>
    ⟨hpres β hβ (hsmall.trans_le (min_le_left _ _)), ?_⟩⟩
  intro p hp hpd
  have hcard : p.roots.card = 3 := by rw [← hp.splits.natDegree_eq_card_roots, hpd]
  obtain ⟨r, s, t, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hr : r ∈ J := hp.mem_of_mem_roots (by rw [hroots]; simp)
  have hs : s ∈ J := hp.mem_of_mem_roots (by rw [hroots]; simp)
  have ht : t ∈ J := hp.mem_of_mem_roots (by rw [hroots]; simp)
  have hfact : p = C p.leadingCoeff * ((X - C r) * ((X - C s) * (X - C t))) := by
    simpa only [hroots, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
      using hp.splits.eq_prod_roots
  have hres := hcount (y := β) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hβ] using
      hsmall.trans_le (min_le_right δ₁ δ₂)) hβ s hs t ht r hr
  rw [scaledTriple_eq hβ.ne', roots_C_mul _ (pow_ne_zero 2 hβ.ne')] at hres
  rw [hfact, linearMap_C_mul, roots_C_mul _ (leadingCoeff_ne_zero.mpr hp.ne_zero),
    derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
    derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
    derivProductPowMap_X_sub_C (betaCoeff_zero β)]
  exact hres

end RealRooted.QuadraticProduct
