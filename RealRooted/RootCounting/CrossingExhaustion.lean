module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.RootCountFinite
import RealRooted.RootMultiplicityMatching
import RealRooted.SameDegreeMultiplicityLowerCount

/-!
# Finite crossing exhaustion

This file isolates the discrete equality case used in root-crossing arguments.
If a sequence of natural-valued chamber counts can drop by at most the
multiplicity of each successive crossing, then its total endpoint drop is at
most the total crossing multiplicity. When the reverse inequality is supplied
by an external crossing budget, every crossing must be an exact downward jump
of its full multiplicity.
-/

public section

open Polynomial Topology

namespace RealRooted

/-- Counting multiplicities over the distinct elements satisfying a predicate
recovers the predicate count in the original multiset. -/
theorem sum_count_filter_toFinset_eq_countP
    {α : Type*} [DecidableEq α] (s : Multiset α) (p : α → Prop)
    [DecidablePred p] :
    ∑ a ∈ s.toFinset.filter p, s.count a = s.countP p := by
  rw [Multiset.countP_eq_card_filter,
    ← Multiset.toFinset_sum_count_eq (s.filter p)]
  refine Finset.sum_congr ?_ ?_
  · ext a
    simp
  · intro a ha
    rw [Multiset.count_filter_of_pos]
    exact (by simpa using ha : a ∈ s ∧ p a).2

/-- If all chamber-count drops are bounded by their crossing multiplicities,
and the endpoint drop exhausts the total multiplicity budget, then every
crossing is a downward jump of its full multiplicity. -/
theorem nat_crossing_exhaustion
    {K : ℕ} {N m : ℕ → ℕ} {D : ℕ}
    (hjump : ∀ i < K, N i ≤ N (i + 1) + m i)
    (hend : N 0 = N K + D)
    (hbudget : ∑ i ∈ Finset.range K, m i ≤ D) :
    ∀ i < K, N i = N (i + 1) + m i := by
  intro i hi
  by_contra hne
  have hlt := Finset.sum_lt_sum (f := fun j => (N j : ℤ) - N (j + 1)) (g := fun j => (m j : ℤ))
    (fun j hj => by have := hjump j (Finset.mem_range.1 hj); lia)
    ⟨i, Finset.mem_range.2 hi, by have := hjump i hi; lia⟩
  rw [Finset.sum_range_sub' (fun j => (N j : ℤ))] at hlt
  have hb : (∑ j ∈ Finset.range K, (m j : ℤ)) ≤ D := by exact_mod_cast hbudget
  lia

/-- Nearby members of a bounded-degree, coefficient-continuous polynomial
family that split and have the same degree can change the strict-upper root
count only through roots at the threshold. In particular the count at the
base parameter is at most the nearby count and the difference is bounded
by the multiplicity at the threshold. -/
theorem eventually_card_roots_filter_gt_bounds_of_continuous_coeff
    {T : Type*} [TopologicalSpace T] (p : T → ℝ[X]) {t : T} {n : ℕ}
    (hdegree : ∀ u, (p u).natDegree ≤ n) (ht : (p t).natDegree = n)
    (hcoeff : ∀ i, Continuous fun u => (p u).coeff i) (hs : (p t).Splits) (x : ℝ) :
    ∀ᶠ u in 𝓝 t, (p u).Splits → (p u).natDegree = n →
      ((p t).roots.filter (x < ·)).card ≤ ((p u).roots.filter (x < ·)).card ∧
      ((p u).roots.filter (x < ·)).card ≤
        ((p t).roots.filter (x < ·)).card + (p t).roots.count x := by
  classical
  obtain ⟨η, hη, hdist⟩ :=
    Multiset.exists_pos_le_abs_sub_of_forall_mem_ne ((p t).roots.filter (· ≠ x)) x
      (fun r hr => (Multiset.mem_filter.mp hr).2)
  obtain ⟨ρ, hρ, hρη, hsep⟩ :=
    Multiset.exists_pos_lt_and_two_mul_le_abs_sub_toFinset (p t).roots hη
  filter_upwards [
    eventually_forall_root_count_le_card_filter_near_of_continuous_coeff
      p hdegree ht hcoeff hs ρ hρ] with u hu
  intro hus hud
  have hcard : (p u).roots.card = (p t).roots.card := by
    rw [← hus.natDegree_eq_card_roots, ← hs.natDegree_eq_card_roots, hud, ht]
  have hmatch := Multiset.rel_of_forall_le_count_of_card_eq hsep (hu hus) hcard
  have haway : ∀ r ∈ (p t).roots, r ≠ x → ρ ≤ |r - x| :=
    fun r hr hrx => hρη.le.trans (hdist r (Multiset.mem_filter.mpr ⟨hr, hrx⟩))
  exact ⟨Multiset.card_filter_gt_le_of_rel_abs_sub_lt_of_gt_sep
    (fun r hr hxr => haway r hr (ne_of_gt hxr)) hmatch,
    Multiset.card_filter_gt_le_add_count_of_rel_abs_sub_lt haway hmatch⟩

private theorem monotoneOn_Icc_of_local_sides {a b : ℝ} {N : ℝ → ℕ}
    (hlocal : ∀ t ∈ Set.Icc a b, ∃ ε > 0, ∀ u ∈ Set.Icc a b,
      |u - t| < ε → (u ≤ t → N u ≤ N t) ∧ (t ≤ u → N t ≤ N u)) :
    MonotoneOn N (Set.Icc a b) := by
  intro l hl r hr hlr
  let E := {t ∈ Set.Icc l r | N l ≤ N t}
  have hlE : l ∈ E := ⟨⟨le_rfl, hlr⟩, le_rfl⟩
  have hEne : E.Nonempty := ⟨l, hlE⟩
  have hEbd : BddAbove E := ⟨r, fun t ht => ht.1.2⟩
  let c := sSup E
  have hlc : l ≤ c := le_csSup hEbd hlE
  have hcr : c ≤ r := csSup_le hEne fun t ht => ht.1.2
  have hc : c ∈ Set.Icc a b := ⟨hl.1.trans hlc, hcr.trans hr.2⟩
  obtain ⟨ε, hε, hnear⟩ := hlocal c hc
  obtain ⟨v, hvE, hvc⟩ := exists_lt_of_lt_csSup hEne (show c - ε < sSup E by linarith)
  have hvc' : v ≤ c := le_csSup hEbd hvE
  have hv : v ∈ Set.Icc a b := ⟨hl.1.trans hvE.1.1, hvE.1.2.trans hr.2⟩
  have hvdist : |v - c| < ε := by rw [abs_of_nonpos (sub_nonpos.mpr hvc')]; linarith
  have hlN : N l ≤ N c := hvE.2.trans ((hnear v hv hvdist).1 hvc')
  have hrc : r ≤ c := by
    by_contra! hcr'
    obtain ⟨u, hcu, hu⟩ := exists_between (lt_min hcr' (lt_add_of_pos_right c hε))
    have hur : u ≤ r := (hu.trans_le (min_le_left _ _)).le
    have huI : u ∈ Set.Icc a b := ⟨hl.1.trans (hlc.trans hcu.le), hur.trans hr.2⟩
    have hudist : |u - c| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcu.le)]
      linarith [hu.trans_le (min_le_right r (c + ε))]
    have huE : u ∈ E :=
      ⟨⟨hlc.trans hcu.le, hur⟩, hlN.trans ((hnear u huI hudist).2 hcu.le)⟩
    exact hcu.not_ge (le_csSup hEbd huE)
  simpa only [le_antisymm hcr hrc] using hlN

/-- If the endpoint drop exhausts a finite budget of crossings, a locally
bounded count is antitone throughout the interval. At each parameter the
nearby count lies between the count there and that count plus the local
crossing weight. The crossing set excludes the initial endpoint. -/
theorem antitoneOn_of_local_crossing_bounds {a b : ℝ} (hab : a ≤ b)
    {N weight : ℝ → ℕ} (crossings : Finset ℝ)
    (hcrossings : ∀ t ∈ crossings, t ∈ Set.Ioc a b)
    (hsupport : ∀ t ∈ Set.Icc a b, t ∉ crossings → weight t = 0)
    (hlocal : ∀ t ∈ Set.Icc a b, ∃ ε > 0, ∀ u ∈ Set.Icc a b,
      |u - t| < ε → N t ≤ N u ∧ N u ≤ N t + weight t)
    (hbudget : N b + ∑ t ∈ crossings, weight t ≤ N a) :
    AntitoneOn N (Set.Icc a b) := by
  classical
  let C := fun t => ∑ s ∈ crossings.filter (· ≤ t), weight s
  have hC : Monotone C := by
    intro u v huv
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.trans huv⟩)
      (fun _ _ _ => Nat.zero_le _)
  have hweight {u t : ℝ} (ht : t ∈ Set.Icc a b) (hut : u < t) :
      C u + weight t ≤ C t := by
    by_cases hmem : t ∈ crossings
    · have hnot : t ∉ crossings.filter (· ≤ u) := fun h =>
        hut.not_ge (Finset.mem_filter.mp h).2
      have hsubset : insert t (crossings.filter (· ≤ u)) ⊆ crossings.filter (· ≤ t) := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact Finset.mem_filter.mpr ⟨hmem, le_rfl⟩
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.trans hut.le⟩
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := weight) hsubset
        (fun _ _ _ => Nat.zero_le _)
      simpa only [Finset.sum_insert hnot, add_comm, C] using hsum
    · simpa only [hsupport t ht hmem, add_zero] using hC hut.le
  let H := fun t => N t + C t
  have hH : MonotoneOn H (Set.Icc a b) := by
    apply monotoneOn_Icc_of_local_sides
    intro t ht
    obtain ⟨ε, hε, hε'⟩ := hlocal t ht
    refine ⟨ε, hε, fun u hu hdist => ⟨?_, ?_⟩⟩
    · intro hut
      rcases lt_or_eq_of_le hut with hut | rfl
      · exact by dsimp [H]; have := hweight ht hut; have := (hε' u hu hdist).2; lia
      · rfl
    · intro htu
      exact add_le_add (hε' u hu hdist).1 (hC htu)
  have hCa : C a = 0 := by
    have hf : crossings.filter (· ≤ a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun t ht => (hcrossings t ht).1.not_ge
    simp [C, hf]
  have hCb : C b = ∑ t ∈ crossings, weight t := by
    have hf : crossings.filter (· ≤ b) = crossings :=
      Finset.filter_eq_self.mpr fun t ht => (hcrossings t ht).2
    simp [C, hf]
  have hends : H b ≤ H a := by simpa [H, hCb, hCa] using hbudget
  intro u hu v hv huv
  have hvu : H v ≤ H u :=
    ((hH hv ⟨hab, le_rfl⟩ hv.2).trans hends).trans (hH ⟨le_rfl, hab⟩ hu hu.1)
  have hCu := hC huv
  change N v + C v ≤ N u + C u at hvu
  lia

/-- For a coefficient-continuous family of split polynomials of constant
degree on a compact parameter interval, a finite crossing budget equal to
the endpoint drop forces the strict-upper root count to be antitone. -/
theorem antitoneOn_card_roots_filter_gt_of_crossing_budget
    (p : ℝ → ℝ[X]) {a b x : ℝ} {n : ℕ} (hab : a ≤ b)
    (hdegree : ∀ u, (p u).natDegree ≤ n)
    (hfull : ∀ u ∈ Set.Icc a b, (p u).natDegree = n)
    (hcoeff : ∀ i, Continuous fun u => (p u).coeff i)
    (hs : ∀ u ∈ Set.Icc a b, (p u).Splits) (crossings : Finset ℝ)
    (hcrossings : ∀ t ∈ crossings, t ∈ Set.Ioc a b)
    (hsupport : ∀ t ∈ Set.Icc a b, t ∉ crossings → x ∉ (p t).roots)
    (hbudget : ((p b).roots.filter (x < ·)).card + ∑ t ∈ crossings, (p t).roots.count x ≤
      ((p a).roots.filter (x < ·)).card) :
    AntitoneOn (fun t => ((p t).roots.filter (x < ·)).card) (Set.Icc a b) := by
  refine antitoneOn_of_local_crossing_bounds hab crossings hcrossings
    (fun t ht hnot => Multiset.count_eq_zero.mpr (hsupport t ht hnot)) ?_ hbudget
  intro t ht
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_card_roots_filter_gt_bounds_of_continuous_coeff
      p hdegree (hfull t ht) hcoeff (hs t ht) x)
  exact ⟨ε, hε, fun u hu hdist => hnear (by simpa only [Real.dist_eq] using hdist)
    (hs u hu) (hfull u hu)⟩

/-- Descartes' rule bounds the crossing budget when evaluation at the
threshold is a polynomial in the parameter. If the endpoint drop already
meets that bound, the strict-upper root count is antitone. -/
theorem antitoneOn_card_roots_filter_gt_of_signVariations
    (p : ℝ → ℝ[X]) (q : ℝ[X]) {a b x : ℝ} {n : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hdegree : ∀ u, (p u).natDegree ≤ n)
    (hfull : ∀ u ∈ Set.Icc a b, (p u).natDegree = n)
    (hcoeff : ∀ i, Continuous fun u => (p u).coeff i)
    (hs : ∀ u ∈ Set.Icc a b, (p u).Splits)
    (heval : ∀ t ∈ Set.Icc a b, q.eval t = (p t).eval x)
    (hleft : ¬ (p a).IsRoot x)
    (hmultiplicity : ∀ t ∈ Set.Ioc a b, (p t).roots.count x ≤ q.roots.count t)
    (hbudget : ((p b).roots.filter (x < ·)).card + q.signVariations ≤
      ((p a).roots.filter (x < ·)).card) :
    AntitoneOn (fun t => ((p t).roots.filter (x < ·)).card) (Set.Icc a b) := by
  classical
  let S := q.roots.toFinset.filter (fun t => t ∈ Set.Ioc a b)
  have hS (t : ℝ) (ht : t ∈ S) : t ∈ Set.Ioc a b := (Finset.mem_filter.mp ht).2
  have hq : q ≠ 0 := by
    intro hq
    apply hleft
    rw [IsRoot, ← heval a ⟨le_rfl, hab⟩, hq, eval_zero]
  have hsupport (t : ℝ) (ht : t ∈ Set.Icc a b) (hnot : t ∉ S) : x ∉ (p t).roots := by
    intro hroot
    have htne : a ≠ t := fun h => hleft (h ▸ isRoot_of_mem_roots hroot)
    have hqt : q.IsRoot t := by
      rw [IsRoot, heval t ht]
      exact (isRoot_of_mem_roots hroot).eq_zero
    have hmem := Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hqt)
    exact hnot (Finset.mem_filter.mpr ⟨hmem, ⟨lt_of_le_of_ne ht.1 htne, ht.2⟩⟩)
  have hsum : ∑ t ∈ S, (p t).roots.count x ≤ q.signVariations := by
    calc
      _ ≤ ∑ t ∈ S, q.roots.count t :=
        Finset.sum_le_sum fun t ht => hmultiplicity t (hS t ht)
      _ ≤ ∑ t ∈ q.roots.toFinset.filter (0 < ·), q.roots.count t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ha.trans_lt (hS t ht).1⟩
        · exact fun _ _ _ => Nat.zero_le _
      _ = q.roots.countP (0 < ·) := sum_count_filter_toFinset_eq_countP q.roots (0 < ·)
      _ ≤ q.signVariations := roots_countP_pos_le_signVariations q
  exact antitoneOn_card_roots_filter_gt_of_crossing_budget p hab hdegree hfull hcoeff hs S
    hS hsupport ((Nat.add_le_add_left hsum _).trans hbudget)

end RealRooted
