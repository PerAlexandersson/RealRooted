module

public import RealRooted.RootLocation.Basic
public import Mathlib.Topology.Order.Real
import RealRooted.RootLocation.Closed
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.WagnerRightSum.Sign
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Boundary values for even-degree interval sources

To extend a positive-evaluation root-location conclusion to zero evaluation, move one copy of
the distinguished source root towards another point of the source interval. Induction on its
multiplicity reduces to a strictly positive evaluation. In the last step, an odd-degree
quotient supplies a root on the required side. Bounded-degree closure then gives the boundary
conclusion. Singleton sources are handled separately.

This is the endpoint-zero argument of the unpublished manuscript tracked in
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374).
-/

public section

open Polynomial Set Filter Topology

namespace RealRooted

/-- An odd-degree positive-leading polynomial nonzero at `c` has a root whose linear factor
at `c` has the same sign as the polynomial. -/
private theorem exists_root_mul_eval_pos {q : ℝ[X]} (hq : q ≠ 0) (hs : q.Splits)
    (hm : q.Monic) (ho : Odd q.natDegree) {c : ℝ} (hc : q.eval c ≠ 0) :
    ∃ a ∈ q.roots, 0 < (c - a) * q.eval c := by
  by_contra h
  push Not at h
  have hrootne : ∀ a ∈ q.roots, a ≠ c := fun a ha hac ↦ hc (hac ▸ (mem_roots hq).mp ha)
  rcases hc.lt_or_gt with hneg | hpos
  · have hlt : ∀ a ∈ q.roots, a < c := by
      intro a ha
      have := h a ha
      have := hrootne a ha
      exact lt_of_le_of_ne (by nlinarith) (hrootne a ha)
    have := eval_pos_of_all_roots_lt hq hs (hasPosLeadingCoeff_of_monic hm) hlt
    linarith
  · have hgt : ∀ a ∈ q.roots, c < a := by
      intro a ha
      have := h a ha
      have := hrootne a ha
      exact lt_of_le_of_ne (by nlinarith) (hrootne a ha).symm
    have hfilter : q.roots.filter (c < ·) = q.roots := Multiset.filter_eq_self.mpr hgt
    have hodd : Odd (q.roots.filter (c < ·)).card := by
      rw [hfilter, ← hs.natDegree_eq_card_roots]
      exact ho
    have := (hs.eval_neg_iff_odd_card_roots_gt (hasPosLeadingCoeff_of_monic hm) hc).mpr hodd
    linarith

/-- Move a single source root inside the interval and pass its root-location conclusion to
the limit. Either all moved images are already available, or their source evaluation is positive.
-/
private theorem isRealRootedIn_map_of_move_root {J S : Set ℝ} (hJ : J.OrdConnected)
    (hS : IsClosed S) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {p q : ℝ[X]} {c a : ℝ} {n N : ℕ}
    (hcJ : c ∈ J) (haJ : a ∈ J) (hac : a ≠ c) (hq : IsRealRootedIn J q)
    (hqm : q.Monic) (hqd : q.natDegree + 1 = n) (hfact : (X - C c) * q = p)
    (hp0 : T p ≠ 0)
    (hdeg : ∀ f : ℝ[X], f.Monic → IsRealRootedIn J f → f.natDegree = n →
      (T f).natDegree ≤ N)
    (hpos : ∀ f : ℝ[X], f.Monic → IsRealRootedIn J f → f.natDegree = n →
      0 < f.eval c → IsRealRootedIn S (T f))
    (ha : q.eval c = 0 ∨ 0 < (c - a) * q.eval c)
    (hzero : ∀ r ∈ J, r ≠ c → q.eval c = 0 →
      IsRealRootedIn S (T ((X - C r) * q))) : IsRealRootedIn S (T p) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let r : ℕ → ℝ := fun k ↦ c + ε k * (a - c)
  have hepos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hele (k : ℕ) : ε k ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hrJ (k : ℕ) : r k ∈ J := by
    have h := hJ.convex hcJ haJ (sub_nonneg.mpr (hele k)) (hepos k).le
      (sub_add_cancel 1 (ε k))
    convert h using 1
    dsimp [r]
    ring
  have hrc (k : ℕ) : r k ≠ c := by
    dsimp [r]
    intro h
    have h0 : ε k * (a - c) = 0 := by linarith
    exact hac (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hepos k).ne'))
  let P : ℕ → ℝ[X] := fun k ↦ (X - C (r k)) * q
  have hPm (k : ℕ) : (P k).Monic := (monic_X_sub_C _).mul hqm
  have hPJ (k : ℕ) : IsRealRootedIn J (P k) := (IsRealRootedIn.X_sub_C (hrJ k)).mul hq
  have hPd (k : ℕ) : (P k).natDegree = n := by
    change ((X - C (r k)) * q).natDegree = n
    rw [natDegree_mul (X_sub_C_ne_zero _) hq.ne_zero, natDegree_X_sub_C]
    lia
  have hPS (k : ℕ) : IsRealRootedIn S (T (P k)) := by
    rcases ha with hqzero | hsign
    · exact hzero (r k) (hrJ k) (hrc k) hqzero
    · apply hpos (P k) (hPm k) (hPJ k) (hPd k)
      have hprod := mul_pos (hepos k) hsign
      simpa only [P, eval_mul, eval_sub, eval_X, eval_C] using
        (show 0 < (c - r k) * q.eval c by dsimp [r]; nlinarith [hprod])
  have hlin (k : ℕ) : T (P k) = T p + C (c - r k) * T q := by
    have hid : P k = p + C (c - r k) * q := by
      rw [← hfact, map_sub]
      dsimp [P]
      ring
    rw [hid, map_add, linearMap_C_mul]
  have hrLim : Tendsto r atTop (𝓝 c) := by
    simpa only [r, ε, zero_mul, add_zero] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (a - c))
  apply IsRealRootedIn.of_tendsto_eval hS hp0
    (fun k ↦ hdeg (P k) (hPm k) (hPJ k) (hPd k)) hPS
  intro z
  simp only [hlin, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    eval_add, eval_mul, eval_C, Complex.ofRealHom_eq_coe]
  have hzlim := (Complex.continuous_ofReal.tendsto 0).comp
    (show Tendsto (fun k ↦ c - r k) atTop (𝓝 0) by
      simpa only [sub_self] using (tendsto_const_nhds (x := c)).sub hrLim)
  simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero] using
    tendsto_const_nhds.add (hzlim.mul_const ((T q).map Complex.ofRealHom |>.eval z))

/-- For monic sources of a fixed positive even degree in an interval, a closed root-location
conclusion valid at positive source evaluation extends to zero evaluation. The singleton-source
case and bounded output degree are explicit; no assumption on simple roots is used. -/
theorem isRealRootedIn_map_of_even_eval_eq_zero {J S : Set ℝ} (hJ : J.OrdConnected)
    (hS : IsClosed S) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {n N : ℕ} (hn : Even n)
    {c : ℝ}
    (hne : ∀ p : ℝ[X], p.Monic → IsRealRootedIn J p → p.natDegree = n → T p ≠ 0)
    (hdeg : ∀ p : ℝ[X], p.Monic → IsRealRootedIn J p → p.natDegree = n →
      (T p).natDegree ≤ N)
    (hpos : ∀ p : ℝ[X], p.Monic → IsRealRootedIn J p → p.natDegree = n →
      0 < p.eval c → IsRealRootedIn S (T p))
    (hsingle : ∀ p : ℝ[X], p.Monic → IsRealRootedIn {c} p → p.natDegree = n →
      IsRealRootedIn S (T p))
    {p : ℝ[X]} (hpm : p.Monic) (hp : IsRealRootedIn J p) (hpn : p.natDegree = n)
    (hpc : p.eval c = 0) : IsRealRootedIn S (T p) := by
  suffices h : ∀ m : ℕ, ∀ p : ℝ[X], p.roots.count c = m → p.Monic →
      IsRealRootedIn J p → p.natDegree = n → p.eval c = 0 → IsRealRootedIn S (T p) from
    h _ p rfl hpm hp hpn hpc
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hcount hpm hp hpn hpc
    by_cases hJc : J ⊆ {c}
    · exact hsingle p hpm (hp.mono hJc) hpn
    have hcJ : c ∈ J := hp.mem_of_isRoot hpc
    let q := p /ₘ (X - C c)
    have hfact : (X - C c) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hpc
    have hq : IsRealRootedIn J q := (IsRealRootedIn.mul_iff.mp (by rw [hfact]; exact hp)).2
    have hqm : q.Monic := by
      have hl := congrArg leadingCoeff hfact
      change q.leadingCoeff = 1
      simpa only [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, hpm.leadingCoeff] using hl
    have hqd : q.natDegree + 1 = n := by
      rw [← hpn, ← hfact, natDegree_mul (X_sub_C_ne_zero c) hq.ne_zero,
        natDegree_X_sub_C]
      lia
    have hroots : p.roots = c ::ₘ q.roots := by
      rw [← hfact, roots_mul (mul_ne_zero (X_sub_C_ne_zero c) hq.ne_zero), roots_X_sub_C]
      rfl
    have hqc : q.roots.count c < m := by
      rw [hroots, Multiset.count_cons_self] at hcount
      lia
    obtain ⟨a, haJ, hac, ha⟩ : ∃ a ∈ J, a ≠ c ∧
        (q.eval c = 0 ∨ 0 < (c - a) * q.eval c) := by
      by_cases hqce : q.eval c = 0
      · obtain ⟨a, haJ, hac⟩ : ∃ a ∈ J, a ≠ c := by
          simpa only [Set.subset_def, Set.mem_singleton_iff, not_forall,
            not_imp, exists_prop] using hJc
        exact ⟨a, haJ, hac, Or.inl hqce⟩
      · have ho : Odd q.natDegree := by
          obtain ⟨k, hk⟩ := hn
          refine ⟨k - 1, ?_⟩
          lia
        obtain ⟨a, har, ha⟩ := exists_root_mul_eval_pos hq.ne_zero hq.splits hqm ho hqce
        exact ⟨a, hq.mem_of_mem_roots har, fun hac ↦ by simp [hac] at ha, Or.inr ha⟩
    apply isRealRootedIn_map_of_move_root hJ hS T hcJ haJ hac hq hqm hqd hfact
      (hne p hpm hp hpn) hdeg hpos ha
    intro r hr hrc hqzero
    have hPcount : ((X - C r) * q).roots.count c = q.roots.count c := by
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hq.ne_zero), roots_X_sub_C]
      simp only [Multiset.count_add, Multiset.count_singleton, hrc.symm, ite_false, zero_add]
    have hPJ := (IsRealRootedIn.X_sub_C hr).mul hq
    have hPm := (monic_X_sub_C r).mul hqm
    have hPd : ((X - C r) * q).natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hq.ne_zero, natDegree_X_sub_C]
      lia
    exact ih _ hqc _ hPcount hPm hPJ hPd (by
      simp only [eval_mul, eval_sub, eval_X, eval_C, hqzero, mul_zero])

end RealRooted
