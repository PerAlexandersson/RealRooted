module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Three-term recurrences with one exceptional root

For `P (n + 2) = (a + b X) P (n + 1) + e X P n` with positive `a`, `b`, `e`, rows with
nonnegative coefficients interlace.  If the first rows have a negative leading coefficient
instead, each row has exactly one positive root and otherwise only negative roots.  The negative
roots still separate: at a negative root of `P (n + 1)` the new row has the sign opposite to
`P n`.  The positive roots need not be ordered.

The rows are shifted by `X ↦ X + r`, so the conditions are on the coefficients of
`(a + b (X - r)) P (n + 1) + e (X - r) P n` around the point `r`.

## Main results

* `ExceptionalRoot.row`: the factored form `c (ρ - X) ∏_{i < m} (X - x i)`.
* `ExceptionalRoot.State`: two consecutive rows, the later one of factored form with `m` negative
  roots separated by the earlier one.
* `ExceptionalRoot.State.start`, `ExceptionalRoot.State.step`: the two quadratic starting rows,
  and one step of the recurrence.
* `ExceptionalRoot.splits_of_exceptional_root`: all rows split when the conditions hold from
  row `t` on.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowExceptionalRoot.lean`).
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted.ExceptionalRoot

/-- The factored form `c (ρ - X) ∏_{i < m} (X - x i)` of a row with `m` negative roots and one
positive root. -/
noncomputable def row (c ρ : ℝ) (m : ℕ) (x : ℕ → ℝ) : ℝ[X] :=
  C c * ((C ρ - X) * ∏ i ∈ range m, (X - C (x i)))

/-- The state of two consecutive rows: `q` has the factored form with `m` decreasing negative
roots `x i`, a positive root and positive scale, and `p` alternates in sign at them; moreover
`p` has degree at most `m + 1`, a nonpositive coefficient of `X ^ (m + 1)` and is positive at
zero. -/
structure State (p q : ℝ[X]) (m : ℕ) : Prop where
  exists_roots : ∃ (c ρ : ℝ) (x : ℕ → ℝ), 0 < c ∧ 0 < ρ ∧ (∀ i < m, x i < 0) ∧
    (∀ i j, i < j → j < m → x j < x i) ∧ q = row c ρ m x ∧
    ∀ i < m, 0 < (-1) ^ i * p.eval (x i)
  degree : p.natDegree ≤ m + 1
  top : p.coeff (m + 1) ≤ 0
  zero : 0 < p.eval 0

private theorem natDegree_prod (m : ℕ) (x : ℕ → ℝ) :
    (∏ i ∈ range m, (X - C (x i))).natDegree = m := by
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)]
  simp

/-- The factored row has degree `m + 1` and top coefficient `-c`. -/
theorem natDegree_row {c ρ : ℝ} (hc : 0 < c) (m : ℕ) (x : ℕ → ℝ) :
    (row c ρ m x).natDegree = m + 1 ∧ (row c ρ m x).coeff (m + 1) = -c := by
  have hform : row c ρ m x = C (-c) * ((X - C ρ) * ∏ i ∈ range m, (X - C (x i))) := by
    rw [row, C_neg]; ring
  have hmonic : ((X - C ρ) * ∏ i ∈ range m, (X - C (x i))).Monic :=
    (monic_X_sub_C ρ).mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i))
  have hdegree : ((X - C ρ) * ∏ i ∈ range m, (X - C (x i))).natDegree = m + 1 := by
    rw [(monic_X_sub_C ρ).natDegree_mul
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)), natDegree_prod, natDegree_X_sub_C,
      add_comm]
  constructor
  · rw [hform, natDegree_C_mul (neg_ne_zero.mpr hc.ne'), hdegree]
  · have := hmonic.coeff_natDegree
    rw [hdegree] at this
    rw [hform, coeff_C_mul, this, mul_one]

/-- The factored row splits. -/
theorem splits_row (c ρ : ℝ) (m : ℕ) (x : ℕ → ℝ) : (row c ρ m x).Splits := by
  have : row c ρ m x = C (-c) * ((X - C ρ) * ∏ i ∈ range m, (X - C (x i))) := by
    rw [row, C_neg]; ring
  rw [this]
  exact (Splits.C _).mul ((Splits.X_sub_C _).mul (Splits.prod fun i _ => Splits.X_sub_C _))

/-- The sign of a factored row between two consecutive negative roots. -/
theorem sign_between {c ρ : ℝ} {m : ℕ} {x : ℕ → ℝ} (hc : 0 < c) {z : ℝ} {k : ℕ}
    (hz : z < ρ) (hk : k ≤ m) (hleft : ∀ i < k, z < x i) (hright : ∀ i, k ≤ i → i < m → x i < z) :
    0 < (-1) ^ k * (row c ρ m x).eval z := by
  have hprod : 0 < (-1) ^ k * ∏ i ∈ range m, (z - x i) := by
    have hneg : 0 < (-1) ^ k * ∏ i ∈ range k, (z - x i) := by
      have : (-1 : ℝ) ^ k * ∏ i ∈ range k, (z - x i) = ∏ i ∈ range k, (x i - z) := by
        rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by ring
      rw [this]
      exact prod_pos fun i hi => sub_pos.mpr (hleft i (mem_range.mp hi))
    rw [← prod_range_mul_prod_Ico _ hk, ← mul_assoc]
    refine mul_pos hneg (prod_pos fun i hi => ?_)
    exact sub_pos.mpr (hright i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have : (-1) ^ k * (row c ρ m x).eval z =
      c * (ρ - z) * ((-1) ^ k * ∏ i ∈ range m, (z - x i)) := by
    simp only [row, eval_mul, eval_C, eval_sub, eval_X, eval_prod]; ring
  rw [this]
  exact mul_pos (mul_pos hc (sub_pos.mpr hz)) hprod

/-- A sign change gives a root. -/
private theorem root_between {f : ℝ[X]} {s u v : ℝ} (huv : u < v) (hu : 0 < s * f.eval u)
    (hv : s * f.eval v < 0) : ∃ z, u < z ∧ z < v ∧ f.eval z = 0 := by
  obtain ⟨z, hz, h⟩ := exists_isRoot_Ioo_of_eval_mul_neg huv
    (by nlinarith [mul_neg_of_pos_of_neg hu hv, sq_nonneg s])
  exact ⟨z, hz.1, hz.2, h⟩

/-- A polynomial of degree `m + 2` with negative leading coefficient which vanishes at `m + 1`
decreasing negative points and one positive point has the factored form. -/
theorem eq_row {f : ℝ[X]} {m : ℕ} {z : ℕ → ℝ} {σ : ℝ} (hdegree : f.natDegree ≤ m + 2)
    (hσ : 0 < σ) (hz : ∀ i < m + 1, z i < 0) (hanti : ∀ i j, i < j → j < m + 1 → z j < z i)
    (hroot : ∀ i < m + 1, f.eval (z i) = 0) (hσroot : f.eval σ = 0) :
    f = row (-f.coeff (m + 2)) σ (m + 1) z := by
  have hform : row (-f.coeff (m + 2)) σ (m + 1) z =
      C (f.coeff (m + 2)) * ((X - C σ) * ∏ i ∈ range (m + 1), (X - C (z i))) := by
    rw [row, C_neg]; ring
  have hmonic : ((X - C σ) * ∏ i ∈ range (m + 1), (X - C (z i))).Monic :=
    (monic_X_sub_C σ).mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i))
  have hproduct : ((X - C σ) * ∏ i ∈ range (m + 1), (X - C (z i))).natDegree = m + 2 := by
    rw [(monic_X_sub_C σ).natDegree_mul
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i)), natDegree_prod, natDegree_X_sub_C]
    lia
  have hinj : Set.InjOn z (range (m + 1)) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h (hanti i j hij (mem_range.mp hj)).ne'
    · exact hij
    · exact absurd h (hanti j i hij (mem_range.mp hi)).ne
  let points : Finset ℝ := insert σ ((range (m + 1)).image z)
  have hnotin : σ ∉ (range (m + 1)).image z := by
    intro h
    obtain ⟨i, hi, h⟩ := mem_image.mp h
    have := hz i (mem_range.mp hi)
    linarith
  have hcard : points.card = m + 2 := by
    rw [card_insert_of_notMem hnotin, card_image_of_injOn hinj, card_range]
  rw [hform, ← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ points ?_ ?_
  · intro t ht
    rw [eval_sub, eval_mul, eval_mul, eval_prod]
    rcases mem_insert.mp ht with rfl | ht
    · simp [hσroot]
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      have : ∏ j ∈ range (m + 1), eval (z i) (X - C (z j)) = 0 :=
        prod_eq_zero hi (by simp)
      rw [this, hroot i (mem_range.mp hi)]
      simp
  · rw [hcard]
    have htop : (f - C (f.coeff (m + 2)) *
        ((X - C σ) * ∏ i ∈ range (m + 1), (X - C (z i)))).coeff (m + 2) = 0 := by
      have := hmonic.coeff_natDegree
      rw [hproduct] at this
      rw [coeff_sub, coeff_C_mul, this, mul_one, sub_self]
    have hle : (f - C (f.coeff (m + 2)) *
        ((X - C σ) * ∏ i ∈ range (m + 1), (X - C (z i)))).natDegree ≤ m + 2 :=
      (natDegree_sub_le _ _).trans (max_le hdegree ((natDegree_C_mul_le _ _).trans hproduct.le))
    rcases hle.lt_or_eq with h | h
    · exact h
    · have hlead : (f - C (f.coeff (m + 2)) *
          ((X - C σ) * ∏ i ∈ range (m + 1), (X - C (z i)))).leadingCoeff = 0 := by
        rw [leadingCoeff, h, htop]
      rw [leadingCoeff_eq_zero.mp hlead, natDegree_zero]
      lia

/-- A polynomial which is positive at zero and has a negative leading coefficient has a positive
root. -/
private theorem exists_pos_root {f : ℝ[X]} {m : ℕ} (hdegree : f.natDegree ≤ m + 2)
    (htop : f.coeff (m + 2) < 0) (hzero : 0 < f.eval 0) : ∃ σ, 0 < σ ∧ f.eval σ = 0 := by
  have hexact : f.natDegree = m + 2 := le_antisymm hdegree (le_natDegree_of_ne_zero htop.ne)
  have hfd : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by lia)
  have hlead : f.leadingCoeff ≤ 0 := by rw [leadingCoeff, hexact]; exact htop.le
  obtain ⟨R, hR, hR0⟩ := (((f.tendsto_atBot_of_leadingCoeff_nonpos hfd hlead).eventually_lt_atBot
    0).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨σ, h0, -, h⟩ := root_between (s := 1) hR0 (by simpa using hzero) (by simpa using hR)
  exact ⟨σ, h0, h⟩

/-- The start: a quadratic row `q` with one negative and one positive root, and an earlier
quadratic row `p`, separated by a negative point `y`. -/
theorem State.start {p₀ p₁ p₂ q₀ q₁ q₂ y : ℝ} (hp₀ : 0 < p₀) (hp₂ : p₂ ≤ 0) (hq₀ : 0 < q₀)
    (hq₂ : q₂ < 0) (hy : y < 0) (hpy : 0 ≤ p₀ + p₁ * y + p₂ * y ^ 2)
    (hqy : q₀ + q₁ * y + q₂ * y ^ 2 < 0) :
    State (C p₀ + C p₁ * X + C p₂ * X ^ 2) (C q₀ + C q₁ * X + C q₂ * X ^ 2) 1 := by
  set q : ℝ[X] := C q₀ + C q₁ * X + C q₂ * X ^ 2 with hq
  have hdegree : q.natDegree ≤ 0 + 2 := by rw [hq]; compute_degree
  have htop : q.coeff (0 + 2) = q₂ := by
    simp [hq]
  have hzero : 0 < q.eval 0 := by simpa [hq] using hq₀
  obtain ⟨σ, hσ, hσroot⟩ := exists_pos_root hdegree (htop ▸ hq₂) hzero
  obtain ⟨x, hyx, hx, hroot⟩ := root_between (f := q) (s := -1) hy
    (by simp only [hq, eval_add, eval_mul, eval_C, eval_X, eval_pow]; linarith) (by linarith)
  refine ⟨⟨-q.coeff (0 + 2), σ, fun _ => x, by rw [htop]; linarith, hσ, fun _ _ => hx,
    fun i j hij hj => by lia, eq_row hdegree hσ (fun _ _ => hx) (fun i j hij hj => by lia)
      (fun _ _ => hroot) hσroot, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · obtain rfl : i = 0 := by lia
    simp only [pow_zero, one_mul, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    -- A concave function which is nonnegative at `y` and positive at zero is positive between.
    have h1 : 0 ≤ x / y := div_nonneg_of_nonpos hx.le hy.le
    have h2 : x / y < 1 := (div_lt_one_of_neg hy).mpr hyx
    have h3 : x / y * y = x := div_mul_cancel₀ _ hy.ne
    set s := x / y with hs
    rw [← h3]
    have h4 : 0 ≤ -p₂ * y ^ 2 * (s * (1 - s)) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg y)) (mul_nonneg h1 (by linarith))
    have h5 := mul_nonneg h1 hpy
    have h6 : 0 < (1 - s) * p₀ := mul_pos (by linarith) hp₀
    nlinarith
  · compute_degree
  · simpa [coeff_X, coeff_C] using hp₂
  · simpa using hp₀

/-- One step of `p, q ↦ q, (a + b X) q + e X p` with positive `a`, `b`, `e` preserves the
state, with one more negative root. -/
theorem State.step {p q : ℝ[X]} {m : ℕ} {a b e : ℝ} (h : State p q m) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) : State q ((C a + C b * X) * q + C e * X * p) (m + 1) := by
  obtain ⟨⟨c, ρ, x, hc, hρ, hx, hanti, rfl, hsign⟩, hdegree, htop, hzero⟩ := h
  obtain ⟨hqdegree, hqtop⟩ := natDegree_row (ρ := ρ) hc m x
  set q := row c ρ m x with hq
  set f := (C a + C b * X) * q + C e * X * p with hf
  have hfdegree : f.natDegree ≤ m + 2 := by
    rw [hf]
    compute_degree
    · lia
  have hftop : f.coeff (m + 2) = -(b * c) + e * p.coeff (m + 1) := by
    have h1 : q.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    rw [hf, add_mul, coeff_add, coeff_add, coeff_C_mul, h1, mul_assoc, coeff_C_mul, mul_assoc,
      coeff_C_mul, coeff_X_mul, coeff_X_mul, hqtop]
    ring
  have hftop' : f.coeff (m + 2) < 0 := by rw [hftop]; nlinarith [mul_pos hb hc]
  have hqzero : 0 < q.eval 0 := by
    have := sign_between (x := x) hc hρ (Nat.zero_le m) (by simp) fun i _ hi => hx i hi
    simpa only [pow_zero, one_mul] using this
  have hfzero : 0 < f.eval 0 := by
    simp only [hf, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero]
    exact mul_pos ha hqzero
  have hfroot (i : ℕ) (hi : i < m) : (-1) ^ i * f.eval (x i) < 0 := by
    have hroot : q.eval (x i) = 0 := by
      rw [hq, row, eval_mul, eval_mul, eval_prod,
        prod_eq_zero (mem_range.mpr hi) (by simp), mul_zero, mul_zero]
    have : (-1) ^ i * f.eval (x i) = e * x i * ((-1) ^ i * p.eval (x i)) := by
      simp only [hf, eval_add, eval_mul, eval_C, eval_X, hroot]; ring
    rw [this]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (hx i hi)) (hsign i hi)
  have hexact : f.natDegree = m + 2 := le_antisymm hfdegree (le_natDegree_of_ne_zero hftop'.ne)
  -- A point to the left of all roots.
  obtain ⟨L, hLx, hL⟩ : ∃ L, (∀ i < m, L < x i) ∧ L < 0 ∧ (-1) ^ m * f.eval L < 0 := by
    let g : ℝ[X] := C ((-1) ^ m) * f.comp (-X)
    have hglead : g.leadingCoeff = f.coeff (m + 2) := by
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp), leadingCoeff_neg,
        leadingCoeff_X, hexact, leadingCoeff, hexact]
      have : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc _ = f.coeff (m + 2) * ((-1 : ℝ) ^ m * (-1) ^ m) := by ring
        _ = _ := by rw [this, mul_one]
    have hgdegree : 0 < g.degree := by
      rw [← natDegree_pos_iff_degree_pos, natDegree_C_mul (pow_ne_zero _ (by norm_num)),
        natDegree_comp, hexact]
      simp
    have hlimit := g.tendsto_atBot_of_leadingCoeff_nonpos hgdegree (hglead ▸ hftop'.le)
    have hbound : ∃ B, ∀ i < m, -B < x i := by
      refine ⟨∑ i ∈ range m, -x i + 1, fun i hi => ?_⟩
      have := single_le_sum (f := fun i => -x i) (s := range m)
        (fun j hj => neg_nonneg.mpr (hx j (mem_range.mp hj)).le) (mem_range.mpr hi)
      linarith
    obtain ⟨B, hB⟩ := hbound
    obtain ⟨T, hT, hTB⟩ := ((hlimit.eventually_lt_atBot 0).and
      (Filter.eventually_ge_atTop (max B 1))).exists
    refine ⟨-T, fun i hi => ?_, ?_, ?_⟩
    · have := hB i hi
      have := (le_max_left _ _).trans hTB
      linarith
    · have := (le_max_right _ _).trans hTB
      linarith
    · simpa [g] using hT
  obtain ⟨hL0, hL⟩ := hL
  obtain ⟨σ, hσ, hσroot⟩ := exists_pos_root hfdegree hftop' hfzero
  let upper : ℕ → ℝ := fun i => if i = 0 then 0 else x (i - 1)
  let lower : ℕ → ℝ := fun i => if i < m then x i else L
  have hupper (i : ℕ) (hi : i < m + 1) : 0 < (-1) ^ i * f.eval (upper i) := by
    rcases i with _ | i
    · simpa [upper] using hfzero
    · have := hfroot i (by lia)
      simp only [upper, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ]
      linarith
  have hlower (i : ℕ) (hi : i < m + 1) : (-1) ^ i * f.eval (lower i) < 0 := by
    by_cases h : i < m
    · simpa only [lower, h, ite_true] using hfroot i h
    · obtain rfl : i = m := by lia
      simpa only [lower, lt_irrefl, ite_false] using hL
  have horder (i : ℕ) (hi : i < m + 1) : lower i < upper i := by
    rcases i with _ | i
    · by_cases h : 0 < m
      · simpa [lower, upper, h] using hx 0 h
      · simpa [lower, upper, h] using hL0
    · by_cases h : i + 1 < m
      · simpa [lower, upper, h] using hanti i (i + 1) (by lia) h
      · simpa [lower, upper, h] using hLx i (by lia)
  have hchoice : ∀ i, ∃ z, i < m + 1 → lower i < z ∧ z < upper i ∧ f.eval z = 0 := by
    intro i
    by_cases hi : i < m + 1
    · obtain ⟨z, h⟩ := root_between (horder i hi) (s := -(-1) ^ i) (f := f)
        (by have := hlower i hi; linarith) (by have := hupper i hi; linarith)
      exact ⟨z, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hchoice
  have hleft (i : ℕ) (hi : i < m + 1) (j : ℕ) (hj : j < i) : z i < x j := by
    have h := (hz i hi).2.1
    simp only [upper, show i ≠ 0 by lia, ite_false] at h
    rcases (Nat.le_sub_one_of_lt hj).lt_or_eq with h' | h'
    · exact h.trans (hanti j (i - 1) h' (by lia))
    · rwa [h']
  have hright (i : ℕ) (hi : i < m + 1) (j : ℕ) (hj : i ≤ j) (hjm : j < m) : x j < z i := by
    have h := (hz i hi).1
    simp only [lower, show i < m by lia, ite_true] at h
    rcases hj.lt_or_eq with h' | h'
    · exact (hanti i j h' hjm).trans h
    · rwa [← h']
  have hneg (i : ℕ) (hi : i < m + 1) : z i < 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simpa [upper] using (hz 0 hi).2.1
    · exact (hleft i hi 0 h).trans (hx 0 (by lia))
  have hzanti (i j : ℕ) (hij : i < j) (hj : j < m + 1) : z j < z i :=
    (hleft j hj i hij).trans (hright i (by lia) i le_rfl (by lia))
  refine ⟨⟨-f.coeff (m + 2), σ, z, neg_pos.mpr hftop', hσ, hneg, hzanti,
    eq_row hfdegree hσ hneg hzanti (fun i hi => (hz i hi).2.2) hσroot, fun i hi => ?_⟩, ?_, ?_,
    hqzero⟩
  · exact sign_between hc ((hneg i hi).trans hρ) (by lia) (hleft i hi) (hright i hi)
  · lia
  · exact (coeff_eq_zero_of_natDegree_lt (by lia)).le

/-- Rows of `P (n + 2) = (a + b (X - r)) P (n + 1) + e (X - r) P n` with positive `a n`, `b n`,
`e n` split, when the conditions are only needed from row `t` on: around `r`, rows `t` and
`t + 1` are quadratics with positive constant terms, nonpositive and negative top coefficients,
separated by a negative point `y`. -/
theorem splits_of_exceptional_root {P : ℕ → ℝ[X]} {r : ℝ} {a b e : ℕ → ℝ} (t : ℕ)
    {p₀ p₁ p₂ q₀ q₁ q₂ : ℝ} (y : ℝ)
    (hrec : ∀ n, P (n + t + 2) = (C (a n) + C (b n) * (X - C r)) * P (n + t + 1) +
      C (e n) * (X - C r) * P (n + t))
    (hp : (P t).comp (X + C r) = C p₀ + C p₁ * X + C p₂ * X ^ 2)
    (hq : (P (t + 1)).comp (X + C r) = C q₀ + C q₁ * X + C q₂ * X ^ 2)
    (hp₀ : 0 < p₀) (hp₂ : p₂ ≤ 0) (hq₀ : 0 < q₀) (hq₂ : q₂ < 0) (hy : y < 0)
    (hpy : 0 ≤ p₀ + p₁ * y + p₂ * y ^ 2) (hqy : q₀ + q₁ * y + q₂ * y ^ 2 < 0)
    (hinit : ∀ n < t + 1, (P n).Splits)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (he : ∀ n, 0 < e n) (n : ℕ) : (P n).Splits := by
  let Q : ℕ → ℝ[X] := fun n => (P (n + t)).comp (X + C r)
  have hrec' (n) : Q (n + 2) = (C (a n) + C (b n) * X) * Q (n + 1) + C (e n) * X * Q n := by
    have h := congrArg (·.comp (X + C r)) (hrec n)
    simpa only [Q, show n + 2 + t = n + t + 2 by lia, show n + 1 + t = n + t + 1 by lia,
      add_comp, mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right] using h
  have all (n) : State (Q n) (Q (n + 1)) (n + 1) := by
    induction n with
    | zero =>
        have h0 : Q 0 = C p₀ + C p₁ * X + C p₂ * X ^ 2 := by simpa only [Q, Nat.zero_add] using hp
        have h1 : Q 1 = C q₀ + C q₁ * X + C q₂ * X ^ 2 := by
          simpa only [Q, Nat.add_comm 1 t] using hq
        rw [Nat.zero_add, h0, h1]
        exact State.start hp₀ hp₂ hq₀ hq₂ hy hpy hqy
    | succ n ih =>
        have := ih.step (ha n) (hb n) (he n)
        rwa [← hrec'] at this
  rcases Nat.lt_or_ge n (t + 1) with h | h
  · exact hinit n h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have hQ : (Q (m + 1)).Splits := by
      obtain ⟨_, _, _, -, -, -, -, h, -⟩ := (all m).exists_roots
      rw [h]
      exact splits_row _ _ _ _
    have : P (t + 1 + m) = (Q (m + 1)).comp (X - C r) := by
      simp only [Q, show m + 1 + t = t + 1 + m by lia, comp_assoc, add_comp, X_comp, C_comp,
        sub_add_cancel, comp_X]
    rw [this]
    exact hQ.comp_X_sub_C r

end RealRooted.ExceptionalRoot
