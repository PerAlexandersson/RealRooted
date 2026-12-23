module

public import RealRooted.BalancedArrays.Claims
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Real-rootedness and the row-weight comparison

Given the three claims of `Board.Claims` for all smaller boards, we prove the `splits` and
`row` claims for a board `B` (RealRooted #2966, "Delete a row to compare its weights").

Plan (each step is a named lemma below):

* `RightOf b p`: `p = 0` or `b ≪ p` with positive leading coefficient; closed under positive
  combinations (`RightOf.sum`), with the two-valued sign rule `RightOf.sign`.
* **Chain** `strictInterl_poly_add_of_le_one`: on a board satisfying the claims,
  `F_a ≪ F_{a + d}` for every `0/1` offset vector `d` with both sides nonzero.
* **Splitting** `Board.splits_of_smaller`: delete a nonempty row; every `F_a` is a positive
  combination of the polynomials of the smaller board, all to the right of `b₀ = F'_a`.
* **Row identities** `sum_rowPart_eraseCell` and `rowPart_succ_eq`.
* **Exact sizes by limits** `sign_limit`, `tendsto_eval_withRowWeight_epsWeight`.
* **Monotone signs** `neg_rowPart_succ`: at a generic point the signs of the row parts `H_j`
  change at most once, from `+` to `-`.
* **Ratio step** `sum_mul_neg_of_ratioMono` and the final comparison.
-/

@[expose] public section

open Polynomial Finset Filter Topology

noncomputable section

namespace RealRooted.BalancedArrays

variable {ρ κ : Type*}

/-! ### Polynomials to the right of a fixed polynomial -/

/-- `p` lies to the right of `b`: if `p` is nonzero then `b ≪ p` and `p` has positive leading
coefficient. -/
def RightOf (b p : ℝ[X]) : Prop := p ≠ 0 → StrictInterl b p ∧ 0 < p.leadingCoeff

/-- Positive combinations of polynomials to the right of `b` lie to the right of `b`. -/
theorem RightOf.sum {ι : Type*} (s : Finset ι) {b : ℝ[X]} {g : ι → ℝ[X]} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) (hg : ∀ i ∈ s, RightOf b (g i)) :
    RightOf b (∑ i ∈ s, C (c i) * g i) :=
  fun hS => strictInterl_sum_of_strictInterl_left s hc hg hS

/-- **Two-valued sign rule.** A polynomial to the right of `b` that does not vanish at `y` has
`β` or `β + 1` roots above `y`, where `β` is the count of `b`, and the sign of
`(-1) ^ β * p.eval y` tells which. -/
theorem RightOf.sign {b p : ℝ[X]} (hp : RightOf b p) {y : ℝ} (hy : p.eval y ≠ 0) :
    (rootCount p y = rootCount b y ∧ 0 < (-1 : ℝ) ^ rootCount b y * p.eval y) ∨
      (rootCount p y = rootCount b y + 1 ∧ (-1 : ℝ) ^ rootCount b y * p.eval y < 0) := by
  have hp0 : p ≠ 0 := fun h => hy (by simp [h])
  obtain ⟨hbp, hlc⟩ := hp hp0
  have hb := rootCount_bounds_of_strictInterl hbp y
  have hs := neg_one_pow_rootCount_mul_eval_pos hbp.2.1.2 hlc hy
  rcases (by lia : rootCount p y = rootCount b y ∨ rootCount p y = rootCount b y + 1) with h | h
  · rw [h] at hs
    exact Or.inl ⟨h, hs⟩
  · rw [h] at hs
    have : (-1 : ℝ) ^ (rootCount b y + 1) * p.eval y =
        -((-1 : ℝ) ^ rootCount b y * p.eval y) := by ring
    exact Or.inr ⟨h, by linarith⟩

/-- A polynomial to the right of `b`, nonvanishing at `y`, has `β + 1` roots above `y` exactly
when `(-1) ^ β * p.eval y < 0`. -/
theorem RightOf.rootCount_eq_succ_iff {b p : ℝ[X]} (hp : RightOf b p) {y : ℝ}
    (hy : p.eval y ≠ 0) :
    rootCount p y = rootCount b y + 1 ↔ (-1 : ℝ) ^ rootCount b y * p.eval y < 0 := by
  rcases hp.sign hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => by lia, fun h => by linarith⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩

/-! ### Elementary facts on root counts -/

/-- A factor `X ^ L` contributes `L` roots above a negative threshold. -/
theorem le_rootCount_of_X_pow_dvd {p : ℝ[X]} (hp : p ≠ 0) {L : ℕ} (hdvd : X ^ L ∣ p) {x : ℝ}
    (hx : x < 0) : L ≤ rootCount p x := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [rootCount, roots_mul hp, roots_X_pow, Multiset.filter_add, Multiset.card_add]
  have hfil : Multiset.filter (x < ·) (L • ({0} : Multiset ℝ)) = L • {0} :=
    Multiset.filter_eq_self.2 fun r hr => by
      rw [Multiset.mem_nsmul, Multiset.mem_singleton] at hr
      rw [hr.2]
      exact hx
  rw [hfil, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
  exact Nat.le_add_right _ _

/-- The root count of `X`. -/
theorem rootCount_X (x : ℝ) : rootCount X x = if x < 0 then 1 else 0 := by
  simp only [rootCount, roots_X, Multiset.filter_singleton]
  split_ifs <;> simp

/-- Two nonzero split polynomials with the same root counts interlace. -/
theorem strictInterl_of_rootCount_eq {f g : ℝ[X]} (hf : f ≠ 0) (hfs : f.Splits) (hg : g ≠ 0)
    (hgs : g.Splits) (h : ∀ x, rootCount f x = rootCount g x) : StrictInterl f g :=
  (strictInterl_iff_rootCount_bounds hf hfs hg hgs).2 fun x => by
    rw [h x]
    exact ⟨le_rfl, Nat.le_succ _⟩

/-! ### Concentrating weights and their limits -/

/-- `(s - j) ^ 2` as a natural number. -/
def sqDist (s j : ℕ) : ℕ := (s - j) ^ 2 + (j - s) ^ 2

/-- `sqDist s j` is `(s - j) ^ 2` over `ℤ`. -/
theorem sqDist_cast (s j : ℕ) : (sqDist s j : ℤ) = ((s : ℤ) - j) ^ 2 := by
  unfold sqDist
  rcases le_total s j with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring

/-- `sqDist s j` vanishes only on the diagonal. -/
theorem sqDist_eq_zero_iff {s j : ℕ} : sqDist s j = 0 ↔ s = j := by
  constructor
  · intro h
    have h1 := sqDist_cast s j
    rw [h, Nat.cast_zero] at h1
    have : (s : ℤ) - j = 0 := by nlinarith
    lia
  · rintro rfl
    simp [sqDist]

/-- The weights `ε ^ ((s - j) ^ 2)`, concentrating on the row size `j` as `ε → 0`. -/
def epsWeight (ε : ℝ) (j s : ℕ) : ℝ := ε ^ sqDist s j

/-- The concentrating weights are positive. -/
theorem epsWeight_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : WeightPos (epsWeight ε j) :=
  fun _ => pow_pos hε _

/-- The concentrating weights are log-concave for `0 < ε ≤ 1`. -/
theorem epsWeight_logConcave {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (j : ℕ) :
    WeightLogConcave (epsWeight ε j) := by
  intro i k hik
  unfold epsWeight
  rw [← pow_add, ← pow_add]
  refine pow_le_pow_of_le_one hε0.le hε1 ?_
  zify
  rw [sqDist_cast, sqDist_cast, sqDist_cast, sqDist_cast]
  have : (i : ℤ) ≤ k := by exact_mod_cast hik
  push_cast
  nlinarith

/-- Moving the center from `j` to `j + 1` increases the ratio of concentrating weights. -/
theorem epsWeight_ratioMono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (j : ℕ) :
    RatioMono (epsWeight ε j) (epsWeight ε (j + 1)) := by
  intro i k hik
  unfold epsWeight
  rw [← pow_add, ← pow_add]
  refine pow_le_pow_of_le_one hε0.le hε1 ?_
  zify
  rw [sqDist_cast, sqDist_cast, sqDist_cast, sqDist_cast]
  have : (i : ℤ) ≤ k := by exact_mod_cast hik
  push_cast
  nlinarith

/-- A finite sum `∑ ε ^ ((t - j) ^ 2) f t` tends to `f j` (or `0` if `j ∉ s`) as `ε → 0⁺`. -/
theorem tendsto_sum_epsWeight (s : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :
    Tendsto (fun ε : ℝ => ∑ t ∈ s, epsWeight ε j t * f t) (𝓝[>] 0)
      (𝓝 (if j ∈ s then f j else 0)) := by
  have hc : Continuous (fun ε : ℝ => ∑ t ∈ s, epsWeight ε j t * f t) := by
    unfold epsWeight
    fun_prop
  have h0 : (∑ t ∈ s, epsWeight 0 j t * f t) = if j ∈ s then f j else 0 := by
    have : ∀ t, epsWeight 0 j t * f t = if j = t then f t else 0 := by
      intro t
      unfold epsWeight
      by_cases ht : t = j
      · subst ht
        simp [sqDist]
      · rw [zero_pow (by rwa [Ne, sqDist_eq_zero_iff]), zero_mul]
        simp [Ne.symm ht]
    simp_rw [this]
    rw [sum_ite_eq]
  rw [← h0]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Sign transfer through a limit.** If for every `ε ∈ (0, 1)` the polynomials `F ε ≪ G ε`
lie to the right of `b`, and at `y` the values converge to `A` and `A'`, then `A` having the
"count `β + 1`" sign forces `A'` not to have the "count `β`" sign. -/
theorem sign_limit {b : ℝ[X]} {y A A' : ℝ} {F G : ℝ → ℝ[X]}
    (hF : ∀ ε, 0 < ε → ε < 1 → RightOf b (F ε)) (hG : ∀ ε, 0 < ε → ε < 1 → RightOf b (G ε))
    (hFG : ∀ ε, 0 < ε → ε < 1 → F ε ≠ 0 → G ε ≠ 0 → StrictInterl (F ε) (G ε))
    (hFt : Tendsto (fun ε => (F ε).eval y) (𝓝[>] 0) (𝓝 A))
    (hGt : Tendsto (fun ε => (G ε).eval y) (𝓝[>] 0) (𝓝 A'))
    (hA : (-1 : ℝ) ^ rootCount b y * A < 0) : (-1 : ℝ) ^ rootCount b y * A' ≤ 0 := by
  by_contra hA'
  push Not at hA'
  set σ := (-1 : ℝ) ^ rootCount b y
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ * (F ε).eval y < 0 :=
    (hFt.const_mul σ).eventually (gt_mem_nhds hA)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < σ * (G ε).eval y :=
    (hGt.const_mul σ).eventually (lt_mem_nhds hA')
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  have hFy : (F ε).eval y ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  have hGy : (G ε).eval y ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
  have hF0 : F ε ≠ 0 := fun h => hFy (by simp [h])
  have hG0 : G ε ≠ 0 := fun h => hGy (by simp [h])
  have hcF := ((hF ε h3.1 h3.2).rootCount_eq_succ_iff hFy).2 h1
  have hcG : rootCount (G ε) y = rootCount b y := by
    rcases (hG ε h3.1 h3.2).sign hGy with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 h2.le)
  have := (rootCount_bounds_of_strictInterl (hFG ε h3.1 h3.2 hF0 hG0) y).1
  lia

/-! ### The ratio step -/

/-- **Ratio step.** If the signs `f j` change at most once, from nonnegative to nonpositive,
and `∑ v j * f j < 0`, then `∑ w j * f j < 0` whenever `w / v` is nondecreasing. -/
theorem sum_mul_neg_of_ratioMono {v w : ℕ → ℝ} (hv : WeightPos v) (hw : WeightPos w)
    (hvw : RatioMono v w) {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j l, j ≤ l → l ≤ n → f j < 0 → f l ≤ 0)
    (hneg : ∑ j ∈ range (n + 1), v j * f j < 0) : ∑ j ∈ range (n + 1), w j * f j < 0 := by
  have hex : ∃ p, p ≤ n ∧ f p < 0 := by
    by_contra hc
    push Not at hc
    refine (sum_nonneg fun j hj => mul_nonneg (hv j).le (hc j ?_)).not_gt hneg
    rw [mem_range] at hj
    lia
  classical
  have hp : Nat.find hex ≤ n ∧ f (Nat.find hex) < 0 := Nat.find_spec hex
  set p := Nat.find hex
  have hlt : ∀ j < p, ¬ (j ≤ n ∧ f j < 0) := fun j hj => Nat.find_min hex hj
  set lam := w p / v p
  have hterm : ∀ j ∈ range (n + 1), w j * f j ≤ lam * (v j * f j) := by
    intro j hj
    have hjn : j ≤ n := by rw [mem_range] at hj; lia
    rcases lt_or_ge j p with hjp | hjp
    · have hf0 : 0 ≤ f j := by
        by_contra h
        exact hlt j hjp ⟨hjn, by linarith⟩
      have h1 := hvw j p hjp.le
      have h2 : w j ≤ lam * v j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (hv p)]
        linarith
      nlinarith
    · have hf0 : f j ≤ 0 := hf p j hjp hjn hp.2
      have h1 := hvw p j hjp
      have h2 : lam * v j ≤ w j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hv p)]
        linarith
      nlinarith
  calc ∑ j ∈ range (n + 1), w j * f j ≤ ∑ j ∈ range (n + 1), lam * (v j * f j) :=
        sum_le_sum hterm
    _ = lam * ∑ j ∈ range (n + 1), v j * f j := by rw [mul_sum]
    _ < 0 := mul_neg_of_pos_of_neg (div_pos (hw p) (hv p)) hneg

/-! ### Levels under `0/1` shifts -/

section Levels

variable [Fintype κ]

/-- Raising offsets raises the lowest level. -/
theorem lowLevel_le_lowLevel_add (a d : κ → ℕ) : lowLevel a ≤ lowLevel (a + d) :=
  Finset.sup_mono_fun fun i _ => Nat.le_add_right (a i) (d i)

/-- A `0/1` shift raises the lowest level by at most one. -/
theorem lowLevel_add_le {d : κ → ℕ} (hd : ∀ i, d i ≤ 1) (a : κ → ℕ) :
    lowLevel (a + d) ≤ lowLevel a + 1 :=
  Finset.sup_le fun i _ => by
    have h1 : a i ≤ lowLevel a := le_sup (f := a) (mem_univ i)
    have := hd i
    simp only [Pi.add_apply]
    lia

variable [DecidableEq κ] [Nonempty κ]

/-- Raising offsets raises the highest level. -/
theorem Board.highLevel_le_highLevel_add (B : Board ρ κ) (a d : κ → ℕ) :
    B.highLevel a ≤ B.highLevel (a + d) := by
  unfold Board.highLevel
  refine Finset.le_inf' _ _ fun i _ => (inf'_le _ (mem_univ i)).trans ?_
  simp only [Pi.add_apply]
  lia

/-- A `0/1` shift raises the highest level by at most one. -/
theorem Board.highLevel_add_le (B : Board ρ κ) {d : κ → ℕ} (hd : ∀ i, d i ≤ 1) (a : κ → ℕ) :
    B.highLevel (a + d) ≤ B.highLevel a + 1 := by
  unfold Board.highLevel
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := κ)) fun i => a i + B.colCount i
  rw [hi]
  refine (inf'_le _ (mem_univ i)).trans ?_
  have := hd i
  simp only [Pi.add_apply]
  lia

omit [Fintype κ] [Nonempty κ] in
/-- Restoring a row adds at most one cell to each column. -/
theorem Board.colCount_le_eraseRow_add_one [DecidableEq ρ] (B : Board ρ κ) (h : ρ) (i : κ) :
    B.colCount i ≤ (B.eraseRow h).colCount i + 1 := by
  unfold Board.colCount Board.colCells
  refine (card_le_card (t := insert (h, i) ((B.eraseRow h).cells.filter (·.2 = i))) ?_).trans
    (card_insert_le _ _)
  intro p hp
  rw [mem_filter] at hp
  rw [mem_insert, mem_filter, Board.eraseRow_cells, mem_filter]
  by_cases hph : p.1 = h
  · exact Or.inl (Prod.ext hph hp.2)
  · exact Or.inr ⟨⟨hp.1, hph⟩, hp.2⟩

/-- Restoring a row raises the highest level by at most one. -/
theorem Board.highLevel_le_eraseRow_add_one [DecidableEq ρ] (B : Board ρ κ) (h : ρ)
    (a : κ → ℕ) : B.highLevel a ≤ (B.eraseRow h).highLevel a + 1 := by
  unfold Board.highLevel
  obtain ⟨i, -, hi⟩ :=
    exists_mem_eq_inf' (univ_nonempty (α := κ)) fun i => a i + (B.eraseRow h).colCount i
  rw [hi]
  refine (inf'_le _ (mem_univ i)).trans ?_
  have := B.colCount_le_eraseRow_add_one h i
  lia

/-- On the empty board the highest level is at most the lowest level. -/
theorem Board.highLevel_le_lowLevel_of_cells_eq_empty {B : Board ρ κ} (hB : B.cells = ∅)
    (a : κ → ℕ) : B.highLevel a ≤ lowLevel a := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  unfold Board.highLevel
  refine (inf'_le _ (mem_univ i)).trans ?_
  have : B.colCount i = 0 := by simp [Board.colCount, Board.colCells, hB]
  rw [this, add_zero]
  exact le_sup (f := a) (mem_univ i)

end Levels

/-! ### Polynomials of boards with positive weights -/

section PosWeights

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Nonempty κ] {B : Board ρ κ}

/-- With positive weights `F_a` has nonnegative coefficients. -/
theorem Board.hasNonnegCoeffs_poly (hc : B.CellPos) (hr : B.RowPos) (a : κ → ℕ) :
    HasNonnegCoeffs (B.poly a) :=
  fun n => B.coeff_poly_nonneg (fun e he => (hc e he).le) (fun h s => (hr h s).le) a n

/-- With positive weights, a nonzero `F_a` has at least `L a` roots above a negative point
(the factor `X ^ L a`). -/
theorem Board.lowLevel_le_rootCount (hc : B.CellPos) (hr : B.RowPos) {a : κ → ℕ}
    (ha : B.poly a ≠ 0) {x : ℝ} (hx : x < 0) : lowLevel a ≤ rootCount (B.poly a) x :=
  le_rootCount_of_X_pow_dvd ha
    (X_pow_dvd_iff.2 fun k hk => (Board.coeff_poly_eq_zero_iff hc hr a k).2 (by lia)) hx

/-- If the highest level is at most the lowest, `F_a` is a monomial (possibly zero). -/
theorem Board.poly_eq_C_mul_X_pow (hc : B.CellPos) (hr : B.RowPos) {a : κ → ℕ}
    (h : B.highLevel a ≤ lowLevel a) :
    B.poly a = C ((B.poly a).coeff (lowLevel a)) * X ^ lowLevel a := by
  ext k
  rw [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [hk]
  · rw [Board.coeff_poly_eq_zero_iff hc hr]
    lia

/-- A nonzero monomial `F_a` has the root counts of `X ^ L a`. -/
theorem Board.rootCount_poly_eq_of_le (hc : B.CellPos) (hr : B.RowPos) {a : κ → ℕ}
    (h : B.highLevel a ≤ lowLevel a) (ha : B.poly a ≠ 0) (x : ℝ) :
    rootCount (B.poly a) x = rootCount (X ^ lowLevel a) x := by
  have hp := Board.poly_eq_C_mul_X_pow hc hr h
  have hc0 : (B.poly a).coeff (lowLevel a) ≠ 0 := fun h0 => ha (by rw [hp, h0, C_0, zero_mul])
  rw [hp, rootCount_C_mul hc0]

end PosWeights

/-! ### The chain along `0/1` offsets -/

section Chain

variable [DecidableEq κ]

/-- The `0/1` offset vector of a set of columns. -/
def ind (S : Finset κ) : κ → ℕ := fun i => if i ∈ S then 1 else 0

/-- The empty set gives the zero offset. -/
@[simp] theorem ind_empty : ind (∅ : Finset κ) = 0 := by
  funext i
  simp [ind]

/-- Indicator offsets are `0/1`. -/
theorem ind_le_one (S : Finset κ) (i : κ) : ind S i ≤ 1 := by
  unfold ind
  split_ifs <;> lia

/-- Adding a new column to the set adds its unit vector. -/
theorem ind_insert {i : κ} {S : Finset κ} (hi : i ∉ S) :
    ind (insert i S) = ind S + Pi.single i 1 := by
  funext k
  simp only [ind, mem_insert, Pi.add_apply, Pi.single_apply]
  by_cases hk : k = i
  · subst hk
    simp [hi]
  · simp [hk]

variable [Fintype κ]

/-- All columns give the all-ones offset. -/
theorem ind_univ : ind (univ : Finset κ) = 1 := by
  funext i
  simp [ind]

/-- Every `0/1` offset vector is the indicator of its support. -/
theorem eq_ind_of_le_one {d : κ → ℕ} (hd : ∀ i, d i ≤ 1) :
    d = ind (univ.filter (d · = 1)) := by
  funext i
  simp only [ind, mem_filter, mem_univ, true_and]
  have := hd i
  split_ifs <;> lia

variable [Fintype ρ] [DecidableEq ρ] [Nonempty κ]

omit [Nonempty κ] in
/-- Root counts increase along a chain of single column shifts. -/
theorem Board.Claims.rootCount_mono_ind {B : Board ρ κ} (hB : B.Claims) {a : κ → ℕ}
    (hne : ∀ S, B.poly (a + ind S) ≠ 0) (x : ℝ) (S D : Finset κ) :
    Disjoint S D → rootCount (B.poly (a + ind S)) x ≤ rootCount (B.poly (a + ind (S ∪ D))) x := by
  induction D using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert i D hi ih =>
    intro hSD
    rw [disjoint_insert_right] at hSD
    have hiS : i ∉ S ∪ D := by
      rw [mem_union, not_or]
      exact ⟨hSD.1, hi⟩
    have hstep := rootCount_bounds_of_strictInterl (hB.shift (a + ind (S ∪ D)) i (hne _)
      (by rw [add_assoc, ← ind_insert hiS]; exact hne _)) x
    rw [union_insert, ind_insert hiS, ← add_assoc]
    exact (ih hSD.2).trans hstep.1

/-- **Chain.** On a board satisfying the claims, `F_a ≪ F_{a + d}` for every `0/1` offset
vector `d` with both sides nonzero. -/
theorem Board.Good.strictInterl_poly_add_of_le_one {B : Board ρ κ} (hB : B.Good)
    (hcl : B.Claims) {a d : κ → ℕ} (ha : B.poly a ≠ 0) (hd : ∀ i, d i ≤ 1)
    (had : B.poly (a + d) ≠ 0) : StrictInterl (B.poly a) (B.poly (a + d)) := by
  obtain ⟨hc, hr, -⟩ := hB
  have hLU := (Board.poly_ne_zero_iff hc hr a).1 ha
  rw [strictInterl_iff_rootCount_bounds ha (hcl.splits a ha) had (hcl.splits _ had)]
  intro x
  rcases le_or_gt 0 x with hx | hx
  · rw [rootCount_eq_zero_of_hasNonnegCoeffs (Board.hasNonnegCoeffs_poly hc hr _) hx,
      rootCount_eq_zero_of_hasNonnegCoeffs (Board.hasNonnegCoeffs_poly hc hr _) hx]
    exact ⟨le_rfl, Nat.zero_le _⟩
  rcases eq_or_lt_of_le hLU with hEq | hlt
  · have h1 := Board.lowLevel_le_rootCount hc hr ha hx
    have h2 : rootCount (B.poly a) x ≤ lowLevel a :=
      (rootCount_le_natDegree _ _).trans (by rw [Board.natDegree_poly hc hr hLU, ← hEq])
    have h3 := (lowLevel_le_lowLevel_add a d).trans (Board.lowLevel_le_rootCount hc hr had hx)
    have h4 : rootCount (B.poly (a + d)) x ≤ lowLevel a + 1 :=
      (rootCount_le_natDegree _ _).trans (by
        rw [Board.natDegree_poly hc hr ((Board.poly_ne_zero_iff hc hr _).1 had)]
        have := B.highLevel_add_le hd a
        lia)
    lia
  · have hne : ∀ S, B.poly (a + ind S) ≠ 0 := fun S => (Board.poly_ne_zero_iff hc hr _).2 (by
      have := lowLevel_add_le (ind_le_one S) a
      have := B.highLevel_le_highLevel_add a (ind S)
      lia)
    rw [eq_ind_of_le_one hd]
    constructor
    · simpa using hcl.rootCount_mono_ind hne x ∅ (univ.filter (d · = 1))
        (disjoint_empty_left _)
    · have := hcl.rootCount_mono_ind hne x (univ.filter (d · = 1)) (univ.filter (d · = 1))ᶜ
        disjoint_compl_right
      rwa [union_compl, ind_univ, Board.poly_add_one, rootCount_X_mul ha hx] at this

end Chain

/-! ### Row parts and splitting -/

section Splitting

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

omit [Fintype ρ] [Fintype κ] in
/-- A subset of one row meets each column at most once. -/
theorem colSize_le_one_of_subset_rowCells {B : Board ρ κ} {h : ρ} {T : Finset (ρ × κ)}
    (hT : T ⊆ B.rowCells h) (i : κ) : colSize T i ≤ 1 := by
  unfold colSize
  refine card_le_one.2 fun p hp q hq => ?_
  rw [mem_filter] at hp hq
  have h1 := (mem_filter.1 (hT hp.1)).2
  have h2 := (mem_filter.1 (hT hq.1)).2
  exact Prod.ext (h1.trans h2.symm) (hp.2.trans hq.2.symm)

/-- Polynomials of the row-deleted board to the right of `b` give row parts to the right
of `b`. -/
theorem rightOf_rowPart {b : ℝ[X]} {E : Board ρ κ} (hc : E.CellPos) {h : ρ} {a : κ → ℕ}
    (hT : ∀ T ⊆ E.rowCells h, RightOf b ((E.eraseRow h).poly (a + colSize T))) (j : ℕ) :
    RightOf b (E.rowPart h a j) := by
  unfold Board.rowPart
  refine RightOf.sum _ (fun _ hT' => prod_pos fun e he => hc e ?_) (fun T hT' => hT T ?_)
  · exact (mem_filter.1 ((mem_powerset.1 (mem_filter.1 hT').1) he)).1
  · exact mem_powerset.1 (mem_filter.1 hT').1

/-- Polynomials of the row-deleted board to the right of `b` give `F_a` to the right of
`b`. -/
theorem rightOf_poly [Nonempty κ] {b : ℝ[X]} {E : Board ρ κ} (hc : E.CellPos) (hr : E.RowPos)
    {h : ρ} {a : κ → ℕ}
    (hT : ∀ T ⊆ E.rowCells h, RightOf b ((E.eraseRow h).poly (a + colSize T))) :
    RightOf b (E.poly a) := by
  rw [Board.poly_row_deletion E h a]
  exact RightOf.sum _ (fun j _ => hr h j) fun j _ => rightOf_rowPart hc hT j

/-- On the row-deleted board, every `F'_{a + 1_T}` lies to the right of `F'_a`. -/
theorem rightOf_eraseRow [Nonempty κ] {B : Board ρ κ} (hB : B.Good) {h : ρ}
    (hcl : (B.eraseRow h).Claims) {a : κ → ℕ} (hb0 : (B.eraseRow h).poly a ≠ 0) :
    ∀ T ⊆ B.rowCells h, RightOf ((B.eraseRow h).poly a) ((B.eraseRow h).poly (a + colSize T)) :=
  fun _ hT hne =>
    ⟨Board.Good.strictInterl_poly_add_of_le_one
        ⟨hB.1.eraseRow h, hB.2.1.eraseRow h, hB.2.2.eraseRow h⟩ hcl hb0
        (colSize_le_one_of_subset_rowCells hT) hne,
      leadingCoeff_pos_of_hasNonnegCoeffs
        (Board.hasNonnegCoeffs_poly (hB.1.eraseRow h) (hB.2.1.eraseRow h) _) hne⟩

/-- **Real-rootedness** from the claims on smaller boards. -/
theorem Board.splits_of_smaller [Nonempty κ] (B : Board ρ κ) (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims) :
    ∀ a, B.poly a ≠ 0 → (B.poly a).Splits := by
  intro a ha
  obtain ⟨hc, hr, hl⟩ := hB
  have hmono : B.highLevel a ≤ lowLevel a → (B.poly a).Splits := fun hle => by
    rw [Board.poly_eq_C_mul_X_pow hc hr hle]
    exact Splits.C_mul_X_pow _ _
  by_cases hrow : ∃ h, (B.rowCells h).Nonempty
  · obtain ⟨h, hne⟩ := hrow
    have hcl := ih _ ⟨hc.eraseRow h, hr.eraseRow h, hl.eraseRow h⟩ (B.card_eraseRow_lt hne)
    by_cases hb0 : (B.eraseRow h).poly a = 0
    · apply hmono
      have := mt (Board.poly_ne_zero_iff (hc.eraseRow h) (hr.eraseRow h) a).2 (not_not.2 hb0)
      have := B.highLevel_le_eraseRow_add_one h a
      lia
    · exact ((rightOf_poly hc hr (rightOf_eraseRow ⟨hc, hr, hl⟩ hcl hb0)) ha).1.2.1.2
  · apply hmono
    refine Board.highLevel_le_lowLevel_of_cells_eq_empty
      (eq_empty_of_forall_notMem fun p hp => hrow ⟨p.1, p, mem_filter.2 ⟨hp, rfl⟩⟩) a

end Splitting

/-! ### Identities for row parts -/

section RowIdentities

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

omit [Fintype ρ] [Fintype κ] in
/-- A subset of row `h` avoiding the cell `e` of row `h` misses the column of `e`. -/
theorem colSize_eq_zero_of_notMem {B : Board ρ κ} {h : ρ} {T : Finset (ρ × κ)}
    (hT : T ⊆ B.rowCells h) {e : ρ × κ} (he : e.1 = h) (heT : e ∉ T) : colSize T e.2 = 0 := by
  unfold colSize
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp hpe
  have : e = p := Prod.ext (he.trans (mem_filter.1 (hT hp)).2.symm) hpe.symm
  exact heT (this ▸ hp)

omit [Fintype ρ] [Fintype κ] in
/-- Column sizes after inserting a new cell, as functions. -/
theorem colSize_insert_eq {e : ρ × κ} {T : Finset (ρ × κ)} (he : e ∉ T) :
    colSize (insert e T) = colSize T + Pi.single e.2 1 := by
  funext i
  rw [colSize_insert he, Pi.add_apply, Pi.single_apply]

omit [Fintype ρ] [Fintype κ] in
/-- The cells of row `h` after erasing a cell. -/
theorem Board.rowCells_eraseCell (B : Board ρ κ) (e : ρ × κ) (h : ρ) :
    (B.eraseCell e).rowCells h = (B.rowCells h).erase e := by
  simp only [Board.rowCells, Board.eraseCell_cells, filter_erase]

omit [Fintype ρ] [Fintype κ] in
/-- Erasing a cell of row `h` and then row `h` is erasing row `h`. -/
theorem Board.eraseRow_eraseCell (B : Board ρ κ) {e : ρ × κ} {h : ρ} (he : e.1 = h) :
    (B.eraseCell e).eraseRow h = B.eraseRow h := by
  refine Board.ext ?_ rfl rfl
  simp only [Board.eraseRow_cells, Board.eraseCell_cells, filter_erase]
  exact erase_eq_of_notMem (by simp [he])

omit [Fintype ρ] [Fintype κ] [DecidableEq κ] in
/-- Replacing the weights of a row twice keeps the last replacement. -/
theorem Board.withRowWeight_withRowWeight (B : Board ρ κ) (h : ρ) (v w : ℕ → ℝ) :
    (B.withRowWeight h v).withRowWeight h w = B.withRowWeight h w := by
  refine Board.ext rfl rfl ?_
  simp [Board.withRowWeight]

/-- Row parts vanish above the number of cells of the row. -/
theorem Board.rowPart_eq_zero_of_lt (B : Board ρ κ) (h : ρ) (a : κ → ℕ) {j : ℕ}
    (hj : #(B.rowCells h) < j) : B.rowPart h a j = 0 := by
  unfold Board.rowPart
  refine sum_eq_zero fun T hT => ?_
  rw [mem_filter, mem_powerset] at hT
  exact absurd (card_le_card hT.1) (by lia)

/-- The row part of `B.eraseCell e` (with `e` in row `h`) as a sum over the polynomials of
`B.eraseRow h`. -/
theorem Board.rowPart_eraseCell (B : Board ρ κ) {e : ρ × κ} {h : ρ} (he : e.1 = h)
    (c : κ → ℕ) (j : ℕ) :
    (B.eraseCell e).rowPart h c j = ∑ T ∈ ((B.rowCells h).erase e).powerset with #T = j,
      C (∏ f ∈ T, B.cellWeight f) * (B.eraseRow h).poly (c + colSize T) := by
  unfold Board.rowPart
  rw [Board.rowCells_eraseCell, Board.eraseRow_eraseCell B he]
  rfl

/-- **Double counting**: each `j`-subset of the row misses `m - j` of its cells. -/
theorem Board.sum_rowPart_eraseCell (B : Board ρ κ) (h : ρ) (a : κ → ℕ) (j : ℕ) :
    ∑ e ∈ B.rowCells h, (B.eraseCell e).rowPart h a j =
      (#(B.rowCells h) - j) • B.rowPart h a j := by
  have h1 : ∀ e ∈ B.rowCells h, (B.eraseCell e).rowPart h a j =
      ∑ T ∈ (B.rowCells h).powerset with #T = j, if e ∉ T then
        C (∏ f ∈ T, B.cellWeight f) * (B.eraseRow h).poly (a + colSize T) else 0 := by
    intro e he
    rw [Board.rowPart_eraseCell B (mem_filter.1 he).2, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter, mem_powerset, subset_erase]
    tauto
  rw [sum_congr rfl h1, sum_comm]
  unfold Board.rowPart
  rw [smul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_filter, mem_powerset] at hT
  rw [← sum_filter, sum_const, ← sdiff_eq_filter, card_sdiff_of_subset hT.1, hT.2]

/-- **Splitting a row part by one cell** `e`: either `e` is unused, or it is used. -/
theorem Board.rowPart_succ_eq (B : Board ρ κ) {h : ρ} {e : ρ × κ} (he : e ∈ B.rowCells h)
    (a : κ → ℕ) (j : ℕ) :
    B.rowPart h a (j + 1) = (B.eraseCell e).rowPart h a (j + 1) +
      C (B.cellWeight e) * (B.eraseCell e).rowPart h (a + Pi.single e.2 1) j := by
  have he1 : e.1 = h := (mem_filter.1 he).2
  have hnot : e ∉ (B.rowCells h).erase e := notMem_erase e _
  rw [Board.rowPart_eraseCell B he1, Board.rowPart_eraseCell B he1, mul_sum]
  unfold Board.rowPart
  conv_lhs => rw [sum_filter, ← insert_erase he, sum_powerset_insert hnot]
  rw [sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have heT : e ∉ T := fun h' => hnot (mem_powerset.1 hT h')
  rw [card_insert_of_notMem heT, colSize_insert_eq heT, prod_insert heT]
  simp only [Nat.add_right_cancel_iff]
  split_ifs
  · rw [← add_assoc, add_right_comm, C_mul, mul_assoc]
  · simp

variable [Nonempty κ]

/-- Row-deletion expansion of `F_a(y)`. -/
theorem Board.eval_poly_eq_sum (B : Board ρ κ) (h : ρ) (a : κ → ℕ) (y : ℝ) :
    (B.poly a).eval y =
      ∑ j ∈ range (#(B.rowCells h) + 1), B.rowWeight h j * (B.rowPart h a j).eval y := by
  rw [Board.poly_row_deletion B h a, eval_finsetSum]
  simp only [eval_mul, eval_C]

/-- Row-deletion expansion of `F_a[v](y)`. -/
theorem Board.eval_withRowWeight_eq_sum (B : Board ρ κ) (h : ρ) (v : ℕ → ℝ) (a : κ → ℕ)
    (y : ℝ) : ((B.withRowWeight h v).poly a).eval y =
      ∑ j ∈ range (#(B.rowCells h) + 1), v j * (B.rowPart h a j).eval y := by
  rw [(B.withRowWeight h v).eval_poly_eq_sum h a y]
  simp only [Board.rowCells_withRowWeight, Board.withRowWeight_rowWeight_self,
    Board.rowPart_withRowWeight]

/-- **Exact row size `j` as a limit**: with the weights `ε ^ ((s - j) ^ 2)` in row `h`,
`F_a(y)` tends to `H_j(y)` as `ε → 0⁺`. -/
theorem Board.tendsto_eval_withRowWeight_epsWeight (B : Board ρ κ) (h : ρ) (a : κ → ℕ)
    (j : ℕ) (y : ℝ) :
    Tendsto (fun ε => ((B.withRowWeight h (epsWeight ε j)).poly a).eval y) (𝓝[>] 0)
      (𝓝 ((B.rowPart h a j).eval y)) := by
  simp_rw [Board.eval_withRowWeight_eq_sum]
  convert tendsto_sum_epsWeight (range (#(B.rowCells h) + 1))
    (fun s => (B.rowPart h a s).eval y) j using 2
  split_ifs with hj
  · rfl
  · rw [B.rowPart_eq_zero_of_lt h a (by rw [mem_range] at hj; lia), eval_zero]

end RowIdentities

/-- A positive combination of polynomials with nonnegative coefficients vanishes only if
every term vanishes. -/
theorem eq_zero_of_sum_C_mul_eq_zero {ι : Type*} {s : Finset ι} {c : ι → ℝ} {g : ι → ℝ[X]}
    (hc : ∀ i ∈ s, 0 < c i) (hg : ∀ i ∈ s, HasNonnegCoeffs (g i))
    (h0 : ∑ i ∈ s, C (c i) * g i = 0) : ∀ i ∈ s, g i = 0 := by
  intro i hi
  ext k
  have hk := congrArg (fun p => p.coeff k) h0
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hk
  have := (sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hc j hj).le (hg j hj k)).1 hk i hi
  rw [coeff_zero]
  exact (mul_eq_zero.1 this).resolve_left (hc i hi).ne'

/-! ### The sign step -/

section SignStep

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Nonempty κ]

omit [Nonempty κ] in
/-- Every reweighting of a row of `B.eraseCell e` satisfies the claims. -/
theorem claims_eraseCell_withRowWeight {B : Board ρ κ} (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims) {e : ρ × κ}
    (he : e ∈ B.cells) (h : ρ) {v : ℕ → ℝ} (hv : WeightPos v) (hvl : WeightLogConcave v) :
    ((B.eraseCell e).withRowWeight h v).Claims :=
  ih _ ⟨(hB.1.eraseCell e).withRowWeight h v, (hB.2.1.eraseCell e).withRowWeight h hv,
    (hB.2.2.eraseCell e).withRowWeight h hvl⟩ (by simpa using B.card_eraseCell_lt he)

omit [Nonempty κ] in
/-- The hypotheses of `rightOf_rowPart` for `B.eraseCell e`, at offsets `a` and
`a + e_i`, where `e = (h, i)`. -/
theorem rightOf_eraseCell_aux {B : Board ρ κ} {h : ρ} {a : κ → ℕ} {b : ℝ[X]}
    (hb : ∀ T ⊆ B.rowCells h, RightOf b ((B.eraseRow h).poly (a + colSize T)))
    {e : ρ × κ} (he : e ∈ B.rowCells h) :
    (∀ T ⊆ (B.eraseCell e).rowCells h,
      RightOf b (((B.eraseCell e).eraseRow h).poly (a + colSize T))) ∧
    (∀ T ⊆ (B.eraseCell e).rowCells h,
      RightOf b (((B.eraseCell e).eraseRow h).poly (a + Pi.single e.2 1 + colSize T))) := by
  have he1 : e.1 = h := (mem_filter.1 he).2
  rw [Board.rowCells_eraseCell, Board.eraseRow_eraseCell B he1]
  refine ⟨fun T hT => hb T (hT.trans (erase_subset _ _)), fun T hT => ?_⟩
  rw [subset_erase] at hT
  rw [add_assoc, add_comm (Pi.single e.2 1), ← colSize_insert_eq hT.2]
  exact hb _ (insert_subset he hT.1)

/-- Reweighted polynomials of `B.eraseCell e` lie to the right of `b`. -/
theorem rightOf_eraseCell_withRowWeight {B : Board ρ κ} (hB : B.Good) {h : ρ} {a : κ → ℕ}
    {b : ℝ[X]} (hb : ∀ T ⊆ B.rowCells h, RightOf b ((B.eraseRow h).poly (a + colSize T)))
    {e : ρ × κ} (he : e ∈ B.rowCells h) {v : ℕ → ℝ} (hv : WeightPos v) :
    RightOf b (((B.eraseCell e).withRowWeight h v).poly a) ∧
    RightOf b (((B.eraseCell e).withRowWeight h v).poly (a + Pi.single e.2 1)) := by
  have hc := (hB.1.eraseCell e).withRowWeight h v
  have hr := (hB.2.1.eraseCell e).withRowWeight h hv
  obtain ⟨h1, h2⟩ := rightOf_eraseCell_aux hb he
  refine ⟨rightOf_poly hc hr (h := h) fun T hT => ?_, rightOf_poly hc hr (h := h) fun T hT => ?_⟩
  · rw [Board.eraseRow_withRowWeight]
    exact h1 T hT
  · rw [Board.eraseRow_withRowWeight]
    exact h2 T hT

/-- **Monotone signs.** At a negative point `y`, if the row part `H_j` has the "count `β + 1`"
sign then so does `H_{j+1}` (for `j` below the row size). -/
theorem neg_rowPart_succ {B : Board ρ κ} (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims)
    {h : ρ} {a : κ → ℕ} (hb0 : (B.eraseRow h).poly a ≠ 0)
    (hb : ∀ T ⊆ B.rowCells h,
      RightOf ((B.eraseRow h).poly a) ((B.eraseRow h).poly (a + colSize T)))
    {y : ℝ} (hy : y < 0)
    (hRy : ∀ e ∈ B.rowCells h, ∀ j ≤ #(B.rowCells h),
      (B.eraseCell e).rowPart h (a + Pi.single e.2 1) j ≠ 0 →
        ((B.eraseCell e).rowPart h (a + Pi.single e.2 1) j).eval y ≠ 0)
    {j : ℕ} (hj : j < #(B.rowCells h))
    (hneg : (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y * (B.rowPart h a j).eval y < 0) :
    (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y * (B.rowPart h a (j + 1)).eval y < 0 := by
  have hσ : (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y ≠ 0 := pow_ne_zero _ (by norm_num)
  -- Step 1: some `P^e_j` has the negative sign.
  obtain ⟨e, he, hPe⟩ : ∃ e ∈ B.rowCells h, (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y *
      ((B.eraseCell e).rowPart h a j).eval y < 0 := by
    have hsum := congrArg (fun p => (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y * p.eval y)
      (B.sum_rowPart_eraseCell h a j)
    simp only [eval_finsetSum, mul_sum, nsmul_eq_mul, eval_mul, eval_natCast] at hsum
    by_contra hcon
    push Not at hcon
    have h1 := sum_nonneg hcon
    have h2 : (0 : ℝ) < ((#(B.rowCells h) - j : ℕ) : ℝ) := by
      exact_mod_cast (by lia : 0 < #(B.rowCells h) - j)
    rw [hsum] at h1
    nlinarith
  have he1 : e.1 = h := (mem_filter.1 he).2
  have heB : e ∈ B.cells := (mem_filter.1 he).1
  have hcl := fun {v : ℕ → ℝ} (hv : WeightPos v) (hvl : WeightLogConcave v) =>
    claims_eraseCell_withRowWeight hB ih heB h hv hvl
  -- Step 2 (i): `P^e_{j+1}` does not have the positive sign.
  have hi : (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y *
      ((B.eraseCell e).rowPart h a (j + 1)).eval y ≤ 0 := by
    refine sign_limit (F := fun ε => ((B.eraseCell e).withRowWeight h (epsWeight ε j)).poly a)
      (G := fun ε => ((B.eraseCell e).withRowWeight h (epsWeight ε (j + 1))).poly a)
      (fun ε hε0 _ => (rightOf_eraseCell_withRowWeight hB hb he (epsWeight_pos hε0 j)).1)
      (fun ε hε0 _ => (rightOf_eraseCell_withRowWeight hB hb he (epsWeight_pos hε0 (j + 1))).1)
      (fun ε hε0 hε1 hF _ => ?_)
      ((B.eraseCell e).tendsto_eval_withRowWeight_epsWeight h a j y)
      ((B.eraseCell e).tendsto_eval_withRowWeight_epsWeight h a (j + 1) y) hPe
    have := (hcl (epsWeight_pos hε0 j) (epsWeight_logConcave hε0 hε1.le j)).row a h
      (epsWeight ε (j + 1)) (epsWeight_pos hε0 _) (epsWeight_logConcave hε0 hε1.le _)
      (by rw [Board.withRowWeight_rowWeight_self]; exact epsWeight_ratioMono hε0 hε1.le j) hF
    rwa [Board.withRowWeight_withRowWeight] at this
  -- Step 2 (ii): the part `R` of `H_{j+1}` using `e` does not have the positive sign.
  have hii : (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y *
      ((B.eraseCell e).rowPart h (a + Pi.single e.2 1) j).eval y ≤ 0 :=
    sign_limit (F := fun ε => ((B.eraseCell e).withRowWeight h (epsWeight ε j)).poly a)
      (G := fun ε =>
        ((B.eraseCell e).withRowWeight h (epsWeight ε j)).poly (a + Pi.single e.2 1))
      (fun ε hε0 _ => (rightOf_eraseCell_withRowWeight hB hb he (epsWeight_pos hε0 j)).1)
      (fun ε hε0 _ => (rightOf_eraseCell_withRowWeight hB hb he (epsWeight_pos hε0 j)).2)
      (fun ε hε0 hε1 hF hG =>
        (hcl (epsWeight_pos hε0 j) (epsWeight_logConcave hε0 hε1.le j)).shift a e.2 hF hG)
      ((B.eraseCell e).tendsto_eval_withRowWeight_epsWeight h a j y)
      ((B.eraseCell e).tendsto_eval_withRowWeight_epsWeight h (a + Pi.single e.2 1) j y) hPe
  -- Step 2 (iii): `R ≠ 0`, by a degree count.
  have hc' := hB.1.eraseRow h
  have hr' := hB.2.1.eraseRow h
  have hR0 : (B.eraseCell e).rowPart h (a + Pi.single e.2 1) j ≠ 0 := by
    intro hR
    have hPy : ((B.eraseCell e).rowPart h a j).eval y ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hPe
      exact lt_irrefl _ hPe
    have hP := rightOf_rowPart (hB.1.eraseCell e) (rightOf_eraseCell_aux hb he).1 j
    have hcnt := (hP.rootCount_eq_succ_iff hPy).2 hPe
    have hL := Board.lowLevel_le_rootCount hc' hr' hb0 hy
    rw [Board.rowPart_eraseCell B he1] at hR
    have hz := eq_zero_of_sum_C_mul_eq_zero
      (fun T hT => prod_pos fun f hf => hB.1 f (mem_filter.1 ((mem_powerset.1
        (mem_filter.1 hT).1).trans (erase_subset _ _) hf)).1)
      (fun T _ => Board.hasNonnegCoeffs_poly hc' hr' _) hR
    have hdeg : ((B.eraseCell e).rowPart h a j).natDegree ≤ lowLevel a := by
      rw [Board.rowPart_eraseCell B he1]
      refine natDegree_sum_le_of_forall_le _ _ fun T hT => (natDegree_C_mul_le _ _).trans ?_
      have hzT := hz T hT
      have hT' := (mem_filter.1 hT).1
      rw [mem_powerset, subset_erase] at hT'
      by_cases hz' : (B.eraseRow h).poly (a + colSize T) = 0
      · rw [hz', natDegree_zero]
        exact Nat.zero_le _
      rw [Board.natDegree_poly hc' hr' ((Board.poly_ne_zero_iff hc' hr' _).1 hz')]
      have hnz := mt (Board.poly_ne_zero_iff hc' hr' (a + Pi.single e.2 1 + colSize T)).2
        (not_not.2 hzT)
      have hd : ∀ i, (Pi.single e.2 1 + colSize T : κ → ℕ) i ≤ 1 := fun i => by
        simp only [Pi.add_apply, Pi.single_apply]
        split_ifs with hi
        · subst hi
          simp [colSize_eq_zero_of_notMem hT'.1 he1 hT'.2]
        · simpa using colSize_le_one_of_subset_rowCells hT'.1 i
      have h1 := lowLevel_add_le hd a
      have h2 := (B.eraseRow h).highLevel_le_highLevel_add (a + colSize T) (Pi.single e.2 1)
      rw [add_assoc] at hnz
      rw [add_assoc, add_comm (colSize T)] at h2
      lia
    have := rootCount_le_natDegree ((B.eraseCell e).rowPart h a j) y
    lia
  have hRy' := hRy e he j hj.le hR0
  have hiii : (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y *
      ((B.eraseCell e).rowPart h (a + Pi.single e.2 1) j).eval y < 0 :=
    lt_of_le_of_ne hii (mul_ne_zero hσ hRy')
  -- Step 3: combine with `H_{j+1} = P^e_{j+1} + c_e R`.
  rw [B.rowPart_succ_eq he a j, eval_add, eval_mul, eval_C, mul_add]
  have := hB.1 e heB
  nlinarith

end SignStep

/-! ### The row-weight comparison -/

section RowComparison

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- **Pointwise comparison.** At a negative point where `F_a[v]`, `F_a[w]` and the relevant
parts `R` do not vanish, `F_a[w]` has at least as many roots above `y` as `F_a[v]`. -/
theorem rootCount_le_of_generic {B : Board ρ κ} (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims)
    {h : ρ} {a : κ → ℕ} (hb0 : (B.eraseRow h).poly a ≠ 0)
    (hb : ∀ T ⊆ B.rowCells h,
      RightOf ((B.eraseRow h).poly a) ((B.eraseRow h).poly (a + colSize T)))
    {w : ℕ → ℝ} (hw : WeightPos w) (hvw : RatioMono (B.rowWeight h) w) {y : ℝ} (hy : y < 0)
    (hFy : (B.poly a).eval y ≠ 0) (hGy : ((B.withRowWeight h w).poly a).eval y ≠ 0)
    (hRy : ∀ e ∈ B.rowCells h, ∀ j ≤ #(B.rowCells h),
      (B.eraseCell e).rowPart h (a + Pi.single e.2 1) j ≠ 0 →
        ((B.eraseCell e).rowPart h (a + Pi.single e.2 1) j).eval y ≠ 0) :
    rootCount (B.poly a) y ≤ rootCount ((B.withRowWeight h w).poly a) y := by
  have hF : RightOf ((B.eraseRow h).poly a) (B.poly a) := rightOf_poly hB.1 hB.2.1 hb
  have hG : RightOf ((B.eraseRow h).poly a) ((B.withRowWeight h w).poly a) :=
    rightOf_poly (hB.1.withRowWeight h w) (hB.2.1.withRowWeight h hw) (h := h) fun T hT => by
      rw [Board.eraseRow_withRowWeight]
      exact hb T hT
  rcases hF.sign hFy with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have hG0 : (B.withRowWeight h w).poly a ≠ 0 := fun h0 => hGy (by simp [h0])
    have := rootCount_bounds_of_strictInterl (hG hG0).1 y
    lia
  rw [h1]
  refine le_of_eq (((hG.rootCount_eq_succ_iff hGy).2 ?_).symm)
  have hmono : ∀ j d, j + d ≤ #(B.rowCells h) →
      (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y * (B.rowPart h a j).eval y < 0 →
      (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y * (B.rowPart h a (j + d)).eval y < 0 := by
    intro j d
    induction d with
    | zero =>
      intro _ hj
      simpa using hj
    | succ d ihd =>
      intro hjd hj
      rw [← add_assoc]
      exact neg_rowPart_succ hB ih hb0 hb hy hRy (by lia) (ihd (by lia) hj)
  have e1 : ∀ u : ℕ → ℝ, (-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y *
      ∑ j ∈ range (#(B.rowCells h) + 1), u j * (B.rowPart h a j).eval y =
      ∑ j ∈ range (#(B.rowCells h) + 1), u j *
        ((-1 : ℝ) ^ rootCount ((B.eraseRow h).poly a) y * (B.rowPart h a j).eval y) :=
    fun u => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
  rw [Board.eval_poly_eq_sum B h a y, e1] at h2
  rw [Board.eval_withRowWeight_eq_sum, e1]
  refine sum_mul_neg_of_ratioMono (fun s => hB.2.1 h s) hw hvw (fun j l hjl hl hj => ?_) h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjl
  exact (hmono j d hl hj).le

/-- **Row-weight comparison** from the claims on smaller boards. -/
theorem Board.row_of_smaller (B : Board ρ κ) (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims) :
    ∀ a h (w : ℕ → ℝ), WeightPos w → WeightLogConcave w → RatioMono (B.rowWeight h) w →
      B.poly a ≠ 0 → StrictInterl (B.poly a) ((B.withRowWeight h w).poly a) := by
  intro a h w hw hwl hvw ha
  obtain ⟨hc, hr, hl⟩ := hB
  have hBw : (B.withRowWeight h w).Good :=
    ⟨hc.withRowWeight h w, hr.withRowWeight h hw, hl.withRowWeight h hwl⟩
  have ihw : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #(B.withRowWeight h w).cells →
      B'.Claims := fun B' hB' hlt => ih B' hB' (by simpa using hlt)
  have hGne : (B.withRowWeight h w).poly a ≠ 0 :=
    (Board.poly_ne_zero_iff hBw.1 hBw.2.1 a).2 ((Board.poly_ne_zero_iff hc hr a).1 ha)
  have hFs := B.splits_of_smaller ⟨hc, hr, hl⟩ ih a ha
  have hGs := (B.withRowWeight h w).splits_of_smaller hBw ihw a hGne
  by_cases hK : (B.rowCells h).Nonempty
  swap
  · -- An empty row contributes a positive scalar.
    have hK0 : #(B.rowCells h) = 0 := by
      rw [card_eq_zero]
      exact not_nonempty_iff_eq_empty.1 hK
    refine strictInterl_of_rootCount_eq ha hFs hGne hGs fun x => ?_
    rw [Board.poly_row_deletion B h a, (B.withRowWeight h w).poly_row_deletion h a]
    simp only [Board.rowCells_withRowWeight, hK0, zero_add, range_one, sum_singleton,
      Board.withRowWeight_rowWeight_self, Board.rowPart_withRowWeight]
    rw [rootCount_C_mul (hr h 0).ne', rootCount_C_mul (hw 0).ne']
  have hcl := ih _ ⟨hc.eraseRow h, hr.eraseRow h, hl.eraseRow h⟩ (B.card_eraseRow_lt hK)
  by_cases hb0 : (B.eraseRow h).poly a = 0
  · -- Both sides are positive multiples of the same monomial.
    have hle : B.highLevel a ≤ lowLevel a := by
      have := mt (Board.poly_ne_zero_iff (hc.eraseRow h) (hr.eraseRow h) a).2 (not_not.2 hb0)
      have := B.highLevel_le_eraseRow_add_one h a
      lia
    refine strictInterl_of_rootCount_eq ha hFs hGne hGs fun x => ?_
    rw [Board.rootCount_poly_eq_of_le hc hr hle ha,
      Board.rootCount_poly_eq_of_le hBw.1 hBw.2.1 hle hGne]
  have hb := rightOf_eraseRow ⟨hc, hr, hl⟩ hcl hb0
  have hF : RightOf ((B.eraseRow h).poly a) (B.poly a) := rightOf_poly hc hr hb
  have hG : RightOf ((B.eraseRow h).poly a) ((B.withRowWeight h w).poly a) :=
    rightOf_poly hBw.1 hBw.2.1 (h := h) fun T hT => by
      rw [Board.eraseRow_withRowWeight]
      exact hb T hT
  rw [strictInterl_iff_rootCount_bounds ha hFs hGne hGs]
  intro x
  have hbF := rootCount_bounds_of_strictInterl (hF ha).1 x
  have hbG := rootCount_bounds_of_strictInterl (hG hGne).1 x
  refine ⟨?_, by lia⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [rootCount_eq_zero_of_hasNonnegCoeffs (Board.hasNonnegCoeffs_poly hc hr a) hx]
    exact Nat.zero_le _
  classical
  -- Move `x` to a nearby generic point `y` with the same counts.
  let fam : Finset ℝ[X] := insert X (insert (B.poly a) (insert ((B.withRowWeight h w).poly a)
    ((B.rowCells h).biUnion fun e => (range (#(B.rowCells h) + 1)).image fun j =>
      (B.eraseCell e).rowPart h (a + Pi.single e.2 1) j)))
  obtain ⟨y, -, hy⟩ :=
    exists_gt_rootCount_eq (fam.filter (· ≠ 0)) id (fun p hp => (mem_filter.1 hp).2) x
  have hmem : ∀ p ∈ fam, p ≠ 0 → rootCount p y = rootCount p x ∧ p.eval y ≠ 0 :=
    fun p hp hp0 => hy p (mem_filter.2 ⟨hp, hp0⟩)
  have hy0 : y < 0 := by
    have := (hmem X (mem_insert_self _ _) X_ne_zero).1
    by_contra hy0
    push Not at hy0
    simp [rootCount_X, hx, not_lt.2 hy0] at this
  have hFx := hmem (B.poly a) (mem_insert_of_mem (mem_insert_self _ _)) ha
  have hGx := hmem _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hGne
  rw [← hFx.1, ← hGx.1]
  refine rootCount_le_of_generic ⟨hc, hr, hl⟩ ih hb0 hb hw hvw hy0 hFx.2 hGx.2
    fun e he j hj hR => (hmem _ ?_ hR).2
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_biUnion.2 ⟨e, he, mem_image_of_mem _ (mem_range.2 (by lia))⟩)))

end RowComparison

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

/-- The `splits` and `row` fields of `Board.Claims` for `B`, from the claims for all boards
with fewer cells. -/
theorem Board.splits_and_row_of_smaller [Nonempty κ] (B : Board ρ κ) (hB : B.Good)
    (ih : ∀ B' : Board ρ κ, B'.Good → #B'.cells < #B.cells → B'.Claims) :
    (∀ a, B.poly a ≠ 0 → (B.poly a).Splits) ∧
    (∀ a h (w : ℕ → ℝ), WeightPos w → WeightLogConcave w → RatioMono (B.rowWeight h) w →
      B.poly a ≠ 0 → StrictInterl (B.poly a) ((B.withRowWeight h w).poly a)) :=
  ⟨B.splits_of_smaller hB ih, B.row_of_smaller hB ih⟩

end RealRooted.BalancedArrays
