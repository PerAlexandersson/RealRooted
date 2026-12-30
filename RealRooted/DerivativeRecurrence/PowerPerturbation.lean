module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Powers added to a first-order derivative family

Let `F (n + 1) = (a₀ + a₁ X) F n + q X (X + ρ) (F n)'` (`family`). If the values of `F n`
between its zeros, and at `-ρ` and `0`, have size at least `M`, then at a zero `w` of `F n` the
inverse of `F n / (X - w)` is convex between the two neighbouring points (`le_prod`,
`le_linear_mul_prod`). This bounds the derivative at `w` from below, and the factor `X (X + ρ)`
cancels the distances to the ends of the interval. So the next row has size at least
`q ρ / 2 * M` at the zeros of `F n` (`Alternates.step`), and a polynomial that stays below this
bound can be added without losing a real zero (`Sized.splits_add`). No information about the
distances between the zeros is needed.

## Main results

* `RealRooted.PowerPerturbation.splits_perturbed`: the rows `F n + b (u + v X) ^ n`
  (`perturbed`) are real-rooted when the values of `F` grow fast enough at the ends of
  `[-ρ, 0]` and between the zeros, compared with the added power.
* `RealRooted.PowerPerturbation.splits_perturbed_of_factor`: the same when both summands
  vanish at `-ρ`.
* `RealRooted.PowerPerturbation.perturbed_ne_zero`,
  `RealRooted.PowerPerturbation.perturbed_ne_zero_of_power`: the rows are nonzero when the
  family or the power dominates at zero.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowPowerPerturbation.lean`).
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted.PowerPerturbation

/-- Two products of linear factors without zeros in `[u, v]`, taken at points of `[u, v]`,
have the same sign. -/
theorem prod_mul_prod_pos {ι : Type*} (S : Finset ι) (z : ι → ℝ) {u v x y : ℝ}
    (hz : ∀ i ∈ S, z i < u ∨ v < z i) (h1 : u ≤ x) (h2 : x ≤ v) (h3 : u ≤ y) (h4 : y ≤ v) :
    0 < (∏ i ∈ S, (x - z i)) * ∏ i ∈ S, (y - z i) := by
  rw [← prod_mul_distrib]
  refine prod_pos fun i hi => ?_
  rcases hz i hi with h | h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- A product of linear factors without zeros in `[u, v]` is at least the weighted harmonic mean
of its values at the ends. -/
theorem le_prod {ι : Type*} (S : Finset ι) (z : ι → ℝ) {k u v w A B : ℝ}
    (huw : u < w) (hwv : w < v) (hz : ∀ i ∈ S, z i < u ∨ v < z i) (hA : 0 < A) (hB : 0 < B)
    (hu : A⁻¹ ≤ k * ∏ i ∈ S, (u - z i)) (hv : B⁻¹ ≤ k * ∏ i ∈ S, (v - z i)) :
    (((v - w) * A + (w - u) * B) / (v - u))⁻¹ ≤ k * ∏ i ∈ S, (w - z i) := by
  have huv : 0 < v - u := by linarith
  set a := (v - w) / (v - u) with ha
  set b := (w - u) / (v - u) with hb
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) huv.le
  have hb₀ : 0 ≤ b := div_nonneg (by linarith) huv.le
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hw : ∀ c, w - c = a * (u - c) + b * (v - c) := by
    intro c; rw [ha, hb]; field_simp; ring
  have hfac : ∀ i ∈ S, |u - z i| ^ a * |v - z i| ^ b ≤ |w - z i| := by
    intro i hi
    have hsame : |w - z i| = a * |u - z i| + b * |v - z i| := by
      rcases hz i hi with h | h
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
        exact hw _
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith [hw (z i)]
    rw [hsame]
    exact Real.geom_mean_le_arith_mean2_weighted ha₀ hb₀ (abs_nonneg _) (abs_nonneg _) hab
  have hgu : 0 < k * ∏ i ∈ S, (u - z i) := (inv_pos.mpr hA).trans_le hu
  have hgv : 0 < k * ∏ i ∈ S, (v - z i) := (inv_pos.mpr hB).trans_le hv
  have hgw : 0 < k * ∏ i ∈ S, (w - z i) := by
    have h := prod_mul_prod_pos S z hz le_rfl (huw.trans hwv).le huw.le hwv.le
    have hk : 0 < (k * k) * ((∏ i ∈ S, (u - z i)) * ∏ i ∈ S, (w - z i)) :=
      mul_pos (mul_self_pos.mpr (left_ne_zero_of_mul hgu.ne')) h
    exact pos_of_mul_pos_right (by linarith [hk] :
      0 < (k * ∏ i ∈ S, (u - z i)) * (k * ∏ i ∈ S, (w - z i))) hgu.le
  have habs : ∀ x, 0 < k * ∏ i ∈ S, (x - z i) →
      k * ∏ i ∈ S, (x - z i) = |k| * ∏ i ∈ S, |x - z i| := by
    intro x hx
    rw [← abs_of_pos hx, abs_mul, abs_prod]
  have hgeom : (k * ∏ i ∈ S, (u - z i)) ^ a * (k * ∏ i ∈ S, (v - z i)) ^ b ≤
      k * ∏ i ∈ S, (w - z i) := by
    rw [habs u hgu, habs v hgv, habs w hgw]
    have hk : 0 < |k| := abs_pos.mpr (left_ne_zero_of_mul hgu.ne')
    rw [Real.mul_rpow hk.le (prod_nonneg fun _ _ => abs_nonneg _),
      Real.mul_rpow hk.le (prod_nonneg fun _ _ => abs_nonneg _),
      ← Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _),
      ← Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _), mul_mul_mul_comm,
      ← Real.rpow_add hk, hab, Real.rpow_one, ← prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => by positivity) hfac) hk.le
  have hinv : A⁻¹ ^ a * B⁻¹ ^ b ≤ k * ∏ i ∈ S, (w - z i) :=
    (mul_le_mul (Real.rpow_le_rpow (by positivity) hu ha₀)
      (Real.rpow_le_rpow (by positivity) hv hb₀) (by positivity) (by positivity)).trans hgeom
  refine le_trans ?_ hinv
  rw [Real.inv_rpow hA.le, Real.inv_rpow hB.le, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  refine (Real.geom_mean_le_arith_mean2_weighted ha₀ hb₀ hA.le hB.le hab).trans_eq ?_
  rw [ha, hb]; ring

/-- The same bound with one more linear factor, whose zero is not known. The signs at the ends show
that it has no zero between them. -/
theorem le_linear_mul_prod {ι : Type*} (S : Finset ι) (z : ι → ℝ) {k l u v w A B : ℝ}
    (huw : u < w) (hwv : w < v) (hz : ∀ i ∈ S, z i < u ∨ v < z i) (hA : 0 < A) (hB : 0 < B)
    (hu : A⁻¹ ≤ (k + l * u) * ∏ i ∈ S, (u - z i)) (hv : B⁻¹ ≤ (k + l * v) * ∏ i ∈ S, (v - z i)) :
    (((v - w) * A + (w - u) * B) / (v - u))⁻¹ ≤ (k + l * w) * ∏ i ∈ S, (w - z i) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp only [zero_mul, add_zero] at hu hv ⊢
    exact le_prod S z huw hwv hz hA hB hu hv
  have hsign : 0 < (k + l * u) * (k + l * v) := by
    have h1 := mul_pos ((inv_pos.mpr hA).trans_le hu) ((inv_pos.mpr hB).trans_le hv)
    rw [mul_mul_mul_comm] at h1
    exact pos_of_mul_pos_left h1
      (prod_mul_prod_pos S z hz le_rfl (huw.trans hwv).le (huw.trans hwv).le le_rfl).le
  have hlin : ∀ x, l * ∏ i ∈ insertNone S, (x - i.elim (-k / l) z) =
      (k + l * x) * ∏ i ∈ S, (x - z i) := by
    intro x
    rw [prod_insertNone]
    simp only [Option.elim_none, Option.elim_some]
    field_simp
    ring
  have hout : -k / l < u ∨ v < -k / l := by
    by_contra h
    push Not at h
    have h1 : l * (u - -k / l) = k + l * u := by field_simp; ring
    have h2 : l * (v - -k / l) = k + l * v := by field_simp; ring
    rw [← h1, ← h2] at hsign
    nlinarith [mul_nonneg (mul_self_nonneg l)
      (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2))]
  have h := le_prod (insertNone S) (fun i => i.elim (-k / l) z) (k := l) huw hwv ?_ hA hB
    (by rwa [hlin]) (by rwa [hlin])
  · rwa [hlin] at h
  · intro i hi
    cases i with
    | none => exact hout
    | some i => exact hz i (some_mem_insertNone.mp hi)

/-- `F` takes values of size at least `M` with alternating signs at `n + 2` points of `[-ρ, 0]`,
and the ends are among them. -/
def Alternates (F : ℝ[X]) (ρ M : ℝ) (n : ℕ) : Prop :=
  ∃ y : ℕ → ℝ, y 0 = -ρ ∧ y (n + 1) = 0 ∧ Monotone y ∧
    ∀ i ≤ n + 1, M ≤ (-1) ^ (n + 1 + i) * F.eval (y i)

/-- The same with another bound `N` for the points inside the interval. -/
def Sized (F : ℝ[X]) (ρ M N : ℝ) (n : ℕ) : Prop :=
  ∃ y : ℕ → ℝ, y 0 = -ρ ∧ y (n + 1) = 0 ∧ Monotone y ∧ M ≤ (-1) ^ (n + 1) * F.eval (-ρ) ∧
    M ≤ F.eval 0 ∧ ∀ i, 1 ≤ i → i ≤ n → N ≤ (-1) ^ (n + 1 + i) * F.eval (y i)

/-- `Sized` with the smaller bound `M` inside gives `Alternates`. -/
theorem Sized.alternates {F : ℝ[X]} {ρ M N : ℝ} {n : ℕ} (h : Sized F ρ M N n) (hMN : M ≤ N) :
    Alternates F ρ M n := by
  obtain ⟨y, hy₀, hyn, hy, hl, hr, hi⟩ := h
  refine ⟨y, hy₀, hyn, hy, fun i hin => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · rwa [hy₀]
  rcases Nat.lt_or_ge n i with hni | hni
  · obtain rfl : i = n + 1 := by lia
    rwa [hyn, Even.neg_one_pow ⟨n + 1, rfl⟩, one_mul]
  · exact hMN.trans (hi i hi₀ hni)

/-- The zeros between the points. -/
theorem exists_zeros {F : ℝ[X]} {M : ℝ} {n : ℕ} {y : ℕ → ℝ} (hM : 0 < M) (hy : Monotone y)
    (h : ∀ i ≤ n + 1, M ≤ (-1) ^ (n + 1 + i) * F.eval (y i)) :
    ∃ w : ℕ → ℝ, ∀ i ≤ n, y i < w i ∧ w i < y (i + 1) ∧ F.eval (w i) = 0 := by
  have key : ∀ i, ∃ w, i ≤ n → y i < w ∧ w < y (i + 1) ∧ F.eval w = 0 := by
    intro i
    by_cases hi : i ≤ n
    · have h1 := hM.trans_le (h i (by lia))
      have h2 := hM.trans_le (h (i + 1) (by lia))
      set G : ℝ[X] := C ((-1) ^ (n + 1 + i)) * F with hG
      have e1 : 0 < G.eval (y i) := by simpa [hG] using h1
      have e2 : G.eval (y (i + 1)) < 0 := by
        have : (-1 : ℝ) ^ (n + 1 + (i + 1)) = -(-1) ^ (n + 1 + i) := by ring
        rw [this] at h2
        simp only [hG, eval_mul, eval_C]; linarith
      obtain ⟨w, hw, hw₀⟩ := intermediate_value_Icc' (hy (Nat.le_succ i))
        G.continuous.continuousOn ⟨e2.le, e1.le⟩
      refine ⟨w, fun _ => ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_, ?_⟩⟩
      · rintro rfl; exact e1.ne' hw₀
      · rintro rfl; exact e2.ne hw₀
      · have : (-1 : ℝ) ^ (n + 1 + i) * F.eval w = 0 := by simpa [hG] using hw₀
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose w hw using key
  exact ⟨w, hw⟩

/-- At most one zero is not among the known ones. -/
theorem eq_prod {F : ℝ[X]} {n : ℕ} {w : ℕ → ℝ} (hdeg : F.natDegree ≤ n + 2)
    (hw : ∀ i ≤ n, ∀ j ≤ n, w i = w j → i = j) (h : ∀ i ≤ n, F.eval (w i) = 0) :
    ∃ k l, F = (C k + C l * X) * ∏ i ∈ range (n + 1), (X - C (w i)) := by
  have hdvd : ∏ i ∈ range (n + 1), (X - C (w i)) ∣ F := by
    refine Finset.prod_dvd_of_coprime ?_ fun i hi => dvd_iff_isRoot.mpr
      (h i (by simpa [Nat.lt_succ_iff] using hi))
    intro i hi j hj hij
    refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun h' => hij ?_).isUnit
    exact hw i (by simpa [Nat.lt_succ_iff] using hi) j (by simpa [Nat.lt_succ_iff] using hj) h'
  obtain ⟨Q, hQ⟩ := hdvd
  by_cases hF : F = 0
  · exact ⟨0, 0, by simp [hF]⟩
  have hQ₀ : Q ≠ 0 := by rintro rfl; exact hF (by simpa using hQ)
  have hmon : (∏ i ∈ range (n + 1), (X - C (w i))).Monic := monic_prod_of_monic _ _
    fun i _ => monic_X_sub_C _
  have hd : F.natDegree = n + 1 + Q.natDegree := by
    rw [hQ, hmon.natDegree_mul' hQ₀, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  obtain ⟨l, k, hlk⟩ := exists_eq_X_add_C_of_natDegree_le_one (by lia : Q.natDegree ≤ 1)
  exact ⟨k, l, by rw [hQ, hlk]; ring⟩

/-- Points separated by a monotone sequence are distinct. -/
theorem zeros_injective {n : ℕ} {y w : ℕ → ℝ} (hy : Monotone y)
    (hw : ∀ i ≤ n, y i < w i ∧ w i < y (i + 1)) :
    ∀ i ≤ n, ∀ j ≤ n, w i = w j → i = j := by
  have key : ∀ i ≤ n, ∀ j ≤ n, i < j → w i < w j := fun i hi j hj hij =>
    (hw i hi).2.trans_le ((hy (by lia : i + 1 ≤ j)).trans (hw j hj).1.le)
  intro i hi j hj h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (key i hi j hj h').ne
  · exact h'
  · exact absurd h (key j hj i hi h').ne'

/-- A polynomial of degree at most `n + 2` with `n + 2` alternating values splits: it has the
`n + 1` zeros between the points, and the last factor is linear. -/
theorem Alternates.splits {F : ℝ[X]} {ρ M : ℝ} {n : ℕ} (h : Alternates F ρ M n) (hM : 0 < M)
    (hdeg : F.natDegree ≤ n + 2) : F.Splits := by
  obtain ⟨y, -, -, hy, hval⟩ := h
  obtain ⟨w, hw⟩ := exists_zeros hM hy hval
  obtain ⟨k, l, rfl⟩ := eq_prod hdeg (zeros_injective hy fun i hi => ⟨(hw i hi).1, (hw i hi).2.1⟩)
    fun i hi => (hw i hi).2.2
  exact (Splits.of_natDegree_le_one (by compute_degree)).mul
    (Splits.prod fun i _ => Splits.X_sub_C _)

/-- The induction step. The factor `X (X + ρ)` of the derivative cancels the distance from a zero
to the ends of the interval. -/
theorem Alternates.step {F : ℝ[X]} {ρ M N N' a₀ a₁ q : ℝ} {n : ℕ} (h : Alternates F ρ M n)
    (hM : 0 < M) (hdeg : F.natDegree ≤ n + 2) (hq : 0 ≤ q)
    (h₀ : N ≤ a₀ * M) (h₁ : N ≤ (a₁ * ρ - a₀) * M) (h₂ : N' ≤ q * ρ / 2 * M)
    (ha₀ : 0 ≤ a₀) (ha₁ : a₀ ≤ a₁ * ρ) :
    Sized ((C a₀ + C a₁ * X) * F + C q * X * (X + C ρ) * F.derivative) ρ N N' (n + 1) := by
  obtain ⟨y, hy₀, hyn, hy, hval⟩ := h
  obtain ⟨w, hw⟩ := exists_zeros hM hy hval
  have hinj := zeros_injective hy fun i hi => ⟨(hw i hi).1, (hw i hi).2.1⟩
  obtain ⟨k, l, hF⟩ := eq_prod hdeg hinj fun i hi => (hw i hi).2.2
  have hlow : ∀ i, -ρ ≤ y i := fun i => hy₀ ▸ hy (Nat.zero_le i)
  have hhigh : ∀ i ≤ n + 1, y i ≤ 0 := fun i hi => hyn ▸ hy hi
  refine ⟨fun i => if i = 0 then -ρ else if i ≤ n + 1 then w (i - 1) else 0, by simp, by simp,
    monotone_nat_of_le_succ fun i => ?_, ?_, ?_, fun i hi₀ hi => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using (hlow 0).trans (hw 0 (Nat.zero_le _)).1.le
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
      by_cases h1 : j + 1 ≤ n
      · simpa [h1, show j ≤ n by lia] using
          ((hw j (by lia)).2.1.le.trans (hw (j + 1) h1).1.le)
      · by_cases h2 : j ≤ n
        · simpa [h1, h2] using (hw j h2).2.1.le.trans (hhigh (j + 1) (by lia))
        · simp [h1, h2]
  · have h3 := hval 0 (by lia)
    rw [hy₀, add_zero] at h3
    have h4 : (-1 : ℝ) ^ (n + 1 + 1) = -(-1) ^ (n + 1) := by ring
    simp only [eval_add, eval_mul, eval_C, eval_X, neg_add_cancel, mul_zero, zero_mul, add_zero, h4]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr ha₁)]
  · have h3 := hval (n + 1) le_rfl
    rw [hyn, Even.neg_one_pow ⟨n + 1, rfl⟩, one_mul] at h3
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero]
    exact h₀.trans (mul_le_mul_of_nonneg_left h3 ha₀)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
    have hj : j ≤ n := by lia
    obtain ⟨hu, hv, hr⟩ := hw j hj
    have hFj : F = (X - C (w j)) *
        ((C k + C l * X) * ∏ i ∈ (range (n + 1)).erase j, (X - C (w i))) := by
      rw [hF, ← mul_prod_erase _ _ (mem_range.mpr (by lia : j < n + 1))]; ring
    set g : ℝ[X] := (C k + C l * X) * ∏ i ∈ (range (n + 1)).erase j, (X - C (w i)) with hg
    have hgx : ∀ x, g.eval x = (k + l * x) * ∏ i ∈ (range (n + 1)).erase j, (x - w i) := by
      intro x; simp [hg, eval_prod]
    have hd : F.derivative.eval (w j) = g.eval (w j) := by
      rw [hFj]; simp [derivative_mul]
    set s : ℝ := (-1) ^ (n + 1 + j) with hs
    have h1 := hval j (by lia)
    have h2 := hval (j + 1) (by lia)
    rw [show (-1 : ℝ) ^ (n + 1 + (j + 1)) = -s by rw [hs]; ring] at h2
    rw [← hs] at h1
    rw [hFj, eval_mul, eval_sub, eval_X, eval_C] at h1 h2
    have hA : 0 < w j - y j := by linarith
    have hB : 0 < y (j + 1) - w j := by linarith
    have hgs : ∀ x, (-s * k + -s * l * x) * ∏ i ∈ (range (n + 1)).erase j, (x - w i) =
        -s * g.eval x := by
      intro x; rw [hgx]; ring
    have hb := le_linear_mul_prod ((range (n + 1)).erase j) w (k := -s * k) (l := -s * l)
      (u := y j) (v := y (j + 1)) (w := w j) (A := (w j - y j) / M)
      (B := (y (j + 1) - w j) / M) hu hv
      (fun i hi => by
        obtain ⟨hij, hi⟩ := mem_erase.mp hi
        have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
        rcases Nat.lt_or_gt_of_ne hij with h' | h'
        · exact Or.inl ((hw i hi).2.1.trans_le (hy (by lia)))
        · exact Or.inr ((hy (by lia : j + 1 ≤ i)).trans_lt (hw i hi).1))
      (div_pos hA hM) (div_pos hB hM)
      (by rw [hgs, inv_div, div_le_iff₀ hA]; linarith)
      (by rw [hgs, inv_div, div_le_iff₀ hB]; linarith)
    rw [hgs] at hb
    have hwρ := hlow j
    have hw0 := hhigh (j + 1) (by lia)
    have hval' : ((C a₀ + C a₁ * X) * F + C q * X * (X + C ρ) * F.derivative).eval (w j) =
        q * w j * (w j + ρ) * g.eval (w j) := by
      simp [hr, hd]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      show j + 1 ≤ n + 1 by lia, ite_true, Nat.add_sub_cancel]
    rw [hval', show (-1 : ℝ) ^ (n + 1 + 1 + (j + 1)) = s by rw [hs]; ring]
    refine h₂.trans ?_
    have hW : 0 ≤ q * (-w j) * (w j + ρ) :=
      mul_nonneg (mul_nonneg hq (by linarith)) (by linarith)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb hW).trans_eq (by ring))
    have huv : 0 < y (j + 1) - y j := by linarith
    have hden : ((y (j + 1) - w j) * ((w j - y j) / M) + (w j - y j) *
        ((y (j + 1) - w j) / M)) / (y (j + 1) - y j) =
        2 * (w j - y j) * (y (j + 1) - w j) / (M * (y (j + 1) - y j)) := by
      field_simp; ring
    rw [hden, inv_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hm : ρ * ((w j - y j) * (y (j + 1) - w j)) ≤
        (-w j) * (w j + ρ) * (y (j + 1) - y j) := by
      nlinarith [mul_nonneg (mul_nonneg hA.le (by linarith : 0 ≤ w j + ρ))
          (by linarith : 0 ≤ -y (j + 1)),
        mul_nonneg (mul_nonneg hB.le (by linarith : 0 ≤ -w j))
          (by linarith : 0 ≤ y j + ρ)]
    nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hq hM.le)]

/-- A polynomial that stays below the values between the zeros can be added. At the ends it may
be larger if it has the right sign there. -/
theorem Sized.splits_add {F E : ℝ[X]} {ρ M N : ℝ} {n : ℕ} (h : Sized F ρ M N n)
    (hF : F.natDegree ≤ n + 2) (hE : E.natDegree ≤ n + 2) (hM : 0 < M)
    (hl : 0 ≤ (-1) ^ (n + 1) * E.eval (-ρ) ∨ |E.eval (-ρ)| < M)
    (hr : 0 ≤ E.eval 0 ∨ |E.eval 0| < M)
    (hsmall : ∀ x, -ρ ≤ x → x ≤ 0 → |E.eval x| < N) : (F + E).Splits := by
  obtain ⟨y, hy₀, hyn, hy, hleft, hright, hval⟩ := h
  have habs : ∀ (k : ℕ) (x : ℝ), -|E.eval x| ≤ (-1) ^ k * E.eval x := by
    intro k x
    have h2 : |(-1 : ℝ) ^ k * E.eval x| = |E.eval x| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h2 ▸ neg_abs_le _
  have hpos : ∀ i ≤ n + 1, 0 < (-1) ^ (n + 1 + i) * (F + E).eval (y i) := by
    intro i hin
    rw [eval_add, mul_add]
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [hy₀, add_zero]
      rcases hl with hl | hl
      · linarith
      · linarith [habs (n + 1) (-ρ)]
    rcases Nat.lt_or_ge n i with hni | hni
    · obtain rfl : i = n + 1 := by lia
      rw [hyn, Even.neg_one_pow ⟨n + 1, rfl⟩, one_mul, one_mul]
      rcases hr with hr | hr
      · linarith
      · linarith [neg_abs_le (E.eval 0)]
    · linarith [hval i hi₀ hni, habs (n + 1 + i) (y i),
        hsmall (y i) (hy₀ ▸ hy (Nat.zero_le i)) (hyn ▸ hy hin)]
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range (n + 2))
    (fun i => (-1 : ℝ) ^ (n + 1 + i) * (F + E).eval (y i)) ⟨0, by simp⟩
  have hm : m ≤ n + 1 := by simpa [Nat.lt_succ_iff] using hm
  exact Alternates.splits (ρ := ρ) (n := n)
    ⟨y, hy₀, hyn, hy, fun i hi => hmin i (mem_range.mpr (by lia))⟩ (hpos m hm)
    ((natDegree_add_le _ _).trans (max_le hF hE))

/-- The alternation for `n = 0`: the values at the two ends. -/
theorem alternates_zero {F : ℝ[X]} {ρ M : ℝ} (hρ : 0 < ρ) (h₀ : M ≤ -F.eval (-ρ))
    (h₁ : M ≤ F.eval 0) : Alternates F ρ M 0 := by
  refine ⟨fun i => if i = 0 then -ρ else 0, by simp, by simp, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using hρ.le
    · simp [hi.ne']
  · intro i hi
    interval_cases i
    · simpa using h₀
    · simpa using h₁

/-- The alternation for `n = 1`: the values at the two ends and at one point between. -/
theorem alternates_one {F : ℝ[X]} {ρ M y : ℝ} (hy₀ : -ρ ≤ y) (hy₁ : y ≤ 0)
    (h₀ : M ≤ F.eval (-ρ)) (h₁ : M ≤ -F.eval y) (h₂ : M ≤ F.eval 0) : Alternates F ρ M 1 := by
  refine ⟨fun i => if i = 0 then -ρ else if i = 1 then y else 0, by simp, by simp, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun i => ?_
    rcases i with _ | _ | i
    · simpa using hy₀
    · simpa using hy₁
    · simp
  · intro i hi
    interval_cases i
    · simpa using h₀
    · simpa [pow_succ] using h₁
    · simpa [pow_succ] using h₂

/-- The family of first order that starts with the constant `c`. -/
noncomputable def family (c ρ : ℝ) (a₀ a₁ q : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => C c
  | n + 1 => (C (a₀ n) + C (a₁ n) * X) * family c ρ a₀ a₁ q n +
      C (q n) * X * (X + C ρ) * (family c ρ a₀ a₁ q n).derivative

/-- The family with a multiple of the power of a linear polynomial added. -/
noncomputable def perturbed (c ρ : ℝ) (a₀ a₁ q : ℕ → ℝ) (b u v : ℝ) (n : ℕ) : ℝ[X] :=
  family c ρ a₀ a₁ q n + C b * (C u + C v * X) ^ n

/-- Row `n` of the family has degree at most `n`. -/
theorem natDegree_family_le (c ρ : ℝ) (a₀ a₁ q : ℕ → ℝ) (n : ℕ) :
    (family c ρ a₀ a₁ q n).natDegree ≤ n := by
  induction n with
  | zero => exact (natDegree_C c).le
  | succ n ih =>
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have : (C (a₀ n) + C (a₁ n) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
        lia
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [family]
        · refine natDegree_mul_le.trans ?_
          have : (C (q n) * X * (X + C ρ) : ℝ[X]).natDegree ≤ 2 := by compute_degree
          have := natDegree_derivative_le (family c ρ a₀ a₁ q n)
          lia

/-- The added power in row `n` has degree at most `n`. -/
theorem natDegree_power_le (b u v : ℝ) (n : ℕ) :
    (C b * (C u + C v * X) ^ n : ℝ[X]).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le n ?_ |>.trans_eq (mul_one n))
  compute_degree

/-- A bound for `b w ^ (m + 3)` from a bound for `b w ^ 3`, when `|w| ≤ r`. -/
theorem abs_mul_pow_lt {b w r A : ℝ} (hw : |w| ≤ r) (hr : 0 < r) (h : |b| * |w| ^ 3 < A) (m : ℕ) :
    |b * w ^ (m + 1 + 2)| < r ^ m * A := by
  rw [abs_mul, abs_pow]
  calc |b| * |w| ^ (m + 1 + 2) = |w| ^ m * (|b| * |w| ^ 3) := by ring
    _ ≤ r ^ m * (|b| * |w| ^ 3) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw m) (by positivity)
    _ < r ^ m * A := mul_lt_mul_of_pos_left h (by positivity)

/-- From row two on the values of the family at the ends of the interval grow at least by the
factor `r`, and between two zeros the next values are at least `s` times as large. Row two has the
size `M`, and one of its zeros may be missing. The number `κ` bounds the linear polynomial. -/
theorem splits_perturbed {c ρ b u v κ r s M : ℝ} {i : ℕ} (a₀ a₁ q : ℕ → ℝ) (hρ : 0 < ρ)
    (hr : 0 < r) (hrs : r ≤ s) (hq : ∀ n, 0 ≤ q (n + 2)) (h₀ : ∀ n, r ≤ a₀ (n + 2))
    (h₁ : ∀ n, r ≤ a₁ (n + 2) * ρ - a₀ (n + 2)) (h₂ : ∀ n, s ≤ q (n + 2) * ρ / 2)
    (hM : 0 < M) (hbase : Alternates (family c ρ a₀ a₁ q 2) ρ M i)
    (hu : |u| ≤ κ) (hv : |u - v * ρ| ≤ κ) (hκ : κ ≤ r) (hb : |b| * κ ^ 3 < s * M)
    (hleft : (i = 1 ∧ 0 ≤ b ∧ u - v * ρ ≤ 0) ∨ |b| * |u - v * ρ| ^ 3 < r * M)
    (hright : (0 ≤ b ∧ 0 ≤ u) ∨ |b| * |u| ^ 3 < r * M)
    (htwo : (perturbed c ρ a₀ a₁ q b u v 2).Splits) (n : ℕ) :
    (perturbed c ρ a₀ a₁ q b u v n).Splits := by
  have hκ₀ : 0 ≤ κ := (abs_nonneg u).trans hu
  have hs : 0 < s := hr.trans_le hrs
  have hpos : ∀ m : ℕ, 0 < r ^ m * M := fun m => by positivity
  have hstep : ∀ m, Alternates (family c ρ a₀ a₁ q (m + 2)) ρ (r ^ m * M) (i + m) →
      Sized (family c ρ a₀ a₁ q (m + 1 + 2)) ρ (r * (r ^ m * M)) (s * (r ^ m * M))
        (i + m + 1) := fun m h =>
    h.step (hpos m) ((natDegree_family_le _ _ _ _ _ _).trans (by lia)) (hq m)
      (mul_le_mul_of_nonneg_right (h₀ m) (hpos m).le)
      (mul_le_mul_of_nonneg_right (h₁ m) (hpos m).le)
      (mul_le_mul_of_nonneg_right (h₂ m) (hpos m).le) (hr.le.trans (h₀ m))
      (sub_nonneg.mp (hr.le.trans (h₁ m)))
  have halt : ∀ m, Alternates (family c ρ a₀ a₁ q (m + 2)) ρ (r ^ m * M) (i + m) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
        have h := (hstep m ih).alternates (mul_le_mul_of_nonneg_right hrs (hpos m).le)
        rwa [← mul_assoc, ← pow_succ'] at h
  rcases Nat.lt_trichotomy n 2 with hn | rfl | hn
  · refine Splits.of_natDegree_le_one (le_trans ?_ (by lia : n ≤ 1))
    exact (natDegree_add_le _ _).trans (max_le (natDegree_family_le _ _ _ _ _ _)
      (natDegree_power_le _ _ _ _))
  · exact htwo
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by lia⟩
  have heval : ∀ x, (C b * (C u + C v * X) ^ (m + 1 + 2) : ℝ[X]).eval x =
      b * (u + v * x) ^ (m + 1 + 2) := by
    intro x; simp
  have hlinear : ∀ x, -ρ ≤ x → x ≤ 0 → |u + v * x| ≤ κ := by
    intro x hx hx₀
    rw [abs_le] at hu hv ⊢
    have h1 : 0 ≤ (x + ρ) / ρ := div_nonneg (by linarith) hρ.le
    have h2 : 0 ≤ -x / ρ := div_nonneg (by linarith) hρ.le
    have h3 : (x + ρ) / ρ + -x / ρ = 1 := by field_simp; ring
    have h4 : u + v * x = (x + ρ) / ρ * u + -x / ρ * (u - v * ρ) := by field_simp; ring
    rw [h4]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hu.1 h1, mul_le_mul_of_nonneg_left hv.1 h2]
    · nlinarith [mul_le_mul_of_nonneg_left hu.2 h1, mul_le_mul_of_nonneg_left hv.2 h2]
  refine (hstep m (halt m)).splits_add ((natDegree_family_le _ _ _ _ _ _).trans (by lia))
    ((natDegree_power_le _ _ _ _).trans (by lia)) (mul_pos hr (hpos m)) ?_ ?_
    fun x hx hx₀ => ?_
  · rw [heval, show u + v * -ρ = u - v * ρ by ring]
    rcases hleft with ⟨rfl, hb₀, hw⟩ | h
    · left
      rw [show 1 + m + 1 + 1 = m + 1 + 2 by ring, mul_left_comm, ← mul_pow]
      exact mul_nonneg hb₀ (pow_nonneg (by linarith) _)
    · right
      exact (abs_mul_pow_lt (hv.trans hκ) hr h m).trans_eq (by ring)
  · rw [heval, mul_zero, add_zero]
    rcases hright with ⟨hb₀, hu₀⟩ | h
    · exact Or.inl (mul_nonneg hb₀ (pow_nonneg hu₀ _))
    · exact Or.inr ((abs_mul_pow_lt (hu.trans hκ) hr h m).trans_eq (by ring))
  · rw [heval]
    have hw := hlinear x hx hx₀
    refine (abs_mul_pow_lt (hw.trans hκ) hr (lt_of_le_of_lt ?_ hb) m).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 3) (abs_nonneg b)

/-- If both summands have the zero `-ρ`, then the conditions are those of the quotients. -/
theorem splits_perturbed_of_factor {c ρ b u v κ r s M : ℝ} {i : ℕ} (a₀ a₁ q : ℕ → ℝ) (hρ : 0 < ρ)
    (hfirst : a₀ 0 = a₁ 0 * ρ) (hzero : u = v * ρ) (hr : 0 < r) (hrs : r ≤ s)
    (hq : ∀ n, 0 ≤ q (n + 3))
    (h₀ : ∀ n, r ≤ a₀ (n + 3)) (h₁ : ∀ n, r ≤ (a₁ (n + 3) + q (n + 3)) * ρ - a₀ (n + 3))
    (h₂ : ∀ n, s ≤ q (n + 3) * ρ / 2) (hM : 0 < M)
    (hbase : Alternates (family (a₁ 0 * c) ρ (fun n => a₀ (n + 1))
      (fun n => a₁ (n + 1) + q (n + 1)) (fun n => q (n + 1)) 2) ρ M i)
    (hu : |u| ≤ κ) (hκ : κ ≤ r) (hb : |b * v| * κ ^ 3 < s * M)
    (hright : (0 ≤ b * v ∧ 0 ≤ u) ∨ |b * v| * |u| ^ 3 < r * M)
    (htwo : (perturbed (a₁ 0 * c) ρ (fun n => a₀ (n + 1)) (fun n => a₁ (n + 1) + q (n + 1))
      (fun n => q (n + 1)) (b * v) u v 2).Splits) (n : ℕ) :
    (perturbed c ρ a₀ a₁ q b u v n).Splits := by
  rcases n with _ | n
  · simp only [perturbed, family, pow_zero, mul_one, ← C_add]
    exact Splits.C _
  have hF : ∀ n, family c ρ a₀ a₁ q (n + 1) = (X + C ρ) * family (a₁ 0 * c) ρ
      (fun n => a₀ (n + 1)) (fun n => a₁ (n + 1) + q (n + 1)) (fun n => q (n + 1)) n := by
    intro n
    induction n with
    | zero =>
        simp only [family, hfirst, derivative_C, C_mul]
        ring
    | succ n ih =>
        rw [family, ih]
        simp only [family, derivative_mul, derivative_add, derivative_X, derivative_C, C_add]
        ring
  have hE : C b * (C u + C v * X) ^ (n + 1) = (X + C ρ) * (C (b * v) * (C u + C v * X) ^ n) := by
    rw [hzero]
    simp only [C_mul]
    ring
  rw [perturbed, hF, hE, ← mul_add]
  refine (Splits.X_add_C ρ).mul (splits_perturbed _ _ _ hρ hr hrs hq h₀ h₁ h₂ hM hbase hu ?_ hκ
    hb (Or.inr ?_) hright htwo n)
  · rw [hzero, sub_self, abs_zero]
    exact (abs_nonneg u).trans hu
  · rw [hzero, sub_self, abs_zero, zero_pow three_ne_zero, mul_zero]
    exact mul_pos hr hM

/-- At zero the family is a product of the numbers `a₀`, which exceeds the power from row `m` on if
it does so there. The rows before are nonzero at a point `x`. -/
theorem perturbed_ne_zero {c ρ b u v x : ℝ} (m : ℕ) (a₀ a₁ q : ℕ → ℝ)
    (hpos : ∀ n, 0 < a₀ (n + m)) (hbelow : ∀ n, -a₀ (n + m) ≤ u) (habove : ∀ n, u ≤ a₀ (n + m))
    (hbase : (0 < (family c ρ a₀ a₁ q m).eval 0 ∧ 0 ≤ b ∧ 0 ≤ u) ∨
      |b| * |u| ^ m < |(family c ρ a₀ a₁ q m).eval 0|)
    (hfirst : ∀ i < m, (perturbed c ρ a₀ a₁ q b u v i).eval x ≠ 0) (n : ℕ) :
    perturbed c ρ a₀ a₁ q b u v n ≠ 0 := by
  rcases Nat.lt_or_ge n m with hn | hn
  · exact fun h => hfirst n hn (by rw [h, eval_zero])
  obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by lia⟩
  have hnext : ∀ n, (family c ρ a₀ a₁ q (n + 1)).eval 0 =
      a₀ n * (family c ρ a₀ a₁ q n).eval 0 := by
    intro n; simp [family]
  have hzero : (perturbed c ρ a₀ a₁ q b u v (k + m)).eval 0 ≠ 0 := by
    rw [perturbed, eval_add, eval_mul, eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_C, eval_X,
      mul_zero, add_zero]
    rcases hbase with ⟨h, hb, hu₀⟩ | h
    · have key : ∀ k, 0 < (family c ρ a₀ a₁ q (k + m)).eval 0 := by
        intro k
        induction k with
        | zero => rwa [Nat.zero_add]
        | succ k ih => rw [Nat.succ_add, hnext]; exact mul_pos (hpos k) ih
      exact (add_pos_of_pos_of_nonneg (key k) (mul_nonneg hb (pow_nonneg hu₀ _))).ne'
    · have key : ∀ k, |b| * |u| ^ (k + m) < |(family c ρ a₀ a₁ q (k + m)).eval 0| := by
        intro k
        induction k with
        | zero => rwa [Nat.zero_add]
        | succ k ih =>
            rw [Nat.succ_add, hnext, abs_mul, abs_of_pos (hpos k), pow_succ, ← mul_assoc, mul_comm]
            exact mul_lt_mul' (abs_le.mpr ⟨hbelow k, habove k⟩) ih (by positivity) (hpos k)
      intro h0
      have h1 := key k
      rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_mul, abs_pow] at h1
      exact lt_irrefl _ h1
  exact fun h => hzero (by rw [h, eval_zero])

/-- The opposite case: at zero the power exceeds the family from row `m` on. -/
theorem perturbed_ne_zero_of_power {c ρ b u v x w : ℝ} (m : ℕ) (a₀ a₁ q : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ a₀ (n + m)) (hle : ∀ n, a₀ (n + m) ≤ w) (hw : 0 < w) (hu : w = |u|)
    (hbase : |(family c ρ a₀ a₁ q m).eval 0| < |b| * |u| ^ m)
    (hfirst : ∀ i < m, (perturbed c ρ a₀ a₁ q b u v i).eval x ≠ 0) (n : ℕ) :
    perturbed c ρ a₀ a₁ q b u v n ≠ 0 := by
  rcases Nat.lt_or_ge n m with hn | hn
  · exact fun h => hfirst n hn (by rw [h, eval_zero])
  obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by lia⟩
  have key : ∀ k, |(family c ρ a₀ a₁ q (k + m)).eval 0| < |b| * |u| ^ (k + m) := by
    intro k
    induction k with
    | zero => rwa [Nat.zero_add]
    | succ k ih =>
        have hnext : (family c ρ a₀ a₁ q (k + m + 1)).eval 0 =
            a₀ (k + m) * (family c ρ a₀ a₁ q (k + m)).eval 0 := by simp [family]
        rw [Nat.succ_add, hnext, abs_mul, abs_of_nonneg (hnonneg k), pow_succ, ← mul_assoc, ← hu]
        calc a₀ (k + m) * |(family c ρ a₀ a₁ q (k + m)).eval 0|
            ≤ w * |(family c ρ a₀ a₁ q (k + m)).eval 0| :=
              mul_le_mul_of_nonneg_right (hle k) (abs_nonneg _)
          _ < w * (|b| * w ^ (k + m)) := mul_lt_mul_of_pos_left (hu ▸ ih) hw
          _ = |b| * w ^ (k + m) * w := mul_comm _ _
  intro h
  have h0 : (perturbed c ρ a₀ a₁ q b u v (k + m)).eval 0 = 0 := by rw [h, eval_zero]
  rw [perturbed, eval_add, eval_mul, eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_C, eval_X,
    mul_zero, add_zero] at h0
  have h1 := key k
  rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_mul, abs_pow] at h1
  exact lt_irrefl _ h1

/-- Two sequences that agree on the first `r` terms, such that agreement on a window of `r`
consecutive terms implies agreement on the next one, are equal. -/
theorem eq_of_window {P Q : ℕ → ℝ[X]} (r : ℕ) (h₀ : ∀ i < r, P i = Q i)
    (hstep : ∀ n, (∀ i < r, P (n + i) = Q (n + i)) → P (n + r) = Q (n + r)) (n : ℕ) :
    P n = Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases hn : n < r
      · exact h₀ n hn
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by lia⟩
        exact hstep m fun i hi => ih _ (by lia)


/-- Derivatives of the next row of a family of first order, at one point. -/
theorem eval_iterate_derivative_next {F H : ℝ[X]} {a₀ a₁ q ρ : ℝ}
    (h : H = (C a₀ + C a₁ * X) * F + C q * X * (X + C ρ) * F.derivative) (x : ℝ) (d : ℕ) :
    (derivative^[d] H).eval x = (a₀ + a₁ * x + d * q * (2 * x + ρ)) * (derivative^[d] F).eval x +
      d * (a₁ + (d - 1) * q) * (derivative^[d - 1] F).eval x +
      q * x * (x + ρ) * (derivative^[d + 1] F).eval x := by
  have key : ∀ d : ℕ, derivative^[d] H =
      (C a₀ + C a₁ * X + C (d * q) * (C 2 * X + C ρ)) * derivative^[d] F +
      C (d * (a₁ + (d - 1) * q)) * derivative^[d - 1] F +
      C q * X * (X + C ρ) * derivative^[d + 1] F := by
    intro d
    induction d with
    | zero => simp [h]
    | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        rcases d with _ | d
        · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
            derivative_add, derivative_mul, derivative_C, derivative_X]
          simp only [C_mul, C_add, C_sub, map_ofNat, Nat.cast_zero, Nat.cast_one, map_one, map_zero,
            zero_add, Nat.sub_self, Function.iterate_zero_apply]
          ring
        · simp only [Function.iterate_succ_apply', derivative_add, derivative_mul, derivative_C,
            derivative_X, Nat.add_sub_cancel]
          simp only [C_mul, C_add, C_sub, map_natCast, Nat.cast_add, Nat.cast_one, map_one,
            map_ofNat]
          ring
  rw [key d]
  simp

end RealRooted.PowerPerturbation
