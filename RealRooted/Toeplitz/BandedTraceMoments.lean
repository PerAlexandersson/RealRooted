/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.FiveDiagonalLimit
import RealRooted.Toeplitz.FiveDiagonalPhase
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Trace moments of banded Toeplitz sections

Let `b(z) = Q(z) / z^r` be a banded Laurent symbol with finite sections
`T_n = laurentSection (bandedSymbol Q r) n`. Its `k`th trace moment is the constant term
`τ_k = CT b(z)^k = [z^{rk}] Q(z)^k` (`bandedMoment Q r k`). This file proves the classical
trace-moment facts used in RealRooted issue #2157 (Step 1 of the manuscript *Real limiting
spectra for balanced five-diagonal Toeplitz matrices*), with complex finite spectra: no reality
of the finite eigenvalues is assumed.

## Main results

* `tendsto_trace_pow_laurentSection_div`: `tr (T_n ^ k) / n → τ_k`. The diagonal entries of
  `T_n ^ k` at distance at least `k (r + deg Q)` from the boundary are exactly `τ_k`.
* `tendsto_sum_roots_pow_div`: the same for the power sums of the eigenvalues,
  `(∑ λ ^ k) / n → τ_k`: the normalized counting measures have the trace moments.
* `eventually_forall_roots_exists_mem_bandedLimitSet`: for a band of type `(r, s)`, all
  eigenvalues of late sections lie within any prescribed distance of the limiting spectrum
  `Λ = bandedLimitSet Q r`. This uses the Schmidt–Spitzer theorem (subsequential limits of
  zeros lie in `Λ`) and the Gershgorin bound.
* `bandedLimitSet_nonempty`: `Λ` is nonempty.
* `tendsto_sum_roots_div_of_eqOn`: for a continuous `g` vanishing on `Λ`,
  `(∑ g(λ)) / n → 0`.
* `im_bandedMoment_eq_zero`: **a real limiting spectrum has real trace moments.**
* `bandedMoment_sub_eq_zero`: if `Λ ⊆ {m}`, every positive moment of the shifted symbol
  `b - m` vanishes.
* `bandedMoment_sub_C_mul_X_pow`: the binomial expansion of the moments of `b - c`.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric

namespace RealRooted.Toeplitz

/-- The `k`th trace moment of the banded symbol `b(z) = Q(z) / z^r`: the constant term of
`b(z) ^ k`, that is, the coefficient of `z ^ (r k)` in `Q(z) ^ k`. -/
@[expose] def bandedMoment {R : Type*} [CommRing R] (Q : R[X]) (r k : ℕ) : R :=
  (Q ^ k).coeff (r * k)

/-! ### Finite sections of powers -/

/-- The nonzero coefficients of the banded symbol `Q(z) / z^r` sit in `[-r, deg Q - r]`. -/
private theorem mem_Icc_of_bandedSymbol_ne_zero (Q : ℂ[X]) (r : ℕ) {m : ℤ}
    (hm : bandedSymbol Q r m ≠ 0) :
    m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r) := by
  unfold bandedSymbol at hm
  split_ifs at hm with h
  · exact absurd rfl hm
  · rw [Finset.mem_Icc]
    refine ⟨by lia, ?_⟩
    by_contra h'
    exact hm (coeff_eq_zero_of_natDegree_lt (by lia))

/-- Laurent coefficients multiply by convolution: `[z^m] (P / z^s) (R / z^r)`. -/
private theorem bandedSymbol_mul (P R : ℂ[X]) (s r : ℕ) (m : ℤ) :
    bandedSymbol (P * R) (s + r) m =
      ∑ a ∈ Finset.Icc (-(s : ℤ)) ((P.natDegree : ℤ) - s),
        bandedSymbol P s a * bandedSymbol R r (m - a) := by
  set d := P.natDegree
  have hre : ∑ a ∈ Finset.Icc (-(s : ℤ)) ((d : ℤ) - s),
      bandedSymbol P s a * bandedSymbol R r (m - a) =
      ∑ x ∈ Finset.range (d + 1), P.coeff x * bandedSymbol R r (m - ((x : ℤ) - s)) := by
    refine Finset.sum_nbij' (fun a => (a + s).toNat) (fun x => (x : ℤ) - s) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
      lia
    · intro x hx
      simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
      lia
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      lia
    · intro x _
      lia
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have h1 : (((a + s).toNat : ℕ) : ℤ) - s = a := by lia
      rw [h1]
      simp only [bandedSymbol, ite_eq_right (show ¬a < -(s : ℤ) by lia)]
  rw [hre]
  by_cases hm : m < -((s + r : ℕ) : ℤ)
  · rw [bandedSymbol, ite_eq_left hm]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [bandedSymbol, ite_eq_left (by lia), mul_zero]
  · rw [bandedSymbol, ite_eq_right hm]
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = m + ((s + r : ℕ) : ℤ) :=
      ⟨(m + ((s + r : ℕ) : ℤ)).toNat, by lia⟩
    rw [show (m + ((s + r : ℕ) : ℤ)).toNat = M by lia, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * R.coeff j)]
    have hL : ∑ x ∈ Finset.range M.succ, P.coeff x * R.coeff (M - x) =
        ∑ x ∈ Finset.range (M + d + 1),
          P.coeff x * (if x ≤ M then R.coeff (M - x) else 0) := by
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (by lia : M.succ ≤ M + d + 1))
        fun x _ hx => by
          rw [Finset.mem_range] at hx
          rw [ite_eq_right (by lia), mul_zero]]
      exact Finset.sum_congr rfl fun x hx => by
        rw [Finset.mem_range] at hx
        rw [ite_eq_left (by lia)]
    have hR : ∑ x ∈ Finset.range (d + 1), P.coeff x * bandedSymbol R r (m - ((x : ℤ) - s)) =
        ∑ x ∈ Finset.range (M + d + 1),
          P.coeff x * (if x ≤ M then R.coeff (M - x) else 0) := by
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (by lia : d + 1 ≤ M + d + 1))
        fun x _ hx => by
          rw [Finset.mem_range] at hx
          rw [coeff_eq_zero_of_natDegree_lt (by lia), zero_mul]]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      unfold bandedSymbol
      by_cases hx : x ≤ M
      · rw [ite_eq_right (by lia), ite_eq_left hx]
        congr 1
        lia
      · rw [ite_eq_left (by lia), ite_eq_right hx]
    rw [hL, hR]

/-- The entries of `T_n ^ k` away from the boundary are the Laurent coefficients of `b ^ k`. -/
private theorem laurentSection_pow_apply (Q : ℂ[X]) (r n k : ℕ) (i j : Fin n)
    (hi : k * (r + Q.natDegree) ≤ i) (hin : (i : ℕ) + k * (r + Q.natDegree) < n) :
    (laurentSection (bandedSymbol Q r) n ^ k) i j =
      bandedSymbol (Q ^ k) (r * k) ((i : ℤ) - j) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [pow_zero, mul_zero, bandedSymbol, CharP.cast_eq_zero, neg_zero, add_zero,
      coeff_one]
    by_cases h : i = j
    · subst h
      simp
    · have h' : (i : ℤ) ≠ j := fun e => h (Fin.ext (by exact_mod_cast e))
      rw [ite_eq_right h]
      split_ifs with h1 h2
      · rfl
      · exact absurd (by lia) h'
      · rfl
  | succ k ih =>
    set N := r + Q.natDegree
    have hk1 : k * N ≤ i := le_trans (Nat.mul_le_mul_right N (Nat.le_succ k)) hi
    have hk2 : (i : ℕ) + k * N < n :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.le_succ k)) _) hin
    have hdeg : (Q ^ k).natDegree ≤ k * Q.natDegree := natDegree_pow_le
    rw [pow_succ, Matrix.mul_apply, pow_succ, mul_add, mul_one, bandedSymbol_mul]
    have ih' (l : Fin n) := ih l hk1 hk2
    simp only [ih']
    have himg : ∑ l : Fin n, bandedSymbol (Q ^ k) (r * k) ((i : ℤ) - l) *
          laurentSection (bandedSymbol Q r) n l j =
        ∑ a ∈ Finset.univ.image (fun l : Fin n => (i : ℤ) - l),
          bandedSymbol (Q ^ k) (r * k) a * bandedSymbol Q r ((i : ℤ) - j - a) := by
      rw [Finset.sum_image fun x _ y _ h => Fin.ext (by lia)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [laurentSection]
      congr 2
      ring
    rw [himg]
    refine (Finset.sum_subset (fun a ha => ?_) fun a _ ha => ?_).symm
    · simp only [Finset.mem_Icc] at ha
      refine Finset.mem_image.2 ⟨⟨((i : ℤ) - a).toNat, by push_cast at ha; lia⟩,
        Finset.mem_univ _, ?_⟩
      simp only
      push_cast at ha
      lia
    · have h0 : bandedSymbol (Q ^ k) (r * k) a = 0 := by
        by_contra h0
        exact ha (by simpa using mem_Icc_of_bandedSymbol_ne_zero (Q ^ k) (r * k) h0)
      rw [h0, zero_mul]

/-- The diagonal entries of `T_n ^ k` away from the boundary are the trace moment `τ_k`. -/
private theorem laurentSection_pow_apply_self (Q : ℂ[X]) (r n k : ℕ) (i : Fin n)
    (hi : k * (r + Q.natDegree) ≤ i) (hin : (i : ℕ) + k * (r + Q.natDegree) < n) :
    (laurentSection (bandedSymbol Q r) n ^ k) i i = bandedMoment Q r k := by
  rw [laurentSection_pow_apply Q r n k i i hi hin, sub_self, bandedSymbol,
    ite_eq_right (by lia), zero_add, Int.toNat_natCast, bandedMoment]

/-- The total mass of the symbol, a bound for its row and column sums. -/
private theorem sum_norm_bandedSymbol_le (Q : ℂ[X]) (r n : ℕ) (j : Fin n) :
    ∑ l : Fin n, ‖bandedSymbol Q r ((l : ℤ) - j)‖ ≤
      ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖ := by
  have hinj : Set.InjOn (fun l : Fin n => (l : ℤ) - (j : ℤ)) (Finset.univ : Finset (Fin n)) :=
    fun i _ l _ h => Fin.ext (by simp only at h; lia)
  have himg := Finset.sum_image (f := fun m => ‖bandedSymbol Q r m‖) hinj
  have hfil := Finset.sum_filter_of_ne (s := Finset.univ.image fun l : Fin n => (l : ℤ) - j)
    (f := fun m => ‖bandedSymbol Q r m‖) (p := fun m => bandedSymbol Q r m ≠ 0)
    (fun m _ h => by simpa using h)
  rw [← himg, ← hfil]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => norm_nonneg _
  exact mem_Icc_of_bandedSymbol_ne_zero Q r (Finset.mem_filter.1 hm).2

/-- The entries of `T_n ^ k` are bounded by the `k`th power of the total mass. -/
private theorem norm_laurentSection_pow_apply_le (Q : ℂ[X]) (r n k : ℕ) (i j : Fin n) :
    ‖(laurentSection (bandedSymbol Q r) n ^ k) i j‖ ≤
      (∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖) ^ k := by
  set M := ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  induction k generalizing j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · simp
    · simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    calc ‖∑ l, (laurentSection (bandedSymbol Q r) n ^ k) i l *
          laurentSection (bandedSymbol Q r) n l j‖
        ≤ ∑ l : Fin n, M ^ k * ‖bandedSymbol Q r ((l : ℤ) - j)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (ih l) (norm_nonneg _)
      _ = M ^ k * ∑ l : Fin n, ‖bandedSymbol Q r ((l : ℤ) - j)‖ := by rw [Finset.mul_sum]
      _ ≤ M ^ k * M := mul_le_mul_of_nonneg_left (sum_norm_bandedSymbol_le Q r n j)
          (pow_nonneg hM k)

/-- At most `2K` indices of `Fin n` lie within distance `K` of the boundary. -/
private theorem card_filter_boundary_le (n K : ℕ) :
    (Finset.univ.filter fun i : Fin n => ¬(K ≤ (i : ℕ) ∧ (i : ℕ) + K < n)).card ≤ 2 * K := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun i : Fin n => ¬(K ≤ (i : ℕ) ∧ (i : ℕ) + K < n))
    (t := Finset.range (2 * K))
    (fun i : Fin n => if (i : ℕ) < K then (i : ℕ) else (i : ℕ) + 2 * K - n)
    (fun i hi => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [Finset.coe_range, Set.mem_Iio]
      have := i.isLt
      split_ifs with h
      · lia
      · lia)
    (fun i hi l hl hil => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hl
      have := i.isLt
      have := l.isLt
      refine Fin.ext ?_
      simp only at hil
      split_ifs at hil with h1 h2 h2
      · exact hil
      · lia
      · lia
      · lia)
  simpa using h

/-- **Trace moments.** For every banded symbol `b(z) = Q(z) / z^r`,
`tr (T_n(b) ^ k) / n → CT b(z) ^ k`. -/
theorem tendsto_trace_pow_laurentSection_div (Q : ℂ[X]) (r k : ℕ) :
    Tendsto (fun n : ℕ => (laurentSection (bandedSymbol Q r) n ^ k).trace / n) atTop
      (𝓝 (bandedMoment Q r k)) := by
  set τ := bandedMoment Q r k
  set K := k * (r + Q.natDegree)
  set M := ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖
  set D := M ^ k + ‖τ‖
  have hD : 0 ≤ D := add_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) k)
    (norm_nonneg _)
  have hbound (n : ℕ) :
      ‖(laurentSection (bandedSymbol Q r) n ^ k).trace - n * τ‖ ≤ (2 * K) * D := by
    have htr : (laurentSection (bandedSymbol Q r) n ^ k).trace - n * τ =
        ∑ i : Fin n, ((laurentSection (bandedSymbol Q r) n ^ k) i i - τ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rfl
    rw [htr]
    calc ‖∑ i : Fin n, ((laurentSection (bandedSymbol Q r) n ^ k) i i - τ)‖
        ≤ ∑ i : Fin n, ‖(laurentSection (bandedSymbol Q r) n ^ k) i i - τ‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, if K ≤ (i : ℕ) ∧ (i : ℕ) + K < n then 0 else D :=
          Finset.sum_le_sum fun i _ => by
            split_ifs with h
            · rw [laurentSection_pow_apply_self Q r n k i h.1 h.2, sub_self, norm_zero]
            · exact (norm_sub_le _ _).trans
                (add_le_add_left (norm_laurentSection_pow_apply_le Q r n k i i) _)
      _ = (Finset.univ.filter fun i : Fin n => ¬(K ≤ (i : ℕ) ∧ (i : ℕ) + K < n)).card * D := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * K) * D := by
          gcongr
          exact_mod_cast card_filter_boundary_le n K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((2 * K) * D))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (laurentSection (bandedSymbol Q r) n ^ k).trace / n - τ =
      ((laurentSection (bandedSymbol Q r) n ^ k).trace - n * τ) / n by field_simp,
    norm_div, Complex.norm_natCast, div_le_div_iff_of_pos_right hnr]
  exact hbound n

/-- **Trace moments of the eigenvalues.** The `k`th power sums of the eigenvalues of the
finite sections, divided by `n`, tend to `CT b(z) ^ k`. -/
theorem tendsto_sum_roots_pow_div (Q : ℂ[X]) (r k : ℕ) :
    Tendsto (fun n : ℕ =>
        ((laurentSection (bandedSymbol Q r) n).charpoly.roots.map (· ^ k)).sum / n) atTop
      (𝓝 (bandedMoment Q r k)) := by
  refine (tendsto_trace_pow_laurentSection_div Q r k).congr fun n => ?_
  have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits (laurentSection (bandedSymbol Q r) n).charpoly) (X ^ k)
  simp only [map_pow, aeval_X, eval_pow, eval_X] at h
  rw [h]

/-! ### Eigenvalues near the limiting spectrum -/

/-- **Eigenvalues accumulate only at the limiting spectrum.** For a band of type `(r, s)`
with `Q(0) ≠ 0`, every eigenvalue of every sufficiently late section lies within distance `δ`
of `Λ = bandedLimitSet Q r`. -/
theorem eventually_forall_roots_exists_mem_bandedLimitSet {r s : ℕ} (Q : ℂ[X])
    (hN : Q.natDegree = r + s) (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ w ∈ (laurentSection (bandedSymbol Q r) n).charpoly.roots,
      ∃ t ∈ bandedLimitSet Q r, dist w t < δ := by
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop h
  have hex (k : ℕ) : ∃ w, w ∈ (laurentSection (bandedSymbol Q r) (φ k)).charpoly.roots ∧
      ∀ t ∈ bandedLimitSet Q r, δ ≤ dist w t := by
    have := hP k
    push Not at this
    exact this
  choose w hw hwδ using hex
  have hroot (k : ℕ) : (laurentSection (bandedSymbol Q r) (φ k)).charpoly.eval (w k) = 0 :=
    (mem_roots (Matrix.charpoly_monic _).ne_zero).1 (hw k)
  set M := ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖
  have hwM (k : ℕ) : w k ∈ closedBall (0 : ℂ) M := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_le_of_eval_charpoly_eq_zero Q r (φ k) (hroot k)
  obtain ⟨a, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hwM
  have ha : a ∈ bandedLimitSet Q r := by
    obtain ⟨v, hf, hmono⟩ := exists_sorted_roots_banded Q hN hs a
    change Complex.IsLimitOfZeros _ a
    rw [isLimitOfZeros_iff_frequently_bandedSymbol Q hN hr hs hQ a v hf hmono]
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim ε hε
    exact ⟨φ (ψ (max K N)), (le_max_right K N).trans ((hψ.id_le _).trans (hφ.id_le _)),
      w (ψ (max K N)), hK _ (le_max_left _ _), hroot _⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  exact absurd (hK K le_rfl) (not_lt.2 (hwδ (ψ K) a ha))

/-- The limiting spectrum of a band of type `(r, s)` with `Q(0) ≠ 0` is nonempty. -/
theorem bandedLimitSet_nonempty {r s : ℕ} (Q : ℂ[X]) (hN : Q.natDegree = r + s) (hr : 0 < r)
    (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0) : (bandedLimitSet Q r).Nonempty := by
  obtain ⟨N, hN'⟩ :=
    eventually_atTop.1 (eventually_forall_roots_exists_mem_bandedLimitSet Q hN hr hs hQ one_pos)
  have hcard : (laurentSection (bandedSymbol Q r) (N + 1)).charpoly.roots.card = N + 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hcard]; lia)
  obtain ⟨t, ht, -⟩ := hN' (N + 1) (Nat.le_succ N) w hw
  exact ⟨t, ht⟩

/-- **Averages of functions vanishing on `Λ`.** If `g` is continuous and vanishes on the
limiting spectrum of a band of type `(r, s)` with `Q(0) ≠ 0`, then `(∑ g(λ)) / n → 0`, the
sum running over the eigenvalues of `T_n` with multiplicity. -/
theorem tendsto_sum_roots_div_of_eqOn {r s : ℕ} (Q : ℂ[X]) (hN : Q.natDegree = r + s)
    (hr : 0 < r) (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0) {g : ℂ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t ∈ bandedLimitSet Q r, g t = 0) :
    Tendsto (fun n : ℕ =>
        ((laurentSection (bandedSymbol Q r) n).charpoly.roots.map g).sum / n) atTop
      (𝓝 0) := by
  set M := ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖
  have huc : UniformContinuousOn g (closedBall 0 (M + 1)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN'⟩ := eventually_atTop.1
    (eventually_forall_roots_exists_mem_bandedLimitSet Q hN hr hs hQ (lt_min hδ one_pos))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hcard : (laurentSection (bandedSymbol Q r) n).charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hterm : ∀ x ∈ (laurentSection (bandedSymbol Q r) n).charpoly.roots.map
      (fun w => ‖g w‖), x ≤ ε / 2 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨t, ht, hdist⟩ := hN' n (le_of_max_le_left hn) w hw
    have hwM : ‖w‖ ≤ M := norm_le_of_eval_charpoly_eq_zero Q r n
      ((mem_roots (Matrix.charpoly_monic _).ne_zero).1 hw)
    have hdist1 : dist w t < 1 := hdist.trans_le (min_le_right _ _)
    have htM : ‖t‖ ≤ M + 1 := by
      have := norm_le_norm_add_norm_sub' t w
      rw [← dist_eq_norm, dist_comm] at this
      linarith
    have := hδg w (by rw [mem_closedBall, dist_zero_right]; linarith) t
      (by rw [mem_closedBall, dist_zero_right]; exact htM) (hdist.trans_le (min_le_left _ _))
    rw [hg0 t ht, dist_zero_right] at this
    exact this.le
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ (by linarith)]
  calc ‖((laurentSection (bandedSymbol Q r) n).charpoly.roots.map g).sum‖
      ≤ ((laurentSection (bandedSymbol Q r) n).charpoly.roots.map (fun w => ‖g w‖)).sum := by
        refine (norm_multiset_sum_le _).trans ?_
        rw [Multiset.map_map]
        rfl
    _ ≤ ((laurentSection (bandedSymbol Q r) n).charpoly.roots.map
          (fun w => ‖g w‖)).card • (ε / 2) := Multiset.sum_le_card_nsmul _ _ hterm
    _ < ε * n := by
        rw [Multiset.card_map, hcard, nsmul_eq_mul]
        nlinarith

/-- **A real limiting spectrum has real trace moments.** For a band of type `(r, s)` with
`Q(0) ≠ 0`, if every point of `Λ` is real, then every trace moment `CT b(z) ^ k` is real. -/
theorem im_bandedMoment_eq_zero {r s : ℕ} (Q : ℂ[X]) (hN : Q.natDegree = r + s) (hr : 0 < r)
    (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q r, t.im = 0) (k : ℕ) :
    (bandedMoment Q r k).im = 0 := by
  have h1 := tendsto_sum_roots_div_of_eqOn Q hN hr hs hQ (g := fun z => ((z ^ k).im : ℂ))
    (by fun_prop) fun t ht => by
      have ht' : t = (t.re : ℂ) := Complex.ext rfl (by simp [hreal t ht])
      rw [ht', ← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_zero]
  have h2 := (Complex.continuous_im.tendsto _).comp (tendsto_sum_roots_pow_div Q r k)
  have h3 := (Complex.continuous_re.tendsto _).comp h1
  rw [Complex.zero_re] at h3
  refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
  simp only [Function.comp_apply, Complex.div_natCast_re, Complex.div_natCast_im]
  congr 1
  induction (laurentSection (bandedSymbol Q r) n).charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

/-- The finite sections of `b - m` are `T_n(b) - m`. -/
private theorem laurentSection_sub_C_mul_X_pow (Q : ℂ[X]) (r n : ℕ) (m : ℂ) :
    laurentSection (bandedSymbol (Q - C m * X ^ r) r) n =
      laurentSection (bandedSymbol Q r) n - Matrix.scalar (Fin n) m := by
  ext i j
  simp only [laurentSection, bandedSymbol, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, coeff_sub, coeff_C_mul, coeff_X_pow]
  by_cases hij : i = j
  · subst hij
    have hr0 : ¬((r : ℤ) < 0) := by lia
    simp [hr0]
  · have h' : (i : ℤ) ≠ j := fun e => hij (Fin.ext (by exact_mod_cast e))
    rw [ite_eq_right hij]
    split_ifs with h1 h2
    · simp
    · exact absurd (by lia) h'
    · simp

/-- **A degenerate limiting spectrum.** For a band of type `(r, s)` with `Q(0) ≠ 0`, if
`Λ ⊆ {m}` then every positive trace moment of `b - m` vanishes. -/
theorem bandedMoment_sub_eq_zero {r s : ℕ} (Q : ℂ[X]) (hN : Q.natDegree = r + s) (hr : 0 < r)
    (hs : 0 < s) (hQ : Q.coeff 0 ≠ 0) {m : ℂ} (hΛ : ∀ t ∈ bandedLimitSet Q r, t = m) {k : ℕ}
    (hk : 0 < k) : bandedMoment (Q - C m * X ^ r) r k = 0 := by
  have h1 := tendsto_sum_roots_div_of_eqOn Q hN hr hs hQ (g := fun z => (z - m) ^ k)
    (by fun_prop) fun t ht => by rw [hΛ t ht, sub_self, zero_pow hk.ne']
  refine tendsto_nhds_unique (tendsto_trace_pow_laurentSection_div (Q - C m * X ^ r) r k)
    (h1.congr fun n => ?_)
  have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits (laurentSection (bandedSymbol Q r) n).charpoly) ((X - C m) ^ k)
  simp only [map_pow, map_sub, aeval_X, aeval_C, eval_pow, eval_sub, eval_X, eval_C] at h
  have hs : Matrix.scalar (Fin n) m = algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) m := rfl
  rw [laurentSection_sub_C_mul_X_pow, hs, h]

/-- **Centering.** The moments of `b - c` are binomial combinations of the moments of `b`. -/
theorem bandedMoment_sub_C_mul_X_pow {R : Type*} [CommRing R] (Q : R[X]) (r k : ℕ) (c : R) :
    bandedMoment (Q - C c * X ^ r) r k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (-c) ^ (k - j) * bandedMoment Q r j := by
  rw [bandedMoment, sub_eq_add_neg, add_pow, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show (-(C c * X ^ r)) ^ (k - j) = C ((-c) ^ (k - j)) * X ^ (r * (k - j)) by
      rw [← neg_mul, ← C_neg, mul_pow, ← C_pow, ← pow_mul],
    show Q ^ j * (C ((-c) ^ (k - j)) * X ^ (r * (k - j))) * (k.choose j : R[X]) =
      C ((k.choose j : R) * (-c) ^ (k - j)) * (Q ^ j * X ^ (r * (k - j))) by
      rw [C_mul, ← map_natCast C]
      ring,
    coeff_C_mul, show r * k = r * j + r * (k - j) by rw [← mul_add]; congr 1; lia,
    coeff_mul_X_pow, bandedMoment]

end RealRooted.Toeplitz
