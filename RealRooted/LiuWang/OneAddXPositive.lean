module

public import Mathlib.Tactic.ComputeDegree
import RealRooted.LiuWang.SequenceProducts
import RealRooted.Linear
public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition

/-!
# Positive one-plus-X recurrence sequences

Degree growth and consecutive interlacing for polynomial sequences satisfying
a positive three-term recurrence with current coefficient one plus X.

This sequence-independent theorem family was first used in the OEIS proof
project in ProofsOeis.OneAddXPositive.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

theorem natDegree_of_one_add_X_positive_coeff
    (P : ℕ → ℝ[X]) (c : ℕ → ℝ) (a : ℝ)
    (h0 : P 0 = 1)
    (h1 : P 1 = 1 + C a * X)
    (hrec : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (C (c n) * X) * P n)
    (ha : a ≠ 0)
    (n : ℕ) :
    (P n).natDegree = n := by
  have hP : ∀ n, (P n).natDegree = n ∧ (P (n + 1)).natDegree = n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [h0], by rw [h1]; compute_degree!⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hne : P (n + 1) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by lia)
      have hmul : ((1 + X) * P (n + 1)).natDegree = n + 2 := by
        have h1X : (1 + X : ℝ[X]).natDegree = 1 := by compute_degree!
        rw [natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by lia)) hne, ih.2, h1X]
        lia
      have hlt : (C (c n) * X * P n).natDegree < n + 2 := by
        have : (C (c n) * X).natDegree ≤ 1 := by compute_degree
        have := natDegree_mul_le (p := C (c n) * X) (q := P n)
        lia
      rw [hrec, natDegree_add_eq_left_of_natDegree_lt (by lia), hmul]
  exact (hP n).1

theorem interlaces_of_one_add_X_positive_coeff_with_base
    (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (h0 : P 0 = 1)
    (hrec : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (C (c n) * X) * P n)
    (hdeg : ∀ n, (P n).natDegree = n)
    (hc_pos : ∀ n, 0 < c n)
    (hbase : StrictInterl (P 0) (P 1))
    (hbase_eval0 : (P 1).eval 0 = 1)
    (hbase_nn : HasNonnegCoeffs (P 1))
    (n : ℕ) :
    Interlaces (P n) (P (n + 1)) := by
  have hnn_oneX : HasNonnegCoeffs (1 + X : ℝ[X]) :=
    hasNonnegCoeffs_one.add hasNonnegCoeffs_X
  have hinv : ∀ n, (P n).eval 0 = 1 ∧ HasNonnegCoeffs (P n) := fun n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp [h0, hasNonnegCoeffs_one]
      · exact ⟨hbase_eval0, hbase_nn⟩
      · obtain ⟨he, hnn⟩ := ih k (by lia)
        obtain ⟨he1, hnn1⟩ := ih (k + 1) (by lia)
        rw [hrec k]
        exact ⟨by simp [he, he1], (hnn_oneX.mul hnn1).add
          (((hasNonnegCoeffs_C (hc_pos k).le).mul hasNonnegCoeffs_X).mul hnn)⟩
  obtain ⟨heval0, hnn⟩ := forall_and.mp hinv
  have hpos (n : ℕ) : HasPosLeadingCoeff (P n) :=
    (hnn n).pos_leadingCoeff fun h => by simpa [h] using heval0 n
  have hdeg_succ (n : ℕ) : (P n).natDegree + 1 = (P (n + 1)).natDegree := by simp_all
  have hno : ∀ n, ∀ r, (P (n + 1)).IsRoot r → ¬ (P n).IsRoot r := by
    intro n
    induction n with
    | zero => simp_all
    | succ n ih =>
      intro r hr1 hr0
      have hev : (P (n + 2)).eval r =
          (1 + r) * (P (n + 1)).eval r + (c n * r) * (P n).eval r := by simp_all
      rw [IsRoot] at hr1 hr0
      rcases (by simpa [hr0, hr1, (hc_pos n).ne'] using hev : r = 0 ∨ (P n).eval r = 0)
        with rfl | hev
      · simp [heval0] at hr0
      · exact ih r hr0 hev
  exact (RealRooted.LiuWang.strictInterl_current_one_add_X_positive_t_lag_sequence
    (c := c) hbase hpos hnn (fun n => le_of_lt (hc_pos n)) hrec hdeg_succ hno n).toInterlaces
      (hdeg_succ n)

theorem interlaces_of_one_add_X_positive_coeff
    (P : ℕ → ℝ[X]) (c : ℕ → ℝ)
    (h0 : P 0 = 1)
    (h1 : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (C (c n) * X) * P n)
    (hdeg : ∀ n, (P n).natDegree = n)
    (hc_pos : ∀ n, 0 < c n)
    (n : ℕ) :
    Interlaces (P n) (P (n + 1)) := by
  have hbase : StrictInterl (P 0) (P 1) := by
    rw [h0]
    apply Interlaces.toStrictInterl
    apply interlaces_one_linear
    rw [h1]
    compute_degree!
  exact interlaces_of_one_add_X_positive_coeff_with_base P c h0 hrec hdeg hc_pos hbase
    (by simp_all) (by rw [h1]; exact hasNonnegCoeffs_one.add hasNonnegCoeffs_X) n


end RealRooted

end
