module

public import RealRooted.Applications.OEIS.A272471.Recurrence
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
import RealRooted.Applications.OEIS.A272471.ContractGeometry
import RealRooted.Applications.OEIS.A272471.ContractEvaluation
import RealRooted.Recurrence.Uniqueness
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Every A272471 row has distinct negative roots

We apply the uniform contraction theorem from the unpublished manuscript
«A272471 — a short proof for every row» (refereed version, December 2026).
The first native row is included. The finite sign-grid theorem gives both
simplicity and the root interval, without a separate coefficient-positivity proof.
-/

public section

namespace RealRooted.Applications.OEIS

open Polynomial

private theorem a272471Polynomial_natDegree_le (n : ℕ) :
    (a272471Polynomial n).natDegree ≤ n / 2 + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp only [a272471Polynomial]; compute_degree
    | 1 => simp only [a272471Polynomial]; compute_degree
    | 2 => simp only [a272471Polynomial]; compute_degree
    | 3 => simp only [a272471Polynomial]; compute_degree
    | k + 4 =>
      have h3 : (2 * a272471Polynomial (k + 3)).natDegree ≤ (k + 4) / 2 + 1 := by
        have h := (natDegree_mul_le (p := (2 : ℝ[X]))
          (q := a272471Polynomial (k + 3))).trans
          (Nat.add_le_add (le_refl _) (ih (k + 3) (by lia)))
        simp only [natDegree_ofNat, zero_add] at h
        lia
      have h2 : ((-1 + X) * a272471Polynomial (k + 2)).natDegree ≤
          (k + 4) / 2 + 1 := by
        have ha : (-1 + X : ℝ[X]).natDegree ≤ 1 := by compute_degree
        have h := natDegree_mul_le_of_le ha (ih (k + 2) (by lia))
        lia
      have h1 : ((1 + X) * a272471Polynomial (k + 1)).natDegree ≤
          (k + 4) / 2 + 1 := by
        have ha : (1 + X : ℝ[X]).natDegree ≤ 1 := by compute_degree
        have h := natDegree_mul_le_of_le ha (ih (k + 1) (by lia))
        lia
      rw [a272471Polynomial]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h3 h2) h1
      · exact (ih k (by lia)).trans (by lia)

namespace A272471

private theorem eval_zero_add_three (n : ℕ) :
    (a272471Polynomial (n + 3)).eval 0 =
      (a272471Polynomial (n + 2)).eval 0 + (a272471Polynomial n).eval 0 := by
  induction n with
  | zero => norm_num [a272471Polynomial]
  | succ n ih =>
    change (a272471Polynomial (n + 4)).eval 0 =
      (a272471Polynomial (n + 3)).eval 0 + (a272471Polynomial (n + 1)).eval 0
    rw [a272471Polynomial]
    simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_one, eval_ofNat, eval_X,
      add_zero, neg_mul, one_mul]
    linarith

private theorem eval_zero_pos (n : ℕ) : 0 < (a272471Polynomial n).eval 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [a272471Polynomial]
    | 1 => norm_num [a272471Polynomial]
    | 2 => norm_num [a272471Polynomial]
    | k + 3 =>
      rw [eval_zero_add_three]
      exact add_pos (ih (k + 2) (by lia)) (ih k (by lia))

private theorem angle_bounds {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j < N) :
    0 < (j : ℝ) * Real.pi / N ∧ (j : ℝ) * Real.pi / N < Real.pi / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by lia)
  have hj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by lia)
  have h2j : (2 : ℝ) * j < N := by exact_mod_cast hj2
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hN (by norm_num)]
  nlinarith [Real.pi_pos]

private theorem cosine_bounds {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j < N) :
    0 < Real.cos ((j : ℝ) * Real.pi / N) ∧
      Real.cos ((j : ℝ) * Real.pi / N) < 1 := by
  have hθ := angle_bounds hj1 hj2
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ.2⟩, ?_⟩
  simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (show (j : ℝ) * Real.pi / N ≤ Real.pi by linarith [Real.pi_pos]) hθ.1

private theorem exists_signed_node (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : 2 * j < n + 3) :
    ∃ x u : ℝ, x < 0 ∧ 1 < u ∧
      1 ≤ Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ)) * u ∧
      branchPolynomial (Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ))) u = 0 ∧
      2 < u ^ 2 + 1 / u ^ 2 ∧ resolventPolynomial x (u ^ 2 + 1 / u ^ 2) = 0 ∧
      0 < (-1 : ℝ) ^ j * (a272471Polynomial n).eval x := by
  obtain ⟨hc0, hc1⟩ := cosine_bounds hj1 hj2
  obtain ⟨w, p, x, hw, hp2, hp3, hx0, hroot, hx, hres, hp, hbranch, hr⟩ :=
    exists_node_data hc0 hc1
  have hw0 : 0 < w := by linarith
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw0.le
  have hr1 : 1 < Real.sqrt w := by linarith
  have hcu : 1 ≤ Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ)) * Real.sqrt w := by
    nlinarith [hp]
  have hz : 2 < w + 1 / w := by
    nlinarith [mul_one_div_cancel hw0.ne', sq_pos_of_pos (show 0 < w - 1 by linarith)]
  have hθ := angle_bounds hj1 hj2
  refine ⟨x, Real.sqrt w, hx0, hr1, hcu, hbranch, by rwa [hs], by rwa [hs], ?_⟩
  exact eval_sign_pos_of_node hr1 hp2 hp3 (by rwa [hs]) (by rwa [hs]) hp hc0 hc1
    hθ.1 (by linarith [Real.pi_pos]) n j (by
      have hN : (n + 3 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp)

private noncomputable def nodePoint (n j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ 2 * j < n + 3 then (exists_signed_node n j h.1 h.2).choose else 0

private theorem nodePoint_zero (n : ℕ) : nodePoint n 0 = 0 := by simp [nodePoint]

private theorem nodePoint_spec {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j < n + 3) :
    ∃ u : ℝ, nodePoint n j < 0 ∧ 1 < u ∧
      1 ≤ Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ)) * u ∧
      branchPolynomial (Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ))) u = 0 ∧
      2 < u ^ 2 + 1 / u ^ 2 ∧
      resolventPolynomial (nodePoint n j) (u ^ 2 + 1 / u ^ 2) = 0 ∧
      0 < (-1 : ℝ) ^ j * (a272471Polynomial n).eval (nodePoint n j) := by
  rw [nodePoint, dite_eq_left ⟨hj1, hj2⟩]
  exact (exists_signed_node n j hj1 hj2).choose_spec

private theorem nodePoint_lt {n i j : ℕ} (hij : i < j) (hj : 2 * j < n + 3) :
    nodePoint n j < nodePoint n i := by
  obtain ⟨u₂, hx₂, _, hcu₂, hbranch₂, _, hres₂, _⟩ := nodePoint_spec (by lia) hj
  by_cases hi : i = 0
  · subst i
    rwa [nodePoint_zero]
  · have hi1 : 1 ≤ i := by lia
    have hi2 : 2 * i < n + 3 := by lia
    obtain ⟨u₁, hx₁, hu₁, _, hbranch₁, hz₁, hres₁, _⟩ := nodePoint_spec hi1 hi2
    have hN : (0 : ℝ) < (n + 3 : ℕ) := by positivity
    have hijR : (i : ℝ) < j := by exact_mod_cast hij
    have hθ := angle_bounds (by lia : 1 ≤ j) hj
    have hcos : Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ)) <
        Real.cos ((i : ℝ) * Real.pi / (n + 3 : ℕ)) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (show (j : ℝ) * Real.pi / (n + 3 : ℕ) ≤ Real.pi by linarith [Real.pi_pos])
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hijR Real.pi_pos) hN
    have hult := lt_of_branchPolynomial_eq_zero (cosine_bounds (by lia) hj).1
      hcu₂ hbranch₁ hbranch₂ hcos
    exact coordinate_lt_of_resolventPolynomial_eq_zero hx₁ hx₂ hz₁
      (sq_add_inv_sq_lt hu₁ hult) hres₁ hres₂

private theorem signed_eval_nodePoint_pos (n j : ℕ) (hj : 2 * j < n + 3) :
    0 < (-1 : ℝ) ^ j * (a272471Polynomial n).eval (nodePoint n j) := by
  by_cases hj0 : j = 0
  · subst j
    simpa only [nodePoint_zero, pow_zero, one_mul] using eval_zero_pos n
  · obtain ⟨_, _, _, _, _, _, _, hs⟩ := nodePoint_spec (by lia) hj
    exact hs

end A272471

/-- Every A272471 row has exactly `n / 2 + 1` distinct, strictly negative roots. -/
theorem a272471Polynomial_roots (n : ℕ) :
    (a272471Polynomial n).Splits ∧ (a272471Polynomial n).roots.Nodup ∧
      (a272471Polynomial n).roots.card = n / 2 + 1 ∧
      ∀ x ∈ (a272471Polynomial n).roots, x < 0 := by
  let d := n / 2 + 1
  let x : Fin (d + 1) → ℝ := fun i ↦ A272471.nodePoint n i.rev
  have hindex (i : Fin (d + 1)) : 2 * (i : ℕ) < n + 3 := by
    have hi := i.isLt
    dsimp [d] at hi
    lia
  have hx : StrictMono x := by
    intro i j hij
    exact A272471.nodePoint_lt (Fin.rev_strictAnti hij) (hindex i.rev)
  have hsign (i : Fin d) :
      (a272471Polynomial n).eval (x i.castSucc) *
        (a272471Polynomial n).eval (x i.succ) < 0 := by
    have h0 := A272471.signed_eval_nodePoint_pos n _ (hindex i.castSucc.rev)
    have h1 := A272471.signed_eval_nodePoint_pos n _ (hindex i.succ.rev)
    have he : (i.castSucc.rev : ℕ) = (i.succ.rev : ℕ) + 1 := by
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      lia
    change (a272471Polynomial n).eval (A272471.nodePoint n (i.castSucc.rev : ℕ)) *
      (a272471Polynomial n).eval (A272471.nodePoint n (i.succ.rev : ℕ)) < 0
    rw [he]
    rw [he, pow_succ] at h0
    rcases neg_one_pow_eq_or ℝ (i.succ.rev : ℕ) with h | h <;>
      simp only [h, one_mul, neg_mul, neg_neg] at h0 h1 <;> nlinarith
  have hp : a272471Polynomial n ≠ 0 := by
    intro hp
    have h := A272471.eval_zero_pos n
    simp only [hp, eval_zero, lt_self_iff_false] at h
  obtain ⟨hdeg, hsplit, hnodup, hlocation⟩ := splits_nodup_roots_of_strict_sign_changes hp
    (a272471Polynomial_natDegree_le n) x hx hsign
  refine ⟨hsplit, hnodup, hsplit.natDegree_eq_card_roots.symm.trans hdeg, ?_⟩
  intro z hz
  have h := (hlocation z hz).2
  simpa only [x, Fin.rev_last, Fin.val_zero, A272471.nodePoint_zero] using h

/-- The native A272471 row has degree `n / 2 + 1`. -/
theorem a272471Polynomial_natDegree (n : ℕ) :
    (a272471Polynomial n).natDegree = n / 2 + 1 := by
  rw [(a272471Polynomial_roots n).1.natDegree_eq_card_roots]
  exact (a272471Polynomial_roots n).2.2.1

/-- Every native A272471 row splits over the reals. -/
theorem a272471Polynomial_splits (n : ℕ) : (a272471Polynomial n).Splits :=
  (a272471Polynomial_roots n).1

/-- Downstream recurrence interface: any sequence with the four native seeds
and recurrence of A272471 has real-rooted rows. This matches the generated
`A272471_splits` endpoint without requiring a generating-function identity. -/
theorem splits_of_a272471_recurrence {P : ℕ → ℝ[X]}
    (h0 : P 0 = 1 + X) (h1 : P 1 = 2 + 4 * X)
    (h2 : P 2 = 3 + 9 * X + X ^ 2) (h3 : P 3 = 4 + 18 * X + 7 * X ^ 2)
    (hrec : ∀ n, P (n + 4) = 2 * P (n + 3) + (-1 + X) * P (n + 2) +
      (1 + X) * P (n + 1) - P n) (n : ℕ) : (P n).Splits := by
  have heq : P n = a272471Polynomial n :=
    sequence_eq_of_same_lag_four_recurrence
      (fun _ a b c d ↦ 2 * a + (-1 + X) * b + (1 + X) * c - d)
      h0 h1 h2 h3 hrec (fun _ ↦ rfl) n
  rw [heq]
  exact a272471Polynomial_splits n

end RealRooted.Applications.OEIS
