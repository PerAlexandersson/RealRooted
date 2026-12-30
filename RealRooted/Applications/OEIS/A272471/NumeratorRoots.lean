module

public import RealRooted.Applications.OEIS.A272471.NumeratorFamily
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
import RealRooted.RootCounting.CubicSignGrid
import Mathlib.Tactic

/-!
# Distinct negative roots throughout the A272471 numerator interval

For every `3/4 ≤ g ≤ 1`, the row `A272471.Numerator.polynomial g n` has exactly
`n / 2 + 1` distinct, strictly negative roots (`polynomial_roots`). The proof is the
A272471 argument of `A272471.ContractRoots`: the sign `(-1)^j` at the algebraic nodes,
from `eval_sign_pos_of_node`, and a positive value at zero, fed into the finite sign-grid
theorem. At `g = 1` this recovers `RealRooted.Applications.OEIS.a272471Polynomial_roots`
through `polynomial_one`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowQuarticContractRoots.lean`).
-/

public section

namespace RealRooted.Applications.OEIS.A272471.Numerator

open Polynomial

private theorem polynomial_natDegree_le (g : ℝ) (n : ℕ) :
    (polynomial g n).natDegree ≤ n / 2 + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [polynomial]
      compute_degree
    | k + 4 =>
      rw [polynomial]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le ?_ ?_) ?_) ((ih k (by lia)).trans (by lia)))
      · exact (natDegree_mul_le_of_le (m := 0) (by compute_degree)
          (ih (k + 3) (by lia))).trans (by lia)
      · exact (natDegree_mul_le_of_le (m := 1) (by compute_degree)
          (ih (k + 2) (by lia))).trans (by lia)
      · exact (natDegree_mul_le_of_le (m := 1) (by compute_degree)
          (ih (k + 1) (by lia))).trans (by lia)

private theorem eval_zero_add_three (g : ℝ) (n : ℕ) :
    (polynomial g (n + 3)).eval 0 =
      (polynomial g (n + 2)).eval 0 + (polynomial g n).eval 0 + (1 - g) := by
  induction n with
  | zero =>
    norm_num [polynomial]
    ring
  | succ n ih =>
    change (polynomial g (n + 4)).eval 0 =
      (polynomial g (n + 3)).eval 0 + (polynomial g (n + 1)).eval 0 + (1 - g)
    rw [polynomial]
    simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_one, eval_ofNat, eval_X,
      add_zero, neg_mul, one_mul]
    linarith

private theorem eval_zero_pos {g : ℝ} (hg1 : g ≤ 1) (n : ℕ) :
    0 < (polynomial g n).eval 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 =>
      norm_num [polynomial]
      linarith
    | k + 3 =>
      rw [eval_zero_add_three]
      exact add_pos_of_pos_of_nonneg
        (add_pos (ih (k + 2) (by lia)) (ih k (by lia))) (sub_nonneg.mpr hg1)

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

private theorem exists_signed_node {g : ℝ} (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) (n j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n + 3) :
    ∃ x u : ℝ, x < 0 ∧ 1 < u ∧
      1 ≤ Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ)) * u ∧
      branchPolynomial (Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ))) u = 0 ∧
      2 < u ^ 2 + 1 / u ^ 2 ∧ resolventPolynomial x (u ^ 2 + 1 / u ^ 2) = 0 ∧
      0 < (-1 : ℝ) ^ j * (polynomial g n).eval x := by
  obtain ⟨hc0, hc1⟩ := cosine_bounds hj1 hj2
  obtain ⟨w, p, x, hw, hp2, hp3, hx0, hroot, hx, hres, hp, hbranch, hr⟩ :=
    exists_node_data hc0 hc1
  have hw0 : 0 < w := by linarith
  have hr1 : 1 < Real.sqrt w := by linarith
  have hz : 2 < w + 1 / w := by
    nlinarith [mul_one_div_cancel hw0.ne', sq_pos_of_pos (show 0 < w - 1 by linarith)]
  rw [← Real.sq_sqrt hw0.le] at hz hres hroot hx
  exact ⟨x, Real.sqrt w, hx0, hr1, by linarith, hbranch, hz, hres,
    eval_sign_pos_of_node hg0 hg1 hr hp2 hp3 hroot hx hp hc0 hc1 (angle_bounds hj1 hj2).1
      (by linarith [Real.pi_pos, (angle_bounds hj1 hj2).2]) n j (by field_simp)⟩

private noncomputable def nodePoint (g : ℝ) (n j : ℕ) : ℝ :=
  if h : 3 / 4 ≤ g ∧ g ≤ 1 ∧ 1 ≤ j ∧ 2 * j < n + 3 then
    (exists_signed_node h.1 h.2.1 n j h.2.2.1 h.2.2.2).choose
  else 0

private theorem nodePoint_zero (g : ℝ) (n : ℕ) : nodePoint g n 0 = 0 := by
  simp [nodePoint]

private theorem nodePoint_spec {g : ℝ} (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n + 3) :
    ∃ u : ℝ, nodePoint g n j < 0 ∧ 1 < u ∧
      1 ≤ Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ)) * u ∧
      branchPolynomial (Real.cos ((j : ℝ) * Real.pi / (n + 3 : ℕ))) u = 0 ∧
      2 < u ^ 2 + 1 / u ^ 2 ∧
      resolventPolynomial (nodePoint g n j) (u ^ 2 + 1 / u ^ 2) = 0 ∧
      0 < (-1 : ℝ) ^ j * (polynomial g n).eval (nodePoint g n j) := by
  rw [nodePoint, dite_eq_left ⟨hg0, hg1, hj1, hj2⟩]
  exact (exists_signed_node hg0 hg1 n j hj1 hj2).choose_spec

private theorem nodePoint_lt {g : ℝ} (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) {n i j : ℕ}
    (hij : i < j) (hj : 2 * j < n + 3) :
    nodePoint g n j < nodePoint g n i := by
  obtain ⟨u₂, hx₂, _, hcu₂, hbranch₂, _, hres₂, _⟩ := nodePoint_spec hg0 hg1 (by lia) hj
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rwa [nodePoint_zero]
  · obtain ⟨u₁, hx₁, hu₁, _, hbranch₁, hz₁, hres₁, _⟩ :=
      nodePoint_spec hg0 hg1 hi1 (by lia : 2 * i < n + 3)
    have hult := lt_of_branchPolynomial_eq_zero (cosine_bounds (by lia) hj).1
      hcu₂ hbranch₁ hbranch₂ (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos, (angle_bounds (by lia : 1 ≤ j) hj).2]) (by gcongr))
    exact coordinate_lt_of_resolventPolynomial_eq_zero hx₁ hx₂ hz₁
      (sq_add_inv_sq_lt hu₁ hult) hres₁ hres₂

private theorem signed_eval_nodePoint_pos {g : ℝ} (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1)
    (n j : ℕ) (hj : 2 * j < n + 3) :
    0 < (-1 : ℝ) ^ j * (polynomial g n).eval (nodePoint g n j) := by
  by_cases hj0 : j = 0
  · subst j
    simpa only [nodePoint_zero, pow_zero, one_mul] using eval_zero_pos hg1 n
  · obtain ⟨_, _, _, _, _, _, _, hs⟩ := nodePoint_spec hg0 hg1 (by lia) hj
    exact hs

/-- Every row in the numerator interval has exactly `n / 2 + 1` distinct, strictly
negative roots. -/
theorem polynomial_roots (g : ℝ) (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) (n : ℕ) :
    (polynomial g n).Splits ∧ (polynomial g n).roots.Nodup ∧
      (polynomial g n).roots.card = n / 2 + 1 ∧
      ∀ x ∈ (polynomial g n).roots, x < 0 := by
  have hindex (i : Fin (n / 2 + 1 + 1)) : 2 * (i : ℕ) < n + 3 := by lia
  have h := splits_nodup_unique_roots_of_strictAnti_alternating
    (polynomial_natDegree_le g n)
    (fun i : Fin (n / 2 + 1 + 1) => nodePoint g n i)
    (fun _ j hij => nodePoint_lt hg0 hg1 hij (hindex j))
    (fun i => signed_eval_nodePoint_pos hg0 hg1 n i (hindex i))
  refine ⟨h.2.1, h.2.2.1, h.2.1.natDegree_eq_card_roots.symm.trans h.1, fun z hz => ?_⟩
  simpa only [Fin.val_zero, nodePoint_zero] using (h.2.2.2.1 z hz).2

/-- Every row in the numerator interval has degree `n / 2 + 1`. -/
theorem polynomial_natDegree (g : ℝ) (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) (n : ℕ) :
    (polynomial g n).natDegree = n / 2 + 1 := by
  rw [(polynomial_roots g hg0 hg1 n).1.natDegree_eq_card_roots]
  exact (polynomial_roots g hg0 hg1 n).2.2.1

/-- Every row in the numerator interval splits over the reals. -/
theorem polynomial_splits (g : ℝ) (hg0 : 3 / 4 ≤ g) (hg1 : g ≤ 1) (n : ℕ) :
    (polynomial g n).Splits :=
  (polynomial_roots g hg0 hg1 n).1

end RealRooted.Applications.OEIS.A272471.Numerator
