module

public import RealRooted.Wronskian.Successor.Gap
import RealRooted.Bezoutian.RootEvaluation
public import RealRooted.Basic.Coefficients

/-!
# Successor-degree Wronskian signs

These sign and root-location lemmas supply the lower-to-higher splitness
transfer for a strict successor-degree Wronskian sign.
-/

public section

open Polynomial

namespace RealRooted

/-- A negative derivative-times-value product at the roots of `f` determines the alternating
signs of `g` at the simple, ordered roots of `f`. -/
lemma eval_mul_neg_one_pow_neg_of_derivative_mul_neg {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f)
    (hf_deg : f.natDegree = n + 1)
    (hW : ∀ t : ℝ, f.IsRoot t → f.derivative.eval t * g.eval t < 0)
    (s : Fin (n + 1) → ℝ) (hs_mono : StrictMono s)
    (hs_roots : ∀ k, f.IsRoot (s k)) :
    ∀ k : Fin (n + 1), g.eval (s k) * (-1) ^ (n - k.val) < 0 := fun k ↦ by
  simpa using sign_p_at_root_of_derivative_mul_pos (p := -g) hf_pos hf_deg
    (fun t ht ↦ by simpa using hW t ht) s hs_mono hs_roots k

/-- A negative Wronskian determines the alternating signs of the
higher-degree polynomial at the simple, ordered roots of its companion. -/
lemma wronskian_sign_at_roots_of_neg_succ {n : ℕ}
    {f g : ℝ[X]} (hf_pos : HasPosLeadingCoeff f)
    (hf_deg : f.natDegree = n + 1)
    (hW : ∀ t : ℝ, f.derivative.eval t * g.eval t - f.eval t * g.derivative.eval t < 0)
    (s : Fin (n + 1) → ℝ) (hs_mono : StrictMono s)
    (hs_roots : ∀ k, f.IsRoot (s k)) :
    ∀ k : Fin (n + 1), g.eval (s k) * (-1) ^ (n - k.val) < 0 :=
  eval_mul_neg_one_pow_neg_of_derivative_mul_neg hf_pos hf_deg
    (fun t ht ↦ by simpa [ht.eq_zero] using hW t) s hs_mono hs_roots

/-- A positive-leading polynomial of degree `n + 2` has a root below `s₀`
when its signed value there is negative. -/
lemma exists_root_lt_of_posLeadingCoeff_eval_mul_negOnePow_neg {n : ℕ} {g : ℝ[X]}
    (hg_pos : HasPosLeadingCoeff g) (hg_deg : g.natDegree = n + 2)
    (s0 : ℝ) (hsign : g.eval s0 * (-1 : ℝ) ^ n < 0) :
    ∃ x, x < s0 ∧ g.IsRoot x :=
  (exists_root_lt_of_eval_mul_neg_one_pow_neg hg_pos hg_deg (by simpa [pow_succ] using hsign)).imp
    fun _ h ↦ ⟨h.2, h.1⟩

/-- A positive-leading polynomial with a negative value has a root above that
point. -/
lemma exists_root_gt_of_posLeadingCoeff_eval_neg {n : ℕ} {g : ℝ[X]}
    (hg_pos : HasPosLeadingCoeff g) (hg_deg : g.natDegree = n + 2)
    (s : ℝ) (hsign : g.eval s < 0) :
    ∃ x, s < x ∧ g.IsRoot x :=
  (exists_root_gt_of_eval_neg hg_pos (by lia) hsign).imp fun _ h ↦ ⟨h.2, h.1⟩

/-- Opposite negative-to-positive endpoint evaluations force a polynomial
root strictly between the endpoints. -/
lemma exists_root_between_of_eval_neg_pos {g : ℝ[X]}
    (a b : ℝ) (hab : a < b) (hga : g.eval a < 0) (hgb : 0 < g.eval b) :
    ∃ x, a < x ∧ x < b ∧ g.IsRoot x :=
  (exists_isRoot_Ioo_of_eval_mul_neg hab (mul_neg_of_neg_of_pos hga hgb)).imp
    fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩

/-- Opposite positive-to-negative endpoint evaluations force a polynomial
root strictly between the endpoints. -/
lemma exists_root_between_of_eval_pos_neg {g : ℝ[X]}
    (a b : ℝ) (hab : a < b) (hga : 0 < g.eval a) (hgb : g.eval b < 0) :
    ∃ x, a < x ∧ x < b ∧ g.IsRoot x :=
  (exists_isRoot_Ioo_of_eval_mul_neg hab (mul_neg_of_pos_of_neg hga hgb)).imp
    fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩

end RealRooted
