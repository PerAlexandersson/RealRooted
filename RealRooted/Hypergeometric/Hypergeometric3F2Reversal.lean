module

public import RealRooted.Hypergeometric.Hypergeometric3F2
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Interlacing.Reversal
import RealRooted.SimpleRoots.Transforms
import RealRooted.Linear

/-!
# Reversal of the hypergeometric differential recurrence

Reflection at the row degree converts the Euler derivative `θ` into `m - θ`.
This gives the native A318107 recurrence from the double-step Pochhammer
specialization `(a,b) = (1,1)`, as in the short proof and its referee report.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.Hypergeometric

private lemma degree_theta {f : ℝ[X]} {m : ℕ} (hf : f.natDegree ≤ m) :
    (X * f.derivative).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt (hf.trans_lt hk), mul_zero]

private lemma reflect_theta {f : ℝ[X]} {m : ℕ} (hf : f.natDegree ≤ m) :
    reflect m (X * f.derivative) = C (m : ℝ) * reflect m f -
      X * (reflect m f).derivative := by
  ext k
  rw [coeff_reflect, coeff_X_mul_derivative, coeff_sub, coeff_C_mul,
    coeff_X_mul_derivative, coeff_reflect]
  by_cases hk : k ≤ m
  · rw [revAt_le hk, Nat.cast_sub hk]
    ring
  · rw [revAt_eq_self_of_lt (by lia : m < k),
      coeff_eq_zero_of_natDegree_lt (by lia : f.natDegree < k)]
    ring

/-- The reflected differential update, with reflection at the actual row degrees. -/
theorem reflect_doublePochhammerStep (a b : ℝ) (n : ℕ) {f g : ℝ[X]}
    (hf : f.natDegree ≤ n + 1) (hg : g.natDegree ≤ n) :
    reflect (n + 2) (doublePochhammerStep a b n f g) =
      C (2 * doublePochhammerB a b n * ((n : ℝ) + a + b) +
          4 * doublePochhammerB a b n * (n + 1)) * reflect (n + 1) f +
        C (doublePochhammerD a b n - doublePochhammerE a b n +
          doublePochhammerB a b n * (n + 1)) * (X * reflect (n + 1) f) -
        C (4 * doublePochhammerB a b n) * (X * (reflect (n + 1) f).derivative) -
        C (doublePochhammerB a b n) * (X ^ 2 * (reflect (n + 1) f).derivative) +
        C (doublePochhammerE a b n) * (X ^ 2 * reflect n g) := by
  have he : doublePochhammerStep a b n f g =
      C (doublePochhammerD a b n - doublePochhammerE a b n) * f +
        C (doublePochhammerB a b n) * (X * f.derivative) +
        C (2 * doublePochhammerB a b n * ((n : ℝ) + a + b)) * (X * f) +
        C (4 * doublePochhammerB a b n) * (X * (X * f.derivative)) +
        C (doublePochhammerE a b n) * g := by
    simp only [doublePochhammerStep, C_mul, map_ofNat]
    ring
  have hr (q : ℝ[X]) (hq : q.natDegree ≤ n + 1) :
      reflect (n + 2) q = reflect (n + 1) q * X := reflect_succ q hq
  have hx (q : ℝ[X]) (hq : q.natDegree ≤ n + 1) :
      reflect (n + 2) (X * q) = reflect (n + 1) q := by
    simpa only [pow_one] using reflect_X_pow_mul q 1 hq
  have hg' : reflect (n + 2) g = reflect n g * X ^ 2 := by
    rw [reflect_succ g (hg.trans (by lia : n ≤ n + 1)), reflect_succ g hg]
    ring
  rw [he]
  simp only [reflect_add, reflect_C_mul]
  rw [hr f hf, hr _ (degree_theta hf), hx f hf, hx _ (degree_theta hf), hg',
    reflect_theta hf]
  push_cast
  simp only [C_add, C_sub, C_mul]
  ring

/-- Reversing the rows preserves their negative, simple, strictly alternating roots. -/
theorem doublePochhammer_reverse_interlaces_and_isCoprime {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) (n : ℕ) :
    Interlaces (doublePochhammer a b n).reverse (doublePochhammer a b (n + 1)).reverse ∧
      IsCoprime (doublePochhammer a b n).reverse (doublePochhammer a b (n + 1)).reverse ∧
      HasSimpleRoots (doublePochhammer a b n).reverse ∧
      HasSimpleRoots (doublePochhammer a b (n + 1)).reverse := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have h := doublePochhammer_interlaces_and_isCoprime ha hab hba n
  have hn (j : ℕ) (x : ℝ) (hx : x ∈ (doublePochhammer a b j).roots) : x < 0 :=
    isRoot_doublePochhammer_neg ha₀ hb₀ j (isRoot_of_mem_roots hx)
  have hi := interlaces_reverse_of_roots_neg h.1 (hn (n + 1)) (hn n)
  have hs (j : ℕ) : (doublePochhammer a b j).Splits :=
    (doublePochhammer_interlaces_and_isCoprime ha hab hba j).1.2.1.2
  have hr (j : ℕ) : (doublePochhammer a b j).reverse.roots =
      (doublePochhammer a b j).roots.map Inv.inv := by
    apply roots_reverse_eq_map_inv (hs j)
    simp
  have hc : IsCoprime (doublePochhammer a b n).reverse
      (doublePochhammer a b (n + 1)).reverse := by
    apply isCoprime_of_no_common_real_root_of_isRealRooted hi.2.1.1 hi.2.1.2
    intro x hx hy
    have hx' := (mem_roots hi.2.1.1).2 hx
    have hy' := (mem_roots hi.1.1).2 hy
    rw [hr] at hx' hy'
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx'
    obtain ⟨s, hs', heq⟩ := Multiset.mem_map.mp hy'
    have heq' : s = r := inv_injective heq
    subst s
    exact h.2.1.not_isRoot_right (isRoot_of_mem_roots hr) (isRoot_of_mem_roots hs')
  exact ⟨hi, hc, h.2.2.1.reverse (hs n), h.2.2.2.reverse (hs (n + 1))⟩

end RealRooted.Hypergeometric
