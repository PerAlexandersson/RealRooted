module

public import RealRooted.PositiveInverseAverage.Preservation
public import RealRooted.AllCombo
public import RealRooted.Basic.ProperPosition
import RealRooted.BalancedArrays.Closure
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.PFPolynomial
import RealRooted.NarayanaTransformation.Rising
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.SimpleRoots.NegativeRootSigns
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic

/-!
# The local interlacing edge of a finite positive inverse average

Let `A` be a normalized finite positive average with shifts in `[0,h]`, and let `S` be a
nonzero polynomial with nonpositive real roots whose gaps are at least `h`. We prove that

`A⁻¹ S ≼ A⁻¹ (X * S(X + h))`,

and in fact that every real pencil of these two polynomials is real-rooted. This is remaining
item 2 of issue #2681, following the pencil argument of issue #2416, comment 7304885167.

For strictly negative roots with gaps larger than `h`, the averages of a pencil at the roots
of `S` have alternating strict signs, so the pencil has a strict sign change before the first
averaging window, between each two consecutive windows and after the last one. Hence every
such pencil has simple real roots, and `A⁻¹ S`, `A⁻¹ (X * S(X + h))` have no common root.
The general case follows by moving the
roots apart, `S(t * X + (1 - t))` with `t → 1⁻`, and by closedness of all-pencil
real-rootedness under coefficientwise limits.

As consequences, the finite inverse-average transform gives the linear-factor edges
`T f ≼ T ((X + C r) * f)` for every PF polynomial `f` and every real `r`.
-/

public section

noncomputable section

open Polynomial Finset Filter Topology

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*} [Fintype ι]

/-! ### Coefficientwise convergence -/

section Convergence

variable {κ : Type*} {l : Filter κ}

private theorem tendsto_coeff_mul {p q : κ → ℝ[X]} {f g : ℝ[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k)))
    (hq : ∀ k, Tendsto (fun i => (q i).coeff k) l (𝓝 (g.coeff k))) (k : ℕ) :
    Tendsto (fun i => (p i * q i).coeff k) l (𝓝 ((f * g).coeff k)) := by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (hp x.1).mul (hq x.2)

private theorem tendsto_coeff_pow {p : κ → ℝ[X]} {f : ℝ[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (m k : ℕ) :
    Tendsto (fun i => (p i ^ m).coeff k) l (𝓝 ((f ^ m).coeff k)) := by
  induction m generalizing k with
  | zero => simpa only [pow_zero] using tendsto_const_nhds
  | succ m ih => simpa only [pow_succ] using tendsto_coeff_mul ih hp k

private theorem tendsto_coeff_comp_right (S : ℝ[X]) {p : κ → ℝ[X]} {f : ℝ[X]}
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (k : ℕ) :
    Tendsto (fun i => (S.comp (p i)).coeff k) l (𝓝 ((S.comp f).coeff k)) := by
  simp only [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff, coeff_C_mul]
  exact tendsto_finsetSum _ fun m _ => (tendsto_coeff_pow hp m k).const_mul _

private theorem tendsto_coeff_affine (M : ℝ[X]) {a b : κ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (k : ℕ) :
    Tendsto (fun i => (C (a i) * M + C (b i)).coeff k) l (𝓝 ((C a₀ * M + C b₀).coeff k)) := by
  simp only [coeff_add, coeff_C_mul, coeff_C]
  refine (ha.mul_const _).add ?_
  split_ifs
  · exact hb
  · exact tendsto_const_nhds

private theorem tendsto_coeff_linearMap (L : ℝ[X] →ₗ[ℝ] ℝ[X]) {p : κ → ℝ[X]} {f : ℝ[X]}
    {N : ℕ} (hdeg : ∀ i, (p i).natDegree ≤ N) (hfdeg : f.natDegree ≤ N)
    (hp : ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (f.coeff k))) (k : ℕ) :
    Tendsto (fun i => (L (p i)).coeff k) l (𝓝 ((L f).coeff k)) := by
  have hsum (g : ℝ[X]) (hg : g.natDegree ≤ N) :
      (L g).coeff k = ∑ m ∈ range (N + 1), g.coeff m * (L (X ^ m)).coeff k := by
    conv_lhs => rw [as_sum_range' g (N + 1) (Nat.lt_succ_of_le hg)]
    simp only [map_sum, finsetSum_coeff, ← smul_X_eq_monomial, map_smul,
      AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul]
  simp only [hsum _ (hdeg _), hsum f hfdeg]
  exact tendsto_finsetSum _ fun m _ => (hp m).mul_const _

end Convergence

/-! ### Signs at the shifted roots -/

private theorem eval_eq_prod_of_roots {S : ℝ[X]} {n : ℕ} (hdeg : S.natDegree = n)
    (r : Fin n → ℝ) (hr : univ.val.map r = S.roots) (y : ℝ) :
    S.eval y = S.leadingCoeff * ∏ j, (y - r j) := by
  have hcard : S.roots.card = S.natDegree := by rw [← hr, hdeg]; simp
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [eval_mul, eval_C, eval_multiset_prod, ← hr, Multiset.map_map, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]

private theorem le_of_gap {n : ℕ} {h : ℝ} (hh : 0 < h) {r : Fin n → ℝ}
    (hgap : ∀ i j, i < j → r i + h < r j) {i j : Fin n} (hij : i ≤ j) : r i ≤ r j := by
  rcases hij.lt_or_eq with hlt | rfl
  · linarith [hgap i j hlt]
  · exact le_rfl

/-- Consecutive shifted roots see opposite signs of `S`, since exactly one root of `S`
separates them. -/
private theorem eval_shift_mul_eval_shift_neg {S : ℝ[X]} {n : ℕ} {c h : ℝ} (hc : c ≠ 0)
    (hh : 0 < h) (r : Fin n → ℝ) (heval : ∀ y, S.eval y = c * ∏ j, (y - r j))
    (hgap : ∀ i j, i < j → r i + h < r j) (i k : Fin n) (hik : k.val = i.val + 1) :
    S.eval (r i + h) * S.eval (r k + h) < 0 := by
  have hik' : i < k := Fin.lt_def.mpr (by lia)
  rw [heval, heval, mul_mul_mul_comm, ← prod_mul_distrib, ← mul_prod_erase univ _ (mem_univ k)]
  refine mul_neg_of_pos_of_neg (mul_self_pos.mpr hc)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hgap i k hik']) (by linarith))
      (prod_pos fun j hj => ?_))
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hjk | hjk
  · have hji : j ≤ i := Fin.le_def.mpr (by have := Fin.lt_def.mp hjk; lia)
    have h1 := le_of_gap hh hgap hji
    have h2 := hgap i k hik'
    exact mul_pos (by linarith) (by linarith)
  · have hij : i < j := hik'.trans hjk
    exact mul_pos_of_neg_of_neg (by linarith [hgap i j hij]) (by linarith [hgap k j hjk])

/-- At the last shifted root, `S` has the sign of its leading coefficient. -/
private theorem mul_eval_shift_last_pos {S : ℝ[X]} {n : ℕ} {c h : ℝ} (hc : c ≠ 0)
    (hh : 0 < h) (r : Fin n → ℝ) (heval : ∀ y, S.eval y = c * ∏ j, (y - r j))
    (hgap : ∀ i j, i < j → r i + h < r j) (i : Fin n) (hlast : n ≤ i.val + 1) :
    0 < c * S.eval (r i + h) := by
  rw [heval, ← mul_assoc]
  refine mul_pos (mul_self_pos.mpr hc) (prod_pos fun j _ => ?_)
  have hji : j ≤ i := Fin.le_def.mpr (by have := j.isLt; lia)
  linarith [le_of_gap hh hgap hji]

/-- A nonzero positive average has a sample at which the averaged function has its sign. -/
private theorem exists_mul_pos_of_sum_eq {w t : ι → ℝ} {f : ℝ → ℝ} {v : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i * f (t i) = v) (hv : v ≠ 0) :
    ∃ i, 0 < f (t i) * v := by
  by_contra! hneg
  have hle : ∑ i, w i * (f (t i) * v) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hneg i)
  have heq : ∑ i, w i * (f (t i) * v) = v * v := by
    simp_rw [← mul_assoc]
    rw [← sum_mul, hsum]
  exact (mul_self_pos.mpr hv).not_ge (heq ▸ hle)

private theorem mul_neg_of_signs {x y u v : ℝ} (hxu : 0 < x * u) (hyv : 0 < y * v)
    (huv : u * v < 0) : x * y < 0 := by
  have hpos : 0 < x * y * (u * v) := by
    have := mul_pos hxu hyv
    linarith [show x * u * (y * v) = x * y * (u * v) by ring]
  exact neg_of_mul_pos_left hpos huv.le

private theorem mul_pos_of_signs {x u v : ℝ} (hxu : 0 < x * u) (huv : 0 < u * v) :
    0 < x * v := by
  have hpos : 0 < x * v * (u * u) := by
    have := mul_pos hxu huv
    linarith [show x * u * (u * v) = x * v * (u * u) by ring]
  exact pos_of_mul_pos_left hpos (mul_self_nonneg u)

private theorem neg_one_pow_mul_prod_pos : ∀ {m : ℕ} (g : Fin m → ℝ), (∀ j, g j < 0) →
    0 < (-1) ^ m * ∏ j, g j
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    rw [Fin.prod_univ_succ, pow_succ]
    have := neg_one_pow_mul_prod_pos (fun j => g j.succ) fun j => hg _
    have e : (-1 : ℝ) ^ m * -1 * (g 0 * ∏ j : Fin m, g j.succ) =
        ((-1) ^ m * ∏ j : Fin m, g j.succ) * -g 0 := by ring
    rw [e]
    exact mul_pos this (neg_pos.mpr (hg 0))

/-- At the first shifted root, `S` has the sign `(-1)^(n-1)` relative to its leading
coefficient. -/
private theorem mul_eval_shift_first_pos {S : ℝ[X]} {m : ℕ} {c h : ℝ} (hc : c ≠ 0)
    (hh : 0 < h) (r : Fin (m + 1) → ℝ) (heval : ∀ y, S.eval y = c * ∏ j, (y - r j))
    (hgap : ∀ i j, i < j → r i + h < r j) :
    0 < (-1) ^ m * (c * S.eval (r 0 + h)) := by
  rw [heval, Fin.prod_univ_succ]
  have hneg := neg_one_pow_mul_prod_pos (fun j : Fin m => r 0 + h - r j.succ) fun j => by
    linarith [hgap 0 j.succ (Fin.succ_pos j)]
  have e : (-1 : ℝ) ^ m * (c * (c * ((r 0 + h - r 0) * ∏ j : Fin m, (r 0 + h - r j.succ)))) =
      c * c * h * ((-1) ^ m * ∏ j : Fin m, (r 0 + h - r j.succ)) := by ring
  rw [e]
  exact mul_pos (mul_pos (mul_self_pos.mpr hc) hh) hneg

/-! ### The strict local edge -/

private theorem natDegree_shift_mul_eq {S : ℝ[X]} (hS : S ≠ 0) (h : ℝ) :
    (X * S.comp (X + C h)).natDegree = S.natDegree + 1 := by
  have hcomp : S.comp (X + C h) ≠ 0 := fun h0 => by
    have := congrArg natDegree h0
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_zero] at this
    exact hS (by
      rw [eq_C_of_natDegree_eq_zero this]
      have := congrArg (eval 0) h0
      simp only [eval_comp, eval_add, eval_X, eval_C, zero_add, eval_zero] at this
      rw [eq_C_of_natDegree_eq_zero ‹S.natDegree = 0›] at this
      simpa using this)
  rw [natDegree_mul X_ne_zero hcomp, natDegree_X, natDegree_comp, natDegree_X_add_C, mul_one,
    add_comm]

private theorem leadingCoeff_shift_mul (S : ℝ[X]) (h : ℝ) :
    (X * S.comp (X + C h)).leadingCoeff = S.leadingCoeff := by
  rw [leadingCoeff_mul, leadingCoeff_X, one_mul,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    leadingCoeff_X_add_C, one_pow, mul_one]

/-- The strict pencil argument: for strictly separated negative roots, every pencil with a
nonzero `p`-component has `n + 1` simple real roots, found between alternating sample points. -/
private theorem pencil_splits_nodup_of_strict {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]} {n : ℕ}
    (hS : S ≠ 0) (hdeg : S.natDegree = n) (r : Fin n → ℝ) (hr : univ.val.map r = S.roots)
    (hneg : ∀ i, r i < 0) (hgap : ∀ i j, i < j → r i + h < r j) (α : ℝ) {β : ℝ}
    (hβ : β ≠ 0) :
    let Q := C α * inverse w s hsum S + C β * inverse w s hsum (X * S.comp (X + C h))
    Q.natDegree = n + 1 ∧ Q.Splits ∧ Q.roots.Nodup := by
  classical
  intro Q
  set c := S.leadingCoeff with hc_def
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hS
  have heval := eval_eq_prod_of_roots hdeg r hr
  have hroot : ∀ i, S.eval (r i) = 0 := fun i => by
    rw [heval, prod_eq_zero (mem_univ i) (sub_self _), mul_zero]
  set U := X * S.comp (X + C h) with hU_def
  have hUeval : ∀ y, U.eval y = y * S.eval (y + h) := fun y => by
    simp only [U, eval_mul, eval_X, eval_comp, eval_add, eval_C]
  set q := inverse w s hsum S with hq_def
  set p := inverse w s hsum U with hp_def
  have hqdeg : q.natDegree = n := (natDegree_inverse w s hsum S).trans hdeg
  have hpdeg : p.natDegree = n + 1 := by
    rw [natDegree_inverse, natDegree_shift_mul_eq hS, hdeg]
  have hplc : p.leadingCoeff = c := by rw [leadingCoeff_inverse, leadingCoeff_shift_mul]
  have hQ_def : Q = C α * q + C β * p := rfl
  have hlow : (C α * q).natDegree < (C β * p).natDegree := by
    rw [natDegree_C_mul hβ, hpdeg]
    exact (natDegree_C_mul_le _ _).trans_lt (by lia)
  have hQdeg : Q.natDegree = n + 1 := by
    rw [hQ_def, natDegree_add_eq_right_of_natDegree_lt hlow, natDegree_C_mul hβ, hpdeg]
  have hQlc : Q.leadingCoeff = β * c := by
    rw [hQ_def, leadingCoeff_add_of_degree_lt (degree_lt_degree hlow), leadingCoeff_mul,
      leadingCoeff_C, hplc]
  have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by lia)
  have havg : average w s Q = C α * S + C β * U := by
    rw [hQ_def, map_add, linearMap_C_mul, linearMap_C_mul, average_inverse, average_inverse]
  set v : Fin n → ℝ := fun i => β * (r i * S.eval (r i + h)) with hv_def
  have hvsum : ∀ i, ∑ j, w j * Q.eval (r i - s j) = v i := fun i => by
    rw [← eval_average, havg]
    simp only [eval_add, eval_mul, eval_C, hroot, hUeval, mul_zero, zero_add, v]
  have hS_ne : ∀ i, S.eval (r i + h) ≠ 0 := fun i => by
    rw [heval]
    refine mul_ne_zero hc (prod_ne_zero_iff.mpr fun j _ => ?_)
    rcases le_or_gt j i with hji | hij
    · linarith [le_of_gap hh hgap hji]
    · linarith [hgap i j hij]
  have hv0 : ∀ i, v i ≠ 0 := fun i => mul_ne_zero hβ (mul_ne_zero (hneg i).ne (hS_ne i))
  choose jsel hjsel using fun i => exists_mul_pos_of_sum_eq (f := fun y => Q.eval y)
    (t := fun j => r i - s j) hw (hvsum i) (hv0 i)
  set b : Fin n → ℝ := fun i => r i - s (jsel i) with hb_def
  have hb_le : ∀ i, b i ≤ r i := fun i => sub_le_self _ (hs (jsel i)).1
  have hb_ge : ∀ i, r i - h ≤ b i := fun i => sub_le_sub_left (hs (jsel i)).2 _
  obtain ⟨B, hBpos, hB0⟩ : ∃ B, 0 < Q.eval B * (β * c) ∧ 0 ≤ B := by
    have hlim := tendsto_atTop_of_leadingCoeff_nonneg (P := C (β * c) * Q)
      (by
        rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hβ hc)) hQ0),
          natDegree_C_mul (mul_ne_zero hβ hc), hQdeg]
        exact_mod_cast Nat.succ_pos n)
      (by rw [leadingCoeff_mul, leadingCoeff_C, hQlc]; exact mul_self_nonneg _)
    obtain ⟨B, hB, hB0⟩ := ((hlim.eventually_gt_atTop 0).and (eventually_ge_atTop 0)).exists
    exact ⟨B, by simpa only [eval_mul, eval_C, mul_comm] using hB, hB0⟩
  set x : Fin (n + 1) → ℝ := fun k => if hk : k.val < n then b ⟨k.val, hk⟩ else B with hx_def
  have hxc : ∀ i : Fin n, x i.castSucc = b i := fun i => by
    simp [x]
  have hxs_in : ∀ i : Fin n, ∀ hi : i.val + 1 < n, x i.succ = b ⟨i.val + 1, hi⟩ :=
    fun i hi => by simp [x, hi]
  have hxs_out : ∀ i : Fin n, ¬ i.val + 1 < n → x i.succ = B :=
    fun i hi => by simp [x, hi]
  have hxmono : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    rw [hxc]
    by_cases hi : i.val + 1 < n
    · rw [hxs_in i hi]
      have := hgap i ⟨i.val + 1, hi⟩ (Fin.lt_def.mpr (by simp))
      linarith [hb_le i, hb_ge ⟨i.val + 1, hi⟩]
    · rw [hxs_out i hi]
      linarith [hb_le i, hneg i]
  have hsign : ∀ i : Fin n, Q.eval (x i.castSucc) * Q.eval (x i.succ) < 0 := by
    intro i
    rw [hxc]
    by_cases hi : i.val + 1 < n
    · rw [hxs_in i hi]
      refine mul_neg_of_signs (hjsel i) (hjsel ⟨i.val + 1, hi⟩) ?_
      have hSS := eval_shift_mul_eval_shift_neg hc hh r heval hgap i ⟨i.val + 1, hi⟩ rfl
      have hrr : 0 < r i * r ⟨i.val + 1, hi⟩ :=
        mul_pos_of_neg_of_neg (hneg _) (hneg _)
      have hββ : 0 < β * β := mul_self_pos.mpr hβ
      simp only [v]
      have : β * (r i * S.eval (r i + h)) *
          (β * (r ⟨i.val + 1, hi⟩ * S.eval (r ⟨i.val + 1, hi⟩ + h))) =
          (β * β) * (r i * r ⟨i.val + 1, hi⟩) *
            (S.eval (r i + h) * S.eval (r ⟨i.val + 1, hi⟩ + h)) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_pos hββ hrr) hSS
    · rw [hxs_out i hi]
      refine mul_neg_of_signs (hjsel i) hBpos ?_
      have hlast := mul_eval_shift_last_pos hc hh r heval hgap i (by lia)
      have : v i * (β * c) = (β * β) * (r i * (c * S.eval (r i + h))) := by
        simp only [v]
        ring
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hβ) (mul_neg_of_neg_of_pos (hneg i) hlast)
  have hx0 : 0 < Q.eval (x 0) * (β * c * (-1) ^ n) := by
    by_cases hn : n = 0
    · have : x 0 = B := by simp [x, hn]
      rw [this, hn, pow_zero, mul_one]
      exact hBpos
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have : x 0 = b 0 := by simp [x]
      rw [this]
      refine mul_pos_of_signs (hjsel 0) ?_
      have hfirst := mul_eval_shift_first_pos hc hh r heval hgap
      have e : v 0 * (β * c * (-1) ^ (m + 1)) =
          (β * β) * (-r 0) * ((-1) ^ m * (c * S.eval (r 0 + h))) := by
        simp only [v]
        ring
      rw [e]
      exact mul_pos (mul_pos (mul_self_pos.mpr hβ) (neg_pos.mpr (hneg 0))) hfirst
  obtain ⟨A, hA, hAsign⟩ := exists_neg_eval_sign_of_leadingCoeff (P := C (β * c) * Q)
    (by rw [leadingCoeff_mul, leadingCoeff_C, hQlc]; exact mul_self_pos.mpr (mul_ne_zero hβ hc))
    (x 0)
  rw [natDegree_C_mul (mul_ne_zero hβ hc), hQdeg, eval_mul, eval_C] at hAsign
  set x' : Fin (n + 2) → ℝ := Fin.cons A x with hx'_def
  have hx'mono : StrictMono x' := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [x', Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using hA
    · simpa only [x', ← Fin.succ_castSucc, Fin.cons_succ] using
        hxmono (Fin.castSucc_lt_succ (i := j))
  have hsign' : ∀ i : Fin (n + 1), Q.eval (x' i.castSucc) * Q.eval (x' i.succ) < 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [x', Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      refine mul_neg_of_signs (u := β * c * (-1) ^ (n + 1)) (by linarith [hAsign]) hx0 ?_
      have e : β * c * (-1) ^ (n + 1) * (β * c * (-1) ^ n) =
          -((β * c) * (β * c) * ((-1) ^ n * (-1) ^ n)) := by ring
      rw [e, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, neg_neg_iff_pos]
      exact mul_self_pos.mpr (mul_ne_zero hβ hc)
    · simpa only [x', ← Fin.succ_castSucc, Fin.cons_succ] using hsign j
  obtain ⟨hQd, hQs, hQnd, -⟩ :=
    splits_nodup_roots_of_strict_sign_changes hQ0 hQdeg.le x' hx'mono hsign'
  exact ⟨hQd, hQs, hQnd⟩

private theorem eval_derivative_ne_zero_of_nodup {P : ℝ[X]} (hP : P ≠ 0) (hnd : P.roots.Nodup)
    {x : ℝ} (hx : P.IsRoot x) : P.derivative.eval x ≠ 0 := fun hd => by
  classical
  have h1 := (one_lt_rootMultiplicity_iff_isRoot hP).mpr ⟨hx, hd⟩
  have h2 := Multiset.nodup_iff_count_le_one.mp hnd x
  rw [count_roots] at h2
  lia

/-- **Strict local edge.** If the roots of `S` are negative and their gaps exceed `h`, then
every real pencil of `A⁻¹ S` and `A⁻¹ (X * S(X + h))` is real-rooted. -/
theorem allComboRealRooted_inverse_shift_of_strict {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]} {n : ℕ}
    (hS : S ≠ 0) (hdeg : S.natDegree = n) (r : Fin n → ℝ) (hr : univ.val.map r = S.roots)
    (hneg : ∀ i, r i < 0) (hgap : ∀ i j, i < j → r i + h < r j) :
    AllComboRealRooted (inverse w s hsum S) (inverse w s hsum (X * S.comp (X + C h))) := by
  intro α β
  by_cases hβ : β = 0
  · simpa only [hβ, C_0, zero_mul, add_zero] using (inverse_roots hw hsum hs hS hdeg r hr
      (fun i j hij => le_of_gap hh hgap hij) (fun i j hij => by linarith [hgap i j hij])).1.C_mul α
  · exact (pencil_splits_nodup_of_strict hw hsum hs hh hS hdeg r hr hneg hgap α hβ).2.1

/-- **Genuine strictness of the local edge.** If the roots of `S` are negative and their gaps
exceed `h`, then `A⁻¹ S` and `A⁻¹ (X * S(X + h))` have no common real root: a common root
would be a double root of a suitable pencil. -/
theorem no_common_root_inverse_shift_of_strict {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]} {n : ℕ}
    (hS : S ≠ 0) (hdeg : S.natDegree = n) (r : Fin n → ℝ) (hr : univ.val.map r = S.roots)
    (hneg : ∀ i, r i < 0) (hgap : ∀ i j, i < j → r i + h < r j) (x : ℝ) :
    ¬ ((inverse w s hsum S).IsRoot x ∧
      (inverse w s hsum (X * S.comp (X + C h))).IsRoot x) := by
  rintro ⟨hqx, hpx⟩
  obtain ⟨hQd, -, hQnd⟩ := pencil_splits_nodup_of_strict hw hsum hs hh hS hdeg r hr hneg hgap
    (-(inverse w s hsum (X * S.comp (X + C h))).derivative.eval x /
      (inverse w s hsum S).derivative.eval x) one_ne_zero
  set q := inverse w s hsum S
  set p := inverse w s hsum (X * S.comp (X + C h))
  have hq0 : q ≠ 0 := by simpa only [map_zero] using (inverse w s hsum).injective.ne hS
  have hqnd : q.roots.Nodup := (inverse_roots_of_separated hw hsum hs hS hdeg r
    (fun i => (mem_roots hS).mp (hr ▸ Multiset.mem_map_of_mem r (mem_univ_val i)))
    (fun i j hij => by linarith [hgap i j hij])).2.1
  have hq' := eval_derivative_ne_zero_of_nodup hq0 hqnd hqx
  refine eval_derivative_ne_zero_of_nodup (x := x) (ne_zero_of_natDegree_gt (n := 0) (by lia))
    hQnd ?_ ?_
  · simp only [IsRoot.def, eval_add, eval_mul, eval_C, hqx.eq_zero, hpx.eq_zero, mul_zero,
      add_zero]
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add,
      eval_mul, eval_C, one_mul]
    field_simp
    ring

/-! ### The weak local edge by approximation -/

/-- **Local edge, all pencils.** Let `S` be nonzero with nonpositive roots `r` whose gaps are
at least `h`. Every real pencil of `A⁻¹ S` and `A⁻¹ (X * S(X + h))` is real-rooted. Equal gaps
and a root at zero are allowed; the proof moves the roots apart and passes to the limit. -/
theorem allComboRealRooted_inverse_shift {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]} {n : ℕ}
    (hS : S ≠ 0) (hdeg : S.natDegree = n) (r : Fin n → ℝ) (hr : univ.val.map r = S.roots)
    (hnonpos : ∀ i, r i ≤ 0) (hgap : ∀ i j, i < j → r i + h ≤ r j) :
    AllComboRealRooted (inverse w s hsum S) (inverse w s hsum (X * S.comp (X + C h))) := by
  classical
  let L : ℝ → ℝ[X] := fun t => C t * X + C (1 - t)
  let L' : ℝ → ℝ[X] := fun t => C t * (X + C h) + C (1 - t)
  have hLdeg : ∀ t, (L t).natDegree ≤ 1 := fun t =>
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).le.trans (Nat.zero_le 1)))
  have hL'deg : ∀ t, (L' t).natDegree ≤ 1 := fun t =>
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_X_add_C h).le) ((natDegree_C _).le.trans (Nat.zero_le 1)))
  have hSdeg : ∀ t, (S.comp (L t)).natDegree ≤ n := fun t =>
    natDegree_comp_le.trans (by nlinarith [hLdeg t, Nat.zero_le (L t).natDegree])
  have hUdeg : ∀ t, (X * S.comp (L' t)).natDegree ≤ n + 1 := fun t =>
    natDegree_mul_le.trans (by
      have := natDegree_comp_le (p := S) (q := L' t)
      have := hL'deg t
      rw [natDegree_X]
      nlinarith)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), AllComboRealRooted (inverse w s hsum (S.comp (L t)))
      (inverse w s hsum (X * S.comp (L' t))) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hL1 : (L t).natDegree = 1 := natDegree_linear ht0
    have hcomp : S.comp (L' t) = (S.comp (L t)).comp (X + C h) := by
      rw [comp_assoc]
      congr 1
      simp only [L, L', add_comp, mul_comp, C_comp, X_comp]
    have hStne : S.comp (L t) ≠ 0 := by
      intro h0
      have := congrArg leadingCoeff h0
      rw [leadingCoeff_comp (by rw [hL1]; exact one_ne_zero), leadingCoeff_zero] at this
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hS)
        (pow_ne_zero _ (by
          change (C t * X + C (1 - t)).leadingCoeff ≠ 0
          rw [leadingCoeff_linear ht0]
          exact ht0)) this
    rw [hcomp]
    refine allComboRealRooted_inverse_shift_of_strict hw hsum hs hh hStne
      (by rw [natDegree_comp, hL1, mul_one, hdeg]) (fun i => t⁻¹ * (r i - (1 - t))) ?_
      (fun i => mul_neg_of_pos_of_neg (inv_pos.mpr ht.1) (by linarith [hnonpos i, ht.2]))
      (fun i j hij => ?_)
    · rw [roots_comp_C_mul_X_add_C S t (1 - t) (IsUnit.mk0 t ht0), ← hr, Multiset.map_map]
      simp only [Function.comp_def, Ring.inverse_eq_inv']
    · have hgt : h * t < r j - r i := by nlinarith [hgap i j hij, ht.2]
      have key : t⁻¹ * (r j - (1 - t)) - t⁻¹ * (r i - (1 - t)) = (r j - r i) / t := by
        field_simp
        ring
      have : h < (r j - r i) / t := (lt_div_iff₀ ht.1).mpr hgt
      linarith
  have ht1 : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht0 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub ht1
    simpa only [sub_self] using this
  have hLlim := tendsto_coeff_affine X ht1 ht0
  have hL'lim := tendsto_coeff_affine (X + C h) ht1 ht0
  simp only [C_1, one_mul, C_0, add_zero] at hLlim hL'lim
  have hSlim : ∀ k, Tendsto (fun t => (S.comp (L t)).coeff k) (𝓝[<] (1 : ℝ))
      (𝓝 (S.coeff k)) := fun k => by
    simpa only [comp_X] using tendsto_coeff_comp_right S hLlim k
  have hUlim : ∀ k, Tendsto (fun t => (X * S.comp (L' t)).coeff k) (𝓝[<] (1 : ℝ))
      (𝓝 ((X * S.comp (X + C h)).coeff k)) :=
    tendsto_coeff_mul (fun _ => tendsto_const_nhds) (tendsto_coeff_comp_right S hL'lim)
  refine BalancedArrays.allComboRealRooted_of_tendsto_coeff (N := n + 1)
    (p := fun t => inverse w s hsum (S.comp (L t)))
    (q := fun t => inverse w s hsum (X * S.comp (L' t)))
    (fun t => by rw [natDegree_inverse]; exact (hSdeg t).trans (Nat.le_succ n))
    (fun t => by rw [natDegree_inverse]; exact hUdeg t)
    (tendsto_coeff_linearMap (inverse w s hsum).toLinearMap (N := n + 1)
      (fun t => (hSdeg t).trans (Nat.le_succ n)) (by lia) hSlim)
    (tendsto_coeff_linearMap (inverse w s hsum).toLinearMap (N := n + 1) hUdeg
      (by rw [natDegree_shift_mul_eq hS, hdeg]) hUlim) hev

private theorem exists_ordered_roots_of_mesh {p : ℝ[X]} {h : ℝ}
    (hp : p.MeshGE h) (hh : 0 < h) :
    ∃ r : Fin p.natDegree → ℝ, StrictMono r ∧ univ.val.map r = p.roots ∧
      ∀ i j, i < j → r i + h ≤ r j := by
  classical
  have hnd := hp.roots_nodup hh
  have hcard : p.roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, splits_iff_card_roots.mp hp.1]
  have hmem := fun k => Multiset.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard k)
  refine ⟨p.roots.toFinset.orderEmbOfFin hcard, OrderEmbedding.strictMono _, ?_, fun i j hij => ?_⟩
  · have := congrArg Finset.val (Finset.map_orderEmbOfFin_univ p.roots.toFinset hcard)
    rwa [Finset.map_val, Multiset.toFinset_val, hnd.dedup] at this
  · have hlt := OrderEmbedding.strictMono (p.roots.toFinset.orderEmbOfFin hcard) hij
    have hdist := ((Polynomial.MeshGE.iff_roots_nodup_pairwise_gap hh).mp hp).2.2 _ (hmem i) _
      (hmem j) hlt.ne
    rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)] at hdist
    linarith

/-- Every real pencil of the local edge is real-rooted for a mesh-`h` PF input. -/
theorem allComboRealRooted_inverse_shift_of_pf {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]}
    (hS : IsPFPolynomial S) (hmesh : S.MeshGE h) :
    AllComboRealRooted (inverse w s hsum S) (inverse w s hsum (X * S.comp (X + C h))) := by
  by_cases hS0 : S = 0
  · intro α β
    simpa only [hS0, zero_comp, mul_zero, map_zero, add_zero] using Splits.zero
  obtain ⟨r, -, hr, hgap⟩ := exists_ordered_roots_of_mesh hmesh hh
  exact allComboRealRooted_inverse_shift hw hsum hs hh hS0 rfl r hr
    (fun i => hS.roots_nonpos _ (hr ▸ Multiset.mem_map_of_mem r (mem_univ_val i))) hgap

/-- **The local edge** `A⁻¹ S ≼ A⁻¹ (X * S(X + h))` for every nonzero mesh-`h` PF input `S`
(item 2 of the remaining list in issue #2681). -/
theorem strictInterl_inverse_shift {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]}
    (hS : IsPFPolynomial S) (hmesh : S.MeshGE h) (hS0 : S ≠ 0) :
    StrictInterl (inverse w s hsum S) (inverse w s hsum (X * S.comp (X + C h))) := by
  have hall := allComboRealRooted_inverse_shift_of_pf hw hsum hs hh hS hmesh
  have hdeg : (inverse w s hsum (X * S.comp (X + C h))).natDegree =
      (inverse w s hsum S).natDegree + 1 := by
    rw [natDegree_inverse, natDegree_inverse, natDegree_shift_mul_eq hS0]
  have hq0 : inverse w s hsum S ≠ 0 := by
    simpa only [map_zero] using (inverse w s hsum).injective.ne hS0
  have hp0 : inverse w s hsum (X * S.comp (X + C h)) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by lia)
  refine (strictInterl_of_allComboRealRooted hq0 hall.left_splits hp0 hall.right_splits hall
    (Or.inl hdeg.symm)).resolve_right fun hpq => ?_
  have := hpq.natDegree_le
  lia

/-- The zero-aware local edge `A⁻¹ S ≼ A⁻¹ (X * S(X + h))` for every mesh-`h` PF input. -/
theorem interl_inverse_shift {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {S : ℝ[X]}
    (hS : IsPFPolynomial S) (hmesh : S.MeshGE h) :
    Interl (inverse w s hsum S) (inverse w s hsum (X * S.comp (X + C h))) := by
  by_cases hS0 : S = 0
  · exact Or.inl (by rw [hS0, map_zero])
  · exact Or.inr (Or.inr (strictInterl_inverse_shift hw hsum hs hh hS hmesh hS0))

/-! ### Linear-factor edges of the transform -/

/-- The transform of a linear-factor multiple is a pencil of the local edge. -/
theorem transform_X_add_C_mul (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h r : ℝ) (f : ℝ[X]) :
    transform w s hsum h ((X + C r) * f) =
      inverse w s hsum (X * (basisTransform (risingFactorialPolynomial h) f).comp (X + C h)) +
        C r * transform w s hsum h f := by
  change inverse w s hsum (basisTransform (risingFactorialPolynomial h) ((X + C r) * f)) =
    _ + C r * inverse w s hsum (basisTransform (risingFactorialPolynomial h) f)
  rw [basisTransform_risingFactorial_mul_X_add_C, map_add]
  exact congrArg _ (linearMap_C_mul (inverse w s hsum).toLinearMap r _)

/-- **Linear-factor edges.** For every nonzero PF polynomial `f` and every real `r`,
`T f ≼ T ((X + C r) * f)`, through the local edge of `S = G_h f`. -/
theorem strictInterl_transform_X_add_C_mul {w s : ι → ℝ} {h : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) (hh : 0 < h) {f : ℝ[X]}
    (hf : IsPFPolynomial f) (hf0 : f ≠ 0) (r : ℝ) :
    StrictInterl (transform w s hsum h f) (transform w s hsum h ((X + C r) * f)) := by
  set S := basisTransform (risingFactorialPolynomial h) f
  set q := transform w s hsum h f
  set p := inverse w s hsum (X * S.comp (X + C h))
  have hall : AllComboRealRooted q p :=
    allComboRealRooted_inverse_shift_of_pf hw hsum hs hh
      (generalizedRisingFactorialPreservesPF hh hf) (meshGE_risingFactorialTransform hh hf)
  have hall' : AllComboRealRooted q (p + C r * q) := fun α β => by
    have heq : C α * q + C β * (p + C r * q) = C (α + β * r) * q + C β * p := by
      rw [C_add, C_mul]
      ring
    rw [heq]
    exact hall _ _
  have hS0 : S ≠ 0 := basisTransform_ne_zero (natDegree_risingFactorialPolynomial h)
    (fun n => (monic_risingFactorialPolynomial h n).ne_zero) hf0
  have hqdeg : q.natDegree = f.natDegree := natDegree_transform w s hsum h f
  have hpdeg : (p + C r * q).natDegree = f.natDegree + 1 := by
    rw [← transform_X_add_C_mul, natDegree_transform, natDegree_mul (X_add_C_ne_zero r) hf0,
      natDegree_X_add_C, add_comm]
  have hq0 : q ≠ 0 := transform_ne_zero w s hsum h hf0
  have hp0 : p + C r * q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by lia)
  rw [transform_X_add_C_mul]
  refine (strictInterl_of_allComboRealRooted hq0 hall'.left_splits hp0 hall'.right_splits hall'
    (Or.inl (by rw [hqdeg, hpdeg]))).resolve_right fun hpq => ?_
  have := hpq.natDegree_le
  lia

end RealRooted.PositiveInverseAverage
