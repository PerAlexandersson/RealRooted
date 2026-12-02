module

public import RealRooted.Favard.Recurrence
import RealRooted.Favard
public import RealRooted.SimpleRoots
import RealRooted.Linear
import RealRooted.MaWang.Strong
import RealRooted.Interlacing.DerivativeLagObstruction
import RealRooted.Wronskian.Forward
import RealRooted.Basic.AffineInterlacing
import Mathlib.Tactic

/-!
# Jacobi recurrence perturbations

We study the monic recurrence and its adjacent-row perturbations from
RealRooted issue #2682 and issue #2416, comment 7304897098 (unpublished proof).
Strictness is expressed by interlacing together with absence of common roots;
the library predicate `StrictInterl` alone allows shared roots.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.JacobiPerturbation

/-- The monic Jacobi-type rows with diagonal `a (n + l)` and subdiagonal
`b n (n + 2l - 1)`. -/
def row (a b l : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (a * l)
  | n + 2 => (X - C (a * (n + 1 + l))) * row a b l (n + 1) -
      C (b * (n + 1) * (n + 2 * l)) * row a b l n

/-- Perturbation by `c n` times the preceding Jacobi row. -/
def perturbation (a b l c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => row a b l (n + 1) + C (c * (n + 1)) * row a b l n

/-- The defining recurrence is already in the library's Favard form. -/
theorem row_satisfiesFavardRecurrence (a b l : ℝ) :
    SatisfiesFavardRecurrence (row a b l) (fun n => a * (n + l))
      (fun n => b * n * (n + 2 * l - 1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [row, Nat.cast_zero, zero_add]
  · intro n
    simp only [row, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 2 * l - 1 = n + 2 * l by ring]

private theorem subdiag_pos {b l : ℝ} (hb : 0 < b) (hl : 0 < l) (n : ℕ) :
    0 < b * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2 * l - 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  exact mul_pos (mul_pos hb (by positivity)) (by linarith)

/-- Every unperturbed row is monic of its index degree. -/
theorem row_isMonicOfDegree (a b l : ℝ) (n : ℕ) :
    (row a b l n).IsMonicOfDegree n :=
  (row_satisfiesFavardRecurrence a b l).isMonicOfDegree n

/-- Perturbation leaves the leading coefficient and degree unchanged. -/
theorem perturbation_isMonicOfDegree (a b l c : ℝ) (n : ℕ) :
    (perturbation a b l c n).IsMonicOfDegree n := by
  cases n with
  | zero => simpa only [perturbation, pow_zero] using isMonicOfDegree_X_pow ℝ 0
  | succ n =>
      apply (row_isMonicOfDegree a b l (n + 1)).add_right
      exact (natDegree_C_mul_le _ _).trans_lt
        (by rw [(row_isMonicOfDegree a b l n).natDegree_eq]; lia)

/-- The ordinary Jacobi rows interlace consecutively. -/
theorem row_strictInterl {a b l : ℝ} (hb : 0 < b) (hl : 0 < l) (n : ℕ) :
    StrictInterl (row a b l n) (row a b l (n + 1)) :=
  favardInterlacing (row_satisfiesFavardRecurrence a b l) (subdiag_pos hb hl) n

/-- Consecutive unperturbed rows have no common real root. -/
theorem row_noCommonRoot {a b l : ℝ} (hb : 0 < b) (hl : 0 < l) (n : ℕ)
    (r : ℝ) (hr : (row a b l n).IsRoot r) :
    ¬ (row a b l (n + 1)).IsRoot r :=
  noCommonRoot_succ_of_favard (row_satisfiesFavardRecurrence a b l)
    (subdiag_pos hb hl) n r hr

/-- The preceding Jacobi row never vanishes at a root of a perturbed row. -/
theorem perturbation_noCommonRoot_row {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (c : ℝ) (n : ℕ) (r : ℝ) (hr : (row a b l n).IsRoot r) :
    ¬ (perturbation a b l c (n + 1)).IsRoot r := by
  intro hs
  have hj := row_noCommonRoot hb hl n r hr
  apply hj
  simpa only [perturbation, IsRoot.def, eval_add, eval_mul, eval_C,
    hr.eq_zero, mul_zero, add_zero] using hs

/-- The preceding Jacobi row interlaces every perturbation, for every real `c`. -/
theorem row_strictInterl_perturbation {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (c : ℝ) (n : ℕ) :
    StrictInterl (row a b l n) (perturbation a b l c (n + 1)) := by
  have hm := perturbation_isMonicOfDegree a b l c (n + 1)
  have hpos := hasPosLeadingCoeff_of_monic hm.monic
  cases n with
  | zero =>
      rw [row]
      exact (interlaces_one_linear hm.natDegree_eq).toStrictInterl
  | succ n =>
      apply strictInterl_of_interlaces_eval_mul_neg_succ
        ((row_strictInterl hb hl n).toInterlaces (by
          simp only [(row_isMonicOfDegree a b l _).natDegree_eq]))
        (hasPosLeadingCoeff_of_monic (row_isMonicOfDegree a b l n).monic)
        hpos
      · simp only [hm.natDegree_eq, (row_isMonicOfDegree a b l _).natDegree_eq]
      · intro r hr
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hprev : (row a b l n).eval r ≠ 0 := by
          intro he
          exact row_noCommonRoot hb hl n r he hr
        have hβ : 0 < b * (n + 1) * (n + 2 * l) := by positivity
        simp only [perturbation, row, eval_add, eval_sub, eval_mul, eval_X, eval_C,
          hr.eq_zero, mul_zero, zero_sub, add_zero]
        nlinarith [sq_pos_of_ne_zero hprev]

/-- Every individual perturbed row has simple real roots, without conditions on `a,c`. -/
theorem perturbation_isSimpleRealRooted {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (c : ℝ) (n : ℕ) : IsSimpleRealRooted (perturbation a b l c n) := by
  cases n with
  | zero =>
      refine ⟨one_ne_zero, Splits.one, ?_⟩
      intro r hr
      simp only [perturbation, IsRoot.def, eval_one, one_ne_zero] at hr
  | succ n =>
      have hi := row_strictInterl_perturbation (a := a) hb hl c n
      exact ⟨hi.2.1.1, hi.2.1.2,
        (hi.hasSimpleRoots_of_no_common_root (fun r hr =>
          perturbation_noCommonRoot_row hb hl c n r hr.1 hr.2)).2⟩

/-- The lower endpoint in the sharp root bound for a positive perturbation. -/
def lowerBound (a b l c : ℝ) (m : ℕ) : ℝ :=
  a * (m + l) - c * (m + 1) - (b / c) * (m + 2 * l - 1)

/-- At a perturbed root the next row is an affine multiple of the preceding Jacobi row. -/
theorem perturbation_eval_succ {a b l c r : ℝ} (hc : c ≠ 0) (n : ℕ)
    (hr : (perturbation a b l c (n + 1)).IsRoot r) :
    (perturbation a b l c (n + 2)).eval r =
      -c * (n + 1) * (r - lowerBound a b l c (n + 1)) * (row a b l n).eval r := by
  have he := hr.eq_zero
  simp only [perturbation, eval_add, eval_mul, eval_C] at he
  simp only [perturbation, row, eval_add, eval_sub, eval_mul, eval_X, eval_C,
    Nat.cast_add, Nat.cast_one, lowerBound] at he ⊢
  rw [eq_neg_of_add_eq_zero_left he]
  field_simp
  ring

private theorem parameter_signs {a b l c : ℝ} (hc : 0 < c)
    (ha : a ^ 2 ≤ 4 * b) (hal : a ^ 2 < 8 * l * b) :
    0 ≤ c - a + b / c ∧ 0 < c - a + 2 * l * b / c := by
  have hbc : b / c * c = b := div_mul_cancel₀ b hc.ne'
  have hlbc : (2 * l * b / c) * c = 2 * l * b := div_mul_cancel₀ _ hc.ne'
  constructor
  · apply nonneg_of_mul_nonneg_left (b := c) _ hc
    nlinarith [sq_nonneg (2 * c - a)]
  · apply pos_of_mul_pos_left (b := c) _ hc.le
    nlinarith [sq_nonneg (2 * c - a)]

private def signedRow (a b l x : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * (row a b l n).eval x

private theorem signedRow_recurrence (a b l x : ℝ) (n : ℕ) :
    signedRow a b l x (n + 2) =
      (a * (n + 1 + l) - x) * signedRow a b l x (n + 1) -
        b * (n + 1) * (n + 2 * l) * signedRow a b l x n := by
  simp only [signedRow, row, eval_sub, eval_mul, eval_X, eval_C,
    pow_succ]
  ring

private theorem signedRow_ratio {a b l c x : ℝ} (hb : 0 < b) (hl : 0 < l)
    (hc : 0 < c) (hk : 0 ≤ c - a + b / c) (he : 0 < c - a + 2 * l * b / c)
    {m : ℕ} (hm : 1 ≤ m) (hx : x ≤ lowerBound a b l c m) :
    ∀ k, k < m → 0 < signedRow a b l x k ∧
      c * (k + 1) * signedRow a b l x k < signedRow a b l x (k + 1) := by
  have hfirst : c < a * l - x := by
    have hm' : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hid : a * l - lowerBound a b l c m - c =
        (c - a + b / c) * (m - 1) + (c - a + 2 * l * b / c) := by
      dsimp only [lowerBound]
      field_simp
      ring
    have hp := mul_nonneg hk hm'
    linarith
  intro k
  induction k with
  | zero =>
      intro _
      simp only [signedRow, row, pow_zero, pow_one, eval_one,
        eval_sub, eval_X, eval_C, Nat.cast_zero, zero_add, mul_one]
      exact ⟨zero_lt_one, by linarith⟩
  | succ k ih =>
      intro hkm
      obtain ⟨hpos, hratio⟩ := ih (by lia)
      have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hnext : 0 < signedRow a b l x (k + 1) :=
        lt_trans (by positivity) hratio
      have hβ : 0 < b * (k + 2 * l) := by positivity
      have hstep : b * (k + 1) * (k + 2 * l) * signedRow a b l x k <
          (b / c) * (k + 2 * l) * signedRow a b l x (k + 1) := by
        have hprod := mul_lt_mul_of_pos_left hratio (mul_pos (div_pos hb hc)
          (by positivity : 0 < (k : ℝ) + 2 * l))
        convert hprod using 1
        field_simp
      have hkm' : (0 : ℝ) ≤ (m : ℝ) - (k + 1) := by
        have : k + 1 ≤ m := by lia
        exact sub_nonneg.mpr (by exact_mod_cast this)
      have hid : a * (k + 1 + l) - lowerBound a b l c m -
          c * (k + 2) - (b / c) * (k + 2 * l) =
          (c - a + b / c) * (m - (k + 1)) := by
        dsimp only [lowerBound]
        ring
      have hcoef : c * (k + 2) + (b / c) * (k + 2 * l) ≤
          a * (k + 1 + l) - x := by
        have := mul_nonneg hk hkm'
        linarith
      refine ⟨hnext, ?_⟩
      rw [signedRow_recurrence]
      push_cast
      nlinarith only [hstep, mul_nonneg (sub_nonneg.mpr hcoef) hnext.le]

/-- Every root lies strictly above the explicit endpoint when `c > 0` and
both sharp parameter inequalities hold. This includes degree one. -/
theorem lowerBound_lt_root {a b l c : ℝ} (hb : 0 < b) (hl : 0 < l) (hc : 0 < c)
    (ha : a ^ 2 ≤ 4 * b) (hal : a ^ 2 < 8 * l * b)
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : (perturbation a b l c m).IsRoot r) :
    lowerBound a b l c m < r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : m ≠ 0)
  by_contra h
  have hx : r ≤ lowerBound a b l c (n + 1) := le_of_not_gt h
  obtain ⟨hk, he⟩ := parameter_signs hc ha hal
  have hratio := (signedRow_ratio hb hl hc hk he (by lia) hx n (by lia)).2
  have hzero := hr.eq_zero
  simp only [perturbation, eval_add, eval_mul, eval_C] at hzero
  have hs : signedRow a b l r (n + 1) =
      c * (n + 1) * signedRow a b l r n := by
    dsimp only [signedRow]
    rw [eq_neg_of_add_eq_zero_left hzero, pow_succ]
    ring
  linarith

/-- Positive perturbations interlace consecutively under the sharp conditions,
with no shared roots. -/
theorem perturbation_strictInterl_of_pos {a b l c : ℝ} (hb : 0 < b) (hl : 0 < l)
    (hc : 0 < c) (ha : a ^ 2 ≤ 4 * b) (hal : a ^ 2 < 8 * l * b) (n : ℕ) :
    StrictInterl (perturbation a b l c (n + 1)) (perturbation a b l c (n + 2)) ∧
      (∀ r, (perturbation a b l c (n + 1)).IsRoot r →
        ¬ (perturbation a b l c (n + 2)).IsRoot r) := by
  have hm := perturbation_isMonicOfDegree a b l c (n + 2)
  have hsign : ∀ r, (perturbation a b l c (n + 1)).IsRoot r →
      (perturbation a b l c (n + 2)).eval r * (row a b l n).eval r < 0 := by
    intro r hr
    rw [perturbation_eval_succ hc.ne' n hr]
    have hgap := lowerBound_lt_root hb hl hc ha hal (by lia) hr
    have hprev : (row a b l n).eval r ≠ 0 := by
      intro he
      exact perturbation_noCommonRoot_row hb hl c n r he hr
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hp := mul_pos (mul_pos hc hn) (sub_pos.mpr hgap)
    nlinarith [mul_pos hp (sq_pos_of_ne_zero hprev)]
  refine ⟨?_, fun r hr hs => ?_⟩
  · apply strictInterl_of_interlaces_eval_mul_neg_succ
      ((row_strictInterl_perturbation hb hl c n).toInterlaces (by
        simp only [(row_isMonicOfDegree a b l _).natDegree_eq,
          (perturbation_isMonicOfDegree a b l c _).natDegree_eq]))
      (hasPosLeadingCoeff_of_monic (row_isMonicOfDegree a b l n).monic)
      (hasPosLeadingCoeff_of_monic hm.monic)
    · simp only [hm.natDegree_eq,
        (perturbation_isMonicOfDegree a b l c _).natDegree_eq]
    · exact hsign
  · have := hsign r hr
    simp only [hs.eq_zero, zero_mul, lt_self_iff_false] at this

/-- Reflection changes the sign of the diagonal parameter. -/
theorem row_comp_neg_X (a b l : ℝ) (n : ℕ) :
    (row (-a) b l n).comp (-X) = C ((-1 : ℝ) ^ n) * row a b l n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [row, one_comp, pow_zero, C_1, mul_one]
  | one =>
      simp only [row, sub_comp, neg_comp, X_comp, C_comp, pow_one, C_neg, C_1, neg_mul]
      ring
  | more n ih ihs =>
      simp only [row, sub_comp, mul_comp, neg_comp, X_comp, C_comp, ih, ihs, pow_succ,
        neg_mul, C_neg, C_mul, C_1]
      ring

/-- Reflection changes the signs of both the diagonal and perturbation parameters. -/
theorem perturbation_comp_neg_X (a b l c : ℝ) (n : ℕ) :
    (perturbation (-a) b l (-c) n).comp (-X) =
      C ((-1 : ℝ) ^ n) * perturbation a b l c n := by
  cases n with
  | zero => simp only [perturbation, one_comp, pow_zero, C_1, mul_one]
  | succ n =>
      simp only [perturbation, add_comp, mul_comp, neg_comp, C_comp, row_comp_neg_X,
        pow_succ, neg_mul, C_neg, C_mul, C_1]
      ring

/-- A zero perturbation is the original orthogonal family. -/
@[simp] theorem perturbation_zero (a b l : ℝ) (n : ℕ) :
    perturbation a b l 0 n = row a b l n := by
  cases n <;> simp only [perturbation, row, zero_mul, C_0, zero_mul, add_zero]

/-- Under the sharp parameter conditions every fixed real perturbation has
consecutive interlacing with no shared roots. -/
theorem perturbation_strictInterl {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (ha : a ^ 2 ≤ 4 * b) (hal : a ^ 2 < 8 * l * b) (c : ℝ) (n : ℕ) :
    StrictInterl (perturbation a b l c (n + 1)) (perturbation a b l c (n + 2)) ∧
      (∀ r, (perturbation a b l c (n + 1)).IsRoot r →
        ¬ (perturbation a b l c (n + 2)).IsRoot r) := by
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · exact perturbation_strictInterl_of_pos hb hl hc ha hal n
  · simp only [perturbation_zero]
    exact ⟨row_strictInterl hb hl (n + 1), row_noCommonRoot hb hl (n + 1)⟩
  · have h := perturbation_strictInterl_of_pos (a := -a) hb hl (neg_pos.mpr hc)
      (by nlinarith) (by nlinarith) n
    have hi := interlaces_comp_neg_X (h.1.toInterlaces (by
      simp only [(perturbation_isMonicOfDegree (-a) b l (-c) _).natDegree_eq]))
    rw [perturbation_comp_neg_X, perturbation_comp_neg_X] at hi
    have hn1 : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hn2 : (-1 : ℝ) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hi' := (hi.toStrictInterl.C_mul_left (inv_ne_zero hn1)).C_mul_right
      (inv_ne_zero hn2)
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn1, inv_mul_cancel₀ hn2,
      C_1, one_mul] at hi'
    refine ⟨hi', ?_⟩
    intro r hr hs
    apply h.2 (-r)
    · have he := congrArg (fun p : ℝ[X] => p.eval r)
        (perturbation_comp_neg_X a b l c (n + 1))
      simpa only [IsRoot.def, eval_comp, eval_neg, eval_X, eval_mul, eval_C,
        hr.eq_zero, mul_zero] using he
    · have he := congrArg (fun p : ℝ[X] => p.eval r)
        (perturbation_comp_neg_X a b l c (n + 2))
      simpa only [IsRoot.def, eval_comp, eval_neg, eval_X, eval_mul, eval_C,
        hs.eq_zero, mul_zero] using he

/-- For a positive perturbation, genuine consecutive interlacing forces the
same strict lower root bound used in the sufficiency proof. -/
theorem lowerBound_lt_root_of_strictInterl {a b l c : ℝ} (hb : 0 < b) (hl : 0 < l)
    (hc : 0 < c) (n : ℕ)
    (hi : StrictInterl (perturbation a b l c (n + 1))
      (perturbation a b l c (n + 2)))
    (hno : ∀ r, (perturbation a b l c (n + 1)).IsRoot r →
      ¬ (perturbation a b l c (n + 2)).IsRoot r)
    {r : ℝ} (hr : (perturbation a b l c (n + 1)).IsRoot r) :
    lowerBound a b l c (n + 1) < r := by
  have hp := hasPosLeadingCoeff_of_monic (perturbation_isMonicOfDegree a b l c (n + 1)).monic
  have hq := hasPosLeadingCoeff_of_monic (perturbation_isMonicOfDegree a b l c (n + 2)).monic
  have hj := hasPosLeadingCoeff_of_monic (row_isMonicOfDegree a b l n).monic
  have hprev : ¬ (row a b l n).IsRoot r := fun he =>
    perturbation_noCommonRoot_row hb hl c n r he hr
  have hprod := (row_strictInterl_perturbation hb hl c n).eval_mul_derivative_pos_of_not_isRoot
    hj hp hr hprev
  have hw := wronskian_eval_pos_of_strictInterl hp hq hi hno
    (by rw [(perturbation_isMonicOfDegree a b l c (n + 2)).natDegree_eq]; lia) r
  simp only [wronskian, eval_sub, eval_mul, hr.eq_zero, zero_mul, zero_sub] at hw
  rw [perturbation_eval_succ hc.ne' n hr] at hw
  have hmul : 0 < c * (n + 1) * (r - lowerBound a b l c (n + 1)) *
      ((row a b l n).eval r * (perturbation a b l c (n + 1)).derivative.eval r) := by
    nlinarith only [hw]
  have hgap := pos_of_mul_pos_right (pos_of_mul_pos_left hmul hprod.le)
    (by positivity : 0 ≤ c * (n + 1))
  exact sub_pos.mp hgap

private theorem exists_root_le_of_interlaces {g f : ℝ[X]} (hi : Interlaces g f)
    {r : ℝ} (hr : g.IsRoot r) : ∃ s, f.IsRoot s ∧ s ≤ r := by
  obtain ⟨hf, hg, hd, rs, ss, hrs, _, hfr, hgr, hint⟩ := hi
  have hrmem : r ∈ ss := Multiset.mem_coe.mp (hgr ▸ (mem_roots hg.1).mpr hr)
  have hlen : 0 < rs.length := by
    have he : rs.length = f.natDegree := by
      rw [← Multiset.coe_card, hfr, splits_iff_card_roots.mp hf.2]
    lia
  obtain ⟨s, rs, rfl⟩ := List.exists_cons_of_ne_nil (by
    intro he
    rw [he] at hlen
    exact (Nat.not_lt_zero 0) hlen : rs ≠ [])
  refine ⟨s, (mem_roots hf.1).mp ?_, ?_⟩
  · rw [← hfr]
    simp only [Multiset.mem_coe, List.mem_cons, true_or]
  · exact listInterlaces_all_ge ss rs s hint r hrmem

private theorem row_exists_root_le_first {a b l : ℝ} (hb : 0 < b) (hl : 0 < l) :
    ∀ n, ∃ r, (row a b l (n + 1)).IsRoot r ∧ r ≤ a * l := by
  intro n
  induction n with
  | zero => exact ⟨a * l, by simp only [row, IsRoot.def, eval_sub, eval_X, eval_C,
      sub_self], le_rfl⟩
  | succ n ih =>
      obtain ⟨r, hr, hle⟩ := ih
      obtain ⟨s, hs, hsr⟩ := exists_root_le_of_interlaces
        ((row_strictInterl hb hl (n + 1)).toInterlaces (by
          simp only [(row_isMonicOfDegree a b l _).natDegree_eq])) hr
      exact ⟨s, hs, hsr.trans hle⟩

private theorem perturbation_exists_root_le_first {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (c : ℝ) (n : ℕ) : ∃ r, (perturbation a b l c (n + 2)).IsRoot r ∧ r ≤ a * l := by
  obtain ⟨r, hr, hle⟩ := row_exists_root_le_first (a := a) hb hl n
  obtain ⟨s, hs, hsr⟩ := exists_root_le_of_interlaces
    ((row_strictInterl_perturbation hb hl c (n + 1)).toInterlaces (by
      simp only [(row_isMonicOfDegree a b l _).natDegree_eq,
        (perturbation_isMonicOfDegree a b l c _).natDegree_eq])) hr
  exact ⟨s, hs, hsr.trans hle⟩

private theorem nonneg_parameter_of_interlacing {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (h : ∀ c n, StrictInterl (perturbation a b l c (n + 1))
      (perturbation a b l c (n + 2)) ∧
      (∀ r, (perturbation a b l c (n + 1)).IsRoot r →
        ¬ (perturbation a b l c (n + 2)).IsRoot r)) :
    ∀ c, 0 < c → a ≤ c + b / c := by
  intro c hc
  by_contra hneg
  have hk : 0 < a - c - b / c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((a * l -
    (2 * a - 3 * c - b / c + (a - 2 * (b / c)) * l)) / (a - c - b / c))
  have hn' := (div_lt_iff₀ hk).mp hn
  obtain ⟨r, hr, hle⟩ := perturbation_exists_root_le_first hb hl c n
  have hg := lowerBound_lt_root_of_strictInterl hb hl hc (n + 1)
    (h c (n + 1)).1 (h c (n + 1)).2 hr
  dsimp only [lowerBound] at hg
  push_cast at hg
  nlinarith

/-- Genuine consecutive interlacing of all perturbations forces both sharp
parameter inequalities. -/
theorem parameter_bounds_of_strictInterl {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (h : ∀ c n, StrictInterl (perturbation a b l c (n + 1))
      (perturbation a b l c (n + 2)) ∧
      (∀ r, (perturbation a b l c (n + 1)).IsRoot r →
        ¬ (perturbation a b l c (n + 2)).IsRoot r)) :
    a ^ 2 ≤ 4 * b ∧ a ^ 2 < 8 * l * b := by
  have ha : a ≤ 2 * Real.sqrt b := by
    have he := nonneg_parameter_of_interlacing hb hl h (Real.sqrt b) (Real.sqrt_pos.mpr hb)
    have hbdiv : b / Real.sqrt b = Real.sqrt b := by
      apply (div_eq_iff (Real.sqrt_pos.mpr hb).ne').mpr
      nlinarith [Real.sq_sqrt hb.le]
    rw [hbdiv] at he
    linarith
  have hal : a ^ 2 < 8 * l * b := by
    have hr : (perturbation a b l (a / 2) 1).IsRoot (a * l - a / 2) := by
      simp only [perturbation, row, IsRoot.def, eval_add, eval_sub,
        eval_X, eval_C, Nat.cast_zero, zero_add, mul_one]
      ring
    have hi := h (a / 2) 0
    have hw := wronskian_eval_pos_of_strictInterl
      (hasPosLeadingCoeff_of_monic (perturbation_isMonicOfDegree a b l (a / 2) 1).monic)
      (hasPosLeadingCoeff_of_monic (perturbation_isMonicOfDegree a b l (a / 2) 2).monic)
      hi.1 hi.2 (by rw [(perturbation_isMonicOfDegree a b l (a / 2) 2).natDegree_eq]; lia)
      (a * l - a / 2)
    norm_num [wronskian, perturbation, row] at hw
    nlinarith
  refine ⟨?_, hal⟩
  by_cases han : 0 ≤ a
  · nlinarith [Real.sq_sqrt hb.le]
  · have href : ∀ c n, StrictInterl (perturbation (-a) b l c (n + 1))
        (perturbation (-a) b l c (n + 2)) ∧
        (∀ r, (perturbation (-a) b l c (n + 1)).IsRoot r →
          ¬ (perturbation (-a) b l c (n + 2)).IsRoot r) := by
      intro c n
      have hi := h (-c) n
      have hr := interlaces_comp_neg_X (hi.1.toInterlaces (by
        simp only [(perturbation_isMonicOfDegree a b l (-c) _).natDegree_eq]))
      have he1 := perturbation_comp_neg_X (-a) b l c (n + 1)
      have he2 := perturbation_comp_neg_X (-a) b l c (n + 2)
      simp only [neg_neg] at he1 he2
      rw [he1, he2] at hr
      have hn1 : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hn2 : (-1 : ℝ) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hr' := (hr.toStrictInterl.C_mul_left (inv_ne_zero hn1)).C_mul_right
        (inv_ne_zero hn2)
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn1, inv_mul_cancel₀ hn2,
        C_1, one_mul] at hr'
      refine ⟨hr', ?_⟩
      intro r hroot hnext
      apply hi.2 (-r)
      · have he := congrArg (fun p : ℝ[X] => p.eval r) he1
        simpa only [IsRoot.def, eval_comp, eval_neg, eval_X, eval_mul, eval_C,
          hroot.eq_zero, mul_zero] using he
      · have he := congrArg (fun p : ℝ[X] => p.eval r) he2
        simpa only [IsRoot.def, eval_comp, eval_neg, eval_X, eval_mul, eval_C,
          hnext.eq_zero, mul_zero] using he
    have he := nonneg_parameter_of_interlacing hb hl href
      (Real.sqrt b) (Real.sqrt_pos.mpr hb)
    have hbdiv : b / Real.sqrt b = Real.sqrt b := by
      apply (div_eq_iff (Real.sqrt_pos.mpr hb).ne').mpr
      nlinarith [Real.sq_sqrt hb.le]
    rw [hbdiv] at he
    nlinarith [Real.sq_sqrt hb.le]

/-- Sharp all-parameter theorem: for every fixed real `c`, all positive-degree
consecutive rows interlace without common roots if and only if
`a² ≤ 4b` and `a² < 8lb`. Simple roots hold separately for every `a,c`. -/
theorem perturbation_strictInterl_iff {a b l : ℝ} (hb : 0 < b) (hl : 0 < l) :
    (∀ c n, StrictInterl (perturbation a b l c (n + 1))
      (perturbation a b l c (n + 2)) ∧
      (∀ r, (perturbation a b l c (n + 1)).IsRoot r →
        ¬ (perturbation a b l c (n + 2)).IsRoot r)) ↔
      a ^ 2 ≤ 4 * b ∧ a ^ 2 < 8 * l * b := by
  exact ⟨parameter_bounds_of_strictInterl hb hl, fun h =>
    perturbation_strictInterl hb hl h.1 h.2⟩

/-- Evaluation of the first consecutive pair at the root of its linear row. -/
theorem perturbation_eval_one_root (a b l c : ℝ) :
    (perturbation a b l c 2).eval (a * l - c) = -(c ^ 2 - a * c + 2 * l * b) := by
  norm_num [perturbation, row]
  ring

/-- Equality in the strict parameter bound produces a shared root already
between the first two perturbations. -/
theorem exists_commonRoot_of_eq {a b l : ℝ} (ha : a ^ 2 = 8 * l * b) :
    ∃ r, (perturbation a b l (a / 2) 1).IsRoot r ∧
      (perturbation a b l (a / 2) 2).IsRoot r := by
  refine ⟨a * l - a / 2, ?_, ?_⟩
  · norm_num [perturbation, row, IsRoot.def]
  · rw [IsRoot.def, perturbation_eval_one_root]
    nlinarith

end RealRooted.JacobiPerturbation
