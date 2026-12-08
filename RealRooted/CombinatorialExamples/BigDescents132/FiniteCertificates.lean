/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.SuccPred.Nat
public import RealRooted.CombinatorialExamples.BigDescents132.Coefficients

/-!
# FiniteCertificates for big-descents polynomials

Exact rational separators for consecutive pairs at indices three through fifty-nine.

The same 2,223 rational separators as in the source are retained. The checker uses natural-number
arithmetic and a proved sign criterion. Kernel reduction validates the finite prefix; the separate
analytic modules supply the all-index tail.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open _root_.Polynomial

/-! ### 1. Pure-`Nat` Homogeneous Even/Odd Horner Sign Evaluator -/

/-- Pure-`Nat` homogeneous even/odd evaluation of `polyOfNatList l` at `-p / q`:
    returns `(evenSum, oddSum, q ^ l.length)` with
    `(evenSum : ℝ) - (oddSum : ℝ) = (q : ℝ) ^ l.length * (polyOfNatList l).eval (-p / q)`. -/
def natHomEval : List ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | [], _, _ => (0, 0, 1)
  | c :: cs, p, q =>
    let r := natHomEval cs p q
    let qp' := q * r.2.2
    (c * qp' + p * r.2.1, p * r.1, qp')

/-- Pure-`Nat` strict sign check of `polyOfNatList l` at `-p / q`. -/
def natSignOk (l : List ℕ) (p q : ℕ) (wantPos : Bool) : Bool :=
  let r := natHomEval l p q
  if wantPos then decide (r.2.1 < r.1) else decide (r.1 < r.2.1)

theorem natHomEval_spec (l : List ℕ) (p q : ℕ) (hq : q ≠ 0) :
    (natHomEval l p q).2.2 = q ^ l.length ∧
    (((natHomEval l p q).1 : ℝ) - ((natHomEval l p q).2.1 : ℝ)) =
      (q : ℝ) ^ l.length * (polyOfNatList l).eval (-(p : ℝ) / (q : ℝ)) := by
  induction l with
  | nil => simp [natHomEval, polyOfNatList]
  | cons c cs ih =>
    rcases ih with ⟨hqp, hev⟩
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    refine ⟨?_, ?_⟩
    · simp only [natHomEval, List.length_cons, hqp, pow_succ']
    · simp only [natHomEval, polyOfNatList, List.length_cons, Polynomial.eval_add,
      Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, hqp, pow_succ']
      push_cast
      have hsub : (c : ℝ) * ((q : ℝ) * (q : ℝ) ^ cs.length) + (p : ℝ) * ((natHomEval cs p q).2.1 :
        ℝ) -
          (p : ℝ) * ((natHomEval cs p q).1 : ℝ) =
          (c : ℝ) * ((q : ℝ) * (q : ℝ) ^ cs.length) -
            (p : ℝ) * (((natHomEval cs p q).1 : ℝ) - ((natHomEval cs p q).2.1 : ℝ)) := by ring
      rw [hsub, hev]
      field_simp [hqR]; ring

theorem natSignOk_pow_sound {l : List ℕ} {p q exp : ℕ}
    (hq : 0 < q) (hok : natSignOk l p q (exp % 2 == 0) = true) :
    0 < (-1 : ℝ) ^ exp * (polyOfNatList l).eval (-(p : ℝ) / (q : ℝ)) := by
  have hspec := (natHomEval_spec l p q hq.ne').2
  have hqpow : 0 < (q : ℝ) ^ l.length := pow_pos (Nat.cast_pos.mpr hq) l.length
  unfold natSignOk at hok
  rcases Nat.mod_two_eq_zero_or_one exp with hev | hodd
  · simp only [hev, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    have hlt : ((natHomEval l p q).2.1 : ℝ) < ((natHomEval l p q).1 : ℝ) := by exact_mod_cast hok
    have hpos : 0 < (q : ℝ) ^ l.length * (polyOfNatList l).eval (-(p : ℝ) / (q : ℝ)) := by linarith
    have hev_pow : (-1 : ℝ) ^ exp = 1 := by
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hev
      rw [pow_mul]; norm_num
    rw [hev_pow, one_mul]
    exact pos_of_mul_pos_right hpos hqpow.le
  · simp only [hodd, show ((1 : ℕ) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hok
    have hlt : ((natHomEval l p q).1 : ℝ) < ((natHomEval l p q).2.1 : ℝ) := by exact_mod_cast hok
    have hneg : (q : ℝ) ^ l.length * (polyOfNatList l).eval (-(p : ℝ) / (q : ℝ)) < 0 := by linarith
    have hodd_pow : (-1 : ℝ) ^ exp = -1 := by
      have hexp : exp = 2 * (exp / 2) + 1 := by lia
      rw [hexp, pow_succ, pow_mul]; norm_num
    rw [hodd_pow]
    have hpos : 0 < (q : ℝ) ^ l.length * (-(polyOfNatList l).eval (-(p : ℝ) / (q : ℝ))) := by
      linarith
    have := pos_of_mul_pos_right hpos hqpow.le
    linarith

/-! ### 2. Pure-`Nat` Alternating-Bracket Pair Checker & Soundness Theorem -/

/-- Check that every `(p, q)` in `pts` is positive (`0 < p ∧ 0 < q`) and strictly decreasing
    as rationals (`p_i / q_i > p_{i+1} / q_{i+1}`). -/
def ptsDecreasing : List (ℕ × ℕ) → Bool
  | [] => true
  | [(p, q)] => decide (0 < p ∧ 0 < q)
  | (p1, q1) :: (p2, q2) :: rest =>
    decide (0 < p1 ∧ 0 < q1 ∧ p2 * q1 < p1 * q2) && ptsDecreasing ((p2, q2) :: rest)

/-- Check exact alternating signs of `bf` and `bg` at every bracket point in `pts`. -/
def checkSignsAux (bf bg : List ℕ) (df : ℕ) (isSucc : Bool) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | idx, (p, q) :: rest =>
    let k := idx / 2
    let fExp := if isSucc then df - k - (idx % 2) else df - k - 1
    let gExp := if isSucc then df - k else df - k - (idx % 2)
    natSignOk bf p q (fExp % 2 == 0) &&
    natSignOk bg p q (gExp % 2 == 0) &&
    checkSignsAux bf bg df isSucc (idx + 1) rest

/-- Complete pure-`Nat` alternating-bracket certificate checker for a pair `(bf, bg)` with `1 ≤ df`.
-/
def checkPairCert (bf bg : List ℕ) (df dg : ℕ) (pts : List (ℕ × ℕ)) : Bool :=
  let isSucc := decide (dg = df + 1)
  decide (1 ≤ df ∧ (dg = df + 1 ∨ dg = df) ∧ pts.length = df + dg - 1) &&
  ptsDecreasing pts &&
  checkSignsAux bf bg df isSucc 0 pts

private theorem ptsDecreasing_adj : ∀ (pts : List (ℕ × ℕ)), ptsDecreasing pts = true →
    (∀ (k : ℕ) (hk : k < pts.length), 0 < (pts[k]).1 ∧ 0 < (pts[k]).2) ∧
    (∀ (k : ℕ) (hk : k + 1 < pts.length),
      (pts[k + 1]).1 * (pts[k]).2 < (pts[k]).1 * (pts[k + 1]).2)
  | [], _ => ⟨fun _ hk => by simp at hk, fun _ hk => by simp at hk⟩
  | [(p, q)], h => by
    simp only [ptsDecreasing, decide_eq_true_eq] at h
    refine ⟨fun k hk => ?_, fun k hk => by simp at hk⟩
    have hk0 : k = 0 := by simp at hk; lia
    subst hk0; exact h
  | (p1, q1) :: (p2, q2) :: rest, h => by
    simp only [ptsDecreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hp1, hq1, hdec⟩, hrest⟩
    have ih := ptsDecreasing_adj ((p2, q2) :: rest) hrest
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · cases k with
      | zero => exact ⟨hp1, hq1⟩
      | succ k' => exact ih.1 k' (by simp at hk ⊢; lia)
    · cases k with
      | zero => exact hdec
      | succ k' => exact ih.2 k' (by simp at hk ⊢; lia)

private theorem checkSignsAux_spec (bf bg : List ℕ) (df : ℕ) (isSucc : Bool) :
    ∀ (idx0 : ℕ) (pts : List (ℕ × ℕ)), checkSignsAux bf bg df isSucc idx0 pts = true →
      ∀ (j : ℕ) (hj : j < pts.length),
        let idx := idx0 + j
        let k := idx / 2
        let fExp := if isSucc then df - k - (idx % 2) else df - k - 1
        let gExp := if isSucc then df - k else df - k - (idx % 2)
        natSignOk bf (pts[j]).1 (pts[j]).2 (fExp % 2 == 0) = true ∧
        natSignOk bg (pts[j]).1 (pts[j]).2 (gExp % 2 == 0) = true
  | _, [], _, _, hj => by simp at hj
  | idx0, (p, q) :: rest, h, j, hj => by
    simp only [checkSignsAux, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact h.1
    | succ j' =>
      have ih := checkSignsAux_spec bf bg df isSucc (idx0 + 1) rest h.2 j' (by simp at hj; lia)
      have hidx : idx0 + 1 + j' = idx0 + (j' + 1) := by lia
      simpa [hidx, List.getElem_cons_succ] using ih

private theorem exists_root_of_alt_signs {P : Polynomial ℝ} {a b : ℝ} {e : ℕ}
    (hab : a < b) (ha : 0 < (-1 : ℝ) ^ (e + 1) * P.eval a) (hb : 0 < (-1 : ℝ) ^ e * P.eval b) :
    ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
  refine exists_root_Ioo_of_sign_change hab ?_
  rw [pow_succ] at ha
  have hsq : ((-1 : ℝ) ^ e) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hprod := mul_pos ha hb
  nlinarith only [hprod, hsq]

/-- The alternating signs bracket each root before choosing the root enumerations. -/
private theorem succ_bracket_root_intervals
    {df dg m : ℕ} {f g : Polynomial ℝ} (hdf1 : 1 ≤ df)
    (hdf : f.natDegree = df) (hdg : g.natDegree = dg)
    (hglc : 0 < g.leadingCoeff) (hg0 : 0 < g.eval 0)
    (ptX : (k : ℕ) → k < m → ℝ)
    (hptX_neg : ∀ (k : ℕ) (hk : k < m), ptX k hk < 0)
    (hptX_step : ∀ (k : ℕ) (hk : k + 1 < m), ptX k (by lia) < ptX (k + 1) hk)
    (hptX_lt : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b → ptX a ha < ptX b hb)
    (hd_succ : dg = df + 1) (hlen2 : m = 2 * df)
    (hf_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2 - j % 2) * f.eval (ptX j hj))
    (hg_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2) * g.eval (ptX j hj)) :
    (∀ k : Fin f.natDegree,
      ∃ r ∈ Set.Ioo (ptX (2 * k.val) (by lia)) (ptX (2 * k.val + 1) (by lia)), f.eval r = 0) ∧
    (∃ r : ℝ, r < ptX 0 (by lia) ∧ g.eval r = 0) ∧
    (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjlt : j < df),
      ∃ r ∈ Set.Ioo (ptX (2 * j - 1) (by lia)) (ptX (2 * j) (by lia)), g.eval r = 0) ∧
    (∃ r ∈ Set.Ioo (ptX (2 * df - 1) (by lia)) 0, g.eval r = 0) := by
  have hrf_ex : ∀ k : Fin f.natDegree,
      ∃ r ∈ Set.Ioo (ptX (2 * k.val) (by lia)) (ptX (2 * k.val + 1) (by lia)), f.eval r = 0 := by
    intro k
    have hk := k.isLt
    have ha := hf_sign (2 * k.val) (by lia)
    have hb := hf_sign (2 * k.val + 1) (by lia)
    have h1 : df - (2 * k.val) / 2 - (2 * k.val) % 2 = (df - k.val - 1) + 1 := by lia
    have h2 : df - (2 * k.val + 1) / 2 - (2 * k.val + 1) % 2 = df - k.val - 1 := by lia
    rw [h1] at ha; rw [h2] at hb
    exact exists_root_of_alt_signs (hptX_step (2 * k.val) (by lia)) ha hb
  -- Construct `rg 0 < ptX 0`, `rg j ∈ (ptX (2j-1), ptX (2j))`, `rg df ∈ (ptX (2df-1), 0)`
  have hrg0_ex : ∃ r : ℝ, r < ptX 0 (by lia) ∧ g.eval r = 0 := by
    rcases exists_neg_eval_sign_of_leadingCoeff hglc (ptX 0 (by lia)) with ⟨M, hM_lt, hM_sign⟩
    rw [hdg, hd_succ] at hM_sign
    have hb := hg_sign 0 (by lia)
    simp only [Nat.zero_div, Nat.sub_zero] at hb
    rcases exists_root_of_alt_signs hM_lt hM_sign hb with ⟨r, hr, hgr⟩
    exact ⟨r, hr.2, hgr⟩
  have hrg_mid_ex : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjlt : j < df),
      ∃ r ∈ Set.Ioo (ptX (2 * j - 1) (by lia)) (ptX (2 * j) (by lia)), g.eval r = 0 := by
    intro j hj1 hjlt
    have ha := hg_sign (2 * j - 1) (by lia)
    have hb := hg_sign (2 * j) (by lia)
    have h1 : df - (2 * j - 1) / 2 = (df - j) + 1 := by lia
    have h2 : df - (2 * j) / 2 = df - j := by lia
    rw [h1] at ha; rw [h2] at hb
    exact exists_root_of_alt_signs (hptX_lt (2 * j - 1) (2 * j) (by lia) (by lia) (by lia)) ha hb
  have hrg_last_ex : ∃ r ∈ Set.Ioo (ptX (2 * df - 1) (by lia)) 0, g.eval r = 0 := by
    have ha := hg_sign (2 * df - 1) (by lia)
    have h1 : df - (2 * df - 1) / 2 = 0 + 1 := by lia
    rw [h1] at ha
    have hb : 0 < (-1 : ℝ) ^ 0 * g.eval 0 := by simpa using hg0
    exact exists_root_of_alt_signs (hptX_neg (2 * df - 1) (by lia)) ha hb
  exact ⟨hrf_ex, hrg0_ex, hrg_mid_ex, hrg_last_ex⟩

/-- Alternating rational brackets yield all roots in the successor-degree case. -/
private theorem roots_and_interlacing_of_succ_brackets
    {df dg m : ℕ} {f g : Polynomial ℝ} (hdf1 : 1 ≤ df)
    (hdf : f.natDegree = df) (hdg : g.natDegree = dg)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff) (hg0 : 0 < g.eval 0)
    (ptX : (k : ℕ) → k < m → ℝ)
    (hptX_neg : ∀ (k : ℕ) (hk : k < m), ptX k hk < 0)
    (hptX_step : ∀ (k : ℕ) (hk : k + 1 < m), ptX k (by lia) < ptX (k + 1) hk)
    (hptX_lt : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b → ptX a ha < ptX b hb)
    (hd_succ : dg = df + 1) (hlen2 : m = 2 * df)
    (hf_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2 - j % 2) * f.eval (ptX j hj))
    (hg_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2) * g.eval (ptX j hj)) :
    HasSimpleNegativeRoots f ∧ HasSimpleNegativeRoots g ∧ StrictInterlaces f g := by
  obtain ⟨hrf_ex, hrg0_ex, hrg_mid_ex, hrg_last_ex⟩ :=
    succ_bracket_root_intervals hdf1 hdf hdg hglc hg0 ptX hptX_neg hptX_step hptX_lt hd_succ hlen2
      hf_sign hg_sign
  let rf : Fin f.natDegree → ℝ := fun k => Classical.choose (hrf_ex k)
  let rg : Fin g.natDegree → ℝ := fun j =>
    if hj0 : j.val = 0 then Classical.choose hrg0_ex
    else if hjlt : j.val < df then Classical.choose (hrg_mid_ex j.val (by lia) hjlt)
    else Classical.choose hrg_last_ex
  have hrf_mem : ∀ k : Fin f.natDegree,
      ptX (2 * k.val) (by lia) < rf k ∧ rf k < ptX (2 * k.val + 1) (by lia) ∧ f.eval (rf k) = 0 :=
        fun k =>
    ⟨(Classical.choose_spec (hrf_ex k)).1.1, (Classical.choose_spec (hrf_ex k)).1.2,
      (Classical.choose_spec (hrf_ex k)).2⟩
  have hrg_root : ∀ j : Fin g.natDegree, g.eval (rg j) = 0 := fun j => by
    dsimp only [rg]; split_ifs with h0 hlt
    · exact (Classical.choose_spec hrg0_ex).2
    · exact (Classical.choose_spec (hrg_mid_ex j.val (by lia) hlt)).2
    · exact (Classical.choose_spec hrg_last_ex).2
  have hrg_lt_rf : ∀ i : Fin f.natDegree, rg (i.castSucc.cast (by lia : f.natDegree + 1 =
    g.natDegree)) < rf i := by
    intro i; have hi := i.isLt; dsimp only [rg]; split_ifs with h0 hlt
    · exact lt_trans (Classical.choose_spec hrg0_ex).1
        (by have := (hrf_mem i).1; simp only [Fin.val_cast, Fin.val_castSucc] at h0; simpa [h0]
          using this)
    · have hhi := (Classical.choose_spec (hrg_mid_ex i.val (by simp at h0; lia) (by
        simp at hlt
        lia))).1.2
      exact lt_trans (by simpa using hhi) (hrf_mem i).1
    · exfalso; simp at hlt; lia
  have hrf_lt_rg : ∀ i : Fin f.natDegree, rf i < rg (i.succ.cast (by lia : f.natDegree + 1 =
    g.natDegree)) := by
    intro i; have hi := i.isLt; dsimp only [rg]; split_ifs with h0 hlt
    · exfalso; simp at h0
    · have hlo := (Classical.choose_spec (hrg_mid_ex (i.val + 1) (by lia) (by
        simp at hlt
        lia))).1.1
      have hidx : 2 * (i.val + 1) - 1 = 2 * i.val + 1 := by lia
      exact lt_trans (hrf_mem i).2.1 (by simpa [hidx] using hlo)
    · have hlo := (Classical.choose_spec hrg_last_ex).1.1
      have hidx : 2 * i.val + 1 = 2 * df - 1 := by simp at hlt; lia
      exact lt_trans (hrf_mem i).2.1 (by simpa [hidx] using hlo)
  have hrf_mono : StrictMono rf := fun a b hab => by
    have ha := a.isLt; have hb := b.isLt
    exact lt_trans (hrf_mem a).2.1 (lt_trans (hptX_lt (2 * a.val + 1) (2 * b.val) (by lia) (by
      lia) (by lia))
      (hrf_mem b).1)
  have hrg_mono : StrictMono rg := by
    refine (strictMono_iff_forall_covBy rg).mpr fun i j hij => ?_
    have hval := Nat.covBy_iff_add_one_eq.mp hij.coe_fin
    have hi : i.val < f.natDegree := by lia
    have h := (hrg_lt_rf ⟨i.val, hi⟩).trans (hrf_lt_rg ⟨i.val, hi⟩)
    simpa only [Fin.cast_mk, Fin.castSucc_mk, Fin.succ_mk, hval] using h
  have hrg_neg : ∀ j : Fin g.natDegree, rg j < 0 := fun j => by
    dsimp only [rg]; split_ifs with h0 hlt
    · exact lt_trans (Classical.choose_spec hrg0_ex).1 (hptX_neg 0 (by lia))
    · exact lt_trans (Classical.choose_spec (hrg_mid_ex j.val (by lia) hlt)).1.2 (hptX_neg (2 *
      j.val) (by lia))
    · exact (Classical.choose_spec hrg_last_ex).1.2
  refine ⟨⟨hflc, rf, hrf_mono, fun i => ⟨lt_trans (hrf_mem i).2.1 (hptX_neg _ (by lia)), (hrf_mem
    i).2.2⟩⟩,
          ⟨hglc, rg, hrg_mono, fun j => ⟨hrg_neg j, hrg_root j⟩⟩,
          ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono, fun i => (hrf_mem i).2.2, hrg_root,
           Or.inl ⟨by lia, hrg_lt_rf, hrf_lt_rg⟩⟩⟩

/-- The alternating signs bracket each root before choosing the root enumerations. -/
private theorem eq_bracket_root_intervals
    {df m : ℕ} {f g : Polynomial ℝ} (hdf1 : 1 ≤ df)
    (hdf : f.natDegree = df)
    (hflc : 0 < f.leadingCoeff) (hg0 : 0 < g.eval 0)
    (ptX : (k : ℕ) → k < m → ℝ)
    (hptX_neg : ∀ (k : ℕ) (hk : k < m), ptX k hk < 0)
    (hptX_step : ∀ (k : ℕ) (hk : k + 1 < m), ptX k (by lia) < ptX (k + 1) hk)
    (hptX_lt : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b → ptX a ha < ptX b hb)
    (hlen2 : m = 2 * df - 1)
    (hf_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2 - 1) * f.eval (ptX j hj))
    (hg_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2 - j % 2) * g.eval (ptX j hj)) :
    (∃ r : ℝ, r < ptX 0 (by lia) ∧ f.eval r = 0) ∧
    (∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < df),
      ∃ r ∈ Set.Ioo (ptX (2 * k - 1) (by lia)) (ptX (2 * k) (by lia)), f.eval r = 0) ∧
    (∀ (j : ℕ) (hjlt : j + 1 < df),
      ∃ r ∈ Set.Ioo (ptX (2 * j) (by lia)) (ptX (2 * j + 1) (by lia)), g.eval r = 0) ∧
    (∃ r ∈ Set.Ioo (ptX (2 * df - 2) (by lia)) 0, g.eval r = 0) := by
  have hrf0_ex : ∃ r : ℝ, r < ptX 0 (by lia) ∧ f.eval r = 0 := by
    rcases exists_neg_eval_sign_of_leadingCoeff hflc (ptX 0 (by lia)) with ⟨M, hM_lt, hM_sign⟩
    have hb := hf_sign 0 (by lia)
    simp only [Nat.zero_div, Nat.sub_zero] at hb
    rw [show f.natDegree = (df - 1) + 1 by lia] at hM_sign
    rcases exists_root_of_alt_signs hM_lt hM_sign hb with ⟨r, hr, hfr⟩
    exact ⟨r, hr.2, hfr⟩
  have hrf_mid_ex : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < df),
      ∃ r ∈ Set.Ioo (ptX (2 * k - 1) (by lia)) (ptX (2 * k) (by lia)), f.eval r = 0 := by
    intro k hk1 hklt
    have ha := hf_sign (2 * k - 1) (by lia)
    have hb := hf_sign (2 * k) (by lia)
    have h1 : df - (2 * k - 1) / 2 - 1 = (df - k - 1) + 1 := by lia
    have h2 : df - (2 * k) / 2 - 1 = df - k - 1 := by lia
    rw [h1] at ha; rw [h2] at hb
    exact exists_root_of_alt_signs (hptX_lt (2 * k - 1) (2 * k) (by lia) (by lia) (by lia)) ha hb
  have hrg_mid_ex : ∀ (j : ℕ) (hjlt : j + 1 < df),
      ∃ r ∈ Set.Ioo (ptX (2 * j) (by lia)) (ptX (2 * j + 1) (by lia)), g.eval r = 0 := by
    intro j hjlt
    have ha := hg_sign (2 * j) (by lia)
    have hb := hg_sign (2 * j + 1) (by lia)
    have h1 : df - (2 * j) / 2 - (2 * j) % 2 = (df - j - 1) + 1 := by lia
    have h2 : df - (2 * j + 1) / 2 - (2 * j + 1) % 2 = df - j - 1 := by lia
    rw [h1] at ha; rw [h2] at hb
    exact exists_root_of_alt_signs (hptX_step (2 * j) (by lia)) ha hb
  have hrg_last_ex : ∃ r ∈ Set.Ioo (ptX (2 * df - 2) (by lia)) 0, g.eval r = 0 := by
    have ha := hg_sign (2 * df - 2) (by lia)
    have h1 : df - (2 * df - 2) / 2 - (2 * df - 2) % 2 = 0 + 1 := by lia
    rw [h1] at ha
    have hb : 0 < (-1 : ℝ) ^ 0 * g.eval 0 := by simpa using hg0
    exact exists_root_of_alt_signs (hptX_neg (2 * df - 2) (by lia)) ha hb
  exact ⟨hrf0_ex, hrf_mid_ex, hrg_mid_ex, hrg_last_ex⟩

/-- Alternating rational brackets yield all roots in the equal-degree case. -/
private theorem roots_and_interlacing_of_eq_brackets
    {df dg m : ℕ} {f g : Polynomial ℝ} (hdf1 : 1 ≤ df)
    (hdf : f.natDegree = df) (hdg : g.natDegree = dg)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff) (hg0 : 0 < g.eval 0)
    (ptX : (k : ℕ) → k < m → ℝ)
    (hptX_neg : ∀ (k : ℕ) (hk : k < m), ptX k hk < 0)
    (hptX_step : ∀ (k : ℕ) (hk : k + 1 < m), ptX k (by lia) < ptX (k + 1) hk)
    (hptX_lt : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b → ptX a ha < ptX b hb)
    (hd_eq : dg = df) (hlen2 : m = 2 * df - 1)
    (hf_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2 - 1) * f.eval (ptX j hj))
    (hg_sign : ∀ (j : ℕ) (hj : j < m),
      0 < (-1 : ℝ) ^ (df - j / 2 - j % 2) * g.eval (ptX j hj)) :
    HasSimpleNegativeRoots f ∧ HasSimpleNegativeRoots g ∧ StrictInterlaces f g := by
  obtain ⟨hrf0_ex, hrf_mid_ex, hrg_mid_ex, hrg_last_ex⟩ :=
    eq_bracket_root_intervals hdf1 hdf hflc hg0 ptX hptX_neg hptX_step hptX_lt hlen2 hf_sign hg_sign
  let rf : Fin f.natDegree → ℝ := fun k =>
    if hk0 : k.val = 0 then Classical.choose hrf0_ex
    else Classical.choose (hrf_mid_ex k.val (by lia) (by have := k.isLt; lia))
  let rg : Fin g.natDegree → ℝ := fun j =>
    if hjlt : j.val + 1 < df then Classical.choose (hrg_mid_ex j.val hjlt)
    else Classical.choose hrg_last_ex
  have hrf_root : ∀ k : Fin f.natDegree, f.eval (rf k) = 0 := fun k => by
    dsimp only [rf]; split_ifs with h0
    · exact (Classical.choose_spec hrf0_ex).2
    · exact (Classical.choose_spec (hrf_mid_ex k.val (by lia) (by have := k.isLt; lia))).2
  have hrg_root : ∀ j : Fin g.natDegree, g.eval (rg j) = 0 := fun j => by
    dsimp only [rg]; split_ifs with hlt
    · exact (Classical.choose_spec (hrg_mid_ex j.val hlt)).2
    · exact (Classical.choose_spec hrg_last_ex).2
  have hrf_lt_rg : ∀ i : Fin f.natDegree, rf i < rg (i.cast (by lia : f.natDegree = g.natDegree))
    := by
    intro i; have hi := i.isLt; dsimp only [rf, rg]
    by_cases h0 : i.val = 0 <;> by_cases hlt : (i.cast (by lia : f.natDegree = g.natDegree)).val +
      1 < df <;>
      simp only [h0, hlt, ↓reduceDIte]
    · exact lt_trans (Classical.choose_spec hrf0_ex).1
        (by have := (Classical.choose_spec (hrg_mid_ex i.val (by simp at hlt; lia))).1.1; simpa
          [h0] using this)
    · have h1 : df = 1 := by simp at hlt; lia
      exact lt_trans (Classical.choose_spec hrf0_ex).1 (by simpa [h1] using (Classical.choose_spec
        hrg_last_ex).1.1)
    · exact lt_trans (Classical.choose_spec (hrf_mid_ex i.val (by lia) (by lia))).1.2
        (by simpa using (Classical.choose_spec (hrg_mid_ex i.val (by simp at hlt; lia))).1.1)
    · have hidx : 2 * i.val = 2 * df - 2 := by simp at hlt; lia
      exact lt_trans (Classical.choose_spec (hrf_mid_ex i.val (by lia) (by lia))).1.2
        (by simpa [hidx] using (Classical.choose_spec hrg_last_ex).1.1)
  have hrg_lt_rf_next : ∀ (i j : Fin f.natDegree), i.val + 1 = j.val →
      rg (i.cast (by lia : f.natDegree = g.natDegree)) < rf j := by
    intro i j hij; have hj := j.isLt; dsimp only [rf, rg]
    have hj0 : j.val ≠ 0 := by lia
    have hilt : (i.cast (by lia : f.natDegree = g.natDegree)).val + 1 < df := by simp; lia
    simp only [hilt, hj0, ↓reduceDIte]
    have hhi := (Classical.choose_spec (hrg_mid_ex i.val (by lia))).1.2
    have hlo := (Classical.choose_spec (hrf_mid_ex j.val (by lia) (by lia))).1.1
    have hidx : 2 * i.val + 1 = 2 * j.val - 1 := by lia
    exact lt_trans (by simpa [hidx] using hhi) hlo
  have hrf_mono : StrictMono rf := by
    refine (strictMono_iff_forall_covBy rf).mpr fun i j hij => ?_
    exact (hrf_lt_rg i).trans (hrg_lt_rf_next i j (Nat.covBy_iff_add_one_eq.mp hij.coe_fin))
  have hrg_mono : StrictMono rg := by
    refine (strictMono_iff_forall_covBy rg).mpr fun i j hij => ?_
    have hval := Nat.covBy_iff_add_one_eq.mp hij.coe_fin
    have hi : i.val < f.natDegree := by lia
    have hj : j.val < f.natDegree := by lia
    have h := (hrg_lt_rf_next ⟨i.val, hi⟩ ⟨j.val, hj⟩ hval).trans (hrf_lt_rg ⟨j.val, hj⟩)
    simpa only [Fin.cast_mk] using h
  have hrf_neg : ∀ k : Fin f.natDegree, rf k < 0 := fun k => by
    dsimp only [rf]; split_ifs with h0
    · exact lt_trans (Classical.choose_spec hrf0_ex).1 (hptX_neg 0 (by lia))
    · exact lt_trans (Classical.choose_spec (hrf_mid_ex k.val (by lia) (by
        have := k.isLt
        lia))).1.2
        (hptX_neg (2 * k.val) (by lia))
  have hrg_neg : ∀ j : Fin g.natDegree, rg j < 0 := fun j => by
    dsimp only [rg]; split_ifs with hlt
    · exact lt_trans (Classical.choose_spec (hrg_mid_ex j.val hlt)).1.2 (hptX_neg (2 * j.val + 1)
      (by lia))
    · exact (Classical.choose_spec hrg_last_ex).1.2
  refine ⟨⟨hflc, rf, hrf_mono, fun k => ⟨hrf_neg k, hrf_root k⟩⟩,
          ⟨hglc, rg, hrg_mono, fun j => ⟨hrg_neg j, hrg_root j⟩⟩,
          ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono, hrf_root, hrg_root,
           Or.inr ⟨by lia, hrf_lt_rg, hrg_lt_rf_next⟩⟩⟩

/-- Master soundness theorem for pure-`Nat` alternating-bracket certificates:
    proves simple negative roots of both `f` and `g` AND `StrictInterlaces f g`. -/
theorem checkPairCert_sound {bf bg : List ℕ} {df dg : ℕ} {pts : List (ℕ × ℕ)}
    {f g : Polynomial ℝ} (hf_eq : polyOfNatList bf = f) (hg_eq : polyOfNatList bg = g)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff)
    (hg0 : 0 < g.eval 0)
    (hdf : f.natDegree = df) (hdg : g.natDegree = dg)
    (hok : checkPairCert bf bg df dg pts = true) :
    HasSimpleNegativeRoots f ∧ HasSimpleNegativeRoots g ∧ StrictInterlaces f g := by
  unfold checkPairCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hdf1, hdeg_disj, hlen⟩, hdec⟩, hsigns⟩
  have hadj := ptsDecreasing_adj pts hdec
  let ptX : (k : ℕ) → k < pts.length → ℝ := fun k hk => -((pts[k]).1 : ℝ) / ((pts[k]).2 : ℝ)
  have hptX_neg : ∀ (k : ℕ) (hk : k < pts.length), ptX k hk < 0 := fun k hk => by
    dsimp only [ptX]
    have hp := hadj.1 k hk
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hp.1)) (Nat.cast_pos.mpr hp.2)
  have hptX_step : ∀ (k : ℕ) (hk : k + 1 < pts.length), ptX k (by lia) < ptX (k + 1) hk := fun k hk
    => by
    dsimp only [ptX]
    have hp1 := hadj.1 k (by lia)
    have hp2 := hadj.1 (k + 1) hk
    have hq1 : (0 : ℝ) < ((pts[k]).2 : ℝ) := Nat.cast_pos.mpr hp1.2
    have hq2 : (0 : ℝ) < ((pts[k + 1]).2 : ℝ) := Nat.cast_pos.mpr hp2.2
    have hlt : ((pts[k + 1]).1 : ℝ) * ((pts[k]).2 : ℝ) < ((pts[k]).1 : ℝ) * ((pts[k + 1]).2 : ℝ) :=
      by
      exact_mod_cast hadj.2 k hk
    rw [div_lt_div_iff₀ hq1 hq2]; linarith
  have hptX_lt : ∀ (a b : ℕ) (ha : a < pts.length) (hb : b < pts.length), a < b → ptX a ha < ptX b
    hb := by
    intro a b ha hb hab
    induction b with
    | zero => lia
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt'
      · exact hptX_step a hb
      · exact lt_trans (ih (by lia) hlt') (hptX_step m hb)
  have hsign_pt : ∀ (j : ℕ) (hj : j < pts.length),
      let isSucc := decide (dg = df + 1)
      let k := j / 2
      let fExp := if isSucc then df - k - (j % 2) else df - k - 1
      let gExp := if isSucc then df - k else df - k - (j % 2)
      0 < (-1 : ℝ) ^ fExp * f.eval (ptX j hj) ∧ 0 < (-1 : ℝ) ^ gExp * g.eval (ptX j hj) := by
    intro j hj
    have hs := checkSignsAux_spec bf bg df (decide (dg = df + 1)) 0 pts hsigns j hj
    simp only [Nat.zero_add] at hs
    have hq := (hadj.1 j hj).2
    rw [← hf_eq, ← hg_eq]
    exact ⟨natSignOk_pow_sound hq hs.1, natSignOk_pow_sound hq hs.2⟩
  rcases hdeg_disj with hd_succ | hd_eq
  · -- Case `dg = df + 1`, `pts.length = 2 * df`
    have hlen2 : pts.length = 2 * df := by lia
    have hisSucc : decide (dg = df + 1) = true := decide_eq_true hd_succ
    have hf_sign : ∀ (j : ℕ) (hj : j < pts.length),
        0 < (-1 : ℝ) ^ (df - j / 2 - j % 2) * f.eval (ptX j hj) := fun j hj => by
      have h := (hsign_pt j hj).1; simp only [hisSucc, ↓reduceIte] at h; exact h
    have hg_sign : ∀ (j : ℕ) (hj : j < pts.length),
        0 < (-1 : ℝ) ^ (df - j / 2) * g.eval (ptX j hj) := fun j hj => by
      have h := (hsign_pt j hj).2; simp only [hisSucc, ↓reduceIte] at h; exact h
    -- Construct `rf k ∈ (ptX (2k), ptX (2k + 1))` for `k < df`
    exact roots_and_interlacing_of_succ_brackets hdf1 hdf hdg hflc hglc hg0
      ptX hptX_neg hptX_step hptX_lt
      hd_succ hlen2 hf_sign hg_sign
  · -- Case `dg = df` (`1 ≤ df`), `pts.length = 2 * df - 1`
    have hlen2 : pts.length = 2 * df - 1 := by lia
    have hisSucc : decide (dg = df + 1) = false := decide_eq_false (by lia)
    have hf_sign : ∀ (j : ℕ) (hj : j < pts.length),
        0 < (-1 : ℝ) ^ (df - j / 2 - 1) * f.eval (ptX j hj) := fun j hj => by
      have h := (hsign_pt j hj).1; simp only [hisSucc, Bool.false_eq_true, ↓reduceIte] at h; exact h
    have hg_sign : ∀ (j : ℕ) (hj : j < pts.length),
        0 < (-1 : ℝ) ^ (df - j / 2 - j % 2) * g.eval (ptX j hj) := fun j hj => by
      have h := (hsign_pt j hj).2; simp only [hisSucc, Bool.false_eq_true, ↓reduceIte] at h; exact h
    exact roots_and_interlacing_of_eq_brackets hdf1 hdf hdg hflc hglc hg0
      ptX hptX_neg hptX_step hptX_lt
      hd_eq hlen2 hf_sign hg_sign

/-! ### 3. Batch Runner Connected to `dp132Table` & Small Base Cases (`n = 0, 1, 2`) -/

/-- Check a contiguous batch of `(n, n + 1)` pairs starting at `n0` against a single `dp132Table
hi`. -/
def checkBatchTbl (tbl : List (List ℕ × List ℕ × List ℕ)) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | n, pts :: rest =>
    let bf := (tbl.getD n ([], [], [])).2.2
    let bg := (tbl.getD (n + 1) ([], [], [])).2.2
    checkPairCert bf bg (deg132 n) (deg132 (n + 1)) pts &&
    checkBatchTbl tbl (n + 1) rest

theorem checkBatchTbl_sound {hi : ℕ} :
    ∀ (n0 : ℕ) (batches : List (List (ℕ × ℕ))),
      1 ≤ n0 → n0 + batches.length ≤ hi →
      checkBatchTbl (dp132Table hi) n0 batches = true →
      ∀ n : ℕ, n0 ≤ n → n < n0 + batches.length →
        HasSimpleNegativeRoots (b132 n) ∧ HasSimpleNegativeRoots (b132 (n + 1)) ∧
        StrictInterlaces (b132 n) (b132 (n + 1))
  | _, [], _, _, _, _, hlo, hhi => by simp at hhi; lia
  | n0, pts :: rest, hn0, hle, hok, n, hlo, hhi => by
    simp only [checkBatchTbl, Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · have hbf : polyOfNatList ((dp132Table hi).getD n0 ([], [], [])).2.2 = b132 n0 := by
        rw [dp132Table_prefix hi n0 (by simp at hle; lia)]
        exact (dp132Table_spec n0).2.2
      have hbg : polyOfNatList ((dp132Table hi).getD (n0 + 1) ([], [], [])).2.2 = b132 (n0 + 1) :=
        by
        rw [dp132Table_prefix hi (n0 + 1) (by simp at hle; lia)]
        exact (dp132Table_spec (n0 + 1)).2.2
      exact checkPairCert_sound hbf hbg (b132_leadingCoeff_pos n0) (b132_leadingCoeff_pos (n0 + 1))
        (by rw [b132_eval_zero (n0 + 1) (by lia)]; positivity)
        (b132_natDegree n0) (b132_natDegree (n0 + 1)) hok.1
    · exact checkBatchTbl_sound (n0 + 1) rest (by lia) (by simp at hle ⊢; lia) hok.2 n
        (by lia) (by simp at hhi ⊢; lia)

/-- Base cases `n = 0, 1, 2` for `HasSimpleNegativeRoots (b132 n)` (degree `0`) and
    `StrictInterlaces (b132 2) (b132 3)`. -/
theorem b132_base_0_1_2 :
    HasSimpleNegativeRoots (b132 0) ∧ HasSimpleNegativeRoots (b132 1) ∧
    HasSimpleNegativeRoots (b132 2) ∧ StrictInterlaces (b132 2) (b132 3) := by
  have hdeg0 : (b132 0).natDegree = 0 := by rw [b132_zero, Polynomial.natDegree_one]
  have hdeg1 : (b132 1).natDegree = 0 := by rw [b132_one, Polynomial.natDegree_one]
  have hdeg2 : (b132 2).natDegree = 0 := by rw [b132_two]; simp
  have hdeg3 : (b132 3).natDegree = 1 := by rw [b132_natDegree 3]; rfl
  have h0 : HasSimpleNegativeRoots (b132 0) :=
    ⟨b132_leadingCoeff_pos 0, fun i => by rw [hdeg0] at i; exact Fin.elim0 i,
     fun i => by rw [hdeg0] at i; exact Fin.elim0 i, fun i => by rw [hdeg0] at i; exact Fin.elim0 i⟩
  have h1 : HasSimpleNegativeRoots (b132 1) :=
    ⟨b132_leadingCoeff_pos 1, fun i => by rw [hdeg1] at i; exact Fin.elim0 i,
     fun i => by rw [hdeg1] at i; exact Fin.elim0 i, fun i => by rw [hdeg1] at i; exact Fin.elim0 i⟩
  have h2 : HasSimpleNegativeRoots (b132 2) :=
    ⟨b132_leadingCoeff_pos 2, fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
     fun i => by rw [hdeg2] at i; exact Fin.elim0 i, fun i => by rw [hdeg2] at i; exact Fin.elim0 i⟩
  have h3root : (b132 3).eval (-(3 / 2 : ℝ)) = 0 := by rw [b132_three]; norm_num
  have h23 : StrictInterlaces (b132 2) (b132 3) := by
    refine ⟨b132_leadingCoeff_pos 2, b132_leadingCoeff_pos 3,
      fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
      fun _ => -(3 / 2 : ℝ),
      fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
      fun a b hab => by rw [hdeg3] at a b; lia,
      fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
      fun _ => h3root,
      Or.inl ⟨by lia, fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
        fun i => by rw [hdeg2] at i; exact Fin.elim0 i⟩⟩
  exact ⟨h0, h1, h2, h23⟩

/-! ### 4. Precomputed Rational Brackets (`3 ≤ n ≤ 59`, 2,223 Points) & Kernel `rfl` Verification -/

private def batch1Pts : List (List (ℕ × ℕ)) := [
  [(2, 1), (1, 1)],
  [(2, 1), (1, 1), (1, 3)],
  [(2, 1), (1, 1), (1, 2), (1, 5)],
  [(9, 1), (3, 1), (1, 1), (1, 2), (1, 3), (1, 8)],
  [(7, 1), (3, 1), (2, 1), (1, 1), (1, 3), (1, 4), (1, 13)],
  [(7, 1), (3, 1), (2, 1), (1, 1), (1, 2), (1, 4), (1, 6), (1, 19)],
  [(23, 1), (7, 1), (3, 1), (2, 1), (1, 1), (1, 2), (1, 3), (1, 6), (1, 8), (1, 26)],
  [(16, 1), (7, 1), (4, 1), (2, 1), (1, 1), (1, 2), (2, 5), (1, 3), (1, 8), (1, 10),
   (1, 36)],
  [(16, 1), (7, 1), (4, 1), (2, 1), (1, 1), (3, 4), (1, 2), (1, 3), (1, 4), (1, 10),
   (1, 13), (1, 47)],
  [(48, 1), (13, 1), (7, 1), (4, 1), (2, 1), (3, 2), (1, 1), (2, 3), (1, 2), (1, 4),
   (1, 5), (1, 13), (1, 16), (1, 60)],
  [(29, 1), (13, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 3), (1, 2), (1, 3),
   (1, 5), (1, 7), (1, 16), (1, 20), (1, 76)],
  [(29, 1), (11, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 4), (1, 2), (1, 3),
   (1, 4), (1, 7), (1, 8), (1, 20), (1, 25), (1, 94)],
  [(87, 1), (22, 1), (11, 1), (6, 1), (4, 1), (3, 1), (2, 1), (4, 3), (1, 1), (2, 3),
   (1, 2), (1, 4), (1, 5), (1, 8), (1, 10), (1, 25), (1, 30), (1, 114)],
  [(49, 1), (22, 1), (10, 1), (6, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 3),
   (1, 2), (1, 3), (2, 9), (1, 5), (1, 10), (1, 12), (1, 30), (1, 36), (1, 138)],
  [(49, 1), (18, 1), (10, 1), (6, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 3),
   (1, 2), (2, 5), (1, 3), (1, 5), (1, 6), (1, 12), (1, 14), (1, 36), (1, 42), (1, 164)],
  [(142, 1), (34, 1), (18, 1), (9, 1), (6, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1),
   (2, 3), (3, 5), (1, 2), (1, 3), (1, 4), (1, 6), (1, 8), (1, 14), (1, 17), (1, 42),
   (1, 49), (1, 194)],
  [(75, 1), (34, 1), (15, 1), (9, 1), (6, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1),
   (4, 5), (2, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 8), (1, 9), (1, 17), (1, 19),
   (1, 49), (1, 58), (1, 227)],
  [(75, 1), (26, 1), (15, 1), (9, 1), (6, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 3),
   (1, 1), (2, 3), (1, 2), (2, 5), (1, 3), (2, 9), (1, 5), (1, 9), (1, 10), (1, 19),
   (1, 22), (1, 58), (1, 66), (1, 264)],
  [(217, 1), (50, 1), (26, 1), (14, 1), (9, 1), (6, 1), (4, 1), (3, 1), (2, 1), (5, 3),
   (3, 2), (1, 1), (2, 3), (3, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 10),
   (1, 12), (1, 22), (1, 25), (1, 66), (1, 76), (1, 304)],
  [(110, 1), (50, 1), (22, 1), (14, 1), (8, 1), (6, 1), (4, 1), (3, 1), (5, 2), (2, 1),
   (3, 2), (1, 1), (4, 5), (2, 3), (1, 2), (1, 3), (2, 7), (1, 4), (1, 6), (1, 7),
   (1, 12), (1, 13), (1, 25), (1, 29), (1, 76), (1, 87), (1, 348)],
  [(110, 1), (37, 1), (22, 1), (12, 1), (8, 1), (6, 1), (4, 1), (3, 1), (5, 2), (2, 1),
   (3, 2), (6, 5), (1, 1), (2, 3), (1, 2), (2, 5), (1, 3), (1, 4), (1, 5), (1, 7),
   (1, 8), (1, 13), (1, 15), (1, 29), (1, 33), (1, 87), (1, 98), (1, 396)],
  [(314, 1), (70, 1), (37, 1), (19, 1), (12, 1), (8, 1), (6, 1), (4, 1), (3, 1), (5, 2),
   (2, 1), (3, 2), (4, 3), (1, 1), (2, 3), (3, 5), (1, 2), (3, 8), (1, 3), (2, 9),
   (1, 5), (1, 8), (1, 9), (1, 15), (1, 17), (1, 33), (1, 37), (1, 98), (1, 111), (1, 449)],
  [(153, 1), (70, 1), (30, 1), (19, 1), (11, 1), (8, 1), (6, 1), (4, 1), (3, 1), (5, 2),
   (2, 1), (3, 2), (4, 3), (1, 1), (3, 4), (2, 3), (1, 2), (2, 5), (1, 3), (1, 4),
   (1, 5), (1, 6), (1, 9), (1, 10), (1, 17), (1, 19), (1, 37), (1, 42), (1, 111), (1, 125),
   (1, 506)]
]

private def batch2Pts : List (List (ℕ × ℕ)) := [
  [(153, 1), (51, 1), (30, 1), (17, 1), (11, 1), (8, 1), (6, 1), (4, 1), (3, 1), (5, 2),
   (2, 1), (3, 2), (4, 3), (1, 1), (3, 4), (2, 3), (1, 2), (3, 7), (1, 3), (2, 7),
   (1, 4), (1, 6), (1, 7), (1, 10), (1, 11), (1, 19), (1, 21), (1, 42), (1, 47), (1, 125),
   (1, 139), (1, 567)],
  [(436, 1), (96, 1), (51, 1), (25, 1), (17, 1), (11, 1), (8, 1), (6, 1), (4, 1), (7, 2),
   (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (5, 6), (2, 3), (3, 5), (1, 2), (2, 5),
   (1, 3), (1, 4), (1, 5), (1, 7), (1, 8), (1, 11), (1, 13), (1, 21), (1, 24), (1, 47),
   (1, 52), (1, 139), (1, 155), (1, 634)],
  [(207, 1), (96, 1), (40, 1), (25, 1), (15, 1), (11, 1), (8, 1), (6, 1), (5, 1), (4, 1),
   (3, 1), (2, 1), (5, 3), (3, 2), (6, 5), (1, 1), (3, 4), (2, 3), (1, 2), (2, 5),
   (1, 3), (1, 4), (2, 9), (1, 5), (2, 15), (1, 8), (1, 13), (1, 14), (1, 24), (1, 26),
   (1, 52), (1, 58), (1, 155), (1, 172), (1, 705)],
  [(207, 1), (67, 1), (40, 1), (22, 1), (15, 1), (10, 1), (8, 1), (6, 1), (5, 1), (4, 1),
   (3, 1), (7, 3), (2, 1), (3, 2), (4, 3), (1, 1), (3, 4), (2, 3), (1, 2), (3, 7),
   (1, 3), (2, 7), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (1, 14), (1, 16), (1, 26),
   (1, 29), (1, 58), (1, 64), (1, 172), (1, 190), (1, 781)],
  [(587, 1), (126, 1), (67, 1), (33, 1), (22, 1), (14, 1), (10, 1), (7, 1), (6, 1), (5, 1),
   (4, 1), (3, 1), (5, 2), (2, 1), (3, 2), (4, 3), (1, 1), (4, 5), (2, 3), (3, 5),
   (1, 2), (2, 5), (1, 3), (3, 11), (1, 4), (1, 6), (1, 7), (1, 9), (1, 10), (1, 16),
   (1, 17), (1, 29), (1, 32), (1, 64), (1, 70), (1, 190), (1, 210), (1, 863)],
  [(272, 1), (126, 1), (51, 1), (33, 1), (19, 1), (14, 1), (10, 1), (7, 1), (6, 1), (5, 1),
   (4, 1), (3, 1), (5, 2), (2, 1), (3, 2), (4, 3), (1, 1), (4, 5), (3, 4), (2, 3),
   (1, 2), (2, 5), (3, 8), (1, 3), (1, 4), (1, 5), (2, 13), (1, 7), (1, 10), (1, 11),
   (1, 17), (1, 19), (1, 32), (1, 35), (1, 70), (1, 77), (1, 210), (1, 231), (1, 950)],
  [(272, 1), (87, 1), (51, 1), (28, 1), (19, 1), (13, 1), (10, 1), (7, 1), (6, 1), (5, 1),
   (4, 1), (3, 1), (5, 2), (2, 1), (3, 2), (4, 3), (1, 1), (7, 8), (3, 4), (2, 3),
   (1, 2), (4, 9), (2, 5), (1, 3), (1, 4), (2, 9), (1, 5), (1, 7), (1, 8), (1, 11),
   (1, 12), (1, 19), (1, 21), (1, 35), (1, 39), (1, 77), (1, 84), (1, 231), (1, 253), (1, 1043)],
  [(769, 1), (162, 1), (87, 1), (41, 1), (28, 1), (17, 1), (13, 1), (9, 1), (7, 1), (6, 1),
   (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (5, 3), (3, 2), (6, 5), (1, 1), (4, 5),
   (2, 3), (3, 5), (1, 2), (2, 5), (1, 3), (2, 7), (1, 4), (1, 5), (1, 6), (1, 8),
   (1, 9), (1, 12), (1, 13), (1, 21), (1, 23), (1, 39), (1, 42), (1, 84), (1, 92), (1, 253),
   (1, 276), (1, 1142)],
  [(350, 1), (162, 1), (65, 1), (41, 1), (24, 1), (17, 1), (12, 1), (9, 1), (7, 1), (6, 1),
   (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (5, 3), (3, 2), (5, 4), (1, 1), (4, 5),
   (3, 4), (2, 3), (1, 2), (2, 5), (3, 8), (1, 3), (1, 4), (1, 5), (2, 11), (1, 6),
   (2, 17), (1, 9), (1, 13), (1, 15), (1, 23), (1, 25), (1, 42), (1, 46), (1, 92), (1, 101),
   (1, 276), (1, 301), (1, 1247)],
  [(350, 1), (110, 1), (65, 1), (35, 1), (24, 1), (16, 1), (12, 1), (9, 1), (7, 1), (6, 1),
   (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (5, 3), (3, 2), (5, 4), (1, 1), (6, 7),
   (3, 4), (2, 3), (1, 2), (5, 11), (2, 5), (1, 3), (1, 4), (3, 13), (1, 5), (1, 6),
   (1, 7), (1, 9), (1, 10), (1, 15), (1, 16), (1, 25), (1, 27), (1, 46), (1, 50), (1, 101),
   (1, 109), (1, 301), (1, 327), (1, 1358)],
  [(986, 1), (205, 1), (110, 1), (52, 1), (35, 1), (22, 1), (16, 1), (11, 1), (9, 1), (7, 1),
   (6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (5, 3), (3, 2), (4, 3), (7, 6),
   (1, 1), (4, 5), (2, 3), (3, 5), (1, 2), (3, 7), (1, 3), (3, 10), (1, 4), (2, 9),
   (1, 5), (1, 7), (1, 8), (1, 10), (1, 11), (1, 16), (1, 17), (1, 27), (1, 29), (1, 50),
   (1, 54), (1, 109), (1, 119), (1, 327), (1, 355), (1, 1476)],
  [(441, 1), (205, 1), (81, 1), (52, 1), (30, 1), (22, 1), (15, 1), (11, 1), (9, 1), (7, 1),
   (6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (7, 4), (3, 2), (4, 3), (6, 5),
   (1, 1), (4, 5), (3, 4), (2, 3), (1, 2), (3, 7), (2, 5), (1, 3), (2, 7), (1, 4),
   (1, 5), (1, 6), (2, 15), (1, 8), (1, 11), (1, 12), (1, 17), (1, 19), (1, 29), (1, 31),
   (1, 54), (1, 59), (1, 119), (1, 128), (1, 355), (1, 384), (1, 1600)],
  [(441, 1), (137, 1), (81, 1), (43, 1), (30, 1), (20, 1), (15, 1), (11, 1), (9, 1), (7, 1),
   (6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (7, 3), (2, 1), (3, 2), (4, 3), (6, 5),
   (1, 1), (5, 6), (3, 4), (2, 3), (1, 2), (5, 11), (2, 5), (4, 11), (1, 3), (1, 4),
   (1, 5), (2, 11), (1, 6), (1, 8), (1, 9), (1, 12), (1, 13), (1, 19), (1, 20), (1, 31),
   (1, 34), (1, 59), (1, 63), (1, 128), (1, 139), (1, 384), (1, 415), (1, 1730)]
]

private def batch3Pts : List (List (ℕ × ℕ)) := [
  [(1239, 1), (254, 1), (137, 1), (64, 1), (43, 1), (26, 1), (20, 1), (14, 1), (11, 1), (8, 1),
   (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (7, 3), (2, 1), (3, 2), (4, 3),
   (5, 4), (1, 1), (5, 6), (3, 4), (2, 3), (3, 5), (1, 2), (3, 7), (2, 5), (1, 3),
   (1, 4), (3, 13), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (1, 13), (1, 14), (1, 20),
   (1, 22), (1, 34), (1, 37), (1, 63), (1, 68), (1, 139), (1, 149), (1, 415), (1, 447), (1, 1868)],
  [(546, 1), (254, 1), (100, 1), (64, 1), (37, 1), (26, 1), (18, 1), (14, 1), (11, 1), (8, 1),
   (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (7, 3), (2, 1), (5, 3), (3, 2),
   (5, 4), (1, 1), (8, 9), (3, 4), (5, 7), (2, 3), (6, 11), (1, 2), (2, 5), (1, 3),
   (2, 7), (1, 4), (2, 9), (1, 5), (2, 13), (1, 7), (2, 19), (1, 10), (1, 14), (1, 15),
   (1, 22), (1, 23), (1, 37), (1, 39), (1, 68), (1, 73), (1, 149), (1, 161), (1, 447), (1, 481),
   (1, 2013)],
  [(546, 1), (167, 1), (100, 1), (52, 1), (37, 1), (24, 1), (18, 1), (13, 1), (11, 1), (8, 1),
   (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (8, 3), (5, 2), (2, 1), (5, 3), (3, 2),
   (4, 3), (7, 6), (1, 1), (5, 6), (3, 4), (2, 3), (3, 5), (1, 2), (2, 5), (3, 8),
   (1, 3), (3, 11), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (1, 11), (1, 15),
   (1, 16), (1, 23), (1, 25), (1, 39), (1, 42), (1, 73), (1, 79), (1, 161), (1, 173), (1, 481),
   (1, 517), (1, 2165)],
  [(1533, 1), (310, 1), (167, 1), (77, 1), (52, 1), (32, 1), (24, 1), (17, 1), (13, 1), (10, 1),
   (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2), (2, 1), (5, 3),
   (3, 2), (4, 3), (6, 5), (1, 1), (5, 6), (3, 4), (2, 3), (3, 5), (1, 2), (3, 7),
   (2, 5), (1, 3), (2, 7), (1, 4), (1, 5), (2, 11), (1, 6), (2, 15), (1, 8), (1, 11),
   (1, 12), (1, 16), (1, 17), (1, 25), (1, 27), (1, 42), (1, 45), (1, 79), (1, 85), (1, 173),
   (1, 185), (1, 517), (1, 554), (1, 2325)],
  [(667, 1), (310, 1), (121, 1), (77, 1), (44, 1), (32, 1), (22, 1), (17, 1), (13, 1), (10, 1),
   (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2), (2, 1), (5, 3),
   (3, 2), (4, 3), (6, 5), (1, 1), (7, 8), (3, 4), (2, 3), (3, 5), (5, 9), (1, 2),
   (2, 5), (1, 3), (3, 10), (1, 4), (2, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
   (1, 12), (1, 13), (1, 17), (1, 19), (1, 27), (1, 29), (1, 45), (1, 49), (1, 85), (1, 91),
   (1, 185), (1, 198), (1, 554), (1, 593), (1, 2492)],
  [(667, 1), (202, 1), (121, 1), (63, 1), (44, 1), (28, 1), (22, 1), (16, 1), (13, 1), (10, 1),
   (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2), (2, 1), (7, 4),
   (3, 2), (4, 3), (5, 4), (10, 9), (1, 1), (4, 5), (2, 3), (5, 8), (3, 5), (1, 2),
   (2, 5), (3, 8), (1, 3), (2, 7), (1, 4), (3, 14), (1, 5), (2, 13), (1, 7), (1, 9),
   (1, 10), (1, 13), (1, 14), (1, 19), (1, 20), (1, 29), (1, 31), (1, 49), (1, 52), (1, 91),
   (1, 97), (1, 198), (1, 212), (1, 593), (1, 634), (1, 2667)],
  [(1870, 1), (375, 1), (202, 1), (93, 1), (63, 1), (38, 1), (28, 1), (20, 1), (16, 1), (12, 1),
   (10, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2), (9, 4),
   (2, 1), (5, 3), (3, 2), (5, 4), (7, 6), (1, 1), (4, 5), (3, 4), (2, 3), (3, 5),
   (1, 2), (4, 9), (2, 5), (1, 3), (2, 7), (3, 11), (1, 4), (1, 5), (1, 6), (1, 7),
   (1, 8), (2, 19), (1, 10), (2, 27), (1, 14), (1, 20), (1, 21), (1, 31), (1, 33), (1, 52),
   (1, 55), (1, 97), (1, 103), (1, 212), (1, 226), (1, 634), (1, 677), (1, 2850)],
  [(805, 1), (375, 1), (145, 1), (93, 1), (52, 1), (38, 1), (26, 1), (20, 1), (15, 1), (12, 1),
   (10, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2), (7, 3),
   (2, 1), (5, 3), (3, 2), (4, 3), (7, 6), (1, 1), (6, 7), (3, 4), (2, 3), (3, 5),
   (5, 9), (1, 2), (2, 5), (1, 3), (5, 16), (2, 7), (1, 4), (1, 5), (2, 11), (1, 6),
   (2, 15), (1, 8), (1, 10), (1, 11), (1, 14), (1, 15), (1, 21), (1, 23), (1, 33), (1, 35),
   (1, 55), (1, 59), (1, 103), (1, 110), (1, 226), (1, 241), (1, 677), (1, 722), (1, 3042)],
  [(805, 1), (242, 1), (145, 1), (74, 1), (52, 1), (34, 1), (26, 1), (19, 1), (15, 1), (12, 1),
   (10, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2), (7, 3),
   (2, 1), (5, 3), (3, 2), (4, 3), (6, 5), (1, 1), (6, 7), (4, 5), (2, 3), (5, 8),
   (3, 5), (1, 2), (2, 5), (3, 8), (1, 3), (3, 10), (1, 4), (2, 9), (1, 5), (1, 6),
   (1, 7), (1, 8), (1, 9), (1, 11), (1, 12), (1, 15), (1, 16), (1, 23), (1, 24), (1, 35),
   (1, 38), (1, 59), (1, 63), (1, 110), (1, 117), (1, 241), (1, 257), (1, 722), (1, 769), (1, 3241)]
]

private def batch4Pts : List (List (ℕ × ℕ)) := [
  [(2253, 1), (448, 1), (242, 1), (110, 1), (74, 1), (45, 1), (34, 1), (23, 1), (19, 1), (14, 1),
   (12, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2),
   (7, 3), (2, 1), (5, 3), (3, 2), (4, 3), (6, 5), (1, 1), (9, 10), (4, 5), (3, 4),
   (2, 3), (3, 5), (1, 2), (4, 9), (2, 5), (4, 11), (1, 3), (2, 7), (1, 4), (3, 14),
   (1, 5), (3, 19), (1, 7), (2, 17), (1, 9), (2, 23), (1, 12), (1, 16), (1, 17), (1, 24),
   (1, 26), (1, 38), (1, 40), (1, 63), (1, 67), (1, 117), (1, 125), (1, 257), (1, 273), (1, 769),
   (1, 817), (1, 3450)],
  [(960, 1), (448, 1), (171, 1), (110, 1), (62, 1), (45, 1), (30, 1), (23, 1), (17, 1), (14, 1),
   (11, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2),
   (7, 3), (2, 1), (7, 4), (3, 2), (4, 3), (5, 4), (9, 8), (1, 1), (5, 6), (3, 4),
   (2, 3), (3, 5), (5, 9), (1, 2), (3, 7), (2, 5), (1, 3), (2, 7), (1, 4), (2, 9),
   (1, 5), (1, 6), (2, 13), (1, 7), (1, 9), (1, 10), (1, 12), (1, 13), (1, 17), (1, 19),
   (1, 26), (1, 27), (1, 40), (1, 42), (1, 67), (1, 71), (1, 125), (1, 132), (1, 273), (1, 290),
   (1, 817), (1, 868), (1, 3667)],
  [(960, 1), (286, 1), (171, 1), (88, 1), (62, 1), (39, 1), (30, 1), (22, 1), (17, 1), (13, 1),
   (11, 1), (9, 1), (8, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2), (3, 1), (5, 2),
   (7, 3), (2, 1), (7, 4), (5, 3), (3, 2), (5, 4), (7, 6), (1, 1), (5, 6), (4, 5),
   (2, 3), (5, 8), (3, 5), (1, 2), (3, 7), (2, 5), (1, 3), (3, 10), (1, 4), (4, 17),
   (1, 5), (2, 11), (1, 6), (1, 7), (1, 8), (2, 19), (1, 10), (1, 13), (1, 14), (1, 19),
   (1, 20), (1, 27), (1, 29), (1, 42), (1, 45), (1, 71), (1, 75), (1, 132), (1, 140), (1, 290),
   (1, 307), (1, 868), (1, 921), (1, 3893)],
  [(2684, 1), (529, 1), (286, 1), (129, 1), (88, 1), (53, 1), (39, 1), (27, 1), (22, 1), (16, 1),
   (13, 1), (11, 1), (9, 1), (8, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2), (3, 1),
   (5, 2), (7, 3), (2, 1), (7, 4), (5, 3), (3, 2), (4, 3), (7, 6), (1, 1), (7, 8),
   (4, 5), (3, 4), (2, 3), (3, 5), (1, 2), (5, 11), (2, 5), (3, 8), (1, 3), (2, 7),
   (1, 4), (2, 9), (1, 5), (3, 17), (1, 6), (2, 15), (1, 8), (1, 10), (1, 11), (1, 14),
   (1, 15), (1, 20), (1, 21), (1, 29), (1, 31), (1, 45), (1, 48), (1, 75), (1, 80), (1, 140),
   (1, 149), (1, 307), (1, 326), (1, 921), (1, 975), (1, 4127)],
  [(1134, 1), (529, 1), (201, 1), (129, 1), (72, 1), (53, 1), (35, 1), (27, 1), (20, 1), (16, 1),
   (13, 1), (11, 1), (9, 1), (8, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2), (3, 1),
   (8, 3), (5, 2), (2, 1), (7, 4), (5, 3), (3, 2), (4, 3), (6, 5), (13, 12), (1, 1),
   (5, 6), (3, 4), (2, 3), (3, 5), (5, 9), (1, 2), (3, 7), (2, 5), (1, 3), (2, 7),
   (3, 11), (1, 4), (3, 14), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 11), (1, 12),
   (1, 15), (1, 16), (1, 21), (1, 22), (1, 31), (1, 32), (1, 48), (1, 50), (1, 80), (1, 84),
   (1, 149), (1, 157), (1, 326), (1, 345), (1, 975), (1, 1032), (1, 4372)],
  [(1134, 1), (336, 1), (201, 1), (102, 1), (72, 1), (46, 1), (35, 1), (25, 1), (20, 1), (16, 1),
   (13, 1), (10, 1), (9, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2), (3, 1),
   (8, 3), (5, 2), (2, 1), (9, 5), (5, 3), (3, 2), (4, 3), (6, 5), (8, 7), (1, 1),
   (5, 6), (3, 4), (2, 3), (5, 8), (3, 5), (1, 2), (3, 7), (2, 5), (1, 3), (5, 16),
   (2, 7), (1, 4), (2, 9), (1, 5), (1, 6), (2, 13), (1, 7), (2, 17), (1, 9), (2, 23),
   (1, 12), (1, 16), (1, 17), (1, 22), (1, 23), (1, 32), (1, 34), (1, 50), (1, 53), (1, 84),
   (1, 89), (1, 157), (1, 166), (1, 345), (1, 364), (1, 1032), (1, 1092), (1, 4625)],
  [(3168, 1), (620, 1), (336, 1), (151, 1), (102, 1), (61, 1), (46, 1), (32, 1), (25, 1), (19, 1),
   (16, 1), (12, 1), (10, 1), (9, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2),
   (3, 1), (8, 3), (5, 2), (9, 4), (2, 1), (5, 3), (3, 2), (4, 3), (5, 4), (8, 7),
   (1, 1), (6, 7), (3, 4), (5, 7), (2, 3), (3, 5), (1, 2), (5, 11), (2, 5), (3, 8),
   (1, 3), (3, 10), (1, 4), (4, 17), (1, 5), (3, 16), (1, 6), (1, 7), (1, 8), (1, 9),
   (1, 10), (1, 12), (1, 13), (1, 17), (1, 18), (1, 23), (1, 25), (1, 34), (1, 36), (1, 53),
   (1, 56), (1, 89), (1, 94), (1, 166), (1, 176), (1, 364), (1, 385), (1, 1092), (1, 1153), (1,
     4889)]
]

private def batch5Pts : List (List (ℕ × ℕ)) := [
  [(1327, 1), (620, 1), (234, 1), (151, 1), (84, 1), (61, 1), (40, 1), (32, 1), (23, 1), (19, 1),
   (15, 1), (12, 1), (10, 1), (9, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2),
   (3, 1), (8, 3), (5, 2), (9, 4), (2, 1), (5, 3), (3, 2), (4, 3), (5, 4), (7, 6),
   (1, 1), (6, 7), (4, 5), (3, 4), (2, 3), (3, 5), (5, 9), (1, 2), (3, 7), (2, 5),
   (4, 11), (1, 3), (2, 7), (1, 4), (2, 9), (1, 5), (2, 11), (1, 6), (3, 22), (1, 8),
   (2, 19), (1, 10), (1, 13), (1, 14), (1, 18), (1, 19), (1, 25), (1, 26), (1, 36), (1, 38),
   (1, 56), (1, 59), (1, 94), (1, 99), (1, 176), (1, 186), (1, 385), (1, 406), (1, 1153), (1, 1216),
   (1, 5162)],
  [(1327, 1), (391, 1), (234, 1), (118, 1), (84, 1), (53, 1), (40, 1), (29, 1), (23, 1), (18, 1),
   (15, 1), (12, 1), (10, 1), (9, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1), (7, 2),
   (3, 1), (8, 3), (5, 2), (9, 4), (2, 1), (7, 4), (3, 2), (7, 5), (4, 3), (7, 6),
   (1, 1), (9, 10), (4, 5), (3, 4), (2, 3), (5, 8), (3, 5), (1, 2), (3, 7), (2, 5),
   (3, 8), (1, 3), (2, 7), (3, 11), (1, 4), (3, 14), (1, 5), (1, 6), (1, 7), (2, 15),
   (1, 8), (1, 10), (1, 11), (2, 27), (1, 14), (1, 19), (1, 20), (1, 26), (1, 27), (1, 38),
   (1, 40), (1, 59), (1, 63), (1, 99), (1, 105), (1, 186), (1, 196), (1, 406), (1, 428), (1, 1216),
   (1, 1282), (1, 5445)],
  [(3707, 1), (721, 1), (391, 1), (174, 1), (118, 1), (70, 1), (53, 1), (36, 1), (29, 1), (22, 1),
   (18, 1), (14, 1), (12, 1), (10, 1), (9, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1),
   (7, 2), (10, 3), (3, 1), (5, 2), (7, 3), (2, 1), (7, 4), (5, 3), (3, 2), (4, 3),
   (6, 5), (11, 10), (1, 1), (6, 7), (3, 4), (5, 7), (2, 3), (3, 5), (1, 2), (6, 13),
   (2, 5), (3, 8), (1, 3), (4, 13), (2, 7), (1, 4), (2, 9), (1, 5), (1, 6), (2, 13),
   (1, 7), (1, 8), (1, 9), (2, 21), (1, 11), (1, 14), (1, 15), (1, 20), (1, 21), (1, 27),
   (1, 29), (1, 40), (1, 42), (1, 63), (1, 66), (1, 105), (1, 110), (1, 196), (1, 206), (1, 428),
   (1, 450), (1, 1282), (1, 1350), (1, 5738)],
  [(1542, 1), (721, 1), (271, 1), (174, 1), (96, 1), (70, 1), (46, 1), (36, 1), (27, 1), (22, 1),
   (17, 1), (14, 1), (12, 1), (10, 1), (8, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1),
   (7, 2), (10, 3), (3, 1), (5, 2), (7, 3), (2, 1), (7, 4), (5, 3), (3, 2), (4, 3),
   (6, 5), (8, 7), (1, 1), (6, 7), (4, 5), (3, 4), (2, 3), (3, 5), (5, 9), (1, 2),
   (4, 9), (2, 5), (4, 11), (1, 3), (2, 7), (1, 4), (3, 13), (1, 5), (3, 16), (1, 6),
   (3, 20), (1, 7), (2, 17), (1, 9), (1, 11), (1, 12), (1, 15), (1, 16), (1, 21), (1, 22),
   (1, 29), (1, 30), (1, 42), (1, 45), (1, 66), (1, 69), (1, 110), (1, 116), (1, 206), (1, 217),
   (1, 450), (1, 474), (1, 1350), (1, 1421), (1, 6042)],
  [(1542, 1), (451, 1), (271, 1), (136, 1), (96, 1), (60, 1), (46, 1), (33, 1), (27, 1), (20, 1),
   (17, 1), (14, 1), (12, 1), (10, 1), (8, 1), (7, 1), (6, 1), (11, 2), (5, 1), (4, 1),
   (7, 2), (10, 3), (3, 1), (5, 2), (7, 3), (2, 1), (7, 4), (5, 3), (3, 2), (4, 3),
   (5, 4), (8, 7), (1, 1), (8, 9), (4, 5), (3, 4), (2, 3), (3, 5), (4, 7), (1, 2),
   (4, 9), (3, 7), (2, 5), (1, 3), (2, 7), (3, 11), (1, 4), (2, 9), (1, 5), (2, 11),
   (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 12), (1, 13), (1, 16), (1, 17), (1, 22),
   (1, 23), (1, 30), (1, 32), (1, 45), (1, 47), (1, 69), (1, 73), (1, 116), (1, 122), (1, 217),
   (1, 228), (1, 474), (1, 498), (1, 1421), (1, 1494), (1, 6356)]
]

private def allPts359 : List (List (ℕ × ℕ)) :=
  batch1Pts ++ batch2Pts ++ batch3Pts ++ batch4Pts ++ batch5Pts

private theorem all_pts_3_59_length : allPts359.length = 57 := by rfl

private theorem cert_all_3_59 :
    checkBatchTbl (dp132Table 60) 3 allPts359 = true := by
  decide +kernel

/-- Combined finite certificate theorem for `3 ≤ n ≤ 59` (pure kernel `rfl`, zero `native_decide`).
-/
theorem b132_finite_certs_3_59 (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 59) :
    HasSimpleNegativeRoots (b132 n) ∧ HasSimpleNegativeRoots (b132 (n + 1)) ∧
    StrictInterlaces (b132 n) (b132 (n + 1)) :=
  checkBatchTbl_sound 3 allPts359 (by lia)
    (by rw [all_pts_3_59_length]) cert_all_3_59 n h1
    (by rw [all_pts_3_59_length]; lia)

/-- **Finite-Range Main Theorem 1A (`n ≤ 59`):** `B_n(t; 132)` has simple strictly negative real
roots
    for every `n ≤ 59`. -/
theorem b132_hasSimpleNegativeRoots_of_le_59 (n : ℕ) (hn : n ≤ 59) :
    HasSimpleNegativeRoots (b132 n) := by
  match n with
  | 0 => exact b132_base_0_1_2.1
  | 1 => exact b132_base_0_1_2.2.1
  | 2 => exact b132_base_0_1_2.2.2.1
  | m + 3 => exact (b132_finite_certs_3_59 (m + 3) (by lia) hn).1

/-- **Finite-Range Main Theorem 1B (`2 ≤ n ≤ 59`):** `B_n(t; 132) ≺_strict B_{n+1}(t; 132)` for
every
    `2 ≤ n ≤ 59`. -/
theorem b132_strictInterlaces_of_le_59 (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 59) :
    StrictInterlaces (b132 n) (b132 (n + 1)) := by
  rcases eq_or_lt_of_le h1 with rfl | hgt
  · exact b132_base_0_1_2.2.2.2
  · exact (b132_finite_certs_3_59 n (by lia) h2).2.2

end RealRooted.BigDescents132.Lee
