module

import RealRooted.Hadamard.Kostov.RootReal
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
public import RealRooted.Hadamard.Kostov.Bernstein

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted
namespace Kostov

/-- `F` has `k` strict sign changes at increasing points of `(0,1)`. -/
def Alt (F : ℝ[X]) (k : ℕ) : Prop :=
  ∃ p : ℕ → ℝ, 0 < p 0 ∧ p k < 1 ∧ (∀ i < k, p i < p (i + 1)) ∧
    ∀ i < k, F.eval (p i) * F.eval (p (i + 1)) < 0

lemma chain_le {α : Type*} [Preorder α] {p : ℕ → α} {k : ℕ}
    (h : ∀ i < k, p i < p (i + 1)) :
    ∀ i j, i ≤ j → j ≤ k → p i ≤ p j := by
  intro i j hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by lia)).trans (h j (by lia)).le

lemma chain_lt {α : Type*} [Preorder α] {p : ℕ → α} {k : ℕ}
    (h : ∀ i < k, p i < p (i + 1)) :
    ∀ i j, i < j → j ≤ k → p i < p j := by
  exact fun i j hij hjk => lt_of_lt_of_le (h i (by lia)) (chain_le h (i + 1) j hij hjk)

lemma moebius_lt {a b : ℝ} (hab : a < b) (hb : b < 1) : a / (1 - a) < b / (1 - b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma Alt.mono {F : ℝ[X]} {k k' : ℕ} (h : Alt F k) (hk : k' ≤ k) : Alt F k' := by
  obtain ⟨p, h0, h1, hinc, halt⟩ := h
  exact ⟨p, h0, lt_of_le_of_lt (chain_le hinc k' k hk le_rfl) h1, fun i hi => hinc i (by lia),
    fun i hi => halt i (by lia)⟩

lemma exists_root_of_mul_neg (R : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : R.eval a * R.eval b < 0) : ∃ r, a < r ∧ r < b ∧ R.eval r = 0 :=
  (exists_isRoot_Ioo_of_eval_mul_neg hab h).imp fun _ hr => ⟨hr.1.1, hr.1.2, hr.2⟩

/-- A nonzero polynomial with `k` strict sign changes has degree at least `k`. -/
lemma le_natDegree_of_alt (R : ℝ[X]) (hR : R ≠ 0) (p : ℕ → ℝ) (k : ℕ)
    (hinc : ∀ i < k, p i < p (i + 1)) (halt : ∀ i < k, R.eval (p i) * R.eval (p (i + 1)) < 0) :
    k ≤ R.natDegree := by
  obtain ⟨s, rfl, hs⟩ := exists_finset_roots_of_strict_sign_changes_nat hinc halt
  exact (Finset.card_le_card fun r hr => Multiset.mem_toFinset.mpr
    ((mem_roots hR).mpr (hs r hr).1)).trans ((Multiset.toFinset_card_le _).trans (card_roots' R))

lemma mul_neg_of_sign_eq_neg {a b : ℝ} (ha : a ≠ 0)
    (h : SignType.sign a = -SignType.sign b) : a * b < 0 := by
  rcases opp_sign_cases h ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_neg_of_neg_of_pos h1 h2
  · exact mul_neg_of_pos_of_neg h1 h2

lemma mul_pos_of_not_sign_eq_neg {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ¬ SignType.sign a = -SignType.sign b) : 0 < a * b := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · exact mul_pos_of_neg_of_neg ha hb
  · exfalso; apply h; rw [sign_neg ha, sign_pos hb]
  · exfalso; apply h; rw [sign_neg hb, sign_pos ha]; rfl
  · exact mul_pos ha hb

/-- The sign variations of the coefficients are realised by an increasing chain of
indices with strictly alternating coefficients, ending at the leading coefficient. -/
lemma signVariations_alt_idx : ∀ (N : ℕ) (P : ℝ[X]), P.support.card = N → P ≠ 0 →
    ∃ idx : ℕ → ℕ, (∀ i < P.signVariations, idx i < idx (i + 1)) ∧
      idx P.signVariations = P.natDegree ∧
      (∀ i ≤ P.signVariations, P.coeff (idx i) ≠ 0) ∧
      (∀ i < P.signVariations, P.coeff (idx i) * P.coeff (idx (i + 1)) < 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P hN hP0
  have hsv := signVariations_eq_eraseLead_add_ite hP0
  have hld : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  by_cases hE : P.eraseLead = 0
  · have h0 : P.signVariations = 0 := by
      rw [hsv, hE, ite_eq_right]
      · simp
      · simp only [leadingCoeff_zero, sign_zero, neg_zero]
        exact sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP0)
    refine ⟨fun _ => P.natDegree, ?_, by simp, fun _ _ => hld, ?_⟩ <;> simp_all
  set E := P.eraseLead with hE_def
  have hEd : E.natDegree < P.natDegree :=
    (eraseLead_natDegree_lt_or_eraseLead_eq_zero P).resolve_right hE
  have hNpos : 0 < N := by rw [← hN]; exact Finset.card_pos.mpr (support_nonempty.mpr hP0)
  obtain ⟨idE, hinc, hlast, hnz, halt⟩ := ih (N - 1) (by lia) E
    (by rw [hE_def, card_support_eraseLead, hN]) hE
  have hlt (i) (hi : i ≤ E.signVariations) : idE i < P.natDegree :=
    lt_of_le_of_lt (hlast ▸ chain_le hinc i _ hi le_rfl) hEd
  have hc (i) (hi : i ≤ E.signVariations) : P.coeff (idE i) = E.coeff (idE i) := by
    rw [hE_def, eraseLead_coeff_of_ne _ (hlt i hi).ne]
  have hle : P.signVariations ≤ E.signVariations + 1 :=
    signVariations_le_eraseLead_succ P
  refine ⟨fun i => if i < P.signVariations then idE i else P.natDegree, ?_,
    by simp, ?_, ?_⟩
  · intro i hi
    simp only [ite_eq_left hi]
    split
    · exact hinc i (by lia)
    · exact hlt i (by lia)
  · intro i _
    dsimp only
    split
    · rw [hc i (by lia)]
      exact hnz i (by lia)
    · exact hld
  · intro i hi
    simp only [ite_eq_left hi]
    rw [hc i (by lia)]
    split
    · rw [hc (i + 1) (by lia)]
      exact halt i (by lia)
    · by_cases h : SignType.sign P.leadingCoeff = -SignType.sign E.leadingCoeff
      · rw [ite_eq_left h] at hsv
        rw [show i = E.signVariations by lia, hlast, mul_comm]
        exact mul_neg_of_sign_eq_neg hld h
      · rw [ite_eq_right h] at hsv
        have hneg := halt i (by lia)
        rw [show i + 1 = E.signVariations by lia, hlast] at hneg
        have hpos := mul_pos_of_not_sign_eq_neg hld (leadingCoeff_ne_zero.mpr hE) h
        change 0 < P.coeff P.natDegree * E.coeff E.natDegree at hpos
        by_contra! hge
        have hs := sq_pos_of_ne_zero hld
        nlinarith [mul_nonneg hge hpos.le, mul_neg_of_neg_of_pos hneg hs]

/-- Roots produced by strict sign changes. -/
lemma exists_roots_of_alt (R : ℝ[X]) (p : ℕ → ℝ) (k : ℕ)
    (hinc : ∀ i < k, p i < p (i + 1)) (halt : ∀ i < k, R.eval (p i) * R.eval (p (i + 1)) < 0) :
    ∃ s : Finset ℝ, s.card = k ∧ ∀ r ∈ s, R.eval r = 0 ∧ p 0 < r ∧ r < p k :=
  exists_finset_roots_of_strict_sign_changes_nat hinc halt

/-- **Variation diminishing for sign changes.**  If `B_n F` has `k` strict sign changes in
`(0,1)`, so does `F` (for `F` vanishing at `0` and `1`). -/
lemma Alt.of_bernOp {n : ℕ} (hn : 2 ≤ n) {F : ℝ[X]} (h0 : F.eval 0 = 0) (h1 : F.eval 1 = 0)
    {k : ℕ} (h : Alt (bernOp n F) k) : Alt F k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ => 1 / 2, by norm_num, by norm_num, by simp, by simp⟩
  obtain ⟨a, ha0, ha1, hinc, halt⟩ := h
  let p := coeffPoly n F
  let t (i : ℕ) := a i / (1 - a i)
  have hlt (i) (hi : i ≤ k) := (chain_le hinc i k hi le_rfl).trans_lt ha1
  have htinc : ∀ i < k, t i < t (i + 1) :=
    fun i hi => moebius_lt (hinc i hi) (hlt _ hi)
  have hpalt (i) (hi : i < k) : p.eval (t i) * p.eval (t (i + 1)) < 0 := by
    have H := halt i hi
    rw [bernOp_eval_eq _ _ _ (hlt i hi.le).ne, bernOp_eval_eq _ _ _ (hlt _ hi).ne,
      mul_mul_mul_comm] at H
    exact neg_of_mul_neg_right H (mul_nonneg (pow_nonneg (sub_nonneg.mpr (hlt i hi.le).le) _)
      (pow_nonneg (sub_nonneg.mpr (hlt _ hi).le) _))
  have hp : p ≠ 0 := by
    intro heq
    simpa [heq] using hpalt 0 hk
  obtain ⟨s, hs, hs'⟩ := exists_roots_of_alt p t k htinc hpalt
  have hcount := card_le_countP_roots p hp s fun r hr => by
    obtain ⟨hroot, hlt', -⟩ := hs' r hr
    exact ⟨hroot, (div_pos ha0 (sub_pos.mpr (hlt 0 (Nat.zero_le _)))).trans hlt'⟩
  have hsv : k ≤ p.signVariations := hs ▸ hcount.trans (roots_countP_pos_le_signVariations p)
  obtain ⟨idx, hiinc, -, hnz, halt'⟩ := signVariations_alt_idx _ p rfl hp
  have hrange (i) (hi : i ≤ k) : 0 < idx i ∧ idx i < n := by
    have hne := hnz i (hi.trans hsv)
    simp only [p, coeffPoly_coeff] at hne
    split at hne
    · have hzero : idx i ≠ 0 := by intro h; simp [h, h0] at hne
      have htop : idx i ≠ n := by intro h; simp [h, div_self hn0.ne', h1] at hne
      lia
    · contradiction
  refine ⟨fun i => (idx i : ℝ) / n, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by exact_mod_cast (hrange 0 (Nat.zero_le _)).1) hn0
  · exact (div_lt_one hn0).mpr (by exact_mod_cast (hrange k le_rfl).2)
  · exact fun i hi => div_lt_div_of_pos_right (by exact_mod_cast hiinc i (hi.trans_le hsv)) hn0
  · intro i hi
    have H := halt' i (hi.trans_le hsv)
    simp only [p, coeffPoly_coeff, ite_eq_left (hrange i hi.le).2.le,
      ite_eq_left (hrange (i + 1) hi).2.le] at H
    rw [mul_mul_mul_comm] at H
    exact neg_of_mul_neg_left H (by positivity)

lemma Alt.of_bernOp_pow {n : ℕ} (hn : 2 ≤ n) : ∀ (r : ℕ) (F : ℝ[X]), F.eval 0 = 0 →
    F.eval 1 = 0 → ∀ k, Alt (((bernOp n) ^ r) F) k → Alt F k := by
  intro r
  induction r with
  | zero => intro F _ _ k h; simpa using h
  | succ r ih =>
    intro F h0 h1 k h
    rw [pow_succ, mul_apply_eq_comp] at h
    exact Alt.of_bernOp hn h0 h1 (ih (bernOp n F) (by rw [bernOp_eval_zero, h0])
      (by rw [bernOp_eval_one n (by lia), h1]) k h)

/-- Sorted version of `eigPoly_eq_prod`. -/
lemma eigPoly_eq_prod_sorted (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃ z : Fin (m - 2) → ℝ, StrictMono z ∧ (∀ i, 0 < z i ∧ z i < 1) ∧
      eigPoly n m = X * (X - C 1) * ∏ i, (X - C (z i)) := by
  obtain ⟨z₀, hinj, hz01, hG⟩ := eigPoly_eq_prod n m hm hmn
  refine ⟨z₀ ∘ Tuple.sort z₀,
    (Tuple.monotone_sort z₀).strictMono_of_injective (hinj.comp (Equiv.injective _)),
    fun i => hz01 _, ?_⟩
  rw [hG]
  congr 1
  exact (Equiv.prod_comp (Tuple.sort z₀) fun j => X - C (z₀ j)).symm

/-- `X (X - 1) ∏ (X - z_i)` with increasing `z_i ∈ (0,1)` has `k` strict sign changes in
`(0,1)`. -/
lemma alt_of_prod {k : ℕ} (z : Fin k → ℝ) (hz : StrictMono z)
    (hz01 : ∀ i, 0 < z i ∧ z i < 1) :
    Alt (X * (X - C 1) * ∏ i, (X - C (z i))) k := by
  set e : ℕ → ℝ := fun i => if i = 0 then 0 else if h : i - 1 < k then z ⟨i - 1, h⟩ else 1
    with he
  have he0 : e 0 = 0 := by simp [he]
  have hek : e (k + 1) = 1 := by simp [he]
  have he_z : ∀ l : Fin k, e (l + 1) = z l := by intro l; simp [he, l.2]
  have he_inc : ∀ i < k + 1, e i < e (i + 1) := by
    intro i hi
    cases i with
    | zero =>
      by_cases hk : 0 < k
      · simpa [he, hk] using (hz01 ⟨0, hk⟩).1
      · simp [he, hk]
    | succ i =>
      have hik : i < k := by lia
      change e (i + 1) < e (i + 1 + 1)
      rw [he_z ⟨i, hik⟩]
      by_cases h : i + 1 < k
      · rw [he_z ⟨i + 1, h⟩]
        exact hz (Fin.mk_lt_mk.mpr (by lia))
      · simpa [he, h] using (hz01 ⟨i, hik⟩).2
  have he_mono := chain_le he_inc
  let q : ℕ → ℝ := fun i => (e i + e (i + 1)) / 2
  have hq1 (i) (hi : i ≤ k) : e i < q i := left_lt_add_div_two.mpr (he_inc i (by lia))
  have hq2 (i) (hi : i ≤ k) : q i < e (i + 1) := add_div_two_lt_right.mpr (he_inc i (by lia))
  have hq0 (i) (hi : i ≤ k) : 0 < q i :=
    he0 ▸ (he_mono 0 i (Nat.zero_le _) (by lia)).trans_lt (hq1 i hi)
  have hqlt (i) (hi : i ≤ k) : q i < 1 :=
    (hq2 i hi).trans_le ((he_mono (i + 1) (k + 1) (by lia) le_rfl).trans_eq hek)
  have hinc (i) (hi : i < k) := (hq2 i hi.le).trans (hq1 (i + 1) hi)
  have hneg (i) (hi : i ≤ k) : q i * (q i - 1) < 0 :=
    mul_neg_of_pos_of_neg (hq0 i hi) (sub_neg.mpr (hqlt i hi))
  refine ⟨q, hq0 0 (Nat.zero_le _), hqlt k le_rfl, hinc, fun i hi => ?_⟩
  simp only [eval_mul, eval_X, eval_sub, eval_C, eval_prod]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, hi⟩)]
  refine mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (hneg i hi.le) (hneg _ hi))
    (mul_neg_of_neg_of_pos ?_ (Finset.prod_pos ?_))
  · rw [← he_z]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hq2 i hi.le)) (sub_pos.mpr (hq1 _ hi))
  intro l hl
  have hne : l.val ≠ i := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
  rw [← he_z]
  rcases lt_or_gt_of_ne hne with h | h
  · have hleft := (he_mono (l + 1) i h (by lia)).trans_lt (hq1 i hi.le)
    exact mul_pos (sub_pos.mpr hleft) (sub_pos.mpr (hleft.trans (hinc i hi)))
  · have hright := (hq2 (i + 1) hi).trans_le (he_mono (i + 2) (l + 1) (by lia) (by lia))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hinc i hi).trans hright)) (sub_neg.mpr hright)

lemma alt_zero (F : ℝ[X]) : Alt F 0 :=
  ⟨fun _ => 1 / 2, by norm_num, by norm_num, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩

lemma eigPoly_alt (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) : Alt (eigPoly n m) (m - 2) := by
  obtain ⟨z, hz, hz01, hG⟩ := eigPoly_eq_prod_sorted n m hm hmn
  rw [hG]; exact alt_of_prod z hz hz01

/-- For `m < d ≤ n`, every combination `G_d - c G_m` has at least `m - 2` strict sign changes
in `(0,1)` (forward iteration of the Bernstein operator, where `G_m` dominates, plus variation
diminishing). -/
lemma alt_comb_gen (n m d : ℕ) (hm : 2 ≤ m) (hmd : m < d) (hdn : d ≤ n) (c : ℝ) :
    Alt (eigPoly n d - c • eigPoly n m) (m - 2) := by
  by_cases hc : c = 0
  · simpa [hc] using (eigPoly_alt n d (by lia) hdn).mono (by lia)
  rcases Nat.eq_zero_or_pos (m - 2) with hk | hk
  · simpa [hk] using alt_zero (eigPoly n d - c • eigPoly n m)
  set k := m - 2 with hkdef
  set f := eigPoly n m with hf
  set g := eigPoly n d with hg
  set H := g - c • f with hH
  have hH0 : H.eval 0 = 0 := by
    simp [hH, hf, hg, eigPoly_eval_zero n m hm (by lia), eigPoly_eval_zero n d (by lia) hdn]
  have hH1 : H.eval 1 = 0 := by
    simp [hH, hf, hg, eigPoly_eval_one n m hm (by lia), eigPoly_eval_one n d (by lia) hdn]
  obtain ⟨q, hq0, hq1, hqinc, hqalt⟩ := eigPoly_alt n m hm (by lia)
  have hfq : ∀ i ≤ k, f.eval (q i) ≠ 0 := fun i hi => by
    rcases hi.lt_or_eq with h | h
    · exact left_ne_zero_of_mul (hqalt i h).ne
    · rw [h]
      simpa [Nat.sub_add_cancel hk] using right_ne_zero_of_mul (hqalt (k - 1) (by lia)).ne
  have hμ : 0 < mu n m := mu_pos n m (by lia)
  set D : ℕ → ℝ := fun r => -(c * (mu n m) ^ r) with hD
  have hD0 : ∀ r, D r ≠ 0 := fun r => neg_ne_zero.mpr (mul_ne_zero hc (pow_ne_zero _ hμ.ne'))
  have hS : ∀ (r : ℕ) (y : ℝ), (((bernOp n) ^ r) H).eval y / D r =
      f.eval y - (mu n d / mu n m) ^ r * (g.eval y / c) := fun r y => by
    rw [hH, map_sub, map_smul, hg, hf, bernOp_pow_eigPoly n m hm (by lia),
      bernOp_pow_eigPoly n d (by lia) hdn, smul_smul]
    simp only [eval_sub, eval_smul, smul_eq_mul, hD, div_pow]
    field_simp; ring
  have hT : ∀ y : ℝ, Filter.Tendsto (fun r : ℕ => (((bernOp n) ^ r) H).eval y / D r)
      Filter.atTop (nhds (f.eval y)) := fun y => by
    simp_rw [hS]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (mu_pos n d hdn).le hμ.le)
      ((div_lt_one hμ).2 (mu_lt_of_lt n m d (by lia) hmd hdn))).mul_const
      (g.eval y / c)).const_sub (f.eval y)
  have hev : ∀ i ∈ Finset.range (k + 1), ∀ᶠ r in Filter.atTop,
      0 < (((bernOp n) ^ r) H).eval (q i) / D r * f.eval (q i) := fun i hi =>
    ((hT (q i)).mul_const _).eventually_const_lt
      (mul_self_pos.2 (hfq i (by simpa [Nat.lt_succ_iff] using hi)))
  obtain ⟨r, hr⟩ := ((Filter.eventually_all_finset _).mpr hev).exists
  refine Alt.of_bernOp_pow (n := n) (by lia) r H hH0 hH1 k ⟨q, hq0, hq1, hqinc, fun i hi => ?_⟩
  have h12 := mul_pos (hr i (Finset.mem_range.mpr (by lia)))
    (hr (i + 1) (Finset.mem_range.mpr (by lia)))
  refine neg_of_mul_pos_left ?_ (hqalt i hi).le
  convert mul_pos h12 (sq_pos_of_ne_zero (hD0 r)) using 1
  field_simp [hD0 r]
  rfl

/-- Every combination `G_{m+1} - c G_m` has at least `m - 2` strict sign changes in `(0,1)`. -/
lemma alt_comb (n m : ℕ) (hm : 2 ≤ m) (hmn : m + 1 ≤ n) (c : ℝ) :
    Alt (eigPoly n (m + 1) - c • eigPoly n m) (m - 2) :=
  alt_comb_gen n m (m + 1) hm (by lia) hmn c

/-- If `p(s) = p'(s) = 0` then `(X - s)^2 ∣ p`. -/
lemma sq_dvd_of_eval_deriv (p : ℝ[X]) (s : ℝ) (h : p.eval s = 0)
    (h' : (derivative p).eval s = 0) : (X - C s) ^ 2 ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [← le_rootMultiplicity_iff hp]
  lia [(one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨h, h'⟩]

/-- Dividing out a factor that is nonpositive on `(0,1)` keeps the strict sign changes in
`(0,1)`, so the degree of the cofactor is at least their number. -/
lemma add_natDegree_le_of_alt_of_eq_mul {F P Q : ℝ[X]} (hF : F ≠ 0) (hFPQ : F = P * Q)
    (hP : ∀ y, 0 < y → y < 1 → P.eval y ≤ 0) {k : ℕ} (halt : Alt F k) :
    k + P.natDegree ≤ F.natDegree := by
  obtain ⟨hP0, hQ0⟩ := mul_ne_zero_iff.mp (hFPQ ▸ hF)
  obtain ⟨p, hp0, hp1, hinc, halt⟩ := halt
  have hw (i : ℕ) (hi : i ≤ k) : P.eval (p i) ≤ 0 :=
    hP _ (hp0.trans_le (chain_le hinc 0 i (Nat.zero_le _) hi))
      ((chain_le hinc i k hi le_rfl).trans_lt hp1)
  have hk := le_natDegree_of_alt Q hQ0 p k hinc fun i hi => by
    have := halt i hi
    rw [hFPQ, eval_mul, eval_mul] at this
    by_contra! hge
    nlinarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hw i hi.le) (hw (i + 1) hi)) hge]
  rw [hFPQ, natDegree_mul hP0 hQ0]
  lia

/-- A polynomial vanishing at `0`, `1` and doubly at an interior point `t`, with `k` strict sign
changes in `(0,1)`, has degree at least `k + 4`. -/
lemma double_root_degree (F : ℝ[X]) (hF : F ≠ 0) (h0 : F.eval 0 = 0) (h1 : F.eval 1 = 0)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hFt : F.eval t = 0)
    (hF't : (derivative F).eval t = 0) (k : ℕ) (halt : Alt F k) : k + 4 ≤ F.natDegree := by
  have hcop : ∀ a b : ℝ, a ≠ b → IsCoprime (X - C a) (X - C b) := fun a b hab =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  obtain ⟨F4, hFeq'⟩ : (X - C 0) * (X - C 1) * (X - C t) ^ 2 ∣ F :=
    IsCoprime.mul_dvd ((hcop 0 t ht0.ne).pow_right.mul_left (hcop 1 t ht1.ne').pow_right)
      (IsCoprime.mul_dvd (hcop 0 1 (by norm_num)) (dvd_iff_isRoot.mpr h0)
        (dvd_iff_isRoot.mpr h1))
      (sq_dvd_of_eval_deriv F t hFt hF't)
  have h := add_natDegree_le_of_alt_of_eq_mul hF hFeq' (fun y hy0 hy1 => by
    simp only [eval_mul, eval_X, eval_sub, eval_C, eval_pow]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)) halt
  have hP : ((X - C 0) * (X - C 1) * (X - C t) ^ 2 : ℝ[X]).natDegree = 4 := by compute_degree!
  lia

/-- If `f` has no double zero at `t` and no combination `g - c • f` has a double zero at `t`,
then the Wronskian `f g' - f' g` does not vanish at `t`. -/
lemma wronskian_eval_ne_zero {f g : ℝ[X]} {t : ℝ}
    (hf : f.eval t = 0 → (derivative f).eval t ≠ 0)
    (hH : ∀ c : ℝ, (g - c • f).eval t = 0 → (derivative (g - c • f)).eval t = 0 → False) :
    (f * derivative g - derivative f * g).eval t ≠ 0 := by
  intro hW
  simp only [eval_sub, eval_mul] at hW
  by_cases hft : f.eval t = 0
  · have hf't := hf hft
    have hgt : g.eval t = 0 := by simpa [hft, hf't] using hW
    refine hH ((derivative g).eval t / (derivative f).eval t) (by simp [hgt, hft]) ?_
    simp [hf't]
  · refine hH (g.eval t / f.eval t) (by simp [hft]) ?_
    simp only [derivative_sub, derivative_smul, eval_sub, eval_smul, smul_eq_mul]
    field_simp
    linear_combination hW

/-- The Wronskian `G_m G_{m+1}' - G_m' G_{m+1}` has no zero in `(0,1)`: otherwise a suitable
combination `G_{m+1} - c G_m` would have a double zero there, which is incompatible with its
`m - 2` sign changes and its degree. -/
lemma wronskian_ne_zero (n m : ℕ) (hm : 2 ≤ m) (hmn : m + 1 ≤ n) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1) :
    (eigPoly n m * derivative (eigPoly n (m + 1)) -
      derivative (eigPoly n m) * eigPoly n (m + 1)).eval t ≠ 0 := by
  set f := eigPoly n m with hf
  set g := eigPoly n (m + 1) with hg
  obtain ⟨hfmon, hfdeg, -⟩ := eigPoly_spec n m hm (by lia)
  obtain ⟨-, hgdeg, -⟩ := eigPoly_spec n (m + 1) (by lia) hmn
  have hf0 := eigPoly_eval_zero n m hm (by lia)
  have hf1 := eigPoly_eval_one n m hm (by lia)
  have hH : ∀ c : ℝ, (g - c • f).eval t = 0 →
      (derivative (g - c • f)).eval t = 0 → False := by
    intro c h h'
    have hne : g - c • f ≠ 0 := by
      intro h0
      have := natDegree_smul_le c f
      rw [← sub_eq_zero.mp h0] at this
      lia
    have := double_root_degree (g - c • f) hne
      (by simp [hf, hg, eigPoly_eval_zero n (m + 1) (by lia) hmn, hf0])
      (by simp [hf, hg, eigPoly_eval_one n (m + 1) (by lia) hmn, hf1]) t ht0 ht1 h h' (m - 2)
      (alt_comb n m hm hmn c)
    have := natDegree_sub_le g (c • f)
    have := natDegree_smul_le c f
    lia
  refine wronskian_eval_ne_zero (fun hft h' => ?_) hH
  have := double_root_degree f hfmon.ne_zero hf0 hf1 t ht0 ht1 hft h' (m - 2)
    (eigPoly_alt n m hm (by lia))
  lia

/-- Sturm separation: if the Wronskian `f g' - f' g` has no zero in `(lo, hi)`, then between
two zeros of `g` in `(lo, hi)` there is a zero of `f` (Rolle applied to `g / f`). -/
lemma exists_zero_between_of_wronskian_ne_zero {f g : ℝ[X]} {lo hi : ℝ}
    (hW : ∀ t, lo < t → t < hi → (f * derivative g - derivative f * g).eval t ≠ 0)
    {a b : ℝ} (ha0 : lo < a) (hab : a < b) (hb1 : b < hi) (hga : g.eval a = 0)
    (hgb : g.eval b = 0) :
    ∃ t, a < t ∧ t < b ∧ f.eval t = 0 := by
  by_contra! hno
  have hfne : ∀ x ∈ Set.Icc a b, f.eval x ≠ 0 := by
    intro x ⟨h1, h2⟩ h
    rcases eq_or_lt_of_le h1 with rfl | h1
    · exact hW _ ha0 (by linarith) (by simp [h, hga])
    rcases eq_or_lt_of_le h2 with rfl | h2
    · exact hW _ (by linarith) hb1 (by simp [h, hgb])
    exact hno x h1 h2 h
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_deriv_eq_zero hab
    (g.continuous.continuousOn.div f.continuous.continuousOn hfne) (by simp [hga, hgb])
  have hfc := hfne c ⟨hc1.le, hc2.le⟩
  rw [deriv_div g.differentiableAt f.differentiableAt hfc] at hc
  exact hW c (by linarith) (by linarith) (by simpa [hfc, mul_comm] using hc)

/-- Between two zeros of `G_{m+1}` in `(0,1)` there is a zero of `G_m` (Rolle). -/
lemma zero_between (n m : ℕ) (hm : 2 ≤ m) (hmn : m + 1 ≤ n) (a b : ℝ) (ha0 : 0 < a)
    (hab : a < b) (hb1 : b < 1) (hga : (eigPoly n (m + 1)).eval a = 0)
    (hgb : (eigPoly n (m + 1)).eval b = 0) :
    ∃ t, a < t ∧ t < b ∧ (eigPoly n m).eval t = 0 :=
  exists_zero_between_of_wronskian_ne_zero (wronskian_ne_zero n m hm hmn) ha0 hab hb1 hga hgb

lemma interlace_of_between {k : ℕ} (z : Fin k → ℝ) (u : Fin (k + 1) → ℝ)
    (hz : StrictMono z)
    (hu : StrictMono u) (hbet : ∀ i : Fin k, ∃ l, u i.castSucc < z l ∧ z l < u i.succ) :
    ∀ i, u i.castSucc < z i ∧ z i < u i.succ := by
  choose σ hσ using hbet
  have hσm : StrictMono σ := fun i i' hii' ↦ hz.lt_iff_lt.mp (by
    linarith [(hσ i).2, (hσ i').1, hu.monotone (Fin.succ_le_castSucc_iff.mpr hii')])
  intro i
  simpa [hσm.apply_eq] using hσ i

end Kostov
end RealRooted
