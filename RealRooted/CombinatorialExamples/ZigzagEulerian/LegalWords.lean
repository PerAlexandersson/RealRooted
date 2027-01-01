module

public import RealRooted.CenteredEulerian.Coefficients
import Mathlib.Tactic

/-!
# Legal words with increasing letter bounds

We cut at the first positive position with a legal suffix. This gives
a unique first indecomposable block and a legal remainder. After division
by the alphabet size in each position, the block counts give the negative
coefficients of the reciprocal of the legal word series.
-/

@[expose] public section

open Finset PowerSeries RealRooted.CenteredEulerian

noncomputable section

namespace RealRooted.ZigzagEulerian.LegalWords

variable (a : ℕ → ℕ)

/-- At position `i` we may choose any letter strictly below `a i`. -/
def Legal : ℕ → List ℕ → Prop
  | _, [] => True
  | i, x :: w => x < a i ∧ Legal (i + 1) w

/-- All legal words of length `n` starting at position `i`. -/
def words (i : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (range (a i) ×ˢ words (i + 1) n).image (fun p => p.1 :: p.2)

private theorem mem_words (i n : ℕ) (w : List ℕ) :
    w ∈ words a i n ↔ w.length = n ∧ Legal a i w := by
  induction n generalizing i w with
  | zero => cases w <;> simp [words, Legal]
  | succ n ih =>
    cases w <;> simp [words, Legal, ih, and_left_comm, and_comm]

private theorem count_words (i n : ℕ) :
    #(words a i n) = ∏ j ∈ range n, a (i + j) := by
  induction n generalizing i with
  | zero => simp [words]
  | succ n ih =>
    rw [words, card_image_of_injective _ (by rintro ⟨x, w⟩ ⟨y, v⟩ h; simpa using h),
      card_product, card_range, ih, prod_range_succ', mul_comm]
    simp only [Nat.add_zero, Nat.add_right_comm i 1]
    simp only [Nat.add_assoc]

private theorem append_legal (ha : Monotone a) (u v : List ℕ)
    (hu : Legal a 0 u) (hv : Legal a 0 v) : Legal a 0 (u ++ v) := by
  have shift (w : List ℕ) (i j : ℕ) (h : i ≤ j) (hw : Legal a i w) : Legal a j w := by
    induction w generalizing i j with
    | nil => trivial
    | cons x w ih => exact ⟨lt_of_lt_of_le hw.1 (ha h), ih _ _ (by lia) hw.2⟩
  suffices ∀ i, Legal a i u → Legal a i (u ++ v) from this 0 hu
  clear hu
  induction u with
  | nil => exact fun i _ => shift v 0 i (Nat.zero_le _) hv
  | cons x u ih => exact fun i h => ⟨h.1, ih _ h.2⟩

private theorem legal_prefix (u v : List ℕ) (i : ℕ) (h : Legal a i (u ++ v)) : Legal a i u := by
  induction u generalizing i with
  | nil => trivial
  | cons x u ih => exact ⟨h.1, ih _ h.2⟩

/-- A legal block admits no internal cut with a legal suffix. -/
def blocks (n : ℕ) : Finset (List ℕ) := by
  classical
  exact (words a 0 n).filter fun w => ∀ j, 0 < j → j < n → ¬ Legal a 0 (w.drop j)

private theorem mem_blocks (n : ℕ) (w : List ℕ) :
    w ∈ blocks a n ↔ (w.length = n ∧ Legal a 0 w) ∧
      ∀ j, 0 < j → j < n → ¬ Legal a 0 (w.drop j) := by
  classical
  rw [blocks, mem_filter, mem_words]

private theorem least_cut {i : ℕ} {u v : List ℕ} (hu : u ∈ blocks a (i + 1))
    (hv : Legal a 0 v) :
    IsLeast {j | 0 < j ∧ Legal a 0 ((u ++ v).drop j)} (i + 1) := by
  obtain ⟨⟨hl, _⟩, hb⟩ := (mem_blocks _ _ _).mp hu
  refine ⟨⟨by lia, by simpa [← hl] using hv⟩, ?_⟩
  rintro j ⟨hj, h⟩
  by_contra! hlt
  rw [List.drop_append_of_le_length (by lia)] at h
  exact hb j hj hlt (legal_prefix a _ _ _ h)

theorem factor_count (ha : Monotone a) (n : ℕ) :
    #(words a 0 (n + 1)) = ∑ i ∈ range (n + 1), #(blocks a (i + 1)) * #(words a 0 (n - i)) := by
  classical
  let s := (range (n + 1)).sigma fun i => blocks a (i + 1) ×ˢ words a 0 (n - i)
  let f : (Σ _ : ℕ, List ℕ × List ℕ) → List ℕ := fun p => p.2.1 ++ p.2.2
  have he : s.image f = words a 0 (n + 1) := by
    ext w
    simp only [s, mem_image, mem_sigma, mem_product, mem_words, mem_blocks, mem_range,
      Sigma.exists, Prod.exists, f]
    constructor
    · rintro ⟨i, u, v, ⟨hi, ⟨⟨hl, hu⟩, _⟩, hl', hv⟩, rfl⟩
      exact ⟨by rw [List.length_append]; lia, append_legal a ha u v hu hv⟩
    · rintro ⟨hl, hw⟩
      have ex : ∃ j, 0 < j ∧ Legal a 0 (w.drop j) :=
        ⟨n + 1, by lia, by rw [← hl, List.drop_length]; trivial⟩
      have hj := Nat.find_spec ex
      have ht := Nat.find_min' ex (m := n + 1)
        ⟨by lia, by rw [← hl, List.drop_length]; trivial⟩
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj.1.ne'
      rw [hi] at hj ht
      refine ⟨i, w.take (i + 1), w.drop (i + 1), ⟨by lia,
        ⟨⟨by rw [List.length_take, min_eq_left (by lia)],
        legal_prefix a _ (w.drop (i + 1)) _ (by simpa using hw)⟩, ?_⟩,
        by rw [List.length_drop]; lia, hj.2⟩, List.take_append_drop _ _⟩
      intro j hj₀ hj₁ he
      have hu := append_legal a ha _ _ he hj.2
      rw [← List.drop_append_of_le_length (by simp; lia), List.take_append_drop] at hu
      have := Nat.find_min' ex ⟨hj₀, hu⟩
      lia
  have hinj : Set.InjOn f s := by
    rintro ⟨i, u, v⟩ h ⟨j, x, y⟩ h' heq
    simp only [s, mem_coe, mem_sigma, mem_product, mem_words] at h h'
    change u ++ v = x ++ y at heq
    have hi := least_cut a h.2.1 h.2.2.2
    rw [heq] at hi
    have hij := Nat.succ.inj (hi.unique (least_cut a h'.2.1 h'.2.2.2))
    subst j
    have hu := ((mem_blocks _ _ _).mp h.2.1).1.1
    have hx := ((mem_blocks _ _ _).mp h'.2.1).1.1
    have huv := congrArg (List.take (i + 1)) heq
    rw [← hu, List.take_left, hu, ← hx, List.take_left] at huv
    subst x
    have hv := List.append_cancel_left heq
    subst y
    rfl
  rw [← he, card_image_of_injOn hinj, card_sigma]
  simp only [card_product]


/-- The probability of allowing the next letter at position `j`, starting at zero. -/
def fraction (j : ℕ) : ℝ := (2 * j + 1 : ℝ) ^ 2 / ((2 * j + 2) * (2 * j + 3))

private theorem common_alphabet (n : ℕ) :
    ∃ (M : ℕ) (b : ℕ → ℕ), 0 < M ∧ Monotone b ∧
      ∀ j < n, (b j : ℝ) = M * fraction j := by
  let d (j : ℕ) := (2 * j + 2) * (2 * j + 3)
  let M := ∏ j ∈ range n, d j
  have hm : 0 < M := prod_pos fun i _ => by unfold d; positivity
  have hf : Monotone fraction := by
    apply monotone_nat_of_le_succ
    intro i
    unfold fraction
    push_cast
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  refine ⟨M, fun j => ⌊(M : ℝ) * fraction j⌋₊, hm, fun i j h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hf h) (by positivity)), ?_⟩
  intro j hj
  obtain ⟨t, ht⟩ := dvd_prod_of_mem d (mem_range.mpr hj)
  have he : (M : ℝ) * fraction j = (↑(t * (2 * j + 1) ^ 2 : ℕ) : ℝ) := by
    unfold M fraction
    rw [ht]
    unfold d
    push_cast
    field_simp
  simp only [he, Nat.floor_natCast]

private theorem coeff_shift (i : ℕ) : coeff i fT = coeff (i + 1) fS := by
  rw [fS_eq_X_mul, coeff_succ_X_mul]

private theorem word_fraction {M n : ℕ} (hm : 0 < M)
    (ha : ∀ j < n, (a j : ℝ) = M * fraction j) :
    (#(words a 0 n) : ℝ) / (M : ℝ) ^ n = coeff (2 * n) fT := by
  rw [count_words]
  simp only [zero_add]
  induction n with
  | zero => simp [coeff_shift, coeff_fS_one]
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_mul, ha n (by lia), pow_succ,
      show 2 * (n + 1) = 2 * n + 2 by lia, coeff_shift, coeff_fS_succ, ic_rec]
    specialize ih fun j hj => ha j (by lia)
    rw [coeff_shift, coeff_fS_succ] at ih
    rw [show (↑(∏ j ∈ range n, a j) : ℝ) =
      ic (2 * n) / (↑(2 * n : ℕ) + 1) * (M : ℝ) ^ n from
      (div_eq_iff (by positivity)).mp ih]
    unfold fraction
    push_cast
    field_simp
    ring

/-- Reciprocal of the legal word series `fT`. -/
def kernel : ℝ⟦X⟧ := fT * hS

private theorem kernel_zero : coeff 0 kernel = 1 := by
  rw [kernel, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_fT,
    ← coeff_zero_eq_constantCoeff_apply, coeff_hS_zero, one_mul]

private theorem even_fT : IsEvenPS fT := by
  apply isEvenPS_of_coeff
  intro n hn
  rw [coeff_shift, isOddPS_fS.coeff_even (by
    rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr hn)]

private theorem conv (n : ℕ) :
    coeff (2 * (n + 1)) fT = ∑ j ∈ range (n + 1),
      -coeff (2 * (j + 1)) kernel * coeff (2 * (n - j)) fT := by
  have he : fT * kernel = 1 := by
    rw [kernel, ← mul_assoc, ← sq, ← AtS, AtS_mul_hS]
  have h := congrArg (coeff (2 * (n + 1))) he
  rw [coeff_mul, coeff_one, ite_eq_right (by lia),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only at h
  rw [← sum_subset (s₁ := (range (n + 2)).image (2 * ·))
    (fun i hi => by simp at hi ⊢; lia) (fun i hmem hi => by
      have : ¬ Even i := fun ⟨r, hr⟩ =>
        hi (mem_image.mpr ⟨r, mem_range.mpr (by simp at hmem; lia), by lia⟩)
      rw [even_fT.coeff_odd (Nat.not_even_iff_odd.mp this), zero_mul]),
    sum_image (by intro a _ b _ hab; lia), sum_range_succ, Nat.sub_self,
    kernel_zero, mul_one] at h
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h), ← sum_range_reflect,
    ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by lia, show 2 * (n + 1) - 2 * (n - j) = 2 * (j + 1) by lia]
  ring

/-- The nonconstant coefficients of `1 - kernel` count first blocks. -/
theorem block_fraction {M n : ℕ} (hm : 0 < M) (hmono : Monotone a)
    (ha : ∀ j < n + 1, (a j : ℝ) = M * fraction j) :
    (#(blocks a (n + 1)) : ℝ) / (M : ℝ) ^ (n + 1) = -coeff (2 * (n + 1)) kernel := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := word_fraction a hm ha
    rw [factor_count a hmono, Nat.cast_sum, sum_div, conv, sum_range_succ,
      sum_range_succ, Nat.sub_self, mul_zero, coeff_shift 0, coeff_fS_one, words,
      card_singleton, Nat.cast_mul, Nat.cast_one, mul_one, mul_one] at he
    refine add_left_cancel ((congrArg (· + _) (sum_congr rfl ?_)).trans he)
    intro j hj
    rw [mem_range] at hj
    rw [← ih j hj (fun i hi => ha i (by lia)), ← word_fraction a hm
      (n := n - j) (fun i hi => ha i (by lia)), div_mul_div_comm, ← pow_add,
      show j + 1 + (n - j) = n + 1 by lia, Nat.cast_mul]

private theorem kernel_nonpos (n : ℕ) : coeff (n + 1) kernel ≤ 0 := by
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ((even_fT.mul isEvenPS_hS).coeff_odd (show Odd (n + 1) from ⟨j, by lia⟩)).le
  obtain ⟨M, b, hm, hb, hf⟩ := common_alphabet (j + 1)
  rw [show n + 1 = 2 * (j + 1) by lia, ← neg_nonneg, ← block_fraction b hm hb hf]
  positivity

private def mass (n : ℕ) := ∑ j ∈ range n, coeff j fT

private theorem mono_mass : Monotone mass := by
  apply monotone_nat_of_le_succ
  intro i
  rw [mass, mass, sum_range_succ, coeff_shift]
  exact le_add_of_nonneg_right (coeff_fS_nonneg _)

private theorem strong_bound (n : ℕ) (hn : 6 ≤ n) :
    mass n + 8 / 7 * (ic n + ic (n + 1)) ≤ 8 / 5 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [mass, sum_range_succ, coeff_shift, coeff_fS_succ, ic_rec, ic_zero, ic_one]
  | succ n hn ih =>
    have he : coeff n fT ≤ 8 / 7 * (ic n - ic (n + 2)) := by
      rw [coeff_shift, coeff_fS_succ, ic_rec]
      have ht : (6 : ℝ) ≤ n := by exact_mod_cast hn
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (ic_props n).1]
    rw [mass, sum_range_succ]
    unfold mass at ih
    linarith

private theorem mass_le (n : ℕ) : mass n ≤ 8 / 5 := by
  refine (mono_mass (le_max_left n 6)).trans ?_
  have h := strong_bound (max n 6) (le_max_right _ _)
  linarith [(ic_props (max n 6)).1, (ic_props (max n 6 + 1)).1]

theorem sum_fS_le (n : ℕ) : ∑ i ∈ range n, coeff i fS ≤ 8 / 5 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ', coeff_fS_zero, add_zero]
    simpa only [mass, coeff_shift] using mass_le n

private theorem recurrence (n : ℕ) :
    coeff (n + 1) fT = ∑ i ∈ range (n + 1), |coeff (i + 1) kernel| * coeff (n - i) fT := by
  have he : kernel * fT = 1 := by rw [mul_comm, kernel, ← mul_assoc, ← sq, ← AtS, AtS_mul_hS]
  have h := congrArg (coeff (n + 1)) he
  rw [coeff_mul, coeff_one, ite_eq_right (by lia),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', kernel_zero,
    one_mul, Nat.sub_zero] at h
  simp only [abs_of_nonpos (kernel_nonpos _), neg_mul, sum_neg_distrib]
  simp only [Nat.add_sub_add_right] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem partial_mass (n : ℕ) :
    mass (n + 1) = 1 + ∑ i ∈ range n, |coeff (i + 1) kernel| * mass (n - i) := by
  induction n with
  | zero => simp [mass, coeff_shift, coeff_fS_one]
  | succ n ih =>
    have step (k : ℕ) : mass (k + 1) = mass k + coeff k fT := sum_range_succ _ _
    rw [step (n + 1), ih, recurrence, add_assoc, sum_range_succ, sum_range_succ,
      ← add_assoc (∑ i ∈ range n, |coeff (i + 1) kernel| * mass (n - i)),
      ← sum_add_distrib]
    simp only [Nat.sub_self, show n + 1 - n = 1 by lia, show mass 1 = coeff 0 fT by simp [mass]]
    congr 2
    exact sum_congr rfl fun i hi => by
      rw [show n + 1 - i = n - i + 1 by rw [mem_range] at hi; lia, step, mul_add]

theorem kernel_sum (k : ℕ) : ∑ i ∈ range k, |coeff (i + 1) kernel| ≤ 3 / 8 := by
  let p := ∑ i ∈ range k, |coeff (i + 1) kernel|
  by_contra! h
  let d := p - 3 / 8
  have hd : 0 < d := sub_pos.mpr h
  have lower (n : ℕ) : 1 ≤ mass (n + 1) := by
    have h₀ : mass 1 = 1 := by simp [mass, coeff_shift, coeff_fS_one]
    rw [← h₀]
    exact mono_mass (by lia)
  have step (n : ℕ) : mass (n + 1) + d ≤ mass (n + k + 1) := by
    have b : p * mass (n + 1) ≤ mass (n + k + 1) - 1 := by
      unfold p
      rw [partial_mass (n + k), add_sub_cancel_left, sum_mul]
      refine le_trans (sum_le_sum (s := range k) (fun i hi =>
        mul_le_mul_of_nonneg_left (mono_mass (show n + 1 ≤ n + k - i by
          rw [mem_range] at hi; lia)) (abs_nonneg (coeff (i + 1) kernel)))) ?_
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by lia))
      intro i _ _
      apply mul_nonneg (abs_nonneg _)
      exact (show 0 ≤ mass 0 by simp [mass]).trans (mono_mass (Nat.zero_le _))
    change mass (n + 1) + (p - 3 / 8) ≤ _
    change 0 < p - 3 / 8 at hd
    nlinarith [lower n, mass_le (n + 1)]
  have it (q : ℕ) : (q : ℝ) * d ≤ mass (q * k + 1) := by
    induction q with
    | zero => norm_num; linarith [lower 0]
    | succ q ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ih _).trans (step _)
  obtain ⟨q, hq⟩ := exists_nat_gt (8 / 5 / d)
  exact (not_lt_of_ge ((it q).trans (mass_le _))) ((div_lt_iff₀ hd).mp hq)

end RealRooted.ZigzagEulerian.LegalWords
