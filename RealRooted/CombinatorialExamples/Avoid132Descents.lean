module

public import RealRooted.Mathlib.Combinatorics.Enumerative.SimionSchmidt
public import RealRooted.Mathlib.Combinatorics.Enumerative.PermStatistics
public import RealRooted.Mathlib.Combinatorics.Enumerative.GenPoly
public import RealRooted.Mathlib.Combinatorics.Enumerative.DyckStatistics
import RealRooted.NarayanaTransformation.Recurrences.Interlacing
import RealRooted.NarayanaTransformation.Endpoints
import RealRooted.NarayanaTransformation.Recurrences.Identities
public import RealRooted.NarayanaTransformation.Coefficients
import RealRooted.PowerSeries.Narayana.GeneratingFunction

/-!
# Descents of `132`-avoiding permutations

The number of `132`-avoiding permutations of `n + 1` letters with `k` descents is the Narayana
number `Nat.narayana (n + 1) (k + 1)`.  Hence their descent polynomial is the Narayana
polynomial `narayanaPolynomial 1 n`, which is real-rooted, and consecutive ones strictly
interlace.

The proof encodes permutations as lists, decomposes a `132`-avoider at its largest letter
(`σ = L ++ [max] ++ R`, every letter of `L` exceeding every letter of `R`, and
`des σ = des L + des R + [R ≠ []]`; see `SimionSchmidt.sum_perms_cons_avoid132`), turns the
resulting recurrence into the functional equation `U = x (1 + U) (1 + t U)`, and reads off the
coefficients of the Narayana Lagrange series `NarayanaSeries.series`.  All of this is private;
the public interface is stated for the staging API `Equiv.Perm.avoiders` and
`Equiv.Perm.descentCount`.
-/

@[expose] public section

open Finset Polynomial
open RealRooted.SimionSchmidt (Avoids132 LAvoids R132 perms mem_perms perms_congr)

namespace RealRooted
namespace Avoid132

/-- Number of descents: positions `i` with `σ i > σ (i + 1)`. -/
private def descents {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, σ ⟨i.val + 1, h⟩ < σ i).card

/-- 132-avoiding permutations of `Fin n` with exactly `k` descents. -/
private def A (n k : ℕ) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin n) => Avoids132 σ ∧ descents σ = k).card


/-- Descents of a list of naturals. -/
private def ldes : List ℕ → ℕ
  | a :: b :: t => (if b < a then 1 else 0) + ldes (b :: t)
  | _ => 0

private lemma ldes_cons_cons (a b : ℕ) (t : List ℕ) :
    ldes (a :: b :: t) = (if b < a then 1 else 0) + ldes (b :: t) := rfl

private lemma ldes_append_cons {s t : List ℕ} {b : ℕ} (hs : ∀ x ∈ s, x < b) :
    ldes (s ++ b :: t) = ldes s + ldes (b :: t) := by
  induction s with
  | nil => simp [ldes]
  | cons x s ih =>
    cases s with
    | nil => simp_all [ldes]; lia
    | cons y s =>
      simp only [List.cons_append] at *
      rw [ldes_cons_cons, ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)), ldes_cons_cons]
      ring

private lemma ldes_cons_top {t : List ℕ} {b : ℕ} (ht : ∀ x ∈ t, x < b) :
    ldes (b :: t) = ldes t + (if t = [] then 0 else 1) := by
  cases t <;> simp_all [ldes]
  lia

private lemma ldes_ofFn : ∀ (n : ℕ) (f : Fin n → ℕ),
    ldes (List.ofFn f) =
      (univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, f ⟨i.val + 1, h⟩ < f i).card
  | 0, f => by simp [ldes]
  | 1, f => by
    simp only [List.ofFn_succ, List.ofFn_zero, ldes]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i _ ⟨h, _⟩; lia
  | n + 2, f => by
    have h := ldes_ofFn (n+1) (fun i => f i.succ)
    rw [List.ofFn_succ] at h
    rw [List.ofFn_succ, List.ofFn_succ, ldes_cons_cons, h,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ (n := n + 1)]
    congr 1
    · exact if_congr ⟨fun h => ⟨by lia, h⟩, fun h => h.2⟩ rfl rfl
    · apply Finset.sum_congr rfl
      intro i _
      apply if_congr _ rfl rfl
      simp only [Fin.val_succ]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨by lia, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨by lia, h'⟩

/-! ### Decomposition at the largest entry -/

/-- Descent polynomial of the `132`-avoiding rearrangements of a list. -/
private noncomputable def D (L : List ℕ) : ℚ[X] := ∑ l ∈ perms (LAvoids R132) L, X ^ ldes l

private lemma D_nil : D [] = 1 := by
  have h : LAvoids R132 [] := fun a b c h => by simp at h
  rw [D, show perms (LAvoids R132) [] = {[]} from
    Finset.ext fun l => by simp +contextual [mem_perms, h]]
  simp [ldes]

/-- The Simion–Schmidt decomposition `l = A ++ m :: B` at the largest entry, with
`des l = des A + des B + [B ≠ []]`. -/
private lemma D_cons (m : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·)) (hm : ∀ x ∈ s, x < m) :
    D (m :: s) = ∑ j ∈ range (s.length + 1),
      D (s.drop j) * ((if j = 0 then 1 else X) * D (s.take j)) := by
  rw [D, SimionSchmidt.sum_perms_cons_avoid132 _ m s hs hm]
  refine sum_congr rfl fun j hj => ?_
  rw [D, D, sum_mul]
  refine sum_congr rfl fun l₁ h₁ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l₂ h₂ => ?_
  replace h₁ := (mem_perms.1 h₁).1
  replace h₂ := (mem_perms.1 h₂).1
  have h₂j : l₂ = [] ↔ j = 0 := by
    rw [mem_range] at hj
    rw [← List.length_eq_zero_iff, h₂.length_eq, List.length_take]
    lia
  rw [ldes_append_cons fun x hx => hm x (List.mem_of_mem_drop (h₁.subset hx)),
    ldes_cons_top fun x hx => hm x (List.mem_of_mem_take (h₂.subset hx))]
  simp only [h₂j]
  split_ifs <;> ring

/-- The decomposition of an increasing nonempty list at its last, largest entry. -/
private lemma D_of_pairwise (s : List ℕ) (hs : s.Pairwise (· < ·)) (h : s ≠ []) :
    D s = ∑ j ∈ range (s.dropLast.length + 1),
      D (s.dropLast.drop j) * ((if j = 0 then 1 else X) * D (s.dropLast.take j)) := by
  have he := List.dropLast_append_getLast h
  have hp : s.Perm (s.getLast h :: s.dropLast) := by
    have := List.perm_append_comm (l₁ := s.dropLast) (l₂ := [s.getLast h])
    rwa [he, List.singleton_append] at this
  rw [← he, List.pairwise_append] at hs
  rw [D, perms_congr hp]
  exact D_cons _ _ hs.1 fun x hx => hs.2.2 x hx _ (List.mem_singleton_self _)

/-- The polynomial `D s` of an increasing list only depends on the length of `s`. -/
private lemma D_eq_of_length (n : ℕ) : ∀ s t : List ℕ, s.Pairwise (· < ·) →
    t.Pairwise (· < ·) → s.length = n → t.length = n → D s = D t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hs ht hsn htn
    rcases n with _ | n
    · rw [List.length_eq_zero_iff.1 hsn, List.length_eq_zero_iff.1 htn]
    · rw [D_of_pairwise s hs (by rintro rfl; simp at hsn),
        D_of_pairwise t ht (by rintro rfl; simp at htn), List.length_dropLast,
        List.length_dropLast, hsn, htn]
      have hs' := hs.sublist s.dropLast_sublist
      have ht' := ht.sublist t.dropLast_sublist
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [ih (n - j) (by lia) _ _ (hs'.sublist (List.drop_sublist j _))
          (ht'.sublist (List.drop_sublist j _))
          (by simp only [List.length_drop, List.length_dropLast, hsn]; lia)
          (by simp only [List.length_drop, List.length_dropLast, htn]; lia),
        ih j (by lia) _ _ (hs'.sublist (List.take_sublist j _))
          (ht'.sublist (List.take_sublist j _))
          (by simp only [List.length_take, List.length_dropLast, hsn]; lia)
          (by simp only [List.length_take, List.length_dropLast, htn]; lia)]

/-! ### From the combinatorial recurrence to power series -/

/-- Descent polynomial of the `132`-avoiding permutation lists of length `n`. -/
private noncomputable def P (n : ℕ) : ℚ[X] := D (List.range n)

private lemma coeff_P (n k : ℕ) : (P n).coeff k = A n k := by
  have hf : (perms (LAvoids R132) (List.range n)).filter (fun l => k = ldes l) =
      perms (fun l => LAvoids R132 l ∧ ldes l = k) (List.range n) := by
    ext l
    simp only [mem_filter, mem_perms]
    grind
  rw [P, D, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_boole, hf, A, SimionSchmidt.card_perm_filter (fun l => LAvoids R132 l ∧ ldes l = k)
    (fun σ => Avoids132 σ ∧ descents σ = k)
    fun σ => (SimionSchmidt.avoids132_iff σ).and (by rw [SimionSchmidt.toL, ldes_ofFn]; rfl)]

private lemma P_zero : P 0 = 1 := by
  rw [P, List.range_zero, D_nil]

private lemma P_succ (n : ℕ) :
    P (n + 1) = ∑ j ∈ range (n + 1), P (n - j) * ((if j = 0 then 1 else X) * P j) := by
  have hr : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  rw [P, D_of_pairwise (List.range (n + 1)) List.pairwise_lt_range (by simp), List.range_succ,
    List.dropLast_concat, List.length_range]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [P, P, D_eq_of_length (n - j) _ (List.range (n - j))
      (hr.sublist (List.drop_sublist j _)) List.pairwise_lt_range (by simp) (by simp),
    D_eq_of_length j _ (List.range j) (hr.sublist (List.take_sublist j _))
      List.pairwise_lt_range (by simp only [List.length_take, List.length_range]; lia) (by simp)]

/-- The generating function `U = Σ_{n ≥ 1} P n x^n`. -/
private noncomputable def U : PowerSeries ℚ[X] := PowerSeries.mk P - 1

private lemma U_eq : U = PowerSeries.X * ((1 + PowerSeries.C (X : ℚ[X]) * U) * (1 + U)) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · simp [U, P_zero]
  · rw [PowerSeries.coeff_succ_X_mul, U, add_sub_cancel, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, add_eq_zero, one_ne_zero,
      and_false, ite_false, sub_zero]
    rw [P_succ]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    rcases j with _ | j <;> simp [P_zero]

/-- The generating function is the Narayana Lagrange series. -/
private lemma U_eq_series : U = NarayanaSeries.series :=
  NarayanaSeries.eq_series_of_eq (by linear_combination U_eq)

private theorem narayana_A (n k : ℕ) :
    (n + 1) * A (n + 1) k = Nat.choose (n + 1) (k + 1) * Nat.choose (n + 1) k := by
  have h := NarayanaSeries.succ_mul_coeff_coeff_series (A := ℚ) n k
  rw [← U_eq_series, show PowerSeries.coeff (n + 1) U = P (n + 1) by simp [U], coeff_P] at h
  rw [mul_comm (Nat.choose _ _)]
  split_ifs at h with hk
  · exact_mod_cast h
  · rw [Nat.choose_eq_zero_of_lt (by lia : n + 1 < k + 1), mul_zero]
    exact_mod_cast h

private lemma descents_eq_descentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    descents σ = σ.descentCount := by
  unfold descents
  rw [Equiv.Perm.descentCount_eq_list, List.descentCount]
  refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨-, h, hlt⟩ := hi
    rw [List.mem_descentSet]
    exact ⟨by simpa using h, by simpa using hlt⟩
  · exact fun a _ b _ h => Fin.ext h
  · intro i hi
    rw [List.mem_descentSet] at hi
    obtain ⟨h, hlt⟩ := hi
    have hn : i + 1 < n := by simpa using h
    refine ⟨⟨i, by lia⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hn, by simpa using hlt⟩

private lemma mem_avoiders_p132_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ Equiv.Perm.avoiders n [⟨3, SimionSchmidt.p132⟩] ↔ Avoids132 σ := by
  rw [← SimionSchmidt.avoids_p132_iff]
  simp only [Equiv.Perm.avoiders, Finset.mem_filter, Finset.mem_univ, true_and,
    List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, and_true]

private lemma card_filter_avoiders_eq (n k : ℕ) :
    ((Equiv.Perm.avoiders n [⟨3, SimionSchmidt.p132⟩]).filter
      (fun σ => σ.descentCount = k)).card = A n k := by
  unfold A
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_avoiders_p132_iff,
    descents_eq_descentCount]

/-- The number of `132`-avoiding permutations of `n + 1` letters with `k` descents is the
Narayana number: `(n + 1) * #{σ avoiding 132 | des σ = k} = C(n + 1, k + 1) * C(n + 1, k)`. -/
theorem succ_mul_card_avoiders_descentCount_eq (n k : ℕ) :
    (n + 1) * ((Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩]).filter
      (fun σ => σ.descentCount = k)).card =
        Nat.choose (n + 1) (k + 1) * Nat.choose (n + 1) k := by
  simpa only [card_filter_avoiders_eq] using narayana_A n k

/-- The descent distribution of `132`-avoiding permutations is given by the Narayana
numbers `Nat.narayana (n + 1) (k + 1)`. -/
theorem card_avoiders_descentCount_eq_narayana (n k : ℕ) :
    ((Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩]).filter
      (fun σ => σ.descentCount = k)).card = Nat.narayana (n + 1) (k + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [succ_mul_card_avoiders_descentCount_eq, Nat.narayana_mul (n + 1) (k + 1) n.succ_ne_zero
    k.succ_ne_zero, Nat.add_sub_cancel]

private lemma mul_succ_eq_of_succ_mul_eq {n k c : ℕ}
    (h : (n + 1) * c = Nat.choose (n + 1) (k + 1) * Nat.choose (n + 1) k) :
    c * (k + 1) = Nat.choose n k * Nat.choose (n + 1) k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc
    (n + 1) * (c * (k + 1)) = ((n + 1) * c) * (k + 1) := by ring
    _ = Nat.choose (n + 1) (k + 1) * Nat.choose (n + 1) k * (k + 1) := by rw [h]
    _ = (Nat.choose (n + 1) (k + 1) * (k + 1)) * Nat.choose (n + 1) k := by ring
    _ = ((n + 1) * Nat.choose n k) * Nat.choose (n + 1) k := by rw [Nat.add_one_mul_choose_eq]
    _ = (n + 1) * (Nat.choose n k * Nat.choose (n + 1) k) := by ring

private lemma card_mul_succ_eq (n k : ℕ) :
    ((Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩]).filter
      (fun σ => σ.descentCount = k)).card * (k + 1) = Nat.choose n k * Nat.choose (n + 1) k :=
  mul_succ_eq_of_succ_mul_eq (succ_mul_card_avoiders_descentCount_eq n k)

/-- The descent polynomial of the `132`-avoiders of `n + 1` letters is the Narayana polynomial
`narayanaPolynomial 1 n`, with coefficients `C(n, k) C(n + 1, k) / (k + 1)`. -/
theorem descentGeneratingPolynomial_succ_eq_narayanaPolynomial (n : ℕ) :
    Finset.genPoly (R := ℝ) (Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩])
      Equiv.Perm.descentCount = narayanaPolynomial 1 n := by
  ext k
  rw [Finset.coeff_genPoly]
  by_cases hk : k ≤ n
  · rw [coeff_narayanaPolynomial_of_le hk, narayanaTransformCoeff]
    have hden : (Nat.choose (1 + k) k : ℝ) = k + 1 := by
      rw [add_comm, Nat.choose_succ_self_right]
      push_cast
      ring
    rw [hden, eq_div_iff (by positivity)]
    exact_mod_cast card_mul_succ_eq n k
  · rw [coeff_narayanaPolynomial_of_lt (Nat.lt_of_not_ge hk)]
    have hc : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    have h0 := card_mul_succ_eq n k
    rw [hc, zero_mul] at h0
    have h1 : ((Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩]).filter
      (fun σ => σ.descentCount = k)).card = 0 := by
      lia
    rw [h1, Nat.cast_zero]

/-- The descent generating polynomial of the `132`-avoiding permutations is real-rooted. -/
theorem isRealRooted_descentGeneratingPolynomial_succ (n : ℕ) :
    Finset.genPoly (R := ℝ) (Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩])
        Equiv.Perm.descentCount ≠ 0 ∧
      (Finset.genPoly (R := ℝ) (Equiv.Perm.avoiders (n + 1) [⟨3, SimionSchmidt.p132⟩])
        Equiv.Perm.descentCount).Splits := by
  rw [descentGeneratingPolynomial_succ_eq_narayanaPolynomial]
  exact ⟨narayanaPolynomial_ne_zero 1 n, splits_narayanaPolynomial 1 n⟩

/-- The descent polynomials of the `132`-avoiders of `n + 2` and `n + 3` letters strictly
interlace. -/
theorem strictInterl_descentGeneratingPolynomial_succ (n : ℕ) :
    StrictInterl
      (Finset.genPoly (R := ℝ) (Equiv.Perm.avoiders (n + 2) [⟨3, SimionSchmidt.p132⟩])
        Equiv.Perm.descentCount)
      (Finset.genPoly (R := ℝ) (Equiv.Perm.avoiders (n + 3) [⟨3, SimionSchmidt.p132⟩])
        Equiv.Perm.descentCount) := by
  simpa only [descentGeneratingPolynomial_succ_eq_narayanaPolynomial] using
    strictInterl_narayanaPolynomial_succ 1 n

end Avoid132
end RealRooted
