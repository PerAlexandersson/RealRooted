module

public import RealRooted.CombinatorialExamples.RossiPermutohedron
public import RealRooted.Mathlib.Combinatorics.Enumerative.Excedance
public import RealRooted.Mathlib.Combinatorics.Enumerative.PermStatistics
import RealRooted.Mathlib.Combinatorics.Enumerative.PermSumDescent
import Mathlib.Tactic

/-!
# Rossi's polynomials as permutation sums (issue #2971)

`RealRooted.CombinatorialExamples.RossiPermutohedron` defines the first-entry refinement
`rossiEntry` by first-entry deletion.  Here we identify it with the permutation statistics of
`Equiv.Perm.inversionCount` and `Equiv.Perm.descentCount`:

* `rossiEntry_eq_sum_perm`: `v_{m+1,i} = ∑_{σ 0 = i} q ^ inv σ * (-y) ^ des σ`;
* `rossiInvDes_eq_sum_perm`: `S_{m+1}(y) = ∑_σ q ^ inv σ * (-y) ^ des σ`;
* `rossiChi_eq_sum_perm`: `rossiChi q n` is Rossi's polynomial
  `χ_n(q;t) = t ^ n - ∑_σ q ^ inv σ (t - 1) ^ des σ t ^ (n - 1 - des σ)`.

The bijection inserts a new first letter `i` and shifts the remaining word by `i.succAbove`;
it adds `i` inversions and one descent exactly when the old first letter is below `i`.
-/

@[expose] public section

open Polynomial Finset Equiv

noncomputable section

namespace RealRooted

variable {m : ℕ}

/-- Insert a new first letter: `σ 0 = i` and `σ (k + 1) = i.succAbove (τ k)`. -/
private def firstInsert (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))) : Perm (Fin (m + 2)) :=
  (finSuccEquiv (m + 1)).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' i).symm)

private theorem firstInsert_zero (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    firstInsert i τ 0 = i := by
  simp [firstInsert, finSuccEquiv_zero, finSuccEquiv'_symm_none]

private theorem firstInsert_succ (i : Fin (m + 2)) (τ : Perm (Fin (m + 1)))
    (k : Fin (m + 1)) : firstInsert i τ k.succ = i.succAbove (τ k) := by
  simp [firstInsert, finSuccEquiv_succ, finSuccEquiv'_symm_some]

private theorem firstInsert_bijective :
    Function.Bijective
      (fun p : Fin (m + 2) × Perm (Fin (m + 1)) => firstInsert p.1 p.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
    simp only at h
    have h0 : i = i' := by simpa [firstInsert_zero] using DFunLike.congr_fun h 0
    subst h0
    refine Prod.ext rfl (Equiv.ext fun k => ?_)
    simpa [firstInsert_succ] using DFunLike.congr_fun h k.succ
  · simp [Fintype.card_perm, Nat.factorial_succ]

private theorem sum_perm_succ {M : Type*} [AddCommMonoid M] (f : Perm (Fin (m + 2)) → M) :
    ∑ σ, f σ = ∑ i : Fin (m + 2), ∑ τ : Perm (Fin (m + 1)), f (firstInsert i τ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ firstInsert_bijective _ _ fun _ => rfl).symm

private theorem descentCount_cons_map (i : Fin (m + 2)) (a : Fin (m + 1))
    (l : List (Fin (m + 1))) :
    (i :: (a :: l).map i.succAbove).descentCount =
      (if a.castSucc < i then 1 else 0) + (a :: l).descentCount := by
  rw [List.map_cons, List.descentCount_cons_cons, ← List.map_cons,
    List.descentCount_map_strictMono _ _ (Fin.strictMono_succAbove i)]
  simp only [Fin.succAbove_lt_iff_castSucc_lt]

private theorem descentCount_firstInsert (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    (firstInsert i τ).descentCount = (if (τ 0 : ℕ) < i then 1 else 0) + τ.descentCount := by
  have hw : List.ofFn (firstInsert i τ) = i :: (List.ofFn τ).map i.succAbove := by
    rw [List.ofFn_succ, firstInsert_zero, List.map_ofFn]
    congr 1
  have hl := List.ofFn_succ (f := ⇑τ)
  rw [Perm.descentCount_eq_list, hw, hl, descentCount_cons_map, ← hl]
  congr 1

private theorem card_head (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    (univ.filter fun k : Fin (m + 1) => (τ k).castSucc < i).card = i := by
  have h1 : (univ.filter fun k : Fin (m + 1) => (τ k).castSucc < i).card =
      (univ.filter fun v : Fin (m + 1) => (v : ℕ) < (i : ℕ)).card :=
    card_equiv τ fun k => by simp [Fin.lt_def]
  rw [h1, Fin.card_filter_val_lt]
  have := i.2
  lia

private theorem inversionCount_firstInsert (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    (firstInsert i τ).inversionCount = i + τ.inversionCount := by
  classical
  set σ := firstInsert i τ with hσ
  have hhead : (σ.inversionSet.filter fun p => p.1 = 0) =
      (univ.filter fun k : Fin (m + 1) => (τ k).castSucc < i).map
        ⟨fun k => ((0 : Fin (m + 2)), k.succ), fun a b h => by simpa using h⟩ := by
    ext ⟨a, b⟩
    simp only [mem_filter, Perm.inversionSet, Finset.product_eq_sprod, mem_product, mem_univ,
      true_and, mem_map]
    constructor
    · rintro ⟨⟨hab, hσab⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hab)
      exact ⟨k, by simpa [hσ, firstInsert_zero, firstInsert_succ,
        Fin.succAbove_lt_iff_castSucc_lt] using hσab, rfl⟩
    · rintro ⟨k, hk, he⟩
      have he' : ((0 : Fin (m + 2)), k.succ) = (a, b) := he
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact ⟨⟨Fin.succ_pos k, by simpa [hσ, firstInsert_zero, firstInsert_succ,
        Fin.succAbove_lt_iff_castSucc_lt] using hk⟩, rfl⟩
  have htail : (σ.inversionSet.filter fun p => ¬p.1 = 0).card = τ.inversionSet.card := by
    symm
    refine card_bij (fun p _ => (p.1.succ, p.2.succ)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Perm.inversionSet, mem_filter, Finset.product_eq_sprod, mem_product,
        mem_univ, true_and] at hp ⊢
      refine ⟨⟨Fin.succ_lt_succ_iff.2 hp.1, ?_⟩, Fin.succ_ne_zero a⟩
      simpa [hσ, firstInsert_succ, (Fin.strictMono_succAbove i).lt_iff_lt] using hp.2
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      simpa using h
    · rintro ⟨a, b⟩ hq
      simp only [mem_filter, Perm.inversionSet, Finset.product_eq_sprod, mem_product,
        mem_univ, true_and] at hq
      obtain ⟨⟨hab, hσab⟩, ha⟩ := hq
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ha
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt ((Fin.succ_pos a).trans hab))
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Perm.inversionSet, mem_filter, Finset.product_eq_sprod, mem_product,
        mem_univ, true_and]
      exact ⟨Fin.succ_lt_succ_iff.1 hab,
        by simpa [hσ, firstInsert_succ, (Fin.strictMono_succAbove i).lt_iff_lt] using hσab⟩
  unfold Perm.inversionCount
  rw [← card_filter_add_card_filter_not (s := σ.inversionSet) (fun p => p.1 = 0), hhead, card_map,
    card_head, htail]

private theorem weight_firstInsert (q : ℝ) (i : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    C (q ^ (firstInsert i τ).inversionCount) * (-X) ^ (firstInsert i τ).descentCount =
      C (q ^ (i : ℕ)) * ((if (τ 0 : ℕ) < i then -X else 1) *
        (C (q ^ τ.inversionCount) * (-X) ^ τ.descentCount)) := by
  rw [inversionCount_firstInsert, descentCount_firstInsert, pow_add, pow_add, C_mul]
  split_ifs <;> ring

/-- **First-entry refinement as a permutation sum.** For `i ≤ m`, `rossiEntry q m i` is the sum
of `q ^ inv σ * (-y) ^ des σ` over permutations `σ` of `m + 1` letters with `σ 0 = i`. -/
theorem rossiEntry_eq_sum_perm (q : ℝ) (m : ℕ) {i : ℕ} (hi : i ≤ m) :
    rossiEntry q m i = ∑ σ : Perm (Fin (m + 1)) with (σ 0 : ℕ) = i,
      C (q ^ σ.inversionCount) * (-X) ^ σ.descentCount := by
  induction m generalizing i with
  | zero =>
    obtain rfl : i = 0 := by lia
    have h1 (σ : Perm (Fin 1)) : σ.inversionCount = 0 ∧ σ.descentCount = 0 :=
      ⟨by simpa using Perm.inversionCount_le σ, by simp⟩
    simp [rossiEntry_zero, h1]
  | succ m ih =>
    have hi' : i < m + 2 := by lia
    rw [sum_filter, sum_perm_succ, Fintype.sum_eq_single ⟨i, hi'⟩ fun i' hi'' => by
      refine sum_eq_zero fun τ _ => ?_
      rw [firstInsert_zero]
      split_ifs with h
      · exact absurd (Fin.ext h) hi''
      · rfl]
    simp only [firstInsert_zero, Fin.val_mk, ↓reduceIte, weight_firstInsert, ← mul_sum]
    rw [rossiEntry_succ]
    congr 1
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (m + 1))
      (g := fun τ : Perm (Fin (m + 1)) => (τ 0 : ℕ)) (fun τ _ => mem_range.2 (τ 0).2)]
    have hfib : ∀ j ∈ range (m + 1),
        ∑ τ : Perm (Fin (m + 1)) with (τ 0 : ℕ) = j,
          (if (τ 0 : ℕ) < i then -X else 1) *
            (C (q ^ τ.inversionCount) * (-X) ^ τ.descentCount) =
        (if j < i then -X else 1) * rossiEntry q m j := fun j hj => by
      rw [ih (by simp at hj; lia), mul_sum]
      refine sum_congr rfl fun τ hτ => ?_
      rw [(mem_filter.1 hτ).2]
    have halg : ∀ j ∈ range (m + 1), (if j < i then -X else 1) * rossiEntry q m j =
        rossiEntry q m j - (1 + X) * (if j < i then rossiEntry q m j else 0) := fun j _ => by
      split_ifs <;> ring
    have hfilt : (range (m + 1)).filter (· < i) = range i := by
      ext j
      simp only [mem_filter, mem_range]
      lia
    rw [sum_congr rfl hfib, sum_congr rfl halg, sum_sub_distrib, ← mul_sum, ← sum_filter, hfilt]
    rfl

/-- **Rossi's descent–inversion polynomial as a permutation sum**:
`S_{m+1}(y) = ∑_σ q ^ inv σ * (-y) ^ des σ` over the permutations of `m + 1` letters. -/
theorem rossiInvDes_eq_sum_perm (q : ℝ) (m : ℕ) :
    rossiInvDes q m = ∑ σ : Perm (Fin (m + 1)),
      C (q ^ σ.inversionCount) * (-X) ^ σ.descentCount := by
  rw [rossiInvDes, sum_congr rfl fun i hi =>
    rossiEntry_eq_sum_perm q m (i := i) (by simp only [mem_range] at hi; lia)]
  exact sum_fiberwise_of_maps_to (fun σ _ => mem_range.2 (σ 0).2) _

private theorem coeff_weight (q : ℝ) {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) :
    (C (q ^ σ.inversionCount) * (-X : ℝ[X]) ^ σ.descentCount).coeff k =
      if k = σ.descentCount then q ^ σ.inversionCount * (-1) ^ σ.descentCount else 0 := by
  have h : (-1 : ℝ[X]) ^ σ.descentCount = C ((-1) ^ σ.descentCount) := by simp
  rw [neg_pow, h, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]

/-- **Rossi's characteristic polynomial as a permutation sum.** For `n ≥ 1`, `rossiChi q n` is
`χ_n(q;t) = t ^ n - ∑_{σ ∈ S_n} q ^ inv σ (t - 1) ^ des σ t ^ (n - 1 - des σ)`. -/
theorem rossiChi_eq_sum_perm (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rossiChi q n = X ^ n - ∑ σ : Perm (Fin n),
      C (q ^ σ.inversionCount) * (X - 1) ^ σ.descentCount * X ^ (n - 1 - σ.descentCount) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rw [rossiChi]
  congr 1
  simp only [Nat.add_sub_cancel]
  rw [rossiInvDes_eq_sum_perm]
  simp only [finsetSum_coeff, coeff_weight, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hd : σ.descentCount ≤ m := List.descentCount_ofFn_le (n := m) σ
  rw [sum_eq_single σ.descentCount]
  · have hX : (X - 1 : ℝ[X]) = -1 * (1 - X) := by ring
    simp only [↓reduceIte]
    rw [hX, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  · intro k _ hk
    simp only [hk, ↓reduceIte, map_zero, zero_mul]
  · intro h
    simp only [mem_range] at h
    lia

end RealRooted
