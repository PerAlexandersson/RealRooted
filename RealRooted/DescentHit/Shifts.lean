module

public import RealRooted.DescentHit.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Basic

public section

namespace RealRooted.DescentHit

/-! ### Lengths and entries -/

@[simp]
theorem length_shifts (n : ℕ) (S : Finset ℕ) : (shifts n S).length = n := by
  simp [shifts]

@[simp]
theorem length_lowerFrom (k : ℕ) (a : List ℕ) : (lowerFrom k a).length = a.length := by
  simp only [lowerFrom, List.length_append, List.length_take, List.length_map, List.length_drop]
  lia

theorem getElem_shifts (n : ℕ) (S : Finset ℕ) (i : ℕ) (h : i < (shifts n S).length) :
    (shifts n S)[i] = i + 1 - (S.filter (· ≤ i + 1)).card := by
  simp [shifts]

theorem getElem_lowerFrom (k : ℕ) (a : List ℕ) (i : ℕ) (h : i < (lowerFrom k a).length) :
    (lowerFrom k a)[i] =
      if i < k then a[i]'(by simpa using h) else a[i]'(by simpa using h) - 1 := by
  simp only [lowerFrom, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_map, List.getElem_drop]
  by_cases hik : i < k
  · have : i < min k a.length := by simpa using And.intro hik (by simpa using h)
    simp [this, hik]
  · have : ¬ i < min k a.length := by lia
    have hlen : i < a.length := by simpa using h
    simp [this, hik]
    congr 2
    lia

/-! ### Lowering -/

theorem lowerFrom_length (a : List ℕ) : lowerFrom a.length a = a := by
  simp [lowerFrom]

theorem lowerFrom_zero (a : List ℕ) : lowerFrom 0 a = a.map (· - 1) := by
  simp [lowerFrom]

theorem shifts_insert {n r : ℕ} {S : Finset ℕ} (hr2 : 2 ≤ r) (hrS : r ∉ S) :
    shifts n (insert r S) = lowerFrom (r - 1) (shifts n S) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [getElem_lowerFrom, getElem_shifts, getElem_shifts]
    by_cases hi : i < r - 1
    · have : (insert r S).filter (· ≤ i + 1) = S.filter (· ≤ i + 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx | hx, h⟩
          · lia
          · exact ⟨hx, h⟩
        · rintro ⟨hx, h⟩
          exact ⟨Or.inr hx, h⟩
      simp [hi, this]
    · have : (insert r S).filter (· ≤ i + 1) = insert r (S.filter (· ≤ i + 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx | hx, h⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hx, h⟩
        · rintro (hx | ⟨hx, h⟩)
          · exact ⟨Or.inl hx, by lia⟩
          · exact ⟨Or.inr hx, h⟩
      have hn : r ∉ S.filter (· ≤ i + 1) := by simp [hrS]
      simp [hi, this, Finset.card_insert_of_notMem hn]
      lia

/-- Decomposition of `lowerFrom (k + 1)` up to permutation. -/
theorem lowerFrom_succ_perm (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    (lowerFrom (k + 1) a).Perm
      (a[k] :: (a.take k ++ (a.drop (k + 1)).map (· - 1))) := by
  have h1 : a.take (k + 1) = a.take k ++ [a[k]] := by
    rw [List.take_add_one]; simp [hk]
  unfold lowerFrom
  rw [h1, List.append_assoc, List.singleton_append]
  exact List.perm_middle

/-- Decomposition of `lowerFrom k` up to permutation. -/
theorem lowerFrom_perm (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    (lowerFrom k a).Perm
      ((a[k] - 1) :: (a.take k ++ (a.drop (k + 1)).map (· - 1))) := by
  have h1 : a.drop k = a[k] :: a.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk]
  unfold lowerFrom
  rw [h1, List.map_cons]
  exact List.perm_middle

/-! ### Step chains -/

/-- A step chain from `x`: `x :: l` where consecutive entries differ by `0` or `1`. -/
theorem isChain_step_mem {x : ℕ} {l : List ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) (x :: l)) :
    x ≤ (x :: l).getLast (List.cons_ne_nil _ _) ∧
      ∀ v, v ∈ x :: l ↔ x ≤ v ∧ v ≤ (x :: l).getLast (List.cons_ne_nil _ _) := by
  induction l generalizing x with
  | nil =>
    simp only [List.getLast_singleton, le_refl, List.mem_cons, List.not_mem_nil, or_false,
      true_and]
    intro v
    lia
  | cons y l ih =>
    rw [List.isChain_cons] at h
    obtain ⟨h1, h2⟩ := h
    have hxy : y = x ∨ y = x + 1 := h1 y (by simp)
    obtain ⟨ih1, ih2⟩ := ih h2
    have hl : (x :: y :: l).getLast (List.cons_ne_nil _ _) =
        (y :: l).getLast (List.cons_ne_nil _ _) := List.getLast_cons (by simp)
    rw [hl]
    refine ⟨by lia, fun v => ?_⟩
    have := ih2 v
    rw [List.mem_cons]
    lia

/-- C7a: a step chain from `x` has `toFinset = Icc x (last element)`. -/
theorem toFinset_of_isChain_step {x : ℕ} {l : List ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) (x :: l)) :
    (x :: l).toFinset = Finset.Icc x ((x :: l).getLast (List.cons_ne_nil _ _)) := by
  ext v
  rw [List.mem_toFinset, Finset.mem_Icc]
  exact (isChain_step_mem h).2 v

/-- C2 (chain part): the shifts form a step chain. -/
theorem isChain_shifts {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 2 n) :
    List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) (shifts n S) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [length_shifts] at hi
  rw [getElem_shifts, getElem_shifts]
  have hsub : S.filter (· ≤ i + 1) ⊆ Finset.Icc 2 (i + 1) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    have := Finset.mem_Icc.1 (hS hx.1)
    simp only [Finset.mem_Icc]
    lia
  have hcard : (S.filter (· ≤ i + 1)).card ≤ i := by
    have := Finset.card_le_card hsub
    simpa using this
  have hstep : (S.filter (· ≤ i + 1 + 1)).card =
      (S.filter (· ≤ i + 1)).card + if i + 2 ∈ S then 1 else 0 := by
    by_cases h2 : i + 2 ∈ S
    · have : S.filter (· ≤ i + 1 + 1) = insert (i + 2) (S.filter (· ≤ i + 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hle⟩
          by_cases hx2 : x = i + 2
          · exact Or.inl hx2
          · exact Or.inr ⟨hx, by lia⟩
        · rintro (rfl | ⟨hx, hle⟩)
          · exact ⟨h2, by lia⟩
          · exact ⟨hx, by lia⟩
      rw [this, Finset.card_insert_of_notMem (by simp)]
      simp [h2]
    · have : S.filter (· ≤ i + 1 + 1) = S.filter (· ≤ i + 1) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hle⟩
          have : x ≠ i + 2 := by
            rintro rfl
            exact h2 hx
          exact ⟨hx, by lia⟩
        · rintro ⟨hx, hle⟩
          exact ⟨hx, by lia⟩
      simp [this, h2]
  rw [hstep]
  split_ifs <;> lia

/-- C2 (start): the shifts start at `1`. -/
theorem head?_shifts {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 2 n) (hn : 1 ≤ n) :
    (shifts n S).head? = some 1 := by
  have h0 : 0 < (shifts n S).length := by rw [length_shifts]; lia
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, getElem_shifts]
  have : S.filter (· ≤ 0 + 1) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx
    have := Finset.mem_Icc.1 (hS hx)
    lia
  simp [this]

/-- The number of removed elements is at most `n - 1`. -/
theorem card_succ_le {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 2 n) (hn : 1 ≤ n) :
    S.card + 1 ≤ n := by
  have := Finset.card_le_card hS
  simp only [Nat.card_Icc] at this
  lia

/-- C5: the shifts take exactly the values `1, …, n - |S|`. -/
theorem toFinset_shifts {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 2 n) (hn : 1 ≤ n) :
    (shifts n S).toFinset = Finset.Icc 1 (n - S.card) := by
  have hch := isChain_shifts hS
  have hhd := head?_shifts hS hn
  have hne : shifts n S ≠ [] := by
    intro h
    have := length_shifts n S
    rw [h] at this
    simp at this
    lia
  have hlast : (shifts n S).getLast hne = n - S.card := by
    rw [List.getLast_eq_getElem, getElem_shifts]
    have : S.filter (· ≤ (shifts n S).length - 1 + 1) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      have := Finset.mem_Icc.1 (hS hx)
      simp only [length_shifts]
      lia
    rw [this]
    simp only [length_shifts]
    lia
  revert hch hhd hne hlast
  cases hl : shifts n S with
  | nil => intro _ _ h; exact absurd rfl h
  | cons x l =>
    intro hch hhd _ hlast
    have hx : x = 1 := by simpa using hhd
    subst hx
    rw [toFinset_of_isChain_step hch]
    simp only [hlast]

/-- C7 interface: splitting a step chain from `1` at position `k`. -/
private theorem chain_split {P Q : List ℕ} {c : ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) (P ++ c :: Q))
    (h1 : (P ++ c :: Q).head? = some 1) :
    1 ≤ c ∧ (∃ p, (∀ v, v ∈ P ↔ 1 ≤ v ∧ v ≤ p) ∧ (c = p ∨ c = p + 1)) ∧
    (∃ q l, (∀ v, v ∈ Q ↔ q ≤ v ∧ v ≤ l) ∧ (q = c ∨ q = c + 1) ∧ q ≤ l + 1) := by
  obtain ⟨hP, hcQ, hlink⟩ := List.isChain_append.1 h
  have hQ : ∃ q l, (∀ v, v ∈ Q ↔ q ≤ v ∧ v ≤ l) ∧ (q = c ∨ q = c + 1) ∧ q ≤ l + 1 := by
    cases Q with
    | nil => exact ⟨c + 1, c, by simp, Or.inr rfl, by lia⟩
    | cons q Q' =>
      rw [List.isChain_cons] at hcQ
      obtain ⟨hr, hch⟩ := hcQ
      obtain ⟨hl1, hl2⟩ := isChain_step_mem hch
      exact ⟨q, _, hl2, hr q (by simp), by lia⟩
  cases P with
  | nil =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h1
    subst h1
    exact ⟨le_rfl, ⟨0, by simp; lia, Or.inr rfl⟩, hQ⟩
  | cons x P' =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
    subst h1
    obtain ⟨hl1, hl2⟩ := isChain_step_mem hP
    have hrel := hlink ((1 :: P').getLast (List.cons_ne_nil _ _))
      (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) c (by simp)
    refine ⟨?_, ⟨_, hl2, hrel⟩, hQ⟩
    lia

private theorem mem_map_pred {Q : List ℕ} (hQ : ∀ w ∈ Q, 1 ≤ w) (v : ℕ) :
    v ∈ Q.map (· - 1) ↔ v + 1 ∈ Q := by
  rw [List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := hQ w hw
    have e : w - 1 + 1 = w := by lia
    rwa [e]
  · intro h
    exact ⟨v + 1, h, by simp⟩

private theorem mem_map_succ {E : List ℕ} (v : ℕ) :
    v ∈ E.map (· + 1) ↔ 1 ≤ v ∧ v - 1 ∈ E := by
  rw [List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · rintro ⟨h1, h2⟩
    exact ⟨v - 1, h2, by lia⟩

private theorem split_take_drop (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    a = a.take k ++ a[k] :: a.drop (k + 1) := by
  rw [List.getElem_cons_drop, List.take_append_drop]

/-- K1: removing the top value of a gap-free list keeps it gap-free. -/
theorem erase_max_gapFree {D : List ℕ} {M : ℕ} (hD : D.toFinset = Finset.Icc 1 M) (hM : M ≠ 0) :
    M ∈ D ∧ ∃ M', (D.erase M).toFinset = Finset.Icc 1 M' ∧ (M' = M ∨ M' + 1 = M) := by
  have hmem : ∀ v, v ∈ D ↔ 1 ≤ v ∧ v ≤ M := fun v => by
    simpa using Finset.ext_iff.1 hD v
  refine ⟨(hmem M).2 ⟨by lia, le_rfl⟩, ?_⟩
  by_cases hM2 : M ∈ D.erase M
  · refine ⟨M, ?_, Or.inl rfl⟩
    ext v
    rw [List.mem_toFinset, Finset.mem_Icc]
    by_cases hv : v = M
    · subst hv
      simp only [hM2, true_iff]
      lia
    · rw [List.mem_erase_of_ne hv, hmem]
  · refine ⟨M - 1, ?_, Or.inr (by lia)⟩
    ext v
    rw [List.mem_toFinset, Finset.mem_Icc]
    by_cases hv : v = M
    · subst hv
      simp only [hM2, false_iff]
      lia
    · rw [List.mem_erase_of_ne hv, hmem]
      lia

private theorem chain_split_getElem {a : List ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) a) (h1 : a.head? = some 1)
    {k : ℕ} (hk : k < a.length) :
    1 ≤ a[k] ∧ (∃ p, (∀ v, v ∈ a.take k ↔ 1 ≤ v ∧ v ≤ p) ∧ (a[k] = p ∨ a[k] = p + 1)) ∧
    (∃ q l, (∀ v, v ∈ a.drop (k + 1) ↔ q ≤ v ∧ v ≤ l) ∧ (q = a[k] ∨ q = a[k] + 1) ∧
      q ≤ l + 1) := by
  apply chain_split
  · rw [← split_take_drop a k hk]
    exact h
  · rw [← split_take_drop a k hk]
    exact h1

/-- Membership in the list `E` of C6/C7. -/
private theorem mem_E {P Q : List ℕ} {c q l : ℕ} (hc : 1 ≤ c)
    (hQ : ∀ v, v ∈ Q ↔ q ≤ v ∧ v ≤ l) (hq : q = c ∨ q = c + 1) (v : ℕ) :
    v ∈ P ++ Q.map (· - 1) ↔ v ∈ P ∨ (q ≤ v + 1 ∧ v + 1 ≤ l) := by
  rw [List.mem_append, mem_map_pred, hQ]
  intro w hw
  have := (hQ w).1 hw
  lia

/-- C7(i). -/
theorem one_le_getElem_of_isChain {a : List ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) a) (h1 : a.head? = some 1)
    {k : ℕ} (hk : k < a.length) : 1 ≤ a[k] :=
  (chain_split_getElem h h1 hk).1

/-- C7(ii). -/
theorem exists_toFinset_eq_Icc_of_zero_notMem {a : List ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) a) (h1 : a.head? = some 1)
    {k : ℕ} (hk : k < a.length)
    (h0 : 0 ∉ a.take k ++ (a.drop (k + 1)).map (· - 1)) :
    ∃ M, (a.take k ++ (a.drop (k + 1)).map (· - 1)).toFinset = Finset.Icc 1 M ∧
      a[k] ≤ M + 1 := by
  obtain ⟨hc, ⟨p, hP, hcp⟩, ⟨q, l, hQ, hq, hql⟩⟩ := chain_split_getElem h h1 hk
  have key := mem_E (P := a.take k) hc hQ hq
  have h0' := fun hh => h0 ((key 0).2 hh)
  simp only [hP] at h0'
  refine ⟨max p (l - 1), ?_, by lia⟩
  ext v
  rw [List.mem_toFinset, Finset.mem_Icc, key, hP]
  lia

/-- C7(iii). -/
theorem eq_one_and_exists_of_zero_mem {a : List ℕ}
    (h : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) a) (h1 : a.head? = some 1)
    {k : ℕ} (hk : k < a.length)
    (h0 : 0 ∈ a.take k ++ (a.drop (k + 1)).map (· - 1)) :
    a[k] = 1 ∧ ∃ M, ((a.take k ++ (a.drop (k + 1)).map (· - 1)).map (· + 1)).toFinset =
      Finset.Icc 1 M := by
  obtain ⟨hc, ⟨p, hP, hcp⟩, ⟨q, l, hQ, hq, hql⟩⟩ := chain_split_getElem h h1 hk
  have key := mem_E (P := a.take k) hc hQ hq
  rw [key, hP] at h0
  refine ⟨by lia, max l (p + 1), ?_⟩
  ext v
  rw [List.mem_toFinset, Finset.mem_Icc, mem_map_succ, key, hP]
  lia

end RealRooted.DescentHit
