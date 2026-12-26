module

public import RealRooted.DescentHit.Defs
import RealRooted.DescentHit.GapFree
import RealRooted.DescentHit.Insert
import RealRooted.DescentHit.InsertRoots
import RealRooted.DescentHit.RootCount
import RealRooted.DescentHit.Series
import RealRooted.DescentHit.Shifts

/-!
# Graphical descent `q`-hit polynomials: interlacing (Li–Zheng Conjecture 5.1(ii))

For `S ⊆ {2, …, n}`, `r ∈ {2, …, n} \ S` and every `q > 0` we prove that `A_S` interlaces
`A_{S ∪ {r}}` with no common root (`strictInterl_descentNumerator_insert`), and that `A_S` has
simple negative roots and degree `|S|`.  Starting from the shifts `a = shifts n S` we lower the
entries one at a time from the right; each step moves the roots strictly to the left.  The list
`lowerFrom (r - 1) a` represents `S ∪ {r}` and `lowerFrom 0 a` represents `t A_S`.  The case
`q < 1` reduces to `q⁻¹ > 1` by the symmetry `numerator_inv`; the dilation is common to all
lists of length `n`.

The library's `StrictInterl` is weak interlacing; the absence of common roots is a separate
conjunct.
-/

public section

open Polynomial

namespace RealRooted.DescentHit

variable {q : ℝ}

variable {n r : ℕ} {S : Finset ℕ}

/-- The numerator of the descent `q`-hit series is `(t; q)_{n+1}` times the hit series. -/
theorem coe_descentNumerator (n : ℕ) (S : Finset ℕ) (q : ℝ) :
    ((descentNumerator n S q : ℝ[X]) : PowerSeries ℝ) =
      (qPochhammer q (n + 1) : PowerSeries ℝ) * hitSeries q (shifts n S) := by
  rw [descentNumerator, coe_numerator, length_shifts]

private theorem StrictRootShift.of_C_mul {f g : ℝ[X]} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : StrictRootShift (C c * f) (C d * g)) : StrictRootShift f g := by
  have := h.C_mul (inv_ne_zero hc) (inv_ne_zero hd)
  rwa [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
    inv_mul_cancel₀ hd, C_1, one_mul, one_mul] at this

private theorem numerator_inv' (hq : q ≠ 0) (D : List ℕ) :
    C (q⁻¹ ^ D.sum) * numerator q D =
      C (q⁻¹ ^ D.length) * (numerator q⁻¹ D).comp (C (q⁻¹ ^ D.length)⁻¹ * X) := by
  have := numerator_inv (inv_ne_zero hq) D
  rwa [inv_inv] at this

/-- Transfer of `StrictRootShift` from `q⁻¹` to `q` for lists of the same length. -/
private theorem strictRootShift_numerator_of_inv (hq : 0 < q) {L₁ L₀ : List ℕ}
    (hlen : L₁.length = L₀.length) (h : StrictRootShift (numerator q⁻¹ L₁) (numerator q⁻¹ L₀)) :
    StrictRootShift (numerator q L₁) (numerator q L₀) := by
  have hq' : (0 : ℝ) < q⁻¹ ^ L₀.length := by positivity
  have e₁ := numerator_inv' hq.ne' L₁
  have e₀ := numerator_inv' hq.ne' L₀
  rw [hlen] at e₁
  have h₂ := h.C_mul_comp (inv_pos.2 hq') hq'.ne' hq'.ne'
  rw [← e₁, ← e₀] at h₂
  exact h₂.of_C_mul (by positivity) (by positivity)

/-- Transfer of negative simplicity from `q⁻¹` to `q`. -/
private theorem isNegativeSimple_numerator_of_inv (hq : 0 < q) {D : List ℕ}
    (h : IsNegativeSimple (numerator q⁻¹ D)) :
    IsNegativeSimple (numerator q D) ∧
      (numerator q D).natDegree = (numerator q⁻¹ D).natDegree := by
  have e := numerator_inv' hq.ne' D
  have hc : (0 : ℝ) < q⁻¹ ^ D.sum := by positivity
  have hd : (0 : ℝ) < q⁻¹ ^ D.length := by positivity
  obtain ⟨h₁, h₂⟩ := IsNegativeSimple.comp_C_mul_X (inv_pos.2 hd) h
  have h₃ := IsNegativeSimple.C_mul hd h₁
  rw [← e] at h₃
  have heq : numerator q D = C (q⁻¹ ^ D.sum)⁻¹ * (C (q⁻¹ ^ D.sum) * numerator q D) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc.ne', C_1, one_mul]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact IsNegativeSimple.C_mul (inv_pos.2 hc) h₃
  · have := congrArg natDegree e
    rwa [natDegree_C_mul hc.ne', natDegree_C_mul hd.ne', h₂] at this

/-- For every `q > 0`, a list of shifts whose distinct values are `1, …, M` has a negative simple
numerator of degree `|D| - M`. -/
theorem isNegativeSimple_numerator (hq : 0 < q) {D : List ℕ} {M : ℕ}
    (hD : D.toFinset = Finset.Icc 1 M) :
    IsNegativeSimple (numerator q D) ∧ (numerator q D).natDegree + M = D.length := by
  rcases le_or_gt 1 q with h1 | h1
  · exact ⟨(rootInv_numerator h1 hD).1.1, (rootInv_numerator h1 hD).2⟩
  · obtain ⟨hP, hdeg⟩ := rootInv_numerator ((one_le_inv₀ hq).2 h1.le) hD
    obtain ⟨h₃, h₄⟩ := isNegativeSimple_numerator_of_inv hq hP.1
    rw [h₄]
    exact ⟨h₃, hdeg⟩

/-- One lowering step for `q ≥ 1` along a step chain starting at `1`. -/
private theorem strictRootShift_lowerFrom_of_one_le (hq : 1 ≤ q) {a : List ℕ}
    (hch : List.IsChain (fun x y : ℕ => y = x ∨ y = x + 1) a) (h1 : a.head? = some 1)
    {k : ℕ} (hk : k < a.length) :
    StrictRootShift (numerator q (lowerFrom (k + 1) a)) (numerator q (lowerFrom k a)) := by
  rw [numerator_perm q (lowerFrom_succ_perm a k hk), numerator_perm q (lowerFrom_perm a k hk)]
  by_cases h0 : 0 ∈ a.take k ++ (a.drop (k + 1)).map (· - 1)
  · obtain ⟨ha, M, hM⟩ := eq_one_and_exists_of_zero_mem hch h1 hk h0
    rw [ha]
    exact strictRootShift_numerator_cons_zero hq h0 hM
  · obtain ⟨M, hM, hle⟩ := exists_toFinset_eq_Icc_of_zero_notMem hch h1 hk h0
    exact strictRootShift_numerator_cons hq hM (one_le_getElem_of_isChain hch h1 hk) hle

/-- **M1.**  Lowering the shift at position `k` (0-based) of `a = shifts n S`, when the later
shifts are already lowered, moves the roots strictly to the left, for every `q > 0`. -/
theorem strictRootShift_lowerFrom_shifts (hq : 0 < q) (hS : S ⊆ Finset.Icc 2 n) {k : ℕ}
    (hk : k < n) :
    StrictRootShift (numerator q (lowerFrom (k + 1) (shifts n S)))
      (numerator q (lowerFrom k (shifts n S))) := by
  have hn : 1 ≤ n := by lia
  have hk' : k < (shifts n S).length := by rw [length_shifts]; exact hk
  have key : ∀ {p : ℝ}, 1 ≤ p → StrictRootShift (numerator p (lowerFrom (k + 1) (shifts n S)))
      (numerator p (lowerFrom k (shifts n S))) := fun hp =>
    strictRootShift_lowerFrom_of_one_le hp (isChain_shifts hS) (head?_shifts hS hn) hk'
  rcases le_or_gt 1 q with h1 | h1
  · exact key h1
  · exact strictRootShift_numerator_of_inv hq (by simp) (key ((one_le_inv₀ hq).2 h1.le))

/-- **M2.**  The lowering path: for `j < k ≤ n` the roots for `lowerFrom j` lie strictly left of
those for `lowerFrom k`. -/
theorem strictRootShift_lowerFrom_shifts_of_lt (hq : 0 < q) (hS : S ⊆ Finset.Icc 2 n)
    {j k : ℕ} (hjk : j < k) (hkn : k ≤ n) :
    StrictRootShift (numerator q (lowerFrom k (shifts n S)))
      (numerator q (lowerFrom j (shifts n S))) := by
  induction k with
  | zero => lia
  | succ k ih =>
    have hstep := strictRootShift_lowerFrom_shifts hq hS (k := k) (by lia)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hj | rfl
    · exact hstep.trans (ih hj (by lia))
    · exact hstep

private theorem descentNumerator_aux (hq : 0 < q) (hS : S ⊆ Finset.Icc 2 n) :
    IsNegativeSimple (descentNumerator n S q) ∧ (descentNumerator n S q).natDegree = S.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : S = ∅ := Finset.subset_empty.1 (hS.trans (by simp))
    subst this
    simp [descentNumerator, shifts, numerator_nil, isNegativeSimple_one]
  · obtain ⟨h₁, h₂⟩ := isNegativeSimple_numerator hq (toFinset_shifts hS hn)
    have := card_succ_le hS hn
    rw [length_shifts] at h₂
    refine ⟨h₁, ?_⟩
    unfold descentNumerator
    lia

/-- **M3.**  For `q > 0` the numerator `A_S` has simple negative roots and positive leading
coefficient. -/
theorem isNegativeSimple_descentNumerator (hq : 0 < q) (hS : S ⊆ Finset.Icc 2 n) :
    IsNegativeSimple (descentNumerator n S q) :=
  (descentNumerator_aux hq hS).1

/-- **M3.**  For `q > 0` the numerator `A_S` has degree `|S|`. -/
theorem natDegree_descentNumerator (hq : 0 < q) (hS : S ⊆ Finset.Icc 2 n) :
    (descentNumerator n S q).natDegree = S.card :=
  (descentNumerator_aux hq hS).2

private theorem X_mul_descentNumerator (hS : S ⊆ Finset.Icc 2 n) (hn : 1 ≤ n) :
    X * descentNumerator n S q = numerator q (lowerFrom 0 (shifts n S)) := by
  have hge : ∀ i (hi : i < (shifts n S).length), 1 ≤ (shifts n S)[i] := fun _ hi =>
    one_le_getElem_of_isChain (isChain_shifts hS) (head?_shifts hS hn) hi
  have h0 : 0 < (shifts n S).length := by rw [length_shifts]; lia
  have hfirst : (shifts n S)[0] = 1 := by
    have := head?_shifts hS hn
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at this
    exact Option.some_injective _ this
  have hmem : 0 ∈ (shifts n S).map (· - 1) :=
    List.mem_map.2 ⟨(shifts n S)[0], List.getElem_mem h0, by simp [hfirst]⟩
  have hid : ((shifts n S).map (· - 1)).map (· + 1) = shifts n S := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, Function.comp_apply]
    have := hge i h₂
    lia
  rw [lowerFrom_zero, numerator_eq_X_mul q hmem, hid, descentNumerator]

/-- **Li–Zheng Conjecture 5.1(ii)** (arXiv:2612.10295, RealRooted issue #2969).  For `q > 0`,
`S ⊆ {2, …, n}` and `r ∈ {2, …, n} \ S`, the numerator `A_S` interlaces `A_{S ∪ {r}}`
(`StrictInterl` is the library's weak interlacing), and the two have no common root; together
with `isNegativeSimple_descentNumerator` this is strict interlacing. -/
theorem strictInterl_descentNumerator_insert (hq : 0 < q) (hS : S ⊆ Finset.Icc 2 n)
    (hr2 : 2 ≤ r) (hrn : r ≤ n) (hrS : r ∉ S) :
    StrictInterl (descentNumerator n S q) (descentNumerator n (insert r S) q) ∧
      ∀ x, (descentNumerator n (insert r S) q).IsRoot x → ¬ (descentNumerator n S q).IsRoot x := by
  have hn : 1 ≤ n := by lia
  have hS' : insert r S ⊆ Finset.Icc 2 n := Finset.insert_subset (Finset.mem_Icc.2 ⟨hr2, hrn⟩) hS
  obtain ⟨hf, hfs, -, -, hfr⟩ := isNegativeSimple_descentNumerator hq hS
  obtain ⟨hg, hgs, -, -, hgr⟩ := isNegativeSimple_descentNumerator hq hS'
  have eS : descentNumerator n S q = numerator q (lowerFrom n (shifts n S)) := by
    have := lowerFrom_length (shifts n S)
    rw [length_shifts] at this
    rw [descentNumerator, this]
  have eI : descentNumerator n (insert r S) q = numerator q (lowerFrom (r - 1) (shifts n S)) := by
    rw [descentNumerator, shifts_insert hr2 hrS]
  have h₁ := strictRootShift_lowerFrom_shifts_of_lt hq hS (j := r - 1) (k := n) (by lia) le_rfl
  have h₂ := strictRootShift_lowerFrom_shifts_of_lt hq hS (j := 0) (k := r - 1) (by lia) (by lia)
  rw [← eS, ← eI] at h₁
  rw [← eI, ← X_mul_descentNumerator hS hn] at h₂
  exact strictInterl_of_strictRootShift hf hfs hg hgs hfr hgr h₁ h₂

end RealRooted.DescentHit
