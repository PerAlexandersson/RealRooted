module

public import RealRooted.DescentHit.Defs
public import RealRooted.BalancedArrays.CountInterl

/-!
# Root counts: general lemmas for the descent `q`-hit interlacing

Lemmas about `BalancedArrays.rootCount` (roots strictly above `x`), `rootCountGe` (roots at or
above `x`) and `StrictRootShift`.  Note that `StrictInterl` is weak interlacing (common roots
allowed); the lemmas about strictness conclude "no common root" separately.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.DescentHit

open BalancedArrays

/-! ## R1: basics -/

/-- Roots at or above `x` are the roots strictly above `x` plus the multiplicity at `x`. -/
theorem rootCountGe_eq_rootCount_add_count (f : ℝ[X]) (x : ℝ) :
    rootCountGe f x = rootCount f x + f.roots.count x := by
  unfold rootCountGe rootCount
  generalize f.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h1 : x < a
    · have h2 : x ≠ a := h1.ne
      simp [h1, h1.le, h2, ih]
      lia
    · by_cases h3 : x = a
      · subst h3
        simp [ih]
        lia
      · have h4 : ¬ x ≤ a := fun h => h3 (le_antisymm h (not_lt.mp h1))
        simp [h1, h4, h3, ih]

/-- Roots strictly above `x` are among the roots at or above `x`. -/
theorem rootCount_le_rootCountGe (f : ℝ[X]) (x : ℝ) : rootCount f x ≤ rootCountGe f x := by
  rw [rootCountGe_eq_rootCount_add_count]
  lia

/-- At a non-root the two counts agree. -/
theorem rootCountGe_eq_rootCount_of_not_isRoot {f : ℝ[X]} {x : ℝ} (hx : ¬ f.IsRoot x) :
    rootCountGe f x = rootCount f x := by
  have hf : f ≠ 0 := fun h => hx (by simp [h])
  have : f.roots.count x = 0 := Multiset.count_eq_zero.mpr fun h => hx ((mem_roots hf).mp h)
  rw [rootCountGe_eq_rootCount_add_count, this, Nat.add_zero]

/-- At a root of a nonzero polynomial the count at or above exceeds the count above. -/
theorem rootCount_add_one_le_rootCountGe {f : ℝ[X]} {x : ℝ} (hf : f ≠ 0) (hx : f.IsRoot x) :
    rootCount f x + 1 ≤ rootCountGe f x := by
  have : 0 < f.roots.count x := Multiset.count_pos.mpr ((mem_roots hf).mpr hx)
  rw [rootCountGe_eq_rootCount_add_count]
  lia

/-- Strictly above `y > x` is a subset of the roots strictly above `x`. -/
theorem rootCountGe_le_rootCount_of_lt (f : ℝ[X]) {x y : ℝ} (h : x < y) :
    rootCountGe f y ≤ rootCount f x := by
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun r hr => ?_)
  exact lt_of_lt_of_le h hr

/-- `rootCount` is antitone in the threshold. -/
theorem rootCount_anti (f : ℝ[X]) {x y : ℝ} (h : x ≤ y) : rootCount f y ≤ rootCount f x := by
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun r hr => ?_)
  exact lt_of_le_of_lt h hr

/-- `rootCountGe` is antitone in the threshold. -/
theorem rootCountGe_anti (f : ℝ[X]) {x y : ℝ} (h : x ≤ y) : rootCountGe f y ≤ rootCountGe f x := by
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun r hr => ?_)
  exact le_trans h hr

/-! ## R2: a threshold just below -/

private theorem exists_lt_forall_roots {f : ℝ[X]} (x : ℝ) :
    ∃ y, y < x ∧ ∀ r ∈ f.roots, r < x → r ≤ y := by
  classical
  set T := f.roots.toFinset.filter (· < x) with hT_def
  by_cases hT : T.Nonempty
  · refine ⟨T.max' hT, (Finset.mem_filter.mp (T.max'_mem hT)).2, fun r hr hrx => ?_⟩
    exact T.le_max' r (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hrx⟩)
  · refine ⟨x - 1, by linarith, fun r hr hrx => ?_⟩
    exact absurd ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hrx⟩⟩ hT

/-- **Left-continuity of `rootCountGe`.**  Just below `x`, the roots strictly above the
threshold are exactly the roots at or above `x`. -/
theorem exists_lt_rootCount_eq_rootCountGe (f : ℝ[X]) (x : ℝ) :
    ∃ y, y < x ∧ ∀ z, y ≤ z → z < x → rootCount f z = rootCountGe f x := by
  obtain ⟨y, hyx, hy⟩ := exists_lt_forall_roots (f := f) x
  refine ⟨y, hyx, fun z hyz hzx => ?_⟩
  unfold rootCount rootCountGe
  congr 1
  refine Multiset.filter_congr fun r hr => ?_
  constructor
  · intro hzr
    by_contra hxr
    have := hy r hr (not_le.mp hxr)
    linarith
  · intro hxr
    linarith

/-! ## R3, R5: counts under interlacing -/

/-- Interlacing bounds the counts at or above `x` as well. -/
theorem rootCountGe_bounds_of_strictInterl {f g : ℝ[X]} (h : StrictInterl f g) (x : ℝ) :
    rootCountGe f x ≤ rootCountGe g x ∧ rootCountGe g x ≤ rootCountGe f x + 1 := by
  obtain ⟨y₁, hy₁, h₁⟩ := exists_lt_rootCount_eq_rootCountGe f x
  obtain ⟨y₂, hy₂, h₂⟩ := exists_lt_rootCount_eq_rootCountGe g x
  have hz : max y₁ y₂ < x := max_lt hy₁ hy₂
  have e₁ := h₁ (max y₁ y₂) (le_max_left _ _) hz
  have e₂ := h₂ (max y₁ y₂) (le_max_right _ _) hz
  have := rootCount_bounds_of_strictInterl h (max y₁ y₂)
  lia

/-- At a root `x` of `g` that is not a root of `f`, interlacing `f ≪ g` forces equal counts
above `x`. -/
theorem rootCount_eq_of_strictInterl_of_isRoot_right {f g : ℝ[X]} (h : StrictInterl f g)
    {x : ℝ} (hg : g.IsRoot x) (hf : ¬ f.IsRoot x) : rootCount f x = rootCount g x := by
  have h1 := rootCount_bounds_of_strictInterl h x
  have h2 := (rootCountGe_bounds_of_strictInterl h x).2
  have h3 := rootCount_add_one_le_rootCountGe h.2.1.1 hg
  rw [rootCountGe_eq_rootCount_of_not_isRoot hf] at h2
  lia

/-- At a root `x` of `f` that is not a root of `g`, interlacing `f ≪ g` gives one more root of
`g` above `x`. -/
theorem rootCount_eq_add_one_of_strictInterl_of_isRoot_left {f g : ℝ[X]} (h : StrictInterl f g)
    {x : ℝ} (hf : f.IsRoot x) (hg : ¬ g.IsRoot x) : rootCount g x = rootCount f x + 1 := by
  have h1 := rootCount_bounds_of_strictInterl h x
  have h2 := (rootCountGe_bounds_of_strictInterl h x).1
  have h3 := rootCount_add_one_le_rootCountGe h.1.1 hf
  rw [rootCountGe_eq_rootCount_of_not_isRoot hg] at h2
  lia

/-! ## R4: dilation -/

private theorem roots_comp_C_mul_X (f : ℝ[X]) {a : ℝ} (ha : a ≠ 0) :
    (f.comp (C a * X)).roots = f.roots.map (fun r => a⁻¹ * r) := by
  simpa using Polynomial.roots_comp_C_mul_X_add_C f a 0 ha.isUnit

/-- Roots of `f(a t)` above `x` correspond to roots of `f` above `a x`. -/
theorem rootCount_comp_C_mul_X (f : ℝ[X]) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    rootCount (f.comp (C a * X)) x = rootCount f (a * x) := by
  unfold rootCount
  rw [roots_comp_C_mul_X f ha.ne', Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun r _ => ?_
  simp only [Function.comp_apply]
  rw [lt_inv_mul_iff₀ ha, mul_comm]

/-- Roots of `f(a t)` at or above `x` correspond to roots of `f` at or above `a x`. -/
theorem rootCountGe_comp_C_mul_X (f : ℝ[X]) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    rootCountGe (f.comp (C a * X)) x = rootCountGe f (a * x) := by
  unfold rootCountGe
  rw [roots_comp_C_mul_X f ha.ne', Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun r _ => ?_
  simp only [Function.comp_apply]
  rw [le_inv_mul_iff₀ ha, mul_comm]

/-! ## R6: algebra of `StrictRootShift` -/

/-- `StrictRootShift` is transitive. -/
theorem StrictRootShift.trans {f g k : ℝ[X]} (h₁ : StrictRootShift f g)
    (h₂ : StrictRootShift g k) : StrictRootShift f k := fun x hx =>
  (h₁ x hx).trans ((rootCount_le_rootCountGe g x).trans (h₂ x hx))

/-- A common factor `X` preserves `StrictRootShift` (the new root `0` lies above all
negative thresholds). -/
theorem StrictRootShift.X_mul {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : StrictRootShift f g) : StrictRootShift (X * f) (X * g) := by
  intro x hx
  have e : rootCountGe (X * f) x = rootCountGe f x + 1 := by
    rw [rootCountGe_eq_rootCount_add_count, rootCountGe_eq_rootCount_add_count,
      rootCount_X_mul hf hx, roots_mul (mul_ne_zero X_ne_zero hf), roots_X, Multiset.count_add,
      Multiset.count_singleton]
    simp [hx.ne]
    lia
  rw [e, rootCount_X_mul hg hx]
  exact Nat.add_le_add_right (h x hx) 1

/-- Dilating both sides by the same positive factor preserves `StrictRootShift`. -/
theorem StrictRootShift.comp_C_mul_X {f g : ℝ[X]} (h : StrictRootShift f g) {a : ℝ}
    (ha : 0 < a) : StrictRootShift (f.comp (C a * X)) (g.comp (C a * X)) := by
  intro x hx
  rw [rootCountGe_comp_C_mul_X f ha, rootCount_comp_C_mul_X g ha]
  exact h _ (mul_neg_of_pos_of_neg ha hx)

/-- Nonzero scalar factors do not change `StrictRootShift`. -/
theorem StrictRootShift.C_mul {f g : ℝ[X]} (h : StrictRootShift f g) {c d : ℝ} (hc : c ≠ 0)
    (hd : d ≠ 0) : StrictRootShift (C c * f) (C d * g) := by
  intro x hx
  have e : rootCountGe (C c * f) x = rootCountGe f x := by
    unfold rootCountGe
    rw [roots_C_mul _ hc]
  rw [e, rootCount_C_mul hd]
  exact h x hx

/-- Combined form used for the `q < 1` reduction: dilate by `a > 0` and rescale by nonzero
constants. -/
theorem StrictRootShift.C_mul_comp {f g : ℝ[X]} (h : StrictRootShift f g) {a : ℝ} (ha : 0 < a)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    StrictRootShift (C c * f.comp (C a * X)) (C d * g.comp (C a * X)) :=
  (h.comp_C_mul_X ha).C_mul hc hd

/-! ## R8: `P ≪ P(q t)` from separated roots -/

private theorem card_filter_window_le_one {s : Multiset ℝ} (hs : s.Nodup) {q x : ℝ}
    (hq : 1 < q) (hgap : ∀ r ∈ s, ∀ t ∈ s, r < t → r < q * t) :
    (s.filter fun r => ¬ x < r ∧ q * x < r).card ≤ 1 := by
  classical
  rw [← Multiset.toFinset_card_of_nodup (hs.filter _), Finset.card_le_one]
  intro a ha b hb
  simp only [Multiset.mem_toFinset, Multiset.mem_filter] at ha hb
  have key : ∀ {a b : ℝ}, a ∈ s → b ∈ s → (¬ x < b ∧ q * x < a) → a < b → False := by
    intro a b has hbs ⟨hb1, ha2⟩ hab
    have h1 := hgap a has b hbs hab
    have : q * b ≤ q * x := mul_le_mul_of_nonneg_left (not_lt.mp hb1) (by linarith)
    linarith
  rcases lt_trichotomy a b with h | h | h
  · exact (key ha.1 hb.1 ⟨hb.2.1, ha.2.2⟩ h).elim
  · exact h
  · exact (key hb.1 ha.1 ⟨ha.2.1, hb.2.2⟩ h).elim

/-- At most one root (counted with multiplicity) lies in each window `(q x, x]` when the roots
are simple and `q`-separated. -/
theorem rootCount_dilate_le_add_one {P : ℝ[X]} {q : ℝ} (hq : 1 < q) (hnd : P.roots.Nodup)
    (hgap : ∀ r ∈ P.roots, ∀ t ∈ P.roots, r < t → r < q * t) {x : ℝ} (hx : x < 0) :
    rootCount P (q * x) ≤ rootCount P x + 1 := by
  classical
  have hle : q * x ≤ x := by nlinarith
  have hsplit := Multiset.filter_add_not (fun r => x < r) (P.roots.filter fun r => q * x < r)
  have h1 : ((P.roots.filter fun r => q * x < r).filter fun r => x < r).card ≤ rootCount P x := by
    refine Multiset.card_le_card ?_
    rw [Multiset.filter_filter]
    exact Multiset.monotone_filter_right _ fun r hr => hr.1
  have h2 := card_filter_window_le_one (x := x) hnd hq hgap
  rw [Multiset.filter_filter] at hsplit
  have h3 : ((P.roots.filter fun r => q * x < r).filter fun r => ¬ x < r).card ≤ 1 := by
    rw [Multiset.filter_filter]
    refine le_trans (Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)) h2
    exact fun r hr => hr
  have h4 : rootCount P (q * x) = (((P.roots.filter fun r => q * x < r).filter fun r => x < r)
      + ((P.roots.filter fun r => q * x < r).filter fun r => ¬ x < r)).card := by
    rw [Multiset.filter_add_not]; rfl
  rw [h4, Multiset.card_add]
  lia

/-- **`P ≪ P(q t)`** for a nonzero split polynomial with simple negative roots separated by the
factor `q > 1` (`r < t` roots implies `r < q t`).  The conclusion includes that `P` and `P(q t)`
have no common root. -/
theorem strictInterl_comp_C_mul_X_self {P : ℝ[X]} (hP : P ≠ 0) (hs : P.Splits) {q : ℝ}
    (hq : 1 < q) (hneg : ∀ r ∈ P.roots, r < 0) (hnd : P.roots.Nodup)
    (hgap : ∀ r ∈ P.roots, ∀ t ∈ P.roots, r < t → r < q * t) :
    StrictInterl P (P.comp (C q * X)) ∧ ∀ x, P.IsRoot x → ¬ (P.comp (C q * X)).IsRoot x := by
  have hq0 : 0 < q := by linarith
  have hg0 : P.comp (C q * X) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.comp (C q⁻¹ * X)) h
    simp only [comp_assoc, zero_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hq0.ne', C_1, one_mul, comp_X] at this
    exact hP this
  have hgs : (P.comp (C q * X)).Splits :=
    hs.comp_of_natDegree_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  refine ⟨strictInterl_of_rootCount_bounds hP hs hg0 hgs fun x => ?_, fun x hPx hcx => ?_⟩
  · rw [rootCount_comp_C_mul_X P hq0]
    by_cases hx : x < 0
    · refine ⟨rootCount_anti P (by nlinarith), rootCount_dilate_le_add_one hq hnd hgap hx⟩
    · have hz : ∀ y, 0 ≤ y → rootCount P y = 0 := fun y hy => by
        unfold rootCount
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro r hr
        have := hneg r hr
        linarith
      rw [hz x (not_lt.mp hx), hz (q * x) (by nlinarith [not_lt.mp hx])]
      simp
  · have hxr : x < 0 := hneg x ((mem_roots hP).mpr hPx)
    have hqx : q * x ∈ P.roots := by
      rw [mem_roots hP]
      simpa [IsRoot.def, eval_comp] using hcx
    have := hgap (q * x) hqx x ((mem_roots hP).mpr hPx) (by nlinarith)
    nlinarith

/-! ## R7: `B = A - c (1 - X) G` -/

/-- **R7a.**  At a root `r` of `A`, the count of `B` above `r` is at least the count of `A` at or
above `r`: the sign of `B(r) = -c (1 - r) G(r)` is opposite to that of `G(r)`. -/
theorem rootCountGe_le_rootCount_of_isRoot_of_eq_sub {G A B : ℝ[X]} {c : ℝ}
    (hGA : StrictInterl G A) (hno : ∀ x, A.IsRoot x → ¬ G.IsRoot x) (hGB : StrictInterl G B)
    (hGlc : 0 < G.leadingCoeff) (hBlc : 0 < B.leadingCoeff) (hc : 0 < c)
    (hB : B = A - C c * (1 - X) * G) {r : ℝ} (hAr : A.IsRoot r) (hr : r < 1) :
    rootCountGe A r ≤ rootCount B r := by
  have hGr : ¬ G.IsRoot r := hno r hAr
  have hGr' : G.eval r ≠ 0 := hGr
  have hBr : B.eval r = -(c * (1 - r) * G.eval r) := by
    rw [hB]
    simp only [eval_sub, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    rw [hAr.eq_zero]
    ring
  have hBr0 : B.eval r ≠ 0 := by
    rw [hBr]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_pos hc (by linarith)).ne' hGr')
  have s1 := neg_one_pow_rootCount_mul_eval_pos hGB.1.2 hGlc hGr'
  have s2 := neg_one_pow_rootCount_mul_eval_pos hGB.2.1.2 hBlc hBr0
  have hb := rootCount_bounds_of_strictInterl hGB r
  have h3 := (rootCountGe_bounds_of_strictInterl hGA r).2
  rw [rootCountGe_eq_rootCount_of_not_isRoot hGr] at h3
  have hcr : 0 < c * (1 - r) := mul_pos hc (by linarith)
  have hne : rootCount B r ≠ rootCount G r := by
    intro heq
    rw [heq, hBr] at s2
    nlinarith
  have := rootCount_le_rootCountGe G r
  rw [rootCountGe_eq_rootCount_of_not_isRoot hGr] at this
  lia

/-- **R7.**  Let `G ≪ A` with no common root and `G ≪ B`, all with positive leading
coefficients, where `B = A - c (1 - X) G` with `c > 0` and all roots of `A` are below `1`.
Then `B` has at least as many roots above `x` as `A` has at or above `x`. -/
theorem rootCountGe_le_of_eq_sub {G A B : ℝ[X]} {c : ℝ}
    (hGA : StrictInterl G A) (hno : ∀ x, A.IsRoot x → ¬ G.IsRoot x) (hGB : StrictInterl G B)
    (hGlc : 0 < G.leadingCoeff) (hBlc : 0 < B.leadingCoeff) (hc : 0 < c)
    (hB : B = A - C c * (1 - X) * G) (hA1 : ∀ r ∈ A.roots, r < 1) (x : ℝ) :
    rootCountGe A x ≤ rootCount B x := by
  classical
  by_cases h : ∃ r ∈ A.roots, x ≤ r
  · set T := A.roots.toFinset.filter (x ≤ ·) with hT
    have hTne : T.Nonempty := by
      obtain ⟨r, hr, hxr⟩ := h
      exact ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hxr⟩⟩
    have hmem := Finset.mem_filter.mp (T.min'_mem hTne)
    set r := T.min' hTne
    have hrA : r ∈ A.roots := Multiset.mem_toFinset.mp hmem.1
    have heq : rootCountGe A x = rootCountGe A r := by
      unfold rootCountGe
      congr 1
      refine Multiset.filter_congr fun s hs => ?_
      constructor
      · intro hxs
        exact T.min'_le s (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, hxs⟩)
      · intro hrs
        exact hmem.2.trans hrs
    have hA0 : A ≠ 0 := hGA.2.1.1
    have := rootCountGe_le_rootCount_of_isRoot_of_eq_sub hGA hno hGB hGlc hBlc hc hB
      ((mem_roots hA0).mp hrA) (hA1 r hrA)
    rw [heq]
    exact this.trans (rootCount_anti B hmem.2)
  · push Not at h
    have : rootCountGe A x = 0 := by
      unfold rootCountGe
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      exact fun r hr => not_le.mpr (h r hr)
    rw [this]
    exact Nat.zero_le _

/-! ## R8': `T ≪ T(q t)` from a common interleaver `P` -/

private theorem comp_C_mul_X_ne_zero {P : ℝ[X]} (hP : P ≠ 0) {q : ℝ} (hq : 0 < q) :
    P.comp (C q * X) ≠ 0 := by
  intro h
  have := congrArg (fun p => p.comp (C q⁻¹ * X)) h
  simp only [comp_assoc, zero_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hq.ne', C_1, one_mul, comp_X] at this
  exact hP this

/-- **`T ≪ T(q t)` via an interleaver.**  If `P ≪ T` and `P(q t) ≪ T` (the latter without a common
root with `T`) and `T` has simple negative roots, then `T ≪ T(q t)` and they have no common root. -/
theorem strictInterl_comp_C_mul_X_self_of_interl {P T : ℝ[X]} {q : ℝ} (hq : 1 < q)
    (hPT : StrictInterl P T)
    (hQT : StrictInterl (P.comp (C q * X)) T)
    (hnoQ : ∀ x, T.IsRoot x → ¬ (P.comp (C q * X)).IsRoot x) (hT : IsNegativeSimple T) :
    StrictInterl T (T.comp (C q * X)) ∧ ∀ x, T.IsRoot x → ¬ (T.comp (C q * X)).IsRoot x := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hT0, hTs, -, -, hTneg⟩ := hT
  have hg0 := comp_C_mul_X_ne_zero hT0 hq0
  have hgs : (T.comp (C q * X)).Splits :=
    hTs.comp_of_natDegree_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  refine ⟨strictInterl_of_rootCount_bounds hT0 hTs hg0 hgs fun x => ?_, fun s hs hcs => ?_⟩
  · rw [rootCount_comp_C_mul_X T hq0]
    by_cases hx : x < 0
    · have h1 := rootCount_anti T (show q * x ≤ x by nlinarith)
      have h2 := (rootCount_bounds_of_strictInterl hPT (q * x)).2
      have h3 := (rootCount_bounds_of_strictInterl hQT x).1
      rw [rootCount_comp_C_mul_X P hq0] at h3
      exact ⟨by lia, by lia⟩
    · have hz : ∀ y, 0 ≤ y → rootCount T y = 0 := fun y hy => by
        unfold rootCount
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro r hr
        have := hTneg r hr
        linarith
      rw [hz x (not_lt.mp hx), hz (q * x) (by nlinarith [not_lt.mp hx])]
      simp
  · have hsr : s < 0 := hTneg s ((mem_roots hT0).mpr hs)
    have hqs : T.IsRoot (q * s) := by simpa [IsRoot.def, eval_comp] using hcs
    have hlt : q * s < s := by nlinarith
    have a1 := rootCountGe_le_rootCount_of_lt T hlt
    have a2 := rootCount_add_one_le_rootCountGe hT0 hqs
    have a3 := (rootCountGe_bounds_of_strictInterl hPT (q * s)).2
    have hPq : ¬ P.IsRoot (q * s) := by
      intro h
      exact hnoQ s hs (by simpa [IsRoot.def, eval_comp] using h)
    rw [rootCountGe_eq_rootCount_of_not_isRoot hPq] at a3
    have a4 : rootCount P (q * s) = rootCount T s := by
      rw [← rootCount_comp_C_mul_X P hq0 s]
      exact rootCount_eq_of_strictInterl_of_isRoot_right hQT hs (hnoQ s hs)
    have a5 := rootCount_add_one_le_rootCountGe hT0 hs
    lia

/-! ## R9: interlacing from a root shift -/

/-- **Interlacing from root shifts.**  Let `f` and `g` be nonzero split polynomials with
negative roots.  If `g` has at least as many roots above `x` as `f` at or above `x`, and `g`
has at most one more root at or above `x` than `f` above `x`, for every `x < 0`, then `f ≪ g`
(weak interlacing) and `f`, `g` have no common root. -/
theorem strictInterl_of_rootCount_shift {f g : ℝ[X]} (hf : f ≠ 0) (hfs : f.Splits)
    (hg : g ≠ 0) (hgs : g.Splits) (hfr : ∀ r ∈ f.roots, r < 0) (hgr : ∀ r ∈ g.roots, r < 0)
    (h₁ : ∀ x < 0, rootCountGe f x ≤ rootCount g x)
    (h₂ : ∀ x < 0, rootCountGe g x ≤ rootCount f x + 1) :
    StrictInterl f g ∧ ∀ x, g.IsRoot x → ¬ f.IsRoot x := by
  have hpos : ∀ {p : ℝ[X]}, (∀ r ∈ p.roots, r < 0) → ∀ x, 0 ≤ x → rootCount p x = 0 := by
    intro p hp x hx
    unfold rootCount
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro r hr
    have := hp r hr
    linarith
  have hb : ∀ x, rootCount f x ≤ rootCount g x ∧ rootCount g x ≤ rootCount f x + 1 := by
    intro x
    by_cases hx : x < 0
    · have := rootCount_le_rootCountGe f x
      have := rootCount_le_rootCountGe g x
      have := h₁ x hx
      have := h₂ x hx
      lia
    · rw [hpos hfr x (not_lt.mp hx), hpos hgr x (not_lt.mp hx)]
      simp
  refine ⟨strictInterl_of_rootCount_bounds hf hfs hg hgs hb, fun x hgx hfx => ?_⟩
  have hx : x < 0 := hgr x ((mem_roots hg).mpr hgx)
  have a1 := rootCount_add_one_le_rootCountGe hf hfx
  have a2 := rootCount_add_one_le_rootCountGe hg hgx
  have := h₁ x hx
  have := h₂ x hx
  lia

/-- **Interlacing from `StrictRootShift`.**  If `f ⇝ g` and `g ⇝ X * f` (in the sense of
`StrictRootShift`) for nonzero split polynomials with negative roots, then `f ≪ g` (weak
interlacing) and `f`, `g` have no common root. -/
theorem strictInterl_of_strictRootShift {f g : ℝ[X]} (hf : f ≠ 0) (hfs : f.Splits)
    (hg : g ≠ 0) (hgs : g.Splits) (hfr : ∀ r ∈ f.roots, r < 0) (hgr : ∀ r ∈ g.roots, r < 0)
    (h₁ : StrictRootShift f g) (h₂ : StrictRootShift g (X * f)) :
    StrictInterl f g ∧ ∀ x, g.IsRoot x → ¬ f.IsRoot x :=
  strictInterl_of_rootCount_shift hf hfs hg hgs hfr hgr h₁ fun x hx => by
    have := h₂ x hx
    rwa [rootCount_X_mul hf hx] at this

end RealRooted.DescentHit
