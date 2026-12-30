/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.CrownPoset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.PowerSeries.Basic
import RealRooted.Mathlib.RingTheory.PowerSeries.ChooseMulChoose
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# The whirl lattice points and the wheel end of the Cao–Fu pencil

Cao–Fu, *Real-rooted Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*,
arXiv:2610.40496v1 (issue #2189), identify the minimum-zero lattice points of `q O(C_(2r))`
with the lattice points of the dilated whirl base polytope through the map `Φ_q`
(`whirlMap`, `CaoFu/CrownPoset.lean`). The spokes of `Φ_q(f)` are the *rises* of `f` into
the maximal elements and the rim coordinates are `q` minus the *drops* out of them. The
wheel base polytope is cut out of the whirl one by `x(rim) ≤ q (r - 1)`, that is, by
`q ≤ ∑ rises` (`whirlMap_rim_sum_le_iff`). We prove:

* the rises and drops of a minimum-zero point have the same sum `s` (its *total rise*), and
  the point is determined by them (`crownRiseDrop_injective`); for `s ≤ q` the minimum-zero
  points of total rise `s` are in bijection with pairs of weak `r`-compositions of `s`
  (`crownRiseDrop_bijective`), hence there are `C(s+r-1, r-1)^2` of them
  (`crownMinZeroRise_eq`);
* consequently `#{min-zero points} = ∑_(s<q) C(s+r-1, r-1)^2 + #{total rise ≥ q}`
  (`crownMinZero_eq_sum_add_wheel`);
* with the double hockey-stick identity
  (`PowerSeries.mk_choose_sq_mul_one_sub_pow`, Ferroni, Lemma A.3), the points of total
  rise at least `q` have generating series `(H_r - t B_(r-1))/(1-t)^(2r)`, so their
  numerator is the `λ = 1` member `pencil n 1` of the Cao–Fu pencil
  (`crownWheelCount_powerSeries`, coefficient form `crownWheelCount_eq_sum`);
* the image of the minimum-zero points under `Φ_q` is exactly the explicit set
  `whirlLatticePoints`: integer points of `[0, q]^E` with coordinate sum `q r` satisfying
  the fan inequalities `x(F) ≤ q rk(F)` (`whirlMap_image_eq_whirlLatticePoints`).

What is not formalized: that `whirlLatticePoints` is `q P(N_r) ∩ ℤ^E`. This is the
polytope half of Cao–Fu, Theorem 2.1, which uses Stanley's vertex description of order
polytopes and Edmonds' description of matroid base polytopes. Also not formalized is
Ferroni's cut `x(rim) ≤ q (r - 1)` from the whirl to the wheel (Proposition 5.3).
Accordingly, `crownWheelCount` is defined as the finite count above.
-/

@[expose] public section

noncomputable section

open Finset

namespace RealRooted.CaoFu

/-- The rise of a crown map into the maximal element `inl i` from the preceding minimal
element `inr (i - 1)`; it is the spoke coordinate of `Φ_q`. -/
def crownRise {r q : ℕ} (f : Crown r → Fin (q + 1)) (i : Fin r) : ℕ :=
  (f (Sum.inl i) : ℕ) - f (Sum.inr ((finRotate r).symm i))

/-- The drop from the maximal element `inl i` to the following minimal element `inr i`;
the rim coordinate of `Φ_q` is `q` minus this drop. -/
def crownDrop {r q : ℕ} (f : Crown r → Fin (q + 1)) (i : Fin r) : ℕ :=
  (f (Sum.inl i) : ℕ) - f (Sum.inr i)

/-- The total rise `∑_i (f(inl i) - f(inr (i - 1)))`, the spoke sum of `Φ_q(f)`. -/
def crownTotalRise {r q : ℕ} (f : Crown r → Fin (q + 1)) : ℕ := ∑ i, crownRise f i

/-- The number of minimum-zero lattice points of `q O(C_(2r))` with total rise `s`. -/
def crownMinZeroRise (r q s : ℕ) : ℕ :=
  Nat.card {f : Crown r → Fin (q + 1) // Monotone f ∧ (∃ x, f x = 0) ∧ crownTotalRise f = s}

/-- The number of minimum-zero lattice points of `q O(C_(2r))` with total rise at least `q`.
Their images under `Φ_q` are the whirl lattice points with `x(rim) ≤ q (r - 1)`
(`whirlMap_rim_sum_le_iff`), which by Cao–Fu, Theorem 2.1 and Ferroni, Proposition 5.3 are
the lattice points of the dilated wheel base polytope (not formalized). -/
def crownWheelCount (r q : ℕ) : ℕ :=
  Nat.card {f : Crown r → Fin (q + 1) // Monotone f ∧ (∃ x, f x = 0) ∧ q ≤ crownTotalRise f}

/-- For an order-preserving map the rise is an exact difference. -/
theorem crownRise_add {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f) (i : Fin r) :
    crownRise f i + f (Sum.inr ((finRotate r).symm i)) = f (Sum.inl i) := by
  have h := ((crown_monotone_iff f).mp hf ((finRotate r).symm i)).2
  rw [Equiv.apply_symm_apply, Fin.le_iff_val_le_val] at h
  unfold crownRise
  lia

/-- For an order-preserving map the drop is an exact difference. -/
theorem crownDrop_add {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f) (i : Fin r) :
    crownDrop f i + f (Sum.inr i) = f (Sum.inl i) := by
  have h := Fin.le_iff_val_le_val.mp ((crown_monotone_iff f).mp hf i).1
  unfold crownDrop
  lia

/-- The drops of an order-preserving map sum to its total rise. -/
theorem sum_crownDrop {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f) :
    ∑ i, crownDrop f i = crownTotalRise f := by
  have h1 : ∑ i, crownRise f i + ∑ i, (f (Sum.inr ((finRotate r).symm i)) : ℕ) =
      ∑ i, (f (Sum.inl i) : ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => crownRise_add hf i
  have h2 : ∑ i, crownDrop f i + ∑ i, (f (Sum.inr i) : ℕ) = ∑ i, (f (Sum.inl i) : ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => crownDrop_add hf i
  have h3 := Equiv.sum_comp (finRotate r).symm fun i => (f (Sum.inr i) : ℕ)
  unfold crownTotalRise
  lia

/-- The spoke coordinates of `Φ_q` are the rises. -/
theorem whirlMap_inl {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f) (i : Fin r) :
    whirlMap r q f (Sum.inl i) = crownRise f i := by
  have h := crownRise_add hf i
  simp only [whirlMap]
  lia

/-- The rim coordinates of `Φ_q` are `q` minus the drops. -/
theorem whirlMap_inr {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f) (i : Fin r) :
    whirlMap r q f (Sum.inr i) = q - crownDrop f i := by
  have h := crownDrop_add hf i
  simp only [whirlMap]
  lia

/-- The total rise is the spoke sum of `Φ_q`. -/
theorem crownTotalRise_eq_sum_whirlMap {r q : ℕ} {f : Crown r → Fin (q + 1)}
    (hf : Monotone f) : (crownTotalRise f : ℤ) = ∑ i, whirlMap r q f (Sum.inl i) := by
  rw [crownTotalRise, Nat.cast_sum]
  exact sum_congr rfl fun i _ => (whirlMap_inl hf i).symm

/-- The wheel inequality `x(rim) ≤ q (r - 1)` on `Φ_q(f)` says that the total rise of `f`
is at least `q`. -/
theorem whirlMap_rim_sum_le_iff {r q : ℕ} {f : Crown r → Fin (q + 1)} (hf : Monotone f) :
    ∑ i, whirlMap r q f (Sum.inr i) ≤ (q : ℤ) * ((r : ℤ) - 1) ↔ q ≤ crownTotalRise f := by
  have hsum := whirlMap_sum r q f
  rw [Fintype.sum_sum_type, ← crownTotalRise_eq_sum_whirlMap hf] at hsum
  rw [mul_sub, mul_one]
  constructor <;> intro h <;> linarith

-- ## Rises and drops determine a minimum-zero point

/-- The potential with rises `u` and drops `d`: partial sums of `u - d` along the crown. -/
private def potential {k : ℕ} (u d : Fin (k + 1) → ℕ) : Fin (k + 1) ⊕ Fin (k + 1) → ℤ
  | Sum.inl i => ((∑ t ∈ Iic i, u t : ℕ) : ℤ) - ((∑ t ∈ Iio i, d t : ℕ) : ℤ)
  | Sum.inr j => ((∑ t ∈ Iic j, u t : ℕ) : ℤ) - ((∑ t ∈ Iic j, d t : ℕ) : ℤ)

/-- Across a maximal element the potential drops by `d`. -/
private theorem potential_drop {k : ℕ} (u d : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    potential u d (Sum.inl i) - potential u d (Sum.inr i) = d i := by
  simp only [potential, Iic_eq_cons_Iio i, sum_cons]
  push_cast
  ring

/-- Into a maximal element the potential rises by `u`. -/
private theorem potential_rise {k : ℕ} (u d : Fin (k + 1) → ℕ) (hud : ∑ t, u t = ∑ t, d t)
    (j : Fin (k + 1)) :
    potential u d (Sum.inl (finRotate _ j)) - potential u d (Sum.inr j) =
      u (finRotate _ j) := by
  by_cases hj : j = Fin.last k
  · subst hj
    have h0 : Iic (0 : Fin (k + 1)) = {0} := by
      ext x
      simp
    have h0' : Iio (0 : Fin (k + 1)) = ∅ := by
      ext x
      simp
    have hl : Iic (Fin.last k) = univ := by
      ext x
      simp [Fin.le_last]
    simp only [potential, finRotate_last, h0, h0', hl, sum_singleton, sum_empty, hud]
    push_cast
    ring
  · have hval := coe_finRotate_of_ne_last hj
    have h1 : Iio (finRotate _ j) = Iic j := by
      ext x
      simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_iff_val_le_val, hval]
      lia
    simp only [potential]
    rw [Iic_eq_cons_Iio (finRotate _ j), sum_cons, h1]
    push_cast
    ring

/-- A pair of rise and drop vectors with equal sums whose potential has oscillation at most
`q` comes from a minimum-zero lattice point of `q O(C_(2r))`. -/
private theorem exists_crown_of_potential {k q : ℕ} (u d : Fin (k + 1) → ℕ)
    (hud : ∑ t, u t = ∑ t, d t)
    (hb : ∀ i j, potential u d (Sum.inl i) - potential u d (Sum.inr j) ≤ q) :
    ∃ f : Crown (k + 1) → Fin (q + 1),
      Monotone f ∧ (∃ x, f x = 0) ∧ crownRise f = u ∧ crownDrop f = d := by
  have hd := potential_drop u d
  have hu := potential_rise u d hud
  have hle : ∀ x y, potential u d x - potential u d y ≤ q := by
    have hx : ∀ x, ∃ i, potential u d x ≤ potential u d (Sum.inl i) := by
      rintro (i | j)
      · exact ⟨i, le_rfl⟩
      · exact ⟨j, by have := hd j; lia⟩
    have hy : ∀ y, ∃ j, potential u d (Sum.inr j) ≤ potential u d y := by
      rintro (i | j)
      · refine ⟨(finRotate _).symm i, ?_⟩
        have := hu ((finRotate _).symm i)
        rw [Equiv.apply_symm_apply] at this
        lia
      · exact ⟨j, le_rfl⟩
    intro x y
    obtain ⟨i, hi⟩ := hx x
    obtain ⟨j, hj⟩ := hy y
    have := hb i j
    lia
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min (potential u d)
  have hnn : ∀ x, 0 ≤ potential u d x - potential u d x₀ := fun x => sub_nonneg.mpr (hx₀ x)
  let f : Crown (k + 1) → Fin (q + 1) := fun x =>
    ⟨(potential u d x - potential u d x₀).toNat, by
      have h1 := hle x x₀
      have h2 := Int.toNat_of_nonneg (hnn x)
      lia⟩
  have hf : ∀ x, ((f x : ℕ) : ℤ) = potential u d x - potential u d x₀ :=
    fun x => Int.toNat_of_nonneg (hnn x)
  refine ⟨f, ?_, ⟨x₀, Fin.ext ?_⟩, funext fun i => ?_, funext fun i => ?_⟩
  · rw [crown_monotone_iff]
    intro j
    have h1 := hf (Sum.inr j)
    have h2 := hf (Sum.inl j)
    have h3 := hf (Sum.inl (finRotate _ j))
    have h4 := hd j
    have h5 := hu j
    exact ⟨Fin.le_iff_val_le_val.mpr (by lia), Fin.le_iff_val_le_val.mpr (by lia)⟩
  · have := hf x₀
    rw [Fin.val_zero]
    lia
  · have h1 := hf (Sum.inl i)
    have h2 := hf (Sum.inr ((finRotate _).symm i))
    have h3 := hu ((finRotate _).symm i)
    rw [Equiv.apply_symm_apply] at h3
    unfold crownRise
    lia
  · have h1 := hf (Sum.inl i)
    have h2 := hf (Sum.inr i)
    have h3 := hd i
    unfold crownDrop
    lia

/-- When rises and drops both sum to `s`, the potential has oscillation at most `s`. -/
private theorem potential_sub_le {k s : ℕ} (u d : Fin (k + 1) → ℕ) (hu : ∑ t, u t = s)
    (hd : ∑ t, d t = s) (i j : Fin (k + 1)) :
    potential u d (Sum.inl i) - potential u d (Sum.inr j) ≤ s := by
  simp only [potential]
  rcases lt_or_ge j i with h | h
  · have h1 : ∑ t ∈ Iic j, d t ≤ ∑ t ∈ Iio i, d t :=
      sum_le_sum_of_subset fun x hx => mem_Iio.mpr ((mem_Iic.mp hx).trans_lt h)
    have h2 : ∑ t ∈ Iic i, u t ≤ ∑ t, u t := sum_le_sum_of_subset (subset_univ _)
    lia
  · have h1 : ∑ t ∈ Iic i, u t ≤ ∑ t ∈ Iic j, u t := sum_le_sum_of_subset (Iic_subset_Iic.mpr h)
    have h2 : ∑ t ∈ Iic j, d t ≤ ∑ t, d t := sum_le_sum_of_subset (subset_univ _)
    lia

/-- Stars and bars: there are `C(s+k, k)` weak compositions of `s` into `k + 1` parts. -/
private theorem card_compositions (k s : ℕ) :
    Nat.card {u : Fin (k + 1) → ℕ // ∑ i, u i = s} = (s + k).choose k := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (k + 1)) s), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin, show k + 1 + s - 1 = s + k by lia,
    Nat.choose_symm_add]

/-- The rises and drops of a minimum-zero lattice point of `q O(C_(2r))` with total rise
`s`, as a pair of weak `r`-compositions of `s`. -/
def crownRiseDrop {r q s : ℕ}
    (f : {f : Crown r → Fin (q + 1) // Monotone f ∧ (∃ x, f x = 0) ∧ crownTotalRise f = s}) :
    {u : Fin r → ℕ // ∑ i, u i = s} × {u : Fin r → ℕ // ∑ i, u i = s} :=
  (⟨crownRise f.1, f.2.2.2⟩, ⟨crownDrop f.1, (sum_crownDrop f.2.1).trans f.2.2.2⟩)

/-- A minimum-zero lattice point is determined by its rises and drops. -/
theorem crownRiseDrop_injective {r q s : ℕ} :
    Function.Injective (crownRiseDrop (r := r) (q := q) (s := s)) := by
  intro f g h
  have hu : crownRise f.1 = crownRise g.1 := congrArg (fun p => p.1.1) h
  have hd : crownDrop f.1 = crownDrop g.1 := congrArg (fun p => p.2.1) h
  refine Subtype.ext (whirlMap_injOn r q f.2.2.1 g.2.2.1 (funext fun e => ?_))
  rcases e with i | i
  · rw [whirlMap_inl f.2.1, whirlMap_inl g.2.1, congrFun hu i]
  · rw [whirlMap_inr f.2.1, whirlMap_inr g.2.1, congrFun hd i]

/-- For total rise `s ≤ q` (in particular `s < q`), `r = k + 1`, the minimum-zero lattice
points of `q O(C_(2r))` with total rise `s` are in bijection with pairs of weak
`r`-compositions of `s`, through their rises and drops. -/
theorem crownRiseDrop_bijective {k q s : ℕ} (hs : s ≤ q) :
    Function.Bijective (crownRiseDrop (r := k + 1) (q := q) (s := s)) := by
  refine ⟨crownRiseDrop_injective, ?_⟩
  rintro ⟨u, d⟩
  obtain ⟨f, hf, hz, hfu, hfd⟩ := exists_crown_of_potential u.1 d.1 (u.2.trans d.2.symm)
    fun i j => (potential_sub_le u.1 d.1 u.2 d.2 i j).trans (by exact_mod_cast hs)
  refine ⟨⟨f, hf, hz, ?_⟩, Prod.ext (Subtype.ext hfu) (Subtype.ext hfd)⟩
  rw [crownTotalRise, hfu]
  exact u.2

/-- There are `C(s+r-1, r-1)^2` minimum-zero lattice points of `q O(C_(2r))` with total
rise `s ≤ q`, `r = k + 1`. -/
theorem crownMinZeroRise_eq {k q s : ℕ} (hs : s ≤ q) :
    crownMinZeroRise (k + 1) q s = (s + k).choose k ^ 2 := by
  rw [crownMinZeroRise, Nat.card_eq_of_bijective _ (crownRiseDrop_bijective hs),
    Nat.card_prod, card_compositions, sq]

/-- The minimum-zero lattice points of `q O(C_(2r))`, `r = k + 1`, split by total rise:
those of total rise `s < q` number `C(s+k, k)^2`, and the rest are counted by
`crownWheelCount`. -/
theorem crownMinZero_eq_sum_add_wheel (k q : ℕ) :
    crownMinZero (k + 1) q =
      ∑ s ∈ range q, (s + k).choose k ^ 2 + crownWheelCount (k + 1) q := by
  classical
  have hcard (Q : (Crown (k + 1) → Fin (q + 1)) → Prop) :
      Nat.card {f // Q f} = #(univ.filter Q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set P : (Crown (k + 1) → Fin (q + 1)) → Prop := fun f => Monotone f ∧ ∃ x, f x = 0
  have hsplit := card_filter_add_card_filter_not (s := univ.filter P)
    (fun f => crownTotalRise f < q)
  have hlow : #((univ.filter P).filter fun f => crownTotalRise f < q) =
      ∑ s ∈ range q, (s + k).choose k ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := crownTotalRise) (t := range q)
      fun f hf => mem_range.mpr (mem_filter.mp hf).2]
    refine sum_congr rfl fun s hs => ?_
    rw [← crownMinZeroRise_eq (mem_range.mp hs).le, crownMinZeroRise, hcard]
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, P]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, -⟩, h4⟩
      exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h4 ▸ mem_range.mp hs⟩, h4⟩
  have hhigh : #((univ.filter P).filter fun f => ¬crownTotalRise f < q) =
      crownWheelCount (k + 1) q := by
    rw [crownWheelCount, hcard]
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, P, not_lt, and_assoc]
  rw [crownMinZero, hcard, ← hlow, ← hhigh, hsplit]
  congr

/-- The points of total rise at least `q` have the `λ = 1` pencil member
`H_r - t B_(r-1)` as their numerator, `r = n + 2`:
`(∑_q crownWheelCount r q X^q) (1 - X)^(2r) = pencil n 1`. This is the wheel end of the
Cao–Fu pencil, through Cao–Fu, Theorem 2.1 and Ferroni's wheel formula. -/
theorem crownWheelCount_powerSeries (n : ℕ) :
    PowerSeries.mk (fun q => (crownWheelCount (n + 2) q : ℝ)) *
      (1 - PowerSeries.X) ^ (2 * (n + 2)) = (pencil n 1 : PowerSeries ℝ) := by
  have hsplit : PowerSeries.mk (fun q => (crownWheelCount (n + 2) q : ℝ)) =
      PowerSeries.mk (fun q => (crownMinZero (n + 2) q : ℝ)) -
        PowerSeries.mk (fun q => ∑ s ∈ range q, ((s + (n + 1)).choose (n + 1) : ℝ) ^ 2) := by
    ext q
    have h : crownMinZero (n + 2) q =
        ∑ s ∈ range q, (s + (n + 1)).choose (n + 1) ^ 2 + crownWheelCount (n + 2) q :=
      crownMinZero_eq_sum_add_wheel (n + 1) q
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h]
    push_cast
    ring
  have hL : PowerSeries.mk (fun q => ∑ s ∈ range q, ((s + (n + 1)).choose (n + 1) : ℝ) ^ 2) *
      (1 - PowerSeries.X) =
      PowerSeries.X * PowerSeries.mk fun s => ((s + (n + 1)).choose (n + 1) : ℝ) ^ 2 := by
    ext q
    cases q with
    | zero => simp
    | succ q =>
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, sum_range_succ]
      ring
  have hB : (binomialSquare (n + 1) : PowerSeries ℝ) =
      PowerSeries.mk fun i => ((n + 1).choose i : ℝ) ^ 2 := by
    ext i
    rw [Polynomial.coeff_coe, binomialSquare_coeff, PowerSeries.coeff_mk]
  have hhock := PowerSeries.mk_choose_sq_mul_one_sub_pow ℝ (n + 1)
  have hmin := crownMinZero_powerSeries n
  rw [hsplit, pencil, correction, Polynomial.C_1, one_mul, Polynomial.coe_sub,
    Polynomial.coe_mul, Polynomial.coe_X, hB]
  linear_combination hmin - (1 - PowerSeries.X) ^ (2 * (n + 1) + 1) * hL -
    PowerSeries.X * hhock

/-- Coefficient form of `crownWheelCount_powerSeries`: the number of minimum-zero lattice
points of `q O(C_(2r))` with total rise at least `q`, `r = n + 2`, is
`∑_(i + j = q) [t^i](H_r - t B_(r-1)) C(2r - 1 + j, 2r - 1)`. -/
theorem crownWheelCount_eq_sum (n q : ℕ) :
    (crownWheelCount (n + 2) q : ℝ) = ∑ p ∈ antidiagonal q,
      (pencil n 1).coeff p.1 * ((2 * n + 3 + p.2).choose (2 * n + 3) : ℝ) := by
  have h := congrArg (· * PowerSeries.mk fun m => ((2 * n + 3 + m).choose (2 * n + 3) : ℝ))
    (crownWheelCount_powerSeries n)
  rw [mul_assoc, show 2 * (n + 2) = 2 * n + 3 + 1 by ring, mul_comm ((1 - PowerSeries.X) ^ _),
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one] at h
  have hq := congrArg (PowerSeries.coeff q) h
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hq
  rw [hq]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]

-- ## The whirl lattice points in explicit form (Lemma 2.1)

/-- The cyclic arc `(j, i]` of rim indices: `Ioc j i` if `j < i`, and otherwise the
wrap-around arc `(j, r - 1] ∪ [0, i]`, which is all of `Fin r` when `i = j`. -/
def crownArc {k : ℕ} (j i : Fin (k + 1)) : Finset (Fin (k + 1)) :=
  if j < i then Ioc j i else Iic i ∪ Ioi j

/-- An arc ends at its right endpoint. -/
theorem mem_crownArc_self {k : ℕ} (j i : Fin (k + 1)) : i ∈ crownArc j i := by
  unfold crownArc
  split_ifs with h
  · exact mem_Ioc.mpr ⟨h, le_rfl⟩
  · exact mem_union_left _ (mem_Iic.mpr le_rfl)

/-- The integer points of `q P(N_r)`, `r = k + 1`, in explicit cyclic form. The wheel edges
are `Fin r ⊕ Fin r` as for `whirlMap`: `inl t` is the spoke `f_t` and `inr t` the rim edge
`e_t` from `v_t` to `v_(t+1)`. The conditions are `0 ≤ x ≤ q`, `x(E) = q r`, and
`x(F) ≤ q |arc|` for every fan `F`: the spokes of a cyclic arc together with the rim edges
inside it. A fan on `ℓ` rim vertices is a spanning tree of them and the hub, so these are
rank inequalities `x(F) ≤ q rk(F)` of the wheel and of the whirl. The identification of
this set with `q P(N_r) ∩ ℤ^E` is Cao–Fu, Theorem 2.1 together with
`whirlMap_image_eq_whirlLatticePoints`; it rests on Stanley's vertex description of order
polytopes and on Edmonds' description of matroid base polytopes, which are not formalized. -/
def whirlLatticePoints (k q : ℕ) : Set (Fin (k + 1) ⊕ Fin (k + 1) → ℤ) :=
  {x | (∀ e, x e ∈ Set.Icc 0 (q : ℤ)) ∧ ∑ e, x e = (q : ℤ) * ((k + 1 : ℕ) : ℤ) ∧
    ∀ i j, ∑ t ∈ crownArc j i, x (Sum.inl t) + ∑ t ∈ (crownArc j i).erase i, x (Sum.inr t) ≤
      (q : ℤ) * #(crownArc j i)}

/-- The potential difference across an arc is the sum of the rises on the arc minus the
drops inside it. -/
private theorem potential_sub_eq_arc {k : ℕ} (u d : Fin (k + 1) → ℕ)
    (hud : ∑ t, u t = ∑ t, d t) (i j : Fin (k + 1)) :
    potential u d (Sum.inl i) - potential u d (Sum.inr j) =
      ∑ t ∈ crownArc j i, (u t : ℤ) - ∑ t ∈ (crownArc j i).erase i, (d t : ℤ) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  simp only [potential, crownArc]
  split_ifs with h
  · have hU : ∑ t ∈ Iic i, u t = ∑ t ∈ Iic j, u t + ∑ t ∈ Ioc j i, u t := by
      rw [← sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_Iic, mem_Ioc, Fin.le_def, Fin.lt_def] at h1 h2; lia)]
      congr 1
      ext t
      simp only [mem_Iic, mem_union, mem_Ioc, Fin.le_def, Fin.lt_def]
      lia
    have hD : ∑ t ∈ Iio i, d t = ∑ t ∈ Iic j, d t + ∑ t ∈ (Ioc j i).erase i, d t := by
      rw [← sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_Iic, mem_erase, mem_Ioc, Fin.le_def, Fin.lt_def] at h1 h2; lia)]
      congr 1
      ext t
      simp only [mem_Iio, mem_Iic, mem_union, mem_erase, mem_Ioc, Fin.le_def, Fin.lt_def,
        ne_eq, Fin.ext_iff]
      lia
    lia
  · have hU : ∑ t, u t = ∑ t ∈ Iic j, u t + ∑ t ∈ Ioi j, u t := by
      rw [← sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_Iic, mem_Ioi, Fin.le_def, Fin.lt_def] at h1 h2; lia)]
      congr 1
      ext t
      simp only [mem_univ, mem_Iic, mem_union, mem_Ioi, Fin.le_def, Fin.lt_def, true_iff]
      lia
    have hD : ∑ t, d t = ∑ t ∈ Iic j, d t + ∑ t ∈ Ioi j, d t := by
      rw [← sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_Iic, mem_Ioi, Fin.le_def, Fin.lt_def] at h1 h2; lia)]
      congr 1
      ext t
      simp only [mem_univ, mem_Iic, mem_union, mem_Ioi, Fin.le_def, Fin.lt_def, true_iff]
      lia
    have hA : ∑ t ∈ Iic i ∪ Ioi j, u t = ∑ t ∈ Iic i, u t + ∑ t ∈ Ioi j, u t :=
      sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_Iic, mem_Ioi, Fin.le_def, Fin.lt_def] at h1 h2 h; lia)
    have hB : ∑ t ∈ (Iic i ∪ Ioi j).erase i, d t = ∑ t ∈ Iio i, d t + ∑ t ∈ Ioi j, d t := by
      rw [← sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_Iio, mem_Ioi, Fin.lt_def] at h1 h2 h; lia)]
      congr 1
      ext t
      simp only [mem_Iio, mem_Iic, mem_union, mem_erase, mem_Ioi, Fin.le_def, Fin.lt_def,
        ne_eq, Fin.ext_iff]
      lia
    lia

/-- For an order-preserving map, the potential of its rises and drops is the map itself up
to the additive constant `f(inr (r - 1))`. -/
private theorem potential_crownRise {k q : ℕ} {f : Crown (k + 1) → Fin (q + 1)}
    (hf : Monotone f) (y : Fin (k + 1) ⊕ Fin (k + 1)) :
    potential (crownRise f) (crownDrop f) y =
      ((f y : ℕ) : ℤ) - ((f (Sum.inr (Fin.last k)) : ℕ) : ℤ) := by
  have hinr : ∀ j, potential (crownRise f) (crownDrop f) (Sum.inr j) =
      ((f (Sum.inr j) : ℕ) : ℤ) - ((f (Sum.inr (Fin.last k)) : ℕ) : ℤ) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have h0 : Iic (0 : Fin (k + 1)) = {0} := by
        ext x
        simp
      have hr : (finRotate (k + 1)).symm 0 = Fin.last k :=
        (Equiv.symm_apply_eq _).mpr finRotate_last.symm
      have h1 := crownRise_add hf 0
      have h2 := crownDrop_add hf 0
      rw [hr] at h1
      simp only [potential, h0, sum_singleton]
      lia
    | succ j ih =>
      have hr : (finRotate (k + 1)).symm j.succ = j.castSucc :=
        (Equiv.symm_apply_eq _).mpr (Fin.ext (by
          rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]
          simp)).symm
      have hI : Iio j.succ = Iic j.castSucc := by
        ext x
        simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        lia
      have h1 := crownRise_add hf j.succ
      have h2 := crownDrop_add hf j.succ
      rw [hr] at h1
      simp only [potential] at ih ⊢
      rw [Iic_eq_cons_Iio j.succ, sum_cons, sum_cons, hI]
      lia
  rcases y with i | j
  · have h := potential_drop (crownRise f) (crownDrop f) i
    have h2 := crownDrop_add hf i
    rw [hinr] at h
    lia
  · exact hinr j

/-- The fan inequality in rise and drop coordinates. -/
private theorem arc_sum_whirl {k q : ℕ} (x : Fin (k + 1) ⊕ Fin (k + 1) → ℤ)
    (u d : Fin (k + 1) → ℕ) (hu : ∀ t, (u t : ℤ) = x (Sum.inl t))
    (hd : ∀ t, (d t : ℤ) = q - x (Sum.inr t)) (i j : Fin (k + 1)) :
    ∑ t ∈ crownArc j i, (u t : ℤ) - ∑ t ∈ (crownArc j i).erase i, (d t : ℤ) - q =
      ∑ t ∈ crownArc j i, x (Sum.inl t) + ∑ t ∈ (crownArc j i).erase i, x (Sum.inr t) -
        (q : ℤ) * #(crownArc j i) := by
  have hc := card_erase_add_one (mem_crownArc_self j i)
  simp only [hu, hd, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [← hc]
  push_cast
  ring

/-- Cao–Fu, Theorem 2.1 (eq:normalized-bijection) in explicit form: the image under `Φ_q`
of the minimum-zero lattice points of `q O(C_(2r))`, `r = k + 1`, is exactly the explicit
set `whirlLatticePoints k q`, and `Φ_q` is injective on them (`whirlMap_injOn`). That this
set is `q P(N_r) ∩ ℤ^E` rests on Edmonds' description of matroid base polytopes (not
formalized); see `whirlLatticePoints`. -/
theorem whirlMap_image_eq_whirlLatticePoints (k q : ℕ) :
    whirlMap (k + 1) q '' {f | Monotone f ∧ ∃ x, f x = 0} = whirlLatticePoints k q := by
  ext x
  constructor
  · rintro ⟨f, ⟨hf, -⟩, rfl⟩
    refine ⟨whirlMap_mem_Icc hf, whirlMap_sum _ _ _, fun i j => ?_⟩
    have hkey := potential_sub_eq_arc (crownRise f) (crownDrop f) (sum_crownDrop hf).symm i j
    rw [potential_crownRise hf, potential_crownRise hf] at hkey
    have harc := arc_sum_whirl (whirlMap (k + 1) q f) (crownRise f) (crownDrop f)
      (fun t => (whirlMap_inl hf t).symm)
      (fun t => by rw [whirlMap_inr hf]; ring) i j
    have h1 := (f (Sum.inl i)).is_le
    lia
  · rintro ⟨hbox, hsum, harc⟩
    let u : Fin (k + 1) → ℕ := fun t => (x (Sum.inl t)).toNat
    let d : Fin (k + 1) → ℕ := fun t => ((q : ℤ) - x (Sum.inr t)).toNat
    have hu (t : Fin (k + 1)) : (u t : ℤ) = x (Sum.inl t) :=
      Int.toNat_of_nonneg (hbox _).1
    have hd (t : Fin (k + 1)) : (d t : ℤ) = q - x (Sum.inr t) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hbox _).2)
    have hud : ∑ t, u t = ∑ t, d t := by
      have h : ((∑ t, u t : ℕ) : ℤ) = ((∑ t, d t : ℕ) : ℤ) := by
        rw [Fintype.sum_sum_type] at hsum
        push_cast
        simp only [hu, hd, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast at hsum ⊢
        linarith
      exact_mod_cast h
    obtain ⟨f, hf, hz, hfu, hfd⟩ := exists_crown_of_potential (q := q) u d hud fun i j => by
      have h1 := arc_sum_whirl x u d hu hd i j
      have h2 := harc i j
      rw [potential_sub_eq_arc u d hud i j]
      lia
    refine ⟨f, ⟨hf, hz⟩, funext fun e => ?_⟩
    rcases e with t | t
    · rw [whirlMap_inl hf, hfu, hu]
    · rw [whirlMap_inr hf, hfd, hd]
      ring

end RealRooted.CaoFu
