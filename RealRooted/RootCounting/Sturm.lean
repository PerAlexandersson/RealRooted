module

public import RealRooted.Mathlib.Algebra.Polynomial.Sturm
import RealRooted.Mathlib.Algebra.Polynomial.FieldDivision
import RealRooted.Mathlib.LinearAlgebra.Matrix.SignVariationTopology
import RealRooted.RootCountJump
public import RealRooted.SimpleRoots
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.Topology.LocallyConstant.Basic
import RealRooted.RootCountFinite
import RealRooted.Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.List.SignVariations
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Sturm root counting

The sign variation of the signed remainder sequence of `p` and `p'` drops by
one at each distinct real root of `p` and is locally constant elsewhere.  This
gives the exact open-interval root count.  The public arbitrary-polynomial API
applies the theorem to the radical, which removes repeated factors without
changing the set of roots.
-/

@[expose] public section

open Filter Polynomial Set UniqueFactorizationMonoid
open scoped Topology

noncomputable section

namespace RealRooted

/-- The classical Sturm sequence of a real polynomial. -/
def sturmSequence (p : ℝ[X]) : List ℝ[X] :=
  Polynomial.signedRemainderSequence p p.derivative

/-- The values of the Sturm sequence at a real point. -/
def sturmValues (p : ℝ[X]) (x : ℝ) : List ℝ :=
  (sturmSequence p).map fun q ↦ q.eval x

/-- The zero-omitting sign variation of a Sturm sequence at a point. -/
def sturmVariations (p : ℝ[X]) (x : ℝ) : ℕ :=
  (sturmValues p x).signVariations

@[simp]
theorem length_sturmValues (p : ℝ[X]) (x : ℝ) :
    (sturmValues p x).length = (sturmSequence p).length := by
  simp [sturmValues]

theorem HasSimpleRoots.noCommonRoot_derivative {p : ℝ[X]}
    (hp : HasSimpleRoots p) :
    Polynomial.NoCommonRoot p p.derivative := by
  exact fun x hx => hp.eval_derivative_ne_zero hx.1 (by simpa [Polynomial.IsRoot] using hx.2)

private theorem eventually_variations_pair_eq
    {p q : ℝ[X]} (hcop : Polynomial.NoCommonRoot p q)
    {x : ℝ} (hpx : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x,
      ((Polynomial.signedRemainderSequence p q).map fun r ↦ r.eval y).signVariations =
        ((Polynomial.signedRemainderSequence p q).map fun r ↦ r.eval x).signVariations := by
  let l := Polynomial.signedRemainderSequence p q
  let vx : List ℝ := l.map fun r ↦ r.eval x
  let vy : ℝ → List ℝ := fun y ↦ l.map fun r ↦ r.eval y
  by_cases hq : q = 0
  · subst q
    simp [Polynomial.signedRemainderSequence_zero_right]
  · have htwo : 2 ≤ vx.length := by
      have hlen' : 2 ≤ (Polynomial.signedRemainderSequence p q).length := by
        have := Polynomial.one_lt_length_signedRemainderSequence (p := p) hq
        lia
      simpa [vx, l] using hlen'
    have hfirst : vx[0]'(by lia) ≠ 0 := by
      simp [vx, l, Polynomial.signedRemainderSequence_ne_zero_right p hq, hpx]
    have hlast : vx[vx.length - 1]'(by lia) ≠ 0 := by
      have hlpos : 0 < l.length := by simp [l, Polynomial.signedRemainderSequence_length_pos]
      have hlidx : l.length - 1 < l.length := by lia
      have hlastl : (l[l.length - 1]'hlidx).eval x ≠ 0 := by
        rw [List.getElem_length_sub_one_eq_getLast hlidx]
        exact Polynomial.eval_getLast_signedRemainderSequence_ne_zero hcop x
      simpa only [vx, List.length_map, List.getElem_map] using hlastl
    have hrem :=
      Polynomial.isSignedRemainderChain_signedRemainderSequence p q
    have hchain :=
      Polynomial.isChain_noCommonRoot_signedRemainderSequence hcop
    have hnodal : ∀ i (hi : i + 2 < vx.length), vx[i + 1] = 0 →
        vx[i] * vx[i + 2] < 0 := by
      intro i hi hz
      simpa [vx, l] using
        Polynomial.eval_neighbors_mul_neg_of_isSignedRemainderChain_of_linearOrder
          hrem hchain x i (by simpa [vx, l] using hi)
            (by simpa [vx, l] using hz)
    let f : ℝ → Fin l.length → ℝ := fun y i ↦ l[i].eval y
    have hf : Tendsto f (nhds x) (nhds (f x)) := by
      rw [tendsto_pi_nhds]
      exact fun i => l[i].continuousAt
    filter_upwards [Fin.eventually_sign_eq_of_tendsto hf] with y hy
    exact List.signVariations_eq_of_sign_eq_on_nonzero_of_interior_nodal
      (x := vx) (y := vy y) (by simp [vx, vy]) htwo hfirst hlast
      (fun i hi hne ↦ by
        convert hy ⟨i, by simpa [vx, l] using hi⟩
          (by simpa [f, vx, l] using hne) using 1 <;>
          simp [f, vx, vy]) hnodal

private theorem eventually_sturmVariations_eq_of_not_isRoot
    {p : ℝ[X]} (hp : HasSimpleRoots p) {x : ℝ}
    (hx : ¬ p.IsRoot x) :
    ∀ᶠ y in 𝓝 x, sturmVariations p y = sturmVariations p x := by
  simpa [sturmVariations, sturmValues, sturmSequence] using
    eventually_variations_pair_eq hp.noCommonRoot_derivative
      ((Polynomial.not_isRoot_iff_eval_ne_zero p x).mp hx)

/-- A polynomial that is nonzero at `x` keeps the sign of its value near `x`. -/
private theorem eventually_sign_eval_eq_of_ne_zero {q : ℝ[X]} {x : ℝ} (hq : q.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (q.eval y) = SignType.sign (q.eval x) :=
  ((continuousAt_sign_of_ne_zero hq).comp (f := fun y ↦ q.eval y) q.continuousAt).eventually_mem
    ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))

private theorem eventually_sturmVariations_root_formula
    {p : ℝ[X]} (hp : HasSimpleRoots p) {x : ℝ}
    (hx : p.IsRoot x) :
    ∀ᶠ y in 𝓝 x,
      sturmVariations p y =
        sturmVariations p x + if y < x then 1 else 0 := by
  have hderx : p.derivative.eval x ≠ 0 := hp.eval_derivative_ne_zero hx
  have hder : p.derivative ≠ 0 := fun h ↦ hderx (by simp [h])
  let tail := Polynomial.signedRemainderSequence p.derivative (-(p % p.derivative))
  obtain ⟨rest, hrest⟩ : ∃ rest, tail = p.derivative :: rest :=
    Polynomial.exists_tail_signedRemainderSequence _ _
  have htail : ∀ᶠ y in 𝓝 x, (tail.map fun q ↦ q.eval y).signVariations =
      (tail.map fun q ↦ q.eval x).signVariations := by
    simpa [tail] using eventually_variations_pair_eq hp.noCommonRoot_derivative.next hderx
  let c := p /ₘ (X - C x)
  have hcx : c.eval x = p.derivative.eval x := Polynomial.eval_divByMonic_at_root hx
  have hseq : sturmSequence p = p :: tail := by
    simpa [sturmSequence, tail] using Polynomial.signedRemainderSequence_ne_zero_right p hder
  have hroot : sturmVariations p x = (tail.map fun q ↦ q.eval x).signVariations := by
    simp [sturmVariations, sturmValues, hseq, hx.eq_zero]
  filter_upwards [htail, eventually_sign_eval_eq_of_ne_zero (hcx ▸ hderx : c.eval x ≠ 0),
    eventually_sign_eval_eq_of_ne_zero hderx] with y htail_y hc hd
  have hd_y_ne : p.derivative.eval y ≠ 0 := sign_ne_zero.mp (hd ▸ sign_ne_zero.mpr hderx)
  have hcd : SignType.sign (c.eval y) = SignType.sign (p.derivative.eval y) := by
    rw [hc, hd, hcx]
  have hpy : p.eval y = (y - x) * c.eval y := by
    rw [← (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hx, eval_mul, eval_sub, eval_X, eval_C]
  rw [sturmVariations, sturmValues, hseq, List.map_cons]
  rcases eq_or_ne y x with rfl | hyx
  · simp [hx.eq_zero, hroot]
  have hpyne : p.eval y ≠ 0 := hpy ▸ mul_ne_zero (sub_ne_zero.mpr hyx)
    (sign_ne_zero.mp (hcd ▸ sign_ne_zero.mpr hd_y_ne))
  simp only [hrest, List.map_cons] at htail_y hroot ⊢
  rw [List.signVariations_cons_cons_of_ne_zero _ hpyne hd_y_ne, htail_y, ← hroot, hpy, sign_mul,
    hcd]
  rcases hyx.lt_or_gt with hylt | hxy
  · simp [hylt, sign_neg (sub_neg.2 hylt), SignType.neg_eq_self_iff, hd_y_ne]
  · simp [hxy.not_gt, sign_pos (sub_pos.2 hxy)]

private theorem Multiset.eventually_card_filter_le_eq_of_not_mem
    (s : Multiset ℝ) {x : ℝ} (hx : x ∉ s) :
    ∀ᶠ y in 𝓝 x,
      (s.filter (· ≤ y)).card = (s.filter (· ≤ x)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      have hax : a ≠ x := fun h ↦ hx (by simp [h])
      have hxs : x ∉ s := fun h ↦ hx (by simp [h])
      rcases lt_or_gt_of_ne hax with hax | hxa
      · filter_upwards [ih hxs, Ioi_mem_nhds hax] with y hy hay
        change a < y at hay
        simp [hy, hax.le, hay.le]
      · filter_upwards [ih hxs, Iio_mem_nhds hxa] with y hy hya
        change y < a at hya
        simp [hy, not_le.mpr hxa, not_le.mpr hya]

private theorem Multiset.eventually_card_filter_le_root_formula
    (s : Multiset ℝ) {x : ℝ} (hx : x ∈ s) (hcount : s.count x = 1) :
    ∀ᶠ y in 𝓝 x,
      (s.filter (· ≤ y)).card + (if y < x then 1 else 0) =
        (s.filter (· ≤ x)).card := by
  have hxerase : x ∉ s.erase x := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, hcount]
  filter_upwards [Multiset.eventually_card_filter_le_eq_of_not_mem
    (s.erase x) hxerase] with y hy
  conv_lhs => rw [← Multiset.cons_erase hx]
  conv_rhs => rw [← Multiset.cons_erase hx]
  by_cases hyx : y < x
  · simp [hyx, hy]
  · simp [hyx, not_lt.mp hyx, hy]

private theorem sturmInvariant_isLocallyConstant {p : ℝ[X]}
    (hp : HasSimpleRoots p) :
    IsLocallyConstant fun x ↦
      sturmVariations p x + (p.roots.filter (· ≤ x)).card := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : p.IsRoot x
  · have hxmem : x ∈ p.roots := (Polynomial.mem_roots hp.ne_zero).2 hx
    filter_upwards [eventually_sturmVariations_root_formula hp hx,
      Multiset.eventually_card_filter_le_root_formula p.roots hxmem
        (hp.roots_count_eq_one hx)] with y hv hc
    rw [hv, ← hc]
    lia
  · have hxmem : x ∉ p.roots := by simpa [Polynomial.mem_roots hp.ne_zero] using hx
    filter_upwards [eventually_sturmVariations_eq_of_not_isRoot hp hx,
      Multiset.eventually_card_filter_le_eq_of_not_mem p.roots hxmem] with y hv hc
    simp [hv, hc]

/-- Sturm's global invariant: variation plus the number of real roots at or
below the threshold is independent of the threshold. -/
theorem sturmVariations_add_card_roots_filter_le_eq
    {p : ℝ[X]} (hp : HasSimpleRoots p) (a b : ℝ) :
    sturmVariations p a + (p.roots.filter (· ≤ a)).card =
      sturmVariations p b + (p.roots.filter (· ≤ b)).card :=
  (sturmInvariant_isLocallyConstant hp).apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ a) (Set.mem_univ b)

/-- Sturm's theorem for a polynomial with simple real roots.  The right
endpoint is not a root, and roots in the open interval are counted exactly. -/
theorem card_roots_filter_Ioo_eq_sturmVariations_sub
    {p : ℝ[X]} (hp : HasSimpleRoots p) {a b : ℝ} (hab : a < b)
    (hb : ¬ p.IsRoot b) :
    (p.roots.filter fun r ↦ a < r ∧ r < b).card =
      sturmVariations p a - sturmVariations p b := by
  have hinv := sturmVariations_add_card_roots_filter_le_eq hp a b
  have hpart := card_filter_Ioo_add_card_filter_ge_eq_card_filter_gt p.roots hab
  have hcard := Multiset.card_filter_le_add_card_filter_gt p.roots a
  have hbmem : b ∉ p.roots := by simpa [Polynomial.mem_roots hp.ne_zero] using hb
  have hge : (p.roots.filter (b ≤ ·)).card =
      (p.roots.filter (b < ·)).card := by
    rw [Multiset.filter_ge_eq_filter_gt_of_not_mem p.roots hbmem]
  rw [hge] at hpart
  have hpart' : (p.roots.filter (· ≤ b)).card =
      (p.roots.filter (· ≤ a)).card +
        (p.roots.filter fun r ↦ a < r ∧ r < b).card := by
    have hbcard := Multiset.card_filter_le_add_card_filter_gt p.roots b
    lia
  rw [hpart'] at hinv
  lia

/-! ## Radical normalization -/

/-- The canonical squarefree part used by the public Sturm API. -/
def sturmSquarefreePart (p : ℝ[X]) : ℝ[X] :=
  radical p

@[simp]
theorem sturmSquarefreePart_ne_zero (p : ℝ[X]) :
    sturmSquarefreePart p ≠ 0 := by
  simp [sturmSquarefreePart]

theorem hasSimpleRoots_sturmSquarefreePart (p : ℝ[X]) :
    HasSimpleRoots (sturmSquarefreePart p) := by
  have hsep : (sturmSquarefreePart p).Separable :=
    PerfectField.separable_iff_squarefree.mpr (by
      simpa [sturmSquarefreePart] using squarefree_radical (a := p))
  intro x hx
  have hpos : 0 < (sturmSquarefreePart p).rootMultiplicity x :=
    (Polynomial.rootMultiplicity_pos (sturmSquarefreePart_ne_zero p)).2 hx
  have hle := Polynomial.rootMultiplicity_le_one_of_separable hsep x
  lia

theorem isRoot_sturmSquarefreePart_iff {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    (sturmSquarefreePart p).IsRoot x ↔ p.IsRoot x := by
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := radical_dvd_self (a := p)
    rw [Polynomial.IsRoot] at hx ⊢
    rw [hq, Polynomial.eval_mul, show (radical p).eval x = 0 by
      simpa [sturmSquarefreePart] using hx, zero_mul]
  · intro hx
    obtain ⟨n, q, hq⟩ := exists_dvd_radical_self_pow hp
    rw [Polynomial.IsRoot] at hx ⊢
    have hpow : (sturmSquarefreePart p).eval x ^ n = 0 := by
      rw [← Polynomial.eval_pow, show sturmSquarefreePart p ^ n = p * q by
        simpa [sturmSquarefreePart] using hq, Polynomial.eval_mul, hx, zero_mul]
    exact eq_zero_of_pow_eq_zero hpow

theorem roots_toFinset_sturmSquarefreePart {p : ℝ[X]} (hp : p ≠ 0) :
    (sturmSquarefreePart p).roots.toFinset = p.roots.toFinset := by
  ext x
  simp only [Multiset.mem_toFinset]
  rw [Polynomial.mem_roots (sturmSquarefreePart_ne_zero p),
    Polynomial.mem_roots hp]
  exact isRoot_sturmSquarefreePart_iff hp x

/-- The number of distinct real roots of `p` in `(a,b)`. -/
def distinctRootCountIoo (p : ℝ[X]) (a b : ℝ) : ℕ :=
  (p.roots.toFinset.filter fun r ↦ a < r ∧ r < b).card

/-- The public Sturm variation applies the signed remainder construction to
the canonical squarefree part. -/
def distinctSturmVariations (p : ℝ[X]) (x : ℝ) : ℕ :=
  sturmVariations (sturmSquarefreePart p) x

/-- Sturm's theorem for an arbitrary nonzero real polynomial, counting
distinct roots in an open interval. -/
theorem distinctRootCountIoo_eq_distinctSturmVariations_sub
    {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (hb : ¬ p.IsRoot b) :
    distinctRootCountIoo p a b =
      distinctSturmVariations p a - distinctSturmVariations p b := by
  let q := sturmSquarefreePart p
  have hq := hasSimpleRoots_sturmSquarefreePart p
  have hqb : ¬ q.IsRoot b := fun h ↦ hb ((isRoot_sturmSquarefreePart_iff hp b).1 h)
  have hcount := card_roots_filter_Ioo_eq_sturmVariations_sub hq hab hqb
  have hnodup := hq.roots_nodup
  calc
    distinctRootCountIoo p a b =
        (q.roots.toFinset.filter fun r ↦ a < r ∧ r < b).card := by
      simp [distinctRootCountIoo, q, roots_toFinset_sturmSquarefreePart hp]
    _ = (q.roots.filter fun r ↦ a < r ∧ r < b).card := by
      rw [← Multiset.toFinset_filter]
      exact Multiset.toFinset_card_of_nodup (hnodup.filter _)
    _ = distinctSturmVariations p a - distinctSturmVariations p b := by
      simpa [distinctSturmVariations, q] using hcount

theorem splits_sturmSquarefreePart_iff {p : ℝ[X]} (hp : p ≠ 0) :
    (sturmSquarefreePart p).Splits ↔ p.Splits := by
  constructor
  · intro hq
    obtain ⟨n, hdiv⟩ := exists_dvd_radical_self_pow hp
    exact (hq.pow n).of_dvd (pow_ne_zero n (sturmSquarefreePart_ne_zero p)) hdiv
  · exact fun h => h.of_dvd hp (by simpa [sturmSquarefreePart] using radical_dvd_self (a := p))

/-- A bounded squarefree Sturm test for real-rootedness.  If `(a,b)` contains
every root, the polynomial is real-rooted exactly when the Sturm count equals
the degree of its squarefree part. -/
theorem splits_iff_distinctSturmVariations_sub_eq_natDegree
    {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b)
    (hbound : ∀ r : ℝ, p.IsRoot r → a < r ∧ r < b) :
    p.Splits ↔
      distinctSturmVariations p a - distinctSturmVariations p b =
        (sturmSquarefreePart p).natDegree := by
  have hb : ¬ p.IsRoot b := fun h ↦ (lt_irrefl b) (hbound b h).2
  rw [← splits_sturmSquarefreePart_iff hp,
    Polynomial.splits_iff_card_roots,
    ← distinctRootCountIoo_eq_distinctSturmVariations_sub hp hab hb]
  have hroots : distinctRootCountIoo p a b =
      (sturmSquarefreePart p).roots.card := by
    rw [← Multiset.toFinset_card_of_nodup
      (hasSimpleRoots_sturmSquarefreePart p).roots_nodup]
    unfold distinctRootCountIoo
    rw [← roots_toFinset_sturmSquarefreePart hp]
    congr 1
    apply Finset.filter_eq_self.mpr
    intro r hr
    exact hbound r <| (isRoot_sturmSquarefreePart_iff hp r).1 <|
      (Polynomial.mem_roots (sturmSquarefreePart_ne_zero p)).1 (by simpa using hr)
  rw [hroots]

end RealRooted
