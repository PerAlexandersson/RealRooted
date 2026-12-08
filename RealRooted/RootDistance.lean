module

public import RealRooted.FiniteFreeRootCount
public import RealRooted.RootLocation.Basic
public import RealRooted.RootPolynomial
public import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Distance between ordered real roots

The unnormalized distance is the sum of absolute coordinate differences. Coordinatewise
minima and maxima give a common bracket and an abstract contraction principle for monotone
operators with an affine root-sum formula, as in RealRooted issue #2367.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The sum of absolute differences between increasingly ordered roots, with multiplicity.
The distance estimates use equal-degree split polynomials; constants have distance zero. -/
def rootDistance (f g : ℝ[X]) : ℝ :=
  ((f.roots.sort (· ≤ ·)).zipWith (fun x y => |x - y|) (g.roots.sort (· ≤ ·))).sum

private theorem sum_sort (s : Multiset ℝ) : (s.sort (· ≤ ·)).sum = s.sum := by
  rw [← Multiset.sum_coe, Multiset.sort_eq]

/-- Root distance is symmetric, even for root lists of unequal lengths. -/
theorem rootDistance_comm (f g : ℝ[X]) : rootDistance f g = rootDistance g f := by
  unfold rootDistance
  rw [List.zipWith_comm]
  simp only [abs_sub_comm]

private theorem sum_abs_sub_triangle {xs ys zs : List ℝ}
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    (xs.zipWith (fun x z => |x - z|) zs).sum ≤
      (xs.zipWith (fun x y => |x - y|) ys).sum +
        (ys.zipWith (fun y z => |y - z|) zs).sum := by
  induction xs generalizing ys zs with
  | nil =>
    have hys : ys = [] := List.length_eq_zero_iff.mp hxy.symm
    subst ys
    simp
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_cons, List.length_nil] at hxy; lia
    | cons y ys =>
      cases zs with
      | nil => simp only [List.length_cons, List.length_nil] at hyz; lia
      | cons z zs =>
        have ht := ih (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hxy)
          (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hyz)
        simp only [List.zipWith_cons_cons, List.sum_cons]
        linarith [abs_sub_le x y z]

/-- The triangle inequality for root lists of the same cardinality. -/
theorem rootDistance_triangle {f g h : ℝ[X]}
    (hfg : f.roots.card = g.roots.card) (hgh : g.roots.card = h.roots.card) :
    rootDistance f h ≤ rootDistance f g + rootDistance g h := by
  apply sum_abs_sub_triangle
  · simpa only [Multiset.length_sort] using hfg
  · simpa only [Multiset.length_sort] using hgh

private theorem sum_abs_sub_of_forall₂ {xs ys : List ℝ}
    (h : List.Forall₂ (· ≤ ·) xs ys) :
    (xs.zipWith (fun x y => |x - y|) ys).sum = ys.sum - xs.sum := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy htail ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons, abs_of_nonpos (sub_nonpos.mpr hxy), ih]
    ring

/-- For ordered root movements the distance is the difference of the root sums. -/
theorem RootwiseLE.rootDistance_eq {f g : ℝ[X]} (hfg : RootwiseLE f g) :
    rootDistance f g = g.roots.sum - f.roots.sum := by
  rw [rootDistance, sum_abs_sub_of_forall₂ hfg, sum_sort, sum_sort]

private theorem sum_abs_sub_le_of_bracket {lo xs ys hi : List ℝ}
    (hlx : List.Forall₂ (· ≤ ·) lo xs) (hly : List.Forall₂ (· ≤ ·) lo ys)
    (hxh : List.Forall₂ (· ≤ ·) xs hi) (hyh : List.Forall₂ (· ≤ ·) ys hi) :
    (xs.zipWith (fun x y => |x - y|) ys).sum ≤ hi.sum - lo.sum := by
  induction hlx generalizing ys hi with
  | nil =>
    cases hly
    cases hxh
    simp
  | @cons l x ls xs hlx htail ih =>
    cases hly with
    | @cons _ y _ ys hly hlytail =>
      cases hxh with
      | @cons _ u _ us hxu hxutail =>
        cases hyh with
        | cons hyu hyutail =>
          have htailbound := ih hlytail hxutail hyutail
          have hbound : |x - y| ≤ u - l := abs_le.mpr ⟨by linarith, by linarith⟩
          simp only [List.zipWith_cons_cons, List.sum_cons]
          linarith

/-- A common coordinatewise bracket bounds the distance by its root-sum width. -/
theorem rootDistance_le_of_rootwiseLE {lo f g hi : ℝ[X]}
    (hlf : RootwiseLE lo f) (hlg : RootwiseLE lo g)
    (hfh : RootwiseLE f hi) (hgh : RootwiseLE g hi) :
    rootDistance f g ≤ hi.roots.sum - lo.roots.sum := by
  simpa only [rootDistance, sum_sort] using sum_abs_sub_le_of_bracket hlf hlg hfh hgh

private theorem pairwise_zipWith {op : ℝ → ℝ → ℝ} {xs ys : List ℝ}
    (hxs : xs.Pairwise (· ≤ ·)) (hys : ys.Pairwise (· ≤ ·))
    (hop : ∀ {a b c d}, a ≤ b → c ≤ d → op a c ≤ op b d) :
    (xs.zipWith op ys).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_zipWith]
  exact hop (List.pairwise_iff_getElem.mp hxs i j _ _ hij)
    (List.pairwise_iff_getElem.mp hys i j _ _ hij)

private theorem sort_coe_of_pairwise {xs : List ℝ} (hxs : xs.Pairwise (· ≤ ·)) :
    (↑xs : Multiset ℝ).sort (· ≤ ·) = xs := by
  apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hxs
  exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)

private theorem forall₂_zipWith_bounds {xs ys : List ℝ} (hlen : xs.length = ys.length) :
    List.Forall₂ (· ≤ ·) (xs.zipWith min ys) xs ∧
      List.Forall₂ (· ≤ ·) (xs.zipWith min ys) ys ∧
      List.Forall₂ (· ≤ ·) xs (xs.zipWith max ys) ∧
      List.Forall₂ (· ≤ ·) ys (xs.zipWith max ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨.nil, .nil, .nil, .nil⟩
    | cons y ys => simp only [List.length_nil, List.length_cons] at hlen; lia
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; lia
    | cons y ys =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (by
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)
      exact ⟨.cons (min_le_left _ _) h₁, .cons (min_le_right _ _) h₂,
        .cons (le_max_left _ _) h₃, .cons (le_max_right _ _) h₄⟩

private theorem sum_max_sub_min {xs ys : List ℝ} (hlen : xs.length = ys.length) :
    (xs.zipWith max ys).sum - (xs.zipWith min ys).sum =
      (xs.zipWith (fun x y => |x - y|) ys).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; lia
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [← ih (by
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen),
        ← max_sub_min_eq_abs]
      rw [max_comm y x, min_comm y x]
      ring

/-- The componentwise minimum and maximum roots give admissible brackets of the same degree,
whose root-sum width is exactly the distance. Arbitrary root sets, endpoints and constants
are allowed. -/
theorem exists_rootwiseLE_bracket {S : Set ℝ} {f g : ℝ[X]}
    (hf : IsRealRootedIn S f) (hg : IsRealRootedIn S g)
    (hdeg : f.natDegree = g.natDegree) :
    ∃ lo hi : ℝ[X], IsRealRootedIn S lo ∧ IsRealRootedIn S hi ∧
      lo.natDegree = f.natDegree ∧ hi.natDegree = f.natDegree ∧
      RootwiseLE lo f ∧ RootwiseLE lo g ∧ RootwiseLE f hi ∧ RootwiseLE g hi ∧
      hi.roots.sum - lo.roots.sum = rootDistance f g := by
  let xs := f.roots.sort (· ≤ ·)
  let ys := g.roots.sort (· ≤ ·)
  have hlen : xs.length = ys.length := by
    simp only [xs, ys, Multiset.length_sort, ← hf.splits.natDegree_eq_card_roots,
      ← hg.splits.natDegree_eq_card_roots, hdeg]
  have hsmin := pairwise_zipWith (Multiset.pairwise_sort f.roots (· ≤ ·))
    (Multiset.pairwise_sort g.roots (· ≤ ·)) (op := min) (fun h₁ h₂ => min_le_min h₁ h₂)
  have hsmax := pairwise_zipWith (Multiset.pairwise_sort f.roots (· ≤ ·))
    (Multiset.pairwise_sort g.roots (· ≤ ·)) (op := max) (fun h₁ h₂ => max_le_max h₁ h₂)
  have hmem {op : ℝ → ℝ → ℝ} (hop : ∀ a b, op a b = a ∨ op a b = b) :
      ∀ r ∈ (xs.zipWith op ys), r ∈ S := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hix := List.lt_length_left_of_zipWith hi
    have hiy := List.lt_length_right_of_zipWith hi
    rw [List.getElem_zipWith]
    rcases hop xs[i] ys[i] with h | h
    · rw [h]
      exact hf.mem_of_mem_roots (by simpa only [xs, Multiset.mem_sort] using List.getElem_mem hix)
    · rw [h]
      exact hg.mem_of_mem_roots (by
        simpa only [ys, Multiset.mem_sort] using
          List.getElem_mem (List.lt_length_right_of_zipWith hi))
  let lo := rootPolynomial (↑(xs.zipWith min ys) : Multiset ℝ)
  let hi := rootPolynomial (↑(xs.zipWith max ys) : Multiset ℝ)
  have hlo : IsRealRootedIn S lo := IsRealRootedIn.multiset_prod_X_sub_C (by
    simpa only [Multiset.mem_coe] using hmem (fun a b => by
      rcases le_total a b with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (min_eq_right h)))
  have hhi : IsRealRootedIn S hi := IsRealRootedIn.multiset_prod_X_sub_C (by
    simpa only [Multiset.mem_coe] using hmem (fun a b => by
      rcases le_total a b with h | h
      · exact Or.inr (max_eq_right h)
      · exact Or.inl (max_eq_left h)))
  have hlroots : lo.roots.sort (· ≤ ·) = xs.zipWith min ys := by
    rw [roots_rootPolynomial, sort_coe_of_pairwise hsmin]
  have hhroots : hi.roots.sort (· ≤ ·) = xs.zipWith max ys := by
    rw [roots_rootPolynomial, sort_coe_of_pairwise hsmax]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := forall₂_zipWith_bounds hlen
  refine ⟨lo, hi, hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo, natDegree_rootPolynomial, Multiset.coe_card, List.length_zipWith,
      hlen, min_self, ys, Multiset.length_sort, ← hg.splits.natDegree_eq_card_roots, hdeg]
  · simp only [hi, natDegree_rootPolynomial, Multiset.coe_card, List.length_zipWith,
      hlen, min_self, ys, Multiset.length_sort, ← hg.splits.natDegree_eq_card_roots, hdeg]
  · simpa only [RootwiseLE, hlroots] using h₁
  · simpa only [RootwiseLE, hlroots] using h₂
  · simpa only [RootwiseLE, hhroots] using h₃
  · simpa only [RootwiseLE, hhroots] using h₄
  · rw [← sum_sort hi.roots, ← sum_sort lo.roots, hhroots, hlroots]
    exact sum_max_sub_min hlen

/-- A nonnegative multiple of the output distance contracts with the corresponding affine
root-sum weight. The multiplier can be zero, so constants need no separate convention. -/
theorem rootDistance_map_mul_le {S : Set ℝ} {T : ℝ[X] → ℝ[X]}
    {n a b : ℝ} {d : ℕ} (hn : 0 ≤ n)
    (hmono : ∀ {f g : ℝ[X]}, IsRealRootedIn S f → IsRealRootedIn S g →
      f.natDegree = d → g.natDegree = d → RootwiseLE f g → RootwiseLE (T f) (T g))
    (hsum : ∀ {f : ℝ[X]}, IsRealRootedIn S f → f.natDegree = d →
      n * (T f).roots.sum = a * f.roots.sum + b)
    {f g : ℝ[X]} (hf : IsRealRootedIn S f) (hg : IsRealRootedIn S g)
    (hfd : f.natDegree = d) (hgd : g.natDegree = d) :
    n * rootDistance (T f) (T g) ≤ a * rootDistance f g := by
  obtain ⟨lo, hi, hlo, hhi, hld, hhd, hlf, hlg, hfh, hgh, hwidth⟩ :=
    exists_rootwiseLE_bracket hf hg (hfd.trans hgd.symm)
  have hl := hld.trans hfd
  have hh := hhd.trans hfd
  calc
    n * rootDistance (T f) (T g) ≤ n * ((T hi).roots.sum - (T lo).roots.sum) :=
      mul_le_mul_of_nonneg_left
        (rootDistance_le_of_rootwiseLE (hmono hlo hf hl hfd hlf) (hmono hlo hg hl hgd hlg)
          (hmono hf hhi hfd hh hfh) (hmono hg hhi hgd hh hgh)) hn
    _ = a * rootDistance f g := by
      rw [mul_sub, hsum hhi hh, hsum hlo hl, ← hwidth]
      ring

/-- A root-monotone operator with affine root sum is Lipschitz with its affine slope.
The output degree is unrestricted. -/
theorem rootDistance_map_le {S : Set ℝ} {T : ℝ[X] → ℝ[X]} {a b : ℝ} {d : ℕ}
    (hmono : ∀ {f g : ℝ[X]}, IsRealRootedIn S f → IsRealRootedIn S g →
      f.natDegree = d → g.natDegree = d → RootwiseLE f g → RootwiseLE (T f) (T g))
    (hsum : ∀ {f : ℝ[X]}, IsRealRootedIn S f → f.natDegree = d →
      (T f).roots.sum = a * f.roots.sum + b)
    {f g : ℝ[X]} (hf : IsRealRootedIn S f) (hg : IsRealRootedIn S g)
    (hfd : f.natDegree = d) (hgd : g.natDegree = d) :
    rootDistance (T f) (T g) ≤ a * rootDistance f g := by
  simpa only [one_mul] using rootDistance_map_mul_le (n := 1) zero_le_one hmono
    (fun hp hd => by simpa only [one_mul] using hsum hp hd) hf hg hfd hgd


end RealRooted
