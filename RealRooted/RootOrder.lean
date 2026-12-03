module

public import RealRooted.FiniteFreeRootCount
public import RealRooted.RootPolynomial
public import RealRooted.Basic.ProperPosition
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Sort

/-!
# Root order under degree-changing operators

The one-root replacement argument allows the output degree to differ from the input degree.
This is the root-monotonicity interface of RealRooted issue #2367. Repeated roots and constants
are included. The only degree requirement is a common output degree for the two inputs.
-/

public section

open Polynomial

namespace RealRooted

/-- One-root replacement preserves root order when an interlacing preserver has a fixed
output degree, which may differ from its input degree. -/
theorem rootwiseLE_map_rootPolynomial_of_degree
    {d n : ℕ} {T : ℝ[X] → ℝ[X]}
    (hdeg : ∀ {f : ℝ[X]}, f ≠ 0 → f.natDegree = d → (T f).natDegree = n)
    (hinterl : ∀ {f g : ℝ[X]}, f.natDegree = d → g.natDegree = d →
      StrictInterl f g → StrictInterl (T f) (T g))
    {xs ys : List ℝ} (hxy : List.Forall₂ (· ≤ ·) xs ys)
    (fixed : Multiset ℝ) (htotal : xs.length + fixed.card = d) :
    RootwiseLE (T (rootPolynomial ((xs : Multiset ℝ) + fixed)))
      (T (rootPolynomial ((ys : Multiset ℝ) + fixed))) := by
  induction hxy generalizing fixed with
  | nil => exact RootwiseLE.refl _
  | @cons x y xs ys hxy htail ih =>
    let s : Multiset ℝ := (xs : Multiset ℝ) + fixed
    have hx : (rootPolynomial (x ::ₘ s)).natDegree = d := by
      rw [natDegree_rootPolynomial]
      simpa only [s, Multiset.card_cons, Multiset.card_add, Multiset.coe_card,
        List.length_cons, Nat.add_right_comm] using htotal
    have hy : (rootPolynomial (y ::ₘ s)).natDegree = d := by
      rw [natDegree_rootPolynomial]
      simpa only [s, Multiset.card_cons, Multiset.card_add, Multiset.coe_card,
        List.length_cons, Nat.add_right_comm] using htotal
    have hstep := RootwiseLE.of_strictInterl_sameDegree
      (hinterl hx hy (strictInterl_rootPolynomial_cons_move s hxy))
      ((hdeg (rootPolynomial_ne_zero _) hx).trans
        (hdeg (rootPolynomial_ne_zero _) hy).symm)
    have htotal' : xs.length + (y ::ₘ fixed).card = d := by
      simpa only [Multiset.card_cons, List.length_cons, Nat.add_right_comm,
        Nat.add_assoc] using htotal
    have hrec := ih (fixed := y ::ₘ fixed) htotal'
    have heq : (↑(y :: ys) : Multiset ℝ) + fixed =
        (↑ys : Multiset ℝ) + (y ::ₘ fixed) := by
      change (y ::ₘ (↑ys : Multiset ℝ)) + fixed = _
      rw [Multiset.cons_add, Multiset.add_cons]
    have heqx : (↑(x :: xs) : Multiset ℝ) + fixed = x ::ₘ s :=
      Multiset.cons_add x (↑xs : Multiset ℝ) fixed
    rw [heqx, heq]
    exact hstep.trans (by simpa only [s, Multiset.add_cons] using hrec)

/-- A homogeneous interlacing preserver with fixed output degree preserves coordinatewise
root order on arbitrary nonzero split inputs of a common degree. -/
theorem RootwiseLE.map_of_degree {d n : ℕ} {T : ℝ[X] → ℝ[X]} {f g : ℝ[X]}
    (hfg : RootwiseLE f g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfs : f.Splits) (hgs : g.Splits) (hfd : f.natDegree = d)
    (hdeg : ∀ {p : ℝ[X]}, p ≠ 0 → p.natDegree = d → (T p).natDegree = n)
    (hinterl : ∀ {p q : ℝ[X]}, p.natDegree = d → q.natDegree = d →
      StrictInterl p q → StrictInterl (T p) (T q))
    (hscale : ∀ (a : ℝ) (p : ℝ[X]), T (C a * p) = C a * T p) :
    RootwiseLE (T f) (T g) := by
  have h := rootwiseLE_map_rootPolynomial_of_degree hdeg hinterl hfg 0 (by
    simpa only [Multiset.card_zero, add_zero, Multiset.length_sort,
      hfs.natDegree_eq_card_roots] using hfd)
  simp only [add_zero, Multiset.sort_eq] at h
  have hfr : f = C f.leadingCoeff * rootPolynomial f.roots := hfs.eq_prod_roots
  have hgr : g = C g.leadingCoeff * rootPolynomial g.roots := hgs.eq_prod_roots
  change List.Forall₂ (· ≤ ·) _ _
  conv_lhs => rw [hfr, hscale, roots_C_mul _ (leadingCoeff_ne_zero.mpr hf)]
  conv_rhs => rw [hgr, hscale, roots_C_mul _ (leadingCoeff_ne_zero.mpr hg)]
  exact h

end RealRooted
