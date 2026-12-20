module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.Mathlib.RingTheory.Polynomial.Jacobi
public import RealRooted.Mathlib.RingTheory.Polynomial.Laguerre.Basic
public import RealRooted.FiniteFreeRootCount
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.RootEnvelopeJacobi
import RealRooted.DerivativeProduct.RootEnvelopeLaguerre
import RealRooted.DerivativeProduct.RootOrder
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import Mathlib.Data.List.Forall2
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic

/-!
# Sharp coordinatewise Jacobi and Laguerre root envelopes

These are the endpoint envelopes of RealRooted issue #2367. Ordered roots are
compared with multiplicities, so repeated roots, endpoints, and constants are included.
The endpoint identities use DLMF 18.5.8 and 18.5.12.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- A split polynomial with all roots at most `a` precedes the pure power at `a`. -/
theorem rootwiseLE_X_sub_C_pow {p : ℝ[X]} (hp : p.Splits) {a : ℝ}
    (ha : ∀ r ∈ p.roots, r ≤ a) : RootwiseLE p ((X - C a) ^ p.natDegree) := by
  apply List.forall₂_iff_get.mpr
  constructor
  · simp [roots_pow, roots_X_sub_C, ← hp.natDegree_eq_card_roots]
  · intro i hi hj
    have hl := List.get_mem (p.roots.sort (· ≤ ·)) ⟨i, hi⟩
    have hr := List.get_mem (((X - C a) ^ p.natDegree).roots.sort (· ≤ ·)) ⟨i, hj⟩
    simp only [Multiset.mem_sort] at hl hr
    simp only [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.mem_replicate] at hr
    rw [hr.2]
    exact ha _ hl

/-- A pure power at `a` precedes a split polynomial with all roots at least `a`. -/
theorem X_sub_C_pow_rootwiseLE {p : ℝ[X]} (hp : p.Splits) {a : ℝ}
    (ha : ∀ r ∈ p.roots, a ≤ r) : RootwiseLE ((X - C a) ^ p.natDegree) p := by
  apply List.forall₂_iff_get.mpr
  constructor
  · simp [roots_pow, roots_X_sub_C, ← hp.natDegree_eq_card_roots]
  · intro i hi hj
    have hl := List.get_mem (((X - C a) ^ p.natDegree).roots.sort (· ≤ ·)) ⟨i, hi⟩
    have hr := List.get_mem (p.roots.sort (· ≤ ·)) ⟨i, hj⟩
    simp only [Multiset.mem_sort] at hl hr
    simp only [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.mem_replicate] at hl
    rw [hl.2]
    exact ha _ hr

/-- Every diamond product is bracketed coordinatewise by the two endpoint products. -/
theorem rootwiseLE_betaProduct_one_endpoints {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) :
    RootwiseLE (betaProduct 1 ((X + 1) ^ f.natDegree) ((X + 1) ^ g.natDegree))
      (betaProduct 1 f g) ∧
    RootwiseLE (betaProduct 1 f g) (betaProduct 1 (X ^ f.natDegree) (X ^ g.natDegree)) := by
  have hX (n : ℕ) : IsRealRootedIn (Icc (-1 : ℝ) 0) (X ^ n) :=
    (IsRealRootedIn.X (by norm_num)).pow n
  have hY (n : ℕ) : IsRealRootedIn (Icc (-1 : ℝ) 0) ((X + 1) ^ n) := by
    simpa only [C_neg, C_1, sub_neg_eq_add] using
      (IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num)).pow n
  have hb {p : ℝ[X]} (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) :
      RootwiseLE ((X + 1) ^ p.natDegree) p ∧ RootwiseLE p (X ^ p.natDegree) := by
    simpa only [C_neg, C_1, C_0, sub_neg_eq_add, sub_zero] using
      And.intro (X_sub_C_pow_rootwiseLE (a := -1) hp.splits fun r hr => (hp.mem_of_mem_roots hr).1)
        (rootwiseLE_X_sub_C_pow (a := 0) hp.splits fun r hr => (hp.mem_of_mem_roots hr).2)
  have hm {p f h : ℝ[X]} (hfh : RootwiseLE f h) (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
      (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h) :
      RootwiseLE (betaProduct 1 p f) (betaProduct 1 p h) ∧
        RootwiseLE (betaProduct 1 f p) (betaProduct 1 h p) := by
    have h := hfh.betaProduct_one hp hf.1 hh.1 hf.2.1 hh.2.1
    exact ⟨h, by simpa only [betaProduct_comm 1 _ p] using h⟩
  exact ⟨(hm (hb hf).1 (hY _) (hY _) hf).2.trans (hm (hb hg).1 hf (hY _) hg).1,
    (hm (hb hf).2 hg hf (hX _)).2.trans (hm (hb hg).2 (hX _) hg (hX _)).1⟩

/-- The sharp Jacobi envelopes, stated for the two factor degrees in increasing order.
Since the endpoint factors themselves are admissible, both bounds are attained. -/
theorem rootwiseLE_betaProduct_one_jacobi_of_degree_le {f g : ℝ[X]} {r M : ℕ}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g)
    (hfr : f.natDegree = r) (hgM : g.natDegree = M) (hrM : r ≤ M) :
    RootwiseLE ((X + 1) ^ M * (shiftedJacobi r 0 (M - r : ℕ)).comp (-X))
      (betaProduct 1 f g) ∧
    RootwiseLE (betaProduct 1 f g)
      (X ^ M * (shiftedJacobi r (M - r : ℕ) 0).comp (-X)) := by
  have h := rootwiseLE_betaProduct_one_endpoints hf hg
  rwa [hfr, hgM, betaProduct_one_X_add_one_pow hrM, betaProduct_one_X_pow hrM] at h

/-- The sharp Jacobi envelopes with the smaller and larger factor degrees chosen automatically. -/
theorem rootwiseLE_betaProduct_one_jacobi {f g : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hg : IsRealRootedIn (Icc (-1 : ℝ) 0) g) :
    let r := min f.natDegree g.natDegree
    let M := max f.natDegree g.natDegree
    RootwiseLE ((X + 1) ^ M * (shiftedJacobi r 0 (M - r : ℕ)).comp (-X))
      (betaProduct 1 f g) ∧
    RootwiseLE (betaProduct 1 f g)
      (X ^ M * (shiftedJacobi r (M - r : ℕ) 0).comp (-X)) := by
  rcases le_total f.natDegree g.natDegree with h | h
  · simpa only [Nat.min_eq_left h, Nat.max_eq_right h] using
      rootwiseLE_betaProduct_one_jacobi_of_degree_le hf hg rfl rfl h
  · simpa only [Nat.min_eq_right h, Nat.max_eq_left h, betaProduct_comm 1 g f] using
      rootwiseLE_betaProduct_one_jacobi_of_degree_le hg hf rfl rfl h

namespace Poisson

/-- The Laguerre upper root envelope for two admissible Poisson factors.
The library's generalized Laguerre polynomial already includes the factor `r!`. -/
theorem rootwiseLE_starC_one_laguerre_of_degree_le {f g : ℝ[X]} {r M : ℕ}
    (hf : IsRealRootedIn (Iic 0) f) (hg : IsRealRootedIn (Iic 0) g)
    (hfr : f.natDegree = r) (hgM : g.natDegree = M) (hrM : r ≤ M) :
    RootwiseLE (starC 1 f g) (X ^ M * generalizedLaguerre r ((M - r : ℕ) : ℝ)) := by
  have hfu : RootwiseLE f (X ^ r) := by
    simpa only [C_0, sub_zero, hfr] using rootwiseLE_X_sub_C_pow hf.splits
      (fun r hr => hf.mem_of_mem_roots hr)
  have hgu : RootwiseLE g (X ^ M) := by
    simpa only [C_0, sub_zero, hgM] using rootwiseLE_X_sub_C_pow hg.splits
      (fun r hr => hg.mem_of_mem_roots hr)
  have hgA : IsAdmissible 1 g :=
    ⟨hg.ne_zero, hg.splits, by simpa only [one_mul, mem_Iic] using hg.2.2⟩
  have hXA : IsAdmissible 1 (X ^ r) :=
    ⟨pow_ne_zero _ X_ne_zero, Splits.X.pow _, by
      intro x hx
      simp only [roots_X_pow, Multiset.nsmul_singleton, Multiset.mem_replicate] at hx
      simp only [hx.2, mul_zero, le_refl]⟩
  have hleft := hfu.starC hgA hf.ne_zero (pow_ne_zero _ X_ne_zero)
    hf.splits (Splits.X.pow _)
  rw [starC_comm 1 g f, starC_comm 1 g _] at hleft
  have hright := hgu.starC hXA hg.ne_zero (pow_ne_zero _ X_ne_zero)
    hg.splits (Splits.X.pow _)
  rw [← starC_one_X_pow hrM]
  exact hleft.trans hright

/-- The Laguerre envelope with `r = min (deg f) (deg g)` and `M = max (deg f) (deg g)`. -/
theorem rootwiseLE_starC_one_laguerre {f g : ℝ[X]}
    (hf : IsRealRootedIn (Iic 0) f) (hg : IsRealRootedIn (Iic 0) g) :
    let r := min f.natDegree g.natDegree
    let M := max f.natDegree g.natDegree
    RootwiseLE (starC 1 f g) (X ^ M * generalizedLaguerre r ((M - r : ℕ) : ℝ)) := by
  rcases le_total f.natDegree g.natDegree with h | h
  · simpa only [Nat.min_eq_left h, Nat.max_eq_right h] using
      rootwiseLE_starC_one_laguerre_of_degree_le hf hg rfl rfl h
  · simpa only [Nat.min_eq_right h, Nat.max_eq_left h, starC_comm 1 g f] using
      rootwiseLE_starC_one_laguerre_of_degree_le hg hf rfl rfl h

end Poisson

end RealRooted
