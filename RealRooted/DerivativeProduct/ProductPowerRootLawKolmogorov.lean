module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.RootLocation.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import RealRooted.DerivativeProduct.BetaFinite
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaRootCount
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.BetaVaryingMean
import RealRooted.DerivativeProduct.CommutingInterlacing
import RealRooted.DerivativeProduct.DiamondEndpointSimplicity
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.ProductPowerExterior
import RealRooted.DerivativeProduct.ProductPowerOddReference
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.RootLocation.CommonInterlacerCounts
import RealRooted.RootLocation.Pairing
public import RealRooted.RootPolynomial
import RealRooted.FiniteFreeRootCount
import RealRooted.LiuOppositeSigns.JensenRootCount
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-!
# Finite Kolmogorov bounds for product-power interval maps

For `0 < β ≤ 1`, every image `F = S_g(p)` of a source polynomial rooted in a preserving
interval has empirical root distribution function within `(2d + 1) / N` of the generalized
geometric reference `G_{β,N}` when the source degree is even, and within `(3d + 1) / N`
when it is odd. Here `d = deg g` and `N = d deg p`. The outputs may have roots outside
`[-1, 0]`, and the source need not be monic.

Even degree: the rounded self-square reference has a common interleaver with `F`, costing one
root, and it is a product of degree-`2d` admissible self-squares, costing `2d` roots by the
largest-degree root-count theorem. Odd degree: the odd reference `H ⋆ (g - b)` costs one
root; replacing the arbitrary real-rooted residual `g - b` by `G_{β,d}` under the fixed
admissible kernel `H` costs at most `d` roots, one per root move; the remaining admissible
product costs `2d` roots. The root-move step holds for every `β > 0`.

As a consequence, the distribution functions of the outputs approach those of the
references uniformly in the threshold, uniformly over all sources of large degree.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 5, finite Kolmogorov bounds.
-/

public section

open Polynomial Set Filter Topology

namespace RealRooted

/-- The associative coefficients of `X (X + 1)` at parameter `β⁻¹` are the beta
coefficients. -/
theorem assocCoeff_inv_eq_betaCoeff {β : ℝ} (hβ : 0 < β) :
    assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2) = betaCoeff β := by
  funext k
  rw [coeff_two_X_mul_X_add_one, assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]

/-- The associative product of `X (X + 1)` at parameter `β⁻¹` is the generalized diamond
product `⋆_β`. -/
theorem assocProduct_inv_eq_betaProduct {β : ℝ} (hβ : 0 < β) (f h : ℝ[X]) :
    assocProduct β⁻¹ (X * (X + 1)) f h = betaProduct β f h := by
  rw [assocProduct, assocCoeff_inv_eq_betaCoeff hβ]
  rfl

/-- A diamond product of equal generalized geometric polynomials is generalized geometric. -/
theorem betaProductList_replicate_geometric {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∀ k : ℕ, betaProductList β (List.replicate k (generalizedGeometricPolynomial β m)) =
      generalizedGeometricPolynomial β (k * m)
  | 0 => by simp [betaProductList]
  | k + 1 => by
    rw [List.replicate_succ, betaProductList, betaProductList_replicate_geometric hβ m k,
      betaProduct_generalizedGeometricPolynomial hβ, Nat.succ_mul, Nat.add_comm]

/-- A nonzero self-square `u ⋆_β u` has positive leading coefficient. -/
theorem hasPosLeadingCoeff_betaProduct_self {β : ℝ} (hβ : 0 < β) {u : ℝ[X]}
    (hu : u ≠ 0) : HasPosLeadingCoeff (betaProduct β u u) := by
  rcases (leadingCoeff_ne_zero.mpr hu).lt_or_gt with h | h
  · have hn := hasPosLeadingCoeff_neg h
    have hs := hn.betaProduct hβ hn
    rwa [show -u = C (-1) * u by simp, betaProduct_C_mul_left, betaProduct_C_mul_right,
      ← mul_assoc, ← C_mul, show (-1 : ℝ) * -1 = 1 by norm_num, C_1, one_mul] at hs
  · exact HasPosLeadingCoeff.betaProduct hβ h h

/-- Upper root counts of two split polynomials of a common degree control their lower
counts, normalized by that degree. -/
theorem abs_rootCDF_sub_le_of_card_gt {f h : ℝ[X]} {N K : ℕ} (hf : f.Splits)
    (hh : h.Splits) (hfd : f.natDegree = N) (hhd : h.natDegree = N) (t : ℝ)
    (hc : |((f.roots.filter (t < ·)).card : ℤ) - (h.roots.filter (t < ·)).card| ≤ K) :
    |((f.roots.filter (· ≤ t)).card : ℝ) / N - ((h.roots.filter (· ≤ t)).card : ℝ) / N| ≤
      (K : ℝ) / N := by
  have hcard {q : ℝ[X]} (hq : q.Splits) (hqd : q.natDegree = N) :
      (q.roots.filter (· ≤ t)).card + (q.roots.filter (t < ·)).card = N := by
    rw [← hqd, hq.natDegree_eq_card_roots, Multiset.card_eq_countP_add_countP (· ≤ t) q.roots]
    simp only [not_le, Multiset.countP_eq_card_filter]
  obtain ⟨h1, h2⟩ := And.intro (hcard hf hfd) (hcard hh hhd)
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have := abs_le.mp hc
  exact_mod_cast abs_le.mpr ⟨by lia, by lia⟩

/-- One root move at a time: replacing a list of residual roots by another list of the same
length changes upper counts of the fixed-kernel image by at most the list length. -/
private theorem abs_card_gt_betaProduct_rootPolynomial_le {β : ℝ} (hβ : 0 < β) {H : ℝ[X]}
    (hH : IsRealRootedIn (Icc (-1 : ℝ) 0) H) (t : ℝ) (xs : List ℝ) :
    ∀ (ys : List ℝ), xs.length = ys.length → ∀ s : Multiset ℝ,
      |(((betaProduct β H (rootPolynomial (xs + s))).roots.filter (t < ·)).card : ℤ) -
        ((betaProduct β H (rootPolynomial (ys + s))).roots.filter (t < ·)).card| ≤
          xs.length := by
  induction xs with
  | nil =>
    intro ys hl s
    simp [List.eq_nil_of_length_eq_zero hl.symm]
  | cons x xs ih =>
    intro ys hl s
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
    have hrec := ih ys (by simpa using hl) (y ::ₘ s)
    rw [Multiset.add_cons, Multiset.add_cons] at hrec
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, Multiset.cons_add,
      List.length_cons]
    refine (abs_sub_le _ _ _).trans ((add_le_add (?_ : _ ≤ (1 : ℤ)) hrec).trans (by lia))
    rcases le_total x y with hxy | hxy <;>
    · have := rootCountAboveOriented_of_strictInterl
        ((strictInterl_rootPolynomial_cons_move (↑xs + s) hxy).betaProduct hβ hH) t
      exact abs_le.mpr ⟨by lia, by lia⟩

/-- **Fixed-kernel root moves.**  For an admissible kernel `H` and arbitrary nonzero
real-rooted residuals `R, R'` of a common degree `m`, the upper root counts of `H ⋆_β R` and
`H ⋆_β R'` differ by at most `m` at every threshold. The residual roots need not lie in
`[-1, 0]`, and every positive parameter is allowed. -/
theorem abs_card_roots_gt_betaProduct_sub_le {β : ℝ} (hβ : 0 < β) {H R R' : ℝ[X]}
    (hH : IsRealRootedIn (Icc (-1 : ℝ) 0) H) (hR : IsRealRootedIn univ R)
    (hR' : IsRealRootedIn univ R') (hd : R.natDegree = R'.natDegree) (t : ℝ) :
    |(((betaProduct β H R).roots.filter (t < ·)).card : ℤ) -
      ((betaProduct β H R').roots.filter (t < ·)).card| ≤ R.natDegree := by
  have hroots {Q : ℝ[X]} (hQ : IsRealRootedIn univ Q) :
      (betaProduct β H Q).roots = (betaProduct β H (rootPolynomial Q.roots)).roots := by
    conv_lhs => rw [hQ.eq_C_mul_rootPolynomial, betaProduct_C_mul_right]
    exact roots_C_mul _ (leadingCoeff_ne_zero.mpr hQ.ne_zero)
  rw [hroots hR, hroots hR', hR.splits.natDegree_eq_card_roots]
  simpa using abs_card_gt_betaProduct_rootPolynomial_le hβ hH t R.roots.toList R'.roots.toList
    (by simp [← hR.splits.natDegree_eq_card_roots, ← hR'.splits.natDegree_eq_card_roots, hd]) 0

/-- A monic source with the same image roots: divide out the leading coefficient. -/
theorem exists_monic_source_derivProductPowMap {c : ℕ → ℝ} {g : ℝ[X]} {J : Set ℝ} {p : ℝ[X]}
    (hp : IsRealRootedIn J p) :
    ∃ p₀ : ℝ[X], p₀.Monic ∧ IsRealRootedIn J p₀ ∧ p₀.natDegree = p.natDegree ∧
      (derivProductPowMap (X * (X + 1)) c g p).roots =
        (derivProductPowMap (X * (X + 1)) c g p₀).roots := by
  refine ⟨rootPolynomial p.roots, rootPolynomial_monic _,
    IsRealRootedIn.multiset_prod_X_sub_C fun r hr => hp.mem_of_mem_roots hr,
    by rw [natDegree_rootPolynomial, ← hp.splits.natDegree_eq_card_roots], ?_⟩
  rw [show derivProductPowMap (X * (X + 1)) c g p =
    C p.leadingCoeff * derivProductPowMap (X * (X + 1)) c g (rootPolynomial p.roots) by
      rw [← linearMap_C_mul, ← hp.eq_C_mul_rootPolynomial],
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hp.ne_zero)]

/-- The image of a monic square rooted in a preserving source set is the generalized diamond
product of the admissible self-squares `(g - r) ⋆_β (g - r)` over its roots. -/
theorem exists_selfSquares_derivProductPowMap {β : ℝ} (hβ : 0 < β) {g : ℝ[X]} (hg : g.natDegree ≠ 0)
    {J : Set ℝ} (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    (m : Multiset ℝ) (hm : ∀ r ∈ m, r ∈ J) :
    ∃ fs : List ℝ[X], (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f ∧
        f.natDegree = 2 * g.natDegree) ∧ fs.length = Multiset.card m ∧
      derivProductPowMap (X * (X + 1)) (betaCoeff β) g (rootPolynomial m ^ 2) =
        betaProductList β fs := by
  induction m using Multiset.induction_on with
  | empty =>
    exact ⟨[], by simp, by simp, by simp [rootPolynomial, derivProductPowMap_one, betaProductList]⟩
  | cons a m ih =>
    obtain ⟨fs, hf, hl, he⟩ := ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    have ha := hm a (Multiset.mem_cons_self a m)
    have hga : g - C a ≠ 0 := fun h => hg (by simpa using congrArg natDegree h)
    have hs : (betaProduct β (g - C a) (g - C a)).Splits := by
      simpa only [derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
        derivProductPowMap_X_sub_C (betaCoeff_zero β), betaProduct] using
        hT _ ((IsRealRootedIn.X_sub_C ha).mul (IsRealRootedIn.X_sub_C ha))
    refine ⟨betaProduct β (g - C a) (g - C a) :: fs, List.forall_mem_cons.2
      ⟨⟨isRealRootedIn_betaProduct_self_of_splits hβ hga hs,
        hasPosLeadingCoeff_betaProduct_self hβ hga, ?_⟩, hf⟩, by simp [hl], ?_⟩
    · rw [natDegree_betaProduct hβ hga hga, natDegree_sub_C]
      ring
    · rw [rootPolynomial_cons, show ((X - C a) * rootPolynomial m) ^ 2 =
          (X - C a) * ((X - C a) * rootPolynomial m ^ 2) by ring,
        derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
        derivProductPowMap_X_sub_C_mul (betaCoeff_zero β), he, betaProductList,
        betaProduct_assoc hβ]
      rfl

/-- A list of polynomials of a common degree `D` has the degree profile of a replicate list. -/
theorem map_natDegree_eq_replicate {fs : List ℝ[X]} {D : ℕ}
    (hf : ∀ f ∈ fs, f.natDegree = D) : fs.map natDegree = List.replicate fs.length D :=
  List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
    obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hx
    exact hf f hm⟩

/-- **Even-source root counts.**  For `0 < β ≤ 1` and an even-degree source rooted in a
preserving interval, the upper root counts of the image and of the generalized geometric
reference of the same degree differ by at most `2 deg g + 1` at every threshold. -/
theorem abs_card_roots_gt_derivProductPowMap_even_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (he : Even p.natDegree) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (t < ·)).card : ℤ) -
      ((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (t < ·)).card| ≤ 2 * g.natDegree + 1 := by
  obtain ⟨p₀, hpm, hp₀, hpd, hroots⟩ :=
    exists_monic_source_derivProductPowMap (c := betaCoeff β) (g := g) hp
  rw [hroots, ← hpd]
  rw [← hpd] at he
  have href := exists_square_reference_derivProductPowMap (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) hg hJ
    hp₀ hpm he (by rw [assocCoeff_inv_eq_betaCoeff hβ]; exact fun q _ hq => hT q hq)
  rw [assocCoeff_inv_eq_betaCoeff hβ] at href
  obtain ⟨q, hqm, hq, hqd, -, hcommon⟩ := href
  have hqr : q = rootPolynomial q.roots := by
    simpa [hqm.leadingCoeff] using hq.eq_C_mul_rootPolynomial
  obtain ⟨fs, hf, hl, hfe⟩ := exists_selfSquares_derivProductPowMap hβ hg hT q.roots fun r hr =>
    hq.mem_of_mem_roots hr
  rw [← hqr] at hfe
  have hdeg {S : Set ℝ} {r : ℝ[X]} (h : IsRealRootedIn S r) :=
    natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
      (coeff_two_X_mul_X_add_one ▸ zero_le_one) (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg h
  have h1 := hcommon.card_roots_filter_gt
    (by rw [(hdeg (hq.pow 2)).2, (hdeg hp₀).2, hqd]) t
  rw [hfe] at h1
  have hlq : fs.length = q.natDegree := by rw [hl, ← hq.splits.natDegree_eq_card_roots]
  have h2 := abs_rootCountAbove_betaProductList_sub_le hβ hβ1 (D := 2 * g.natDegree)
    (fs := fs) (hs := List.replicate fs.length (generalizedGeometricPolynomial β
      (2 * g.natDegree)))
    (fun f hm => ⟨(hf f hm).1, (hf f hm).2.1⟩)
    (fun h hm => (List.eq_of_mem_replicate hm) ▸ ⟨isRealRootedIn_generalizedGeometricPolynomial
      hβ _, hasPosLeadingCoeff_generalizedGeometricPolynomial hβ _⟩)
    (by rw [map_natDegree_eq_replicate fun f hm => (hf f hm).2.2, List.map_replicate,
      natDegree_generalizedGeometricPolynomial hβ])
    (fun f hm => (hf f hm).2.2.le) t
  rw [betaProductList_replicate_geometric hβ, hlq,
    show q.natDegree * (2 * g.natDegree) = p₀.natDegree * g.natDegree by
      rw [← hqd, natDegree_pow]
      ring] at h2
  have h3 := abs_le.mp h2
  exact abs_le.mpr ⟨by lia, by lia⟩

/-- **Odd reference with self-square factors.**  For an odd-degree source `p` rooted in a
preserving interval and a level `b` of that interval, there are admissible factors
`f_1, ..., f_L` of degree `2 deg g`, with `deg g + 2 L deg g = deg p · deg g`, such that the
upper root counts of the image and of `(f_1 ⋆_β ... ⋆_β f_L) ⋆_β (g - b)` differ by at most one
at every threshold. -/
theorem exists_odd_selfSquares_derivProductPowMap {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (ho : Odd p.natDegree) {b : ℝ} (hb : b ∈ J) :
    ∃ fs : List ℝ[X], (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f ∧
        f.natDegree = 2 * g.natDegree) ∧
      g.natDegree + fs.length * (2 * g.natDegree) = p.natDegree * g.natDegree ∧
      ∀ t : ℝ, |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter
          (t < ·)).card : ℤ) -
        ((betaProduct β (betaProductList β fs) (g - C b)).roots.filter (t < ·)).card| ≤ 1 := by
  obtain ⟨p₀, hpm, hp₀, hpd, hroots⟩ :=
    exists_monic_source_derivProductPowMap (c := betaCoeff β) (g := g) hp
  rw [hroots, ← hpd]
  rw [← hpd] at ho
  have href := exists_odd_reference_derivProductPowMap (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) hg hJ
    (by rw [assocCoeff_inv_eq_betaCoeff hβ]; exact hT) hp₀ hpm ho hb
  simp only [assocProduct_inv_eq_betaProduct hβ, assocCoeff_inv_eq_betaCoeff hβ] at href
  obtain ⟨q, hqm, hq, hqd, -, hcommon, hrd⟩ := href
  have hqr : q = rootPolynomial q.roots := by
    simpa [hqm.leadingCoeff] using hq.eq_C_mul_rootPolynomial
  obtain ⟨fs, hf, hl, hfe⟩ := exists_selfSquares_derivProductPowMap hβ hg hT q.roots
    fun r hr => hq.mem_of_mem_roots hr
  rw [← hqr] at hfe
  rw [hfe] at hcommon hrd
  refine ⟨fs, hf, ?_, fun t => ?_⟩
  · rw [hl, ← hq.splits.natDegree_eq_card_roots, ← hqd, natDegree_pow]
    ring
  · have h1 := hcommon.card_roots_filter_gt hrd t
    exact abs_le.mpr ⟨by lia, by lia⟩

/-- **Admissible head factor.**  For `0 < β ≤ 1`, an admissible `R` of degree `d` and
admissible factors `f_1, ..., f_L` of degree `2d`, the upper root counts of
`(f_1 ⋆_β ... ⋆_β f_L) ⋆_β R` and of the generalized geometric reference of the same degree
differ by at most `2d` at every threshold. -/
theorem abs_card_gt_betaProduct_admissible_head_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {R : ℝ[X]} {d : ℕ} (hRa : IsRealRootedIn (Icc (-1 : ℝ) 0) R) (hRp : HasPosLeadingCoeff R)
    (hRd : R.natDegree = d) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f ∧ HasPosLeadingCoeff f ∧
      f.natDegree = 2 * d) (t : ℝ) :
    |(((betaProduct β (betaProductList β fs) R).roots.filter (t < ·)).card : ℤ) -
      ((generalizedGeometricPolynomial β (d + fs.length * (2 * d))).roots.filter
        (t < ·)).card| ≤ 2 * d := by
  have hG := fun n => isRealRootedIn_generalizedGeometricPolynomial hβ n
  have h := abs_rootCountAbove_betaProductList_sub_le hβ hβ1 (D := 2 * d) (fs := R :: fs)
    (hs := generalizedGeometricPolynomial β d ::
      List.replicate fs.length (generalizedGeometricPolynomial β (2 * d)))
    (List.forall_mem_cons.2 ⟨⟨hRa, hRp⟩, fun f hm => ⟨(hf f hm).1, (hf f hm).2.1⟩⟩)
    (List.forall_mem_cons.2 ⟨⟨hG _, hasPosLeadingCoeff_generalizedGeometricPolynomial hβ _⟩,
      fun h hm => (List.eq_of_mem_replicate hm) ▸ ⟨hG _,
        hasPosLeadingCoeff_generalizedGeometricPolynomial hβ _⟩⟩)
    (by simp only [List.map_cons, map_natDegree_eq_replicate fun f hm => (hf f hm).2.2,
      List.map_replicate, natDegree_generalizedGeometricPolynomial hβ, hRd])
    (List.forall_mem_cons.2 ⟨by rw [hRd]; lia, fun f hm => (hf f hm).2.2.le⟩) t
  rwa [betaProductList, betaProductList, betaProductList_replicate_geometric hβ,
    betaProduct_generalizedGeometricPolynomial hβ, betaProduct_comm] at h

/-- **Odd-source root counts.**  For `0 < β ≤ 1` and an odd-degree source rooted in a
preserving interval, the upper root counts of the image and of the generalized geometric
reference of the same degree differ by at most `3 deg g + 1` at every threshold. -/
theorem abs_card_roots_gt_derivProductPowMap_odd_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (ho : Odd p.natDegree) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (t < ·)).card : ℤ) -
      ((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (t < ·)).card| ≤ 3 * g.natDegree + 1 := by
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < Multiset.card p.roots by rw [← hp.splits.natDegree_eq_card_roots]; exact ho.pos)
  have hbJ := hp.mem_of_mem_roots hb
  obtain ⟨fs, hf, hdeg, h1⟩ := exists_odd_selfSquares_derivProductPowMap hβ hg hJ hT hp ho hbJ
  have hgb : IsRealRootedIn univ (g - C b) := by
    have hs := hT _ (IsRealRootedIn.X_sub_C hbJ)
    rw [derivProductPowMap_X_sub_C (betaCoeff_zero β)] at hs
    exact IsRealRootedIn.univ_iff.mpr ⟨fun h => hg (by simpa using congrArg natDegree h), hs⟩
  have hG := isRealRootedIn_generalizedGeometricPolynomial hβ g.natDegree
  have h2 := abs_card_roots_gt_betaProduct_sub_le hβ
    (isRealRootedIn_betaProductList hβ fun f hm => (hf f hm).1) hgb (hG.mono (subset_univ _))
    (by rw [natDegree_sub_C, natDegree_generalizedGeometricPolynomial hβ]) t
  rw [natDegree_sub_C] at h2
  have h3 := abs_card_gt_betaProduct_admissible_head_sub_le hβ hβ1 hG
    (hasPosLeadingCoeff_generalizedGeometricPolynomial hβ _)
    (natDegree_generalizedGeometricPolynomial hβ _) hf t
  rw [hdeg] at h3
  have h4 := abs_le.mp (h1 t)
  have h5 := abs_le.mp h2
  have h6 := abs_le.mp h3
  exact abs_le.mpr ⟨by lia, by lia⟩

/-- The image of a source rooted in a preserving set has degree `deg p · deg g`. -/
theorem natDegree_derivProductPowMap_beta {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ} {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).natDegree =
      p.natDegree * g.natDegree :=
  (natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (coeff_two_X_mul_X_add_one ▸ zero_le_one) (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg
    hp).2

/-- **Even-source Kolmogorov bound** (issue #2374, Section 5).  For `0 < β ≤ 1`, the
empirical root distribution functions of an even-source image and of the generalized geometric
reference of the same degree `N = deg p · deg g` differ by at most `(2 deg g + 1) / N`. -/
theorem abs_rootCDF_derivProductPowMap_even_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (he : Even p.natDegree) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (· ≤ t)).card : ℝ) /
        (p.natDegree * g.natDegree : ℕ) -
      (((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (· ≤ t)).card : ℝ) / (p.natDegree * g.natDegree : ℕ)| ≤
      ((2 * g.natDegree + 1 : ℕ) : ℝ) / (p.natDegree * g.natDegree : ℕ) :=
  abs_rootCDF_sub_le_of_card_gt (hT p hp)
    (isRealRootedIn_generalizedGeometricPolynomial hβ _).splits
    (natDegree_derivProductPowMap_beta hβ hg hp)
    (natDegree_generalizedGeometricPolynomial hβ _) t
    (by exact_mod_cast abs_card_roots_gt_derivProductPowMap_even_sub_le hβ hβ1 hg hJ hT hp he t)

/-- **Kolmogorov bound in every source degree** (issue #2374, Section 5).  For
`0 < β ≤ 1`, the empirical root distribution functions of every image and of the generalized
geometric reference of the same degree `N = deg p · deg g` differ by at most
`(3 deg g + 1) / N`; for odd source degree this is the bound of the issue. -/
theorem abs_rootCDF_derivProductPowMap_sub_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (t : ℝ) :
    |(((derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).roots.filter (· ≤ t)).card : ℝ) /
        (p.natDegree * g.natDegree : ℕ) -
      (((generalizedGeometricPolynomial β (p.natDegree * g.natDegree)).roots.filter
        (· ≤ t)).card : ℝ) / (p.natDegree * g.natDegree : ℕ)| ≤
      ((3 * g.natDegree + 1 : ℕ) : ℝ) / (p.natDegree * g.natDegree : ℕ) := by
  refine abs_rootCDF_sub_le_of_card_gt (hT p hp)
    (isRealRootedIn_generalizedGeometricPolynomial hβ _).splits
    (natDegree_derivProductPowMap_beta hβ hg hp)
    (natDegree_generalizedGeometricPolynomial hβ _) t ?_
  rcases Nat.even_or_odd p.natDegree with he | ho
  · have := abs_card_roots_gt_derivProductPowMap_even_sub_le hβ hβ1 hg hJ hT hp he t
    push_cast
    lia
  · exact_mod_cast abs_card_roots_gt_derivProductPowMap_odd_sub_le hβ hβ1 hg hJ hT hp ho t

/-- **Uniform Kolmogorov approach to the reference.**  For `0 < β ≤ 1` and sources rooted in a
preserving interval whose degrees tend to infinity, the empirical root distribution functions
of the images minus those of the generalized geometric references of the same degrees tend to
zero uniformly in the threshold. -/
theorem tendstoUniformly_rootCDF_derivProductPowMap {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {ι : Type*} {l : Filter ι} {p : ι → ℝ[X]} (hp : ∀ i, IsRealRootedIn J (p i))
    (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    TendstoUniformly (fun i t =>
      (((derivProductPowMap (X * (X + 1)) (betaCoeff β) g (p i)).roots.filter
          (· ≤ t)).card : ℝ) / ((p i).natDegree * g.natDegree : ℕ) -
        (((generalizedGeometricPolynomial β ((p i).natDegree * g.natDegree)).roots.filter
          (· ≤ t)).card : ℝ) / ((p i).natDegree * g.natDegree : ℕ)) (fun _ => 0) l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [(tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
    (hdeg.atTop_mul_const' (Nat.pos_of_ne_zero hg)))).eventually (gt_mem_nhds hε)] with i hi t
  rw [dist_zero_left, Real.norm_eq_abs]
  exact (abs_rootCDF_derivProductPowMap_sub_le hβ hβ1 hg hJ hT (hp i) t).trans_lt hi

end RealRooted
