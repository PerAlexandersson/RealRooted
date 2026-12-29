module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.RootVieta.Newton
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

/-!
# Finitely many generators of real-rooted product powers

Let `⋆ = assocProduct a w` be an associative derivative product with `a > 0`, a quadratic weight
`w` and `A = w.coeff 2 ≥ 0` (issue #2371, building on the two-test criterion in
`RealRooted.DerivativeProduct.ProductPowerCriteria`).

* **Finite generators** (Theorem 3 of issue #2371,
  `forall_isRealRootedIn_assocListProduct_iff`).  For nonzero generators `q i`, every product
  `q i₁ ⋆ ⋯ ⋆ q iₘ` (any word, so any exponent vector) is real-rooted if and only if every square
  `q i ⋆ q i` and every squarefree product of distinct generators is real-rooted.  The proof
  reduces exponents modulo two: a repeated generator contributes the factor `q i ⋆ q i`, whose
  roots lie in `W = {x | w x ≤ 0}`, and multiplication by it preserves real-rootedness.
* **Source sets** (`forall_isRealRootedIn_derivProductPowMap_iff_squarefree`).  For a
  nonconstant `g` and any source set `J`, the product-power map `S_g` sends every polynomial
  rooted in `J` to a real-rooted polynomial if and only if it does so for every `(X - r) ^ 2`,
  `r ∈ J`, and every squarefree `∏ r ∈ E, (X - r)` with `E ⊆ J` finite.
* **Finite source sets** (Corollary 4 of issue #2371, `derivProductPowMap_finset_tfae`).  For a
  finite source set `J` with `s` elements, it suffices to test inputs of degree at most
  `max s 2`, namely the squares `(X - r) ^ 2` and the nonempty squarefree products.
* **Hermite locus of the singleton test** (`forall_isRealRootedIn_singleton_iff_hermite`).  A
  source value `r` passes the singleton test if and only if the Hermite matrices (of Newton
  sums) of the monic normalizations of `g - r` and `g ⋆ g - 2 r g + r ^ 2` are positive
  semidefinite; the normalizing constants `lc g` and `lc (g ⋆ g)` do not depend on `r`.

Separate tests of each generator, or of each source value, do not suffice: see
`RealRooted.DerivativeProduct.ProductPowerMixedCounterexample`.
-/

public section

open Polynomial Set

noncomputable section

namespace RealRooted

variable {a : ℝ} {w : ℝ[X]}

/-- The product `f₁ ⋆ (f₂ ⋆ (⋯ ⋆ (fₘ ⋆ 1)))` of a list of polynomials under the associative
derivative product `assocProduct a w`. -/
@[expose] def assocListProduct (a : ℝ) (w : ℝ[X]) (l : List ℝ[X]) : ℝ[X] :=
  l.foldr (assocProduct a w) 1

/-- The empty list product is `1`. -/
@[simp] theorem assocListProduct_nil : assocListProduct a w [] = 1 := rfl

/-- The list product of `f :: l` is `f ⋆ (product of l)`. -/
@[simp] theorem assocListProduct_cons (f : ℝ[X]) (l : List ℝ[X]) :
    assocListProduct a w (f :: l) = assocProduct a w f (assocListProduct a w l) := rfl

/-- The product of a two-element list is the product of its entries. -/
theorem assocListProduct_pair (f g : ℝ[X]) :
    assocListProduct a w [f, g] = assocProduct a w f g := by
  rw [assocListProduct_cons, assocListProduct_cons, assocListProduct_nil]
  congr 1
  exact derivProduct_one_right_of_zero_eq_one (assocCoeff_zero _ _) g

/-- The list product is invariant under permutations of the list. -/
theorem assocListProduct_perm (ha : 0 ≤ a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    {l₁ l₂ : List ℝ[X]} (h : l₁.Perm l₂) :
    assocListProduct a w l₁ = assocListProduct a w l₂ := by
  induction h with
  | nil => rfl
  | cons f _ ih => rw [assocListProduct_cons, assocListProduct_cons, ih]
  | swap f g l =>
    simp only [assocListProduct_cons]
    rw [← assocProduct_assoc ha hw hA, assocProduct_comm a w g f, assocProduct_assoc ha hw hA]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A product of nonzero polynomials is nonzero. -/
theorem assocListProduct_ne_zero (ha : 0 ≤ a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    {l : List ℝ[X]} (hl : ∀ f ∈ l, f ≠ 0) : assocListProduct a w l ≠ 0 := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [assocListProduct_cons]
    exact derivProduct_ne_zero hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha hA)
      (hl f List.mem_cons_self) (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))

/-- A list with a repeated entry is a permutation of a list starting with that entry twice. -/
private theorem exists_perm_cons_cons_of_not_nodup {ι : Type*} {l : List ι} (hl : ¬l.Nodup) :
    ∃ i : ι, ∃ l' : List ι, l.Perm (i :: i :: l') := by
  classical
  rw [List.nodup_iff_count_le_one] at hl
  push Not at hl
  obtain ⟨i, hi⟩ := hl
  have hmem : i ∈ l := List.count_pos_iff.mp (by lia)
  have hmem' : i ∈ l.erase i := List.count_pos_iff.mp (by rw [List.count_erase_self]; lia)
  exact ⟨i, (l.erase i).erase i,
    (List.perm_cons_erase hmem).trans ((List.perm_cons_erase hmem').cons i)⟩

/-- **Exponent reduction modulo two.**  If all squares `q i ⋆ q i` and all products of distinct
generators are real-rooted, then every product of generators is real-rooted. -/
theorem isRealRootedIn_assocListProduct_of_squarefree (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) {ι : Type*} {q : ι → ℝ[X]} (hq : ∀ i, q i ≠ 0)
    (hsq : ∀ i, (assocProduct a w (q i) (q i)).Splits)
    (hsf : ∀ l : List ι, l.Nodup → (assocListProduct a w (l.map q)).Splits) (l : List ι) :
    IsRealRootedIn univ (assocListProduct a w (l.map q)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hl : l.Nodup
    · refine IsRealRootedIn.univ_iff.2 ⟨assocListProduct_ne_zero ha.le hw hA ?_, hsf l hl⟩
      simpa using fun i _ ↦ hq i
    · obtain ⟨i, l', hp⟩ := exists_perm_cons_cons_of_not_nodup hl
      have hlen : l'.length < n := by
        have := hp.length_eq
        simp only [List.length_cons] at this
        lia
      rw [assocListProduct_perm ha.le hw hA (hp.map q), List.map_cons, List.map_cons,
        assocListProduct_cons, assocListProduct_cons, ← assocProduct_assoc ha.le hw hA]
      exact assocProduct_isRealRootedIn_univ ha hw hA
        (isRealRootedIn_of_splits_assocProduct_self ha hw hA (hq i) (hsq i)) (ih _ hlen l' rfl)

/-- **Finite generators** (Theorem 3 of issue #2371).  For nonzero generators `q i`, every
product `q i₁ ⋆ ⋯ ⋆ q iₘ` of generators (with repetitions, so with arbitrary exponents) is
real-rooted if and only if every square `q i ⋆ q i` and every product of distinct generators
is real-rooted. -/
theorem forall_isRealRootedIn_assocListProduct_iff (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) {ι : Type*} {q : ι → ℝ[X]} (hq : ∀ i, q i ≠ 0) :
    (∀ l : List ι, IsRealRootedIn univ (assocListProduct a w (l.map q))) ↔
      (∀ i, (assocProduct a w (q i) (q i)).Splits) ∧
        ∀ l : List ι, l.Nodup → (assocListProduct a w (l.map q)).Splits := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun l _ ↦ (h l).splits⟩,
    fun h ↦ isRealRootedIn_assocListProduct_of_squarefree ha hw hA hq h.1 h.2⟩
  have := (h [i, i]).splits
  rwa [List.map_cons, List.map_cons, List.map_nil, assocListProduct_pair] at this

/-- **Finite generators, finite index form.**  For finitely many nonzero generators, the
squarefree tests can be indexed by the finite sets of indices. -/
theorem forall_isRealRootedIn_assocListProduct_iff_finset (ha : 0 < a)
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) {ι : Type*} {q : ι → ℝ[X]} (hq : ∀ i, q i ≠ 0) :
    (∀ l : List ι, IsRealRootedIn univ (assocListProduct a w (l.map q))) ↔
      (∀ i, (assocProduct a w (q i) (q i)).Splits) ∧
        ∀ E : Finset ι, (assocListProduct a w (E.toList.map q)).Splits := by
  rw [forall_isRealRootedIn_assocListProduct_iff ha hw hA hq]
  refine and_congr_right fun _ ↦ ⟨fun h E ↦ h _ E.nodup_toList, fun h l hl ↦ ?_⟩
  classical
  rw [assocListProduct_perm ha.le hw hA ((List.toFinset_toList hl).symm.map q)]
  exact h _

/-! ### Source sets for product-power maps -/

section Source

variable {g : ℝ[X]}

private theorem assocProduct_assoc'' (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (f g h : ℝ[X]) :
    derivProduct w (assocCoeff a (w.coeff 2)) (derivProduct w (assocCoeff a (w.coeff 2)) f g) h =
      derivProduct w (assocCoeff a (w.coeff 2)) f
        (derivProduct w (assocCoeff a (w.coeff 2)) g h) :=
  assocProduct_assoc ha.le hw hA f g h

/-- `S_g` sends the square `(X - r) ^ 2` to the self-product `(g - r) ⋆ (g - r)`. -/
theorem derivProductPowMap_X_sub_C_sq (r : ℝ) :
    derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C r) ^ 2) =
      assocProduct a w (g - C r) (g - C r) := by
  have hc0 := assocCoeff_zero a (w.coeff 2)
  rw [derivProductPowMap_X_sub_C_pow hc0, derivProductPow_succ, derivProductPow_one hc0]
  rfl

private theorem sub_C_ne_zero_of_natDegree_ne_zero' (hg : g.natDegree ≠ 0) (r : ℝ) :
    g - C r ≠ 0 := by
  intro h
  apply hg
  have := congrArg natDegree h
  rwa [natDegree_sub_C, natDegree_zero] at this

/-- A polynomial with no repeated linear factor that splits has no repeated roots. -/
private theorem nodup_roots_of_not_sq_dvd {p : ℝ[X]} (hp : p ≠ 0)
    (h : ¬∃ r : ℝ, (X - C r) ^ 2 ∣ p) : p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  rw [count_roots]
  by_contra hr
  exact h ⟨r, (le_rootMultiplicity_iff hp).mp (by lia)⟩

/-- **Squarefree source tests.**  If `S_g` sends every `(X - r) ^ 2`, `r ∈ J`, and every
product `∏ r ∈ E, (X - r)`, `E ⊆ J` finite, to a real-rooted polynomial, then it sends every
polynomial rooted in `J` to a real-rooted polynomial. -/
theorem isRealRootedIn_derivProductPowMap_of_squarefree (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (hsq : ∀ r ∈ J, (derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C r) ^ 2)).Splits)
    (hsf : ∀ E : Finset ℝ, ↑E ⊆ J →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (∏ r ∈ E, (X - C r))).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  have hc0 := assocCoeff_zero a (w.coeff 2)
  have hc := assocCoeff_nonneg ha.le hA
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hdvd : ∃ r : ℝ, (X - C r) ^ 2 ∣ p
    · obtain ⟨r, p', rfl⟩ := hdvd
      obtain ⟨hr2, hp'⟩ := IsRealRootedIn.mul_iff.mp hp
      have hr : r ∈ J := hr2.mem_of_isRoot (by simp)
      have hlen : p'.natDegree < n := by
        rw [← hn, natDegree_mul hr2.ne_zero hp'.ne_zero, natDegree_pow, natDegree_X_sub_C]
        lia
      rw [derivProductPowMap_mul hc0 (assocProduct_assoc'' ha hw hA)]
      have hsq' := hsq r hr
      rw [derivProductPowMap_X_sub_C_sq] at hsq' ⊢
      exact assocProduct_isRealRootedIn_univ ha hw hA
        (isRealRootedIn_of_splits_assocProduct_self ha hw hA
          (sub_C_ne_zero_of_natDegree_ne_zero' hg r) hsq') (ih _ hlen hp' rfl)
    · have hnd := nodup_roots_of_not_sq_dvd hp.ne_zero hdvd
      have hprod : (p.roots.map fun r ↦ X - C r).prod = ∏ r ∈ p.roots.toFinset, (X - C r) := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
      have hE : ↑p.roots.toFinset ⊆ J := fun r hr ↦
        hp.mem_of_mem_roots (Multiset.mem_toFinset.mp hr)
      have hprodR : IsRealRootedIn univ (∏ r ∈ p.roots.toFinset, (X - C r)) :=
        IsRealRootedIn.prod _ fun r _ ↦ IsRealRootedIn.X_sub_C (mem_univ r)
      rw [hp.splits.eq_prod_roots, hprod, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      refine IsRealRootedIn.C_mul (leadingCoeff_ne_zero.mpr hp.ne_zero) ?_
      exact IsRealRootedIn.univ_iff.2
        ⟨(natDegree_derivProductPowMap hw hA hc0 hc hg hprodR).1, hsf _ hE⟩

/-- **Source sets** (issue #2371).  For a nonconstant `g` and any source set `J`, the map
`S_g` sends every polynomial rooted in `J` to a real-rooted polynomial if and only if it sends
every square `(X - r) ^ 2`, `r ∈ J`, and every squarefree product `∏ r ∈ E, (X - r)` over a
finite `E ⊆ J` to a real-rooted polynomial. -/
theorem forall_isRealRootedIn_derivProductPowMap_iff_squarefree (ha : 0 < a)
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) {J : Set ℝ} :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
      (∀ r ∈ J, (derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C r) ^ 2)).Splits) ∧
        ∀ E : Finset ℝ, ↑E ⊆ J →
          (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (∏ r ∈ E, (X - C r))).Splits := by
  refine ⟨fun h ↦ ⟨fun r hr ↦ (h _ ((IsRealRootedIn.X_sub_C hr).pow 2)).splits,
    fun E hE ↦ (h _ (IsRealRootedIn.prod _ fun r hr ↦ IsRealRootedIn.X_sub_C (hE hr))).splits⟩,
    fun h _ hp ↦ isRealRootedIn_derivProductPowMap_of_squarefree ha hw hA hg h.1 h.2 hp⟩

/-- **Finite source sets** (Corollary 4 of issue #2371).  Let `J` be a finite source set with
`s` elements and `g` nonconstant.  The following are equivalent:
1. `S_g` sends every polynomial rooted in `J` to a real-rooted polynomial;
2. it does so for every such polynomial of degree at most `max s 2`;
3. it sends every square `(X - r) ^ 2`, `r ∈ J`, and every product `∏ r ∈ E, (X - r)` over a
   nonempty `E ⊆ J` to a real-rooted polynomial. -/
theorem derivProductPowMap_finset_tfae (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (J : Finset ℝ) :
    List.TFAE
      [∀ p : ℝ[X], IsRealRootedIn ↑J p →
        IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p),
      ∀ p : ℝ[X], IsRealRootedIn ↑J p → p.natDegree ≤ max J.card 2 →
        IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p),
      (∀ r ∈ J, (derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C r) ^ 2)).Splits) ∧
        ∀ E ⊆ J, E.Nonempty →
          (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (∏ r ∈ E, (X - C r))).Splits] := by
  tfae_have 1 → 2 := fun h p hp _ ↦ h p hp
  tfae_have 2 → 3 := fun h ↦ by
    refine ⟨fun r hr ↦ (h _ ((IsRealRootedIn.X_sub_C hr).pow 2) ?_).splits,
      fun E hE _ ↦ (h _ (IsRealRootedIn.prod _ fun r hr ↦ IsRealRootedIn.X_sub_C (hE hr))
        ?_).splits⟩
    · rw [natDegree_pow, natDegree_X_sub_C]
      lia
    · rw [natDegree_prod _ _ fun r _ ↦ X_sub_C_ne_zero r]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hE).trans (le_max_left _ _)
  tfae_have 3 → 1 := fun h ↦ by
    refine (forall_isRealRootedIn_derivProductPowMap_iff_squarefree ha hw hA hg).2
      ⟨fun r hr ↦ h.1 r hr, fun E hE ↦ ?_⟩
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp [derivProductPowMap_one]
    · exact h.2 E (by exact_mod_cast hE) hne
  tfae_finish

/-- The images in the finite source test have degree at most `deg g * max s 2`. -/
theorem natDegree_derivProductPowMap_le_of_finset (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (ha : 0 < a) (hg : g.natDegree ≠ 0) {J : Finset ℝ} {p : ℝ[X]} (hp : IsRealRootedIn ↑J p)
    (hdeg : p.natDegree ≤ max J.card 2) :
    (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).natDegree ≤
      g.natDegree * max J.card 2 := by
  rw [(natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA)
    hg hp).2, mul_comm]
  exact Nat.mul_le_mul_left _ hdeg

/-! ### The Hermite locus of the singleton test -/

/-- The self-product of a level expands as `(g - r) ⋆ (g - r) = g ⋆ g - 2 r g + r ^ 2`. -/
theorem assocProduct_sub_C_self (r : ℝ) :
    assocProduct a w (g - C r) (g - C r) = assocProduct a w g g - 2 * C r * g + C r ^ 2 := by
  have hl (f : ℝ[X]) : assocProduct a w (C r) f = C r * f := by
    rw [assocProduct, derivProduct_C_left, assocCoeff_zero, one_mul]
  have hr (f : ℝ[X]) : assocProduct a w f (C r) = C r * f := by
    rw [assocProduct_comm, hl]
  have hsubR (f f₁ f₂ : ℝ[X]) :
      assocProduct a w f (f₁ - f₂) = assocProduct a w f f₁ - assocProduct a w f f₂ :=
    map_sub (derivProductLinearMap w (assocCoeff a (w.coeff 2)) f) f₁ f₂
  have hsubL (f₁ f₂ f : ℝ[X]) :
      assocProduct a w (f₁ - f₂) f = assocProduct a w f₁ f - assocProduct a w f₂ f := by
    rw [assocProduct_comm, hsubR, assocProduct_comm a w f f₁, assocProduct_comm a w f f₂]
  simp only [hsubL, hsubR, hl, hr]
  ring

/-- A nonzero polynomial splits if and only if the Hermite matrix of its monic normalization is
positive semidefinite. -/
private theorem splits_iff_hermiteMatrix_normalize {p : ℝ[X]} {b : ℝ} (hp : p ≠ 0)
    (hb : p.leadingCoeff = b) : p.Splits ↔ (hermiteMatrix (C b⁻¹ * p)).PosSemidef := by
  subst hb
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← splits_iff_hermiteMatrix_posSemidef
    (monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl))]
  refine ⟨fun h ↦ h.C_mul _, fun h ↦ ?_⟩
  simpa [← mul_assoc, ← C_mul, hl] using h.C_mul p.leadingCoeff

/-- **Hermite locus of the singleton test** (issue #2371).  For nonconstant `g`, the map `S_g`
sends every polynomial rooted in `{r}` to a real-rooted polynomial if and only if the Hermite
matrices of `(g - r) / lc g` and of `(g ⋆ g - 2 r g + r ^ 2) / lc (g ⋆ g)` are positive
semidefinite.  Both normalizing constants are independent of `r` (the coefficients of the two
normalized polynomials are therefore polynomial in `r`; that their Newton sums are polynomial
in `r` is not formalized here). -/
theorem forall_isRealRootedIn_singleton_iff_hermite (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (r : ℝ) :
    (∀ p : ℝ[X], IsRealRootedIn {r} p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
      (hermiteMatrix (C g.leadingCoeff⁻¹ * (g - C r))).PosSemidef ∧
        (hermiteMatrix (C (assocProduct a w g g).leadingCoeff⁻¹ *
          (assocProduct a w g g - 2 * C r * g + C r ^ 2))).PosSemidef := by
  have hc0 := assocCoeff_zero a (w.coeff 2)
  have hc := assocCoeff_nonneg ha.le hA
  have hgr := sub_C_ne_zero_of_natDegree_ne_zero' hg r
  have hg0 : g ≠ 0 := fun h ↦ hg (by simp [h])
  have hlc : (g - C r).leadingCoeff = g.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt
      (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hg)))
  have hK : (assocProduct a w (g - C r) (g - C r)).leadingCoeff =
      (assocProduct a w g g).leadingCoeff := by
    rw [assocProduct, assocProduct, leadingCoeff_derivProduct hw hA hc0 hc hgr hgr,
      leadingCoeff_derivProduct hw hA hc0 hc hg0 hg0, hlc, natDegree_sub_C]
  rw [forall_isRealRootedIn_derivProductPowMap_singleton_iff ha hw hA hgr,
    ← assocProduct_sub_C_self]
  exact and_congr (splits_iff_hermiteMatrix_normalize hgr hlc)
    (splits_iff_hermiteMatrix_normalize
      (derivProduct_ne_zero hw hA hc0 hc hgr hgr) hK)

end Source

end RealRooted
