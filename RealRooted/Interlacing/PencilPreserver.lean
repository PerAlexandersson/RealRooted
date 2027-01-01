module

import RealRooted.OperatorPreservesInterlacing
import RealRooted.Interlacing.NegativeRoots
import RealRooted.LiuOppositeSigns.RootDeletion
public import RealRooted.SimpleRoots
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.Polynomial.Degree.Operations
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic

/-!
# Linear maps preserving interlacing of negative-rooted pairs

`IsNegativeSimple p`: `p` has positive leading coefficient and simple, strictly negative roots;
equivalently `IsRealRootedIn (Set.Iio 0) p` with simple roots and positive leading coefficient
(`isNegativeSimple_iff_isRealRootedIn`).
A linear map `T : ℝ[X] →ₗ[ℝ] ℝ[X]` that
* maps negative-simple polynomials to negative-simple polynomials of one higher degree
  (`MapsNegativeSimpleBySucc`), and
* maps every `(X − ρ) q` with `q` negative-simple to a polynomial with simple real roots
  (`MapsAffineNegativeSimple`)
preserves strict interlacing without common roots of negative-simple pairs `f ≪ g`
(`strictInterl_map_of_negative_simple_pencil`).  The proof runs through the Obreschkoff pencil:
every member `α f + β g` is a multiple of a negative-simple `q` or of `(X − ρ) q`
(`hasNegativeSimplePencilShapes_of_strictInterl`), so `T` keeps the whole pencil real-rooted.
The no-common-root hypothesis is needed: the repository's `StrictInterl` allows common roots, and
then pencil members can have double roots.  `strictInterl_iterate_of_negative_simple` iterates
the statement along `P (n+1) = T (P n)`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A positive-leading polynomial with pairwise simple, strictly negative roots. -/
def IsNegativeSimple (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.Splits ∧ HasSimpleRoots p ∧ HasPosLeadingCoeff p ∧
    ∀ r ∈ p.roots, r < 0

/-- Negative-simplicity in terms of root location: rooted in `(-∞, 0)`, with simple roots and a
positive leading coefficient. -/
theorem isNegativeSimple_iff_isRealRootedIn {p : ℝ[X]} :
    IsNegativeSimple p ↔
      IsRealRootedIn (Set.Iio 0) p ∧ HasSimpleRoots p ∧ HasPosLeadingCoeff p :=
  ⟨fun ⟨h0, hs, hsimple, hpos, hneg⟩ => ⟨⟨h0, hs, hneg⟩, hsimple, hpos⟩,
    fun ⟨⟨h0, hs, hneg⟩, hsimple, hpos⟩ => ⟨h0, hs, hsimple, hpos, hneg⟩⟩

/-- H1: `T` raises every negative-simple input by one degree. -/
def MapsNegativeSimpleBySucc (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ ⦃q : ℝ[X]⦄, IsNegativeSimple q →
    IsNegativeSimple (T q) ∧ (T q).natDegree = q.natDegree + 1

/-- H2: `T` sends every affine negative-simple input to a simple split polynomial. -/
def MapsAffineNegativeSimple (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ ⦃q : ℝ[X]⦄ (ρ : ℝ), IsNegativeSimple q →
    IsSimpleRealRooted (T ((X - C ρ) * q))

/-- The root-shape assertion needed to apply H1 or H2 to a pencil member.

The assertion is independent of `T`: each nonzero split member is either a
nonzero scalar multiple of a negative-simple polynomial or has one affine
factor followed by a negative-simple polynomial. -/
def HasNegativeSimplePencilShapes (f g : ℝ[X]) : Prop :=
  ∀ α β : ℝ,
    (C α * f + C β * g ≠ 0 ∧ (C α * f + C β * g).Splits) →
      ∃ (c : ℝ) (q : ℝ[X]), c ≠ 0 ∧ IsNegativeSimple q ∧
        (C α * f + C β * g = C c * q ∨
          ∃ ρ : ℝ, C α * f + C β * g = C c * ((X - C ρ) * q))

private lemma map_C_mul {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {c : ℝ} {p : ℝ[X]} :
    T (C c * p) = C c * T p := by
  simpa only [Polynomial.smul_eq_C_mul] using T.map_smul c p

/-- Deleting a simple root prevents that root from remaining in the cofactor. -/
private lemma not_isRoot_deleteRootFactor_of_hasSimpleRoots
    {p : ℝ[X]} {r : ℝ} (hp_simple : HasSimpleRoots p) (hr : p.IsRoot r) :
    ¬ (LiuOppositeSigns.deleteRootFactor p r).IsRoot r := by
  intro hqr
  rw [Polynomial.IsRoot.def] at hqr
  have hfactor := LiuOppositeSigns.factor_deleteRootFactor_of_isRoot hr
  have hder : p.derivative.eval r = 0 := by
    rw [← hfactor]
    simp [Polynomial.derivative_mul, hqr]
  exact hp_simple.eval_derivative_ne_zero hr hder

/-- Deleting one root from a positive-leading simple split polynomial preserves
negative-simplicity when every remaining root is negative. -/
private theorem deleteRootFactor_isNegativeSimple_of_roots_neg
    {p : ℝ[X]} {r : ℝ} (hp_ne : p ≠ 0) (hp_splits : p.Splits)
    (hp_simple : HasSimpleRoots p) (hp_pos : HasPosLeadingCoeff p)
    (hr : p.IsRoot r)
    (hneg : ∀ s ∈ (LiuOppositeSigns.deleteRootFactor p r).roots, s < 0) :
    IsNegativeSimple (LiuOppositeSigns.deleteRootFactor p r) := by
  let q := LiuOppositeSigns.deleteRootFactor p r
  have hq := LiuOppositeSigns.deleteRootFactor_ne_zero_and_splits_of_isRoot
    hp_ne hp_splits hr
  have hfactor : (X - C r) * q = p :=
    LiuOppositeSigns.factor_deleteRootFactor_of_isRoot hr
  have hq_not_root : ¬ q.IsRoot r :=
    not_isRoot_deleteRootFactor_of_hasSimpleRoots hp_simple hr
  refine ⟨hq.1, hq.2, fun s hs => ?_, ?_, hneg⟩
  · have hs_p : p.IsRoot s := hfactor ▸ hs.dvd (dvd_mul_left q _)
    have hs_ne : s ≠ r := fun hEq => hq_not_root (hEq ▸ hs)
    have hmult := hp_simple s hs_p
    rw [← hfactor, Polynomial.rootMultiplicity_mul
      (by simpa [hfactor] using hp_ne), Polynomial.rootMultiplicity_X_sub_C] at hmult
    simpa [hs_ne] using hmult
  · simpa only [q, HasPosLeadingCoeff,
      LiuOppositeSigns.leadingCoeff_deleteRootFactor_of_isRoot hp_ne hr] using hp_pos

private theorem negativeSimple_shape_of_strictInterl
    {f p : ℝ[X]} (hf : IsNegativeSimple f)
    (hp_ne : p ≠ 0) (hp_splits : p.Splits)
    (hp_simple : HasSimpleRoots p) (hp_pos : HasPosLeadingCoeff p)
    (hfp : StrictInterl f p)
    (hdeg : p.natDegree = f.natDegree + 1) :
    ∃ (c : ℝ) (q : ℝ[X]), c ≠ 0 ∧ IsNegativeSimple q ∧
      (p = C c * q ∨ ∃ ρ : ℝ, p = C c * ((X - C ρ) * q)) := by
  obtain ⟨_, _, _, rs, ss, _, _, hrs, hss, hint⟩ := hfp.toInterlaces hdeg.symm
  have hne : rs ≠ [] := by
    have := hp_splits.length_eq_natDegree_of_coe_eq_roots hrs
    rintro rfl
    simp [hdeg] at this
  let ρ := rs.getLast hne
  have hρ : p.IsRoot ρ := by
    rw [← mem_roots hp_ne, ← hrs]
    exact Multiset.mem_coe.mpr (List.getLast_mem hne)
  let q := LiuOppositeSigns.deleteRootFactor p ρ
  have hq : q.roots = ↑rs.dropLast := by
    apply add_left_cancel (a := ({ρ} : Multiset ℝ))
    rw [← LiuOppositeSigns.roots_eq_singleton_add_roots_deleteRootFactor_of_isRoot hp_ne hρ,
      ← hrs, add_comm]
    exact congrArg (fun l : List ℝ => (l : Multiset ℝ)) (List.dropLast_append_getLast hne).symm
  refine ⟨1, q, one_ne_zero, ?_, Or.inr ⟨ρ, ?_⟩⟩
  · apply deleteRootFactor_isNegativeSimple_of_roots_neg hp_ne hp_splits hp_simple hp_pos hρ
    intro s hs
    have hneg : ∀ t ∈ ss, t < 0 := by
      intro t ht
      apply hf.2.2.2.2
      rwa [← hss, Multiset.mem_coe]
    exact listInterlaces_dropLast_lt_zero_of_forall_lt_zero hint hneg s
      (Multiset.mem_coe.mp (hq ▸ hs))
  · rw [map_one, one_mul, LiuOppositeSigns.factor_deleteRootFactor_of_isRoot hρ]

/-- Every nonzero split member of a strictly-root-disjoint negative pencil has
the required negative-simple root shape. -/
theorem hasNegativeSimplePencilShapes_of_strictInterl
    {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hdeg : g.natDegree = f.natDegree + 1)
    (hcop : ∀ r, ¬ (f.IsRoot r ∧ g.IsRoot r))
    (hf : IsNegativeSimple f) (hg : IsNegativeSimple g) :
    HasNegativeSimplePencilShapes f g := by
  have hall := allComboRealRooted_of_strictInterl hfg
  intro α β hp
  by_cases hβ : β = 0
  · exact ⟨α, f, fun hα => by simp [hα, hβ] at hp, hf, .inl (by simp [hβ])⟩
  set P₀ := C (β⁻¹ * α) * f + g with hP₀
  have hP : C α * f + C β * g = C β * P₀ := by
    rw [hP₀, mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel_left₀ hβ]
  have hlt : (C (β⁻¹ * α) * f).natDegree < g.natDegree :=
    (natDegree_C_mul_le _ f).trans_lt (by lia)
  have hdeg₀ : P₀.natDegree = f.natDegree + 1 := by
    rw [hP₀, natDegree_add_eq_right_of_natDegree_lt hlt, hdeg]
  have hP₀ne : P₀ ≠ 0 := fun h => hp.1 (by rw [hP, h, mul_zero])
  have hsplit : P₀.Splits := by simpa [hP₀] using hall (β⁻¹ * α) 1
  have hstr : StrictInterl f P₀ := .forward_of_orientation_of_succDegree hdeg₀ <|
    strictInterl_of_allComboRealRooted hf.1 hf.2.1 hP₀ne hsplit
      (hall.linear_recombination (a := 1) (b := 0) (c := β⁻¹ * α) (d := 1) (by simp)
        (by simp [hP₀])) (.inl hdeg₀.symm)
  have hno (r : ℝ) (hr : f.IsRoot r ∧ P₀.IsRoot r) : False :=
    hcop r ⟨hr.1, by simpa [hP₀, hr.1.eq_zero] using hr.2⟩
  obtain ⟨c, q, hc, hq, hform⟩ := negativeSimple_shape_of_strictInterl hf hP₀ne hsplit
    (hstr.hasSimpleRoots_of_no_common_root hno).2 (by
      rw [HasPosLeadingCoeff, hP₀, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)]
      exact hg.2.2.2.1) hstr hdeg₀
  refine ⟨β * c, q, mul_ne_zero hβ hc, hq, ?_⟩
  simp only [hP, C_mul, mul_assoc]
  exact hform.imp (congrArg _) fun ⟨ρ, h⟩ => ⟨ρ, congrArg _ h⟩


/-- A linear map satisfying H1--H2 preserves the oriented successor-degree
interlacing relation and root-disjointness of a negative-simple pencil. -/
theorem strictInterl_map_of_negative_simple_pencil
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {f g : ℝ[X]}
    (hfg : StrictInterl f g)
    (hdeg : g.natDegree = f.natDegree + 1)
    (hcop : ∀ r, ¬ (f.IsRoot r ∧ g.IsRoot r))
    (hf : IsNegativeSimple f) (hg : IsNegativeSimple g)
    (hT₁ : MapsNegativeSimpleBySucc T)
    (hT₂ : MapsAffineNegativeSimple T)
    : StrictInterl (T f) (T g) ∧
      ∀ r, ¬ ((T f).IsRoot r ∧ (T g).IsRoot r) := by
  have hshape := hasNegativeSimplePencilShapes_of_strictInterl hfg hdeg hcop hf hg
  have hall := allComboRealRooted_of_strictInterl hfg
  have hmap (α β : ℝ) (hne : C α * f + C β * g ≠ 0) :
      IsSimpleRealRooted (T (C α * f + C β * g)) := by
    obtain ⟨c, q, hc, hq, hform⟩ := hshape α β ⟨hne, hall α β⟩
    have scale {p : ℝ[X]} (hp : IsSimpleRealRooted p) : IsSimpleRealRooted (C c * p) :=
      ⟨mul_ne_zero (C_ne_zero.mpr hc) hp.1, hp.2.1.C_mul c, hp.2.2.C_mul hc⟩
    rcases hform with h | ⟨ρ, h⟩
    · rw [h, map_C_mul]
      have hTq := (hT₁ hq).1
      exact scale ⟨hTq.1, hTq.2.1, hTq.2.2.1⟩
    · rw [h, map_C_mul]
      exact scale (hT₂ ρ hq)
  have hTf := hT₁ hf
  have hTg := hT₁ hg
  constructor
  · have hallT : AllComboRealRooted (T f) (T g) :=
      allComboRealRooted_map_of_pencil hall fun α β hp => Or.inr (hmap α β hp.1).2.1
    have hd : (T f).natDegree + 1 = (T g).natDegree := by rw [hTf.2, hTg.2, hdeg]
    exact StrictInterl.forward_of_orientation_of_succDegree hd.symm
      (strictInterl_of_allComboRealRooted hTf.1.1 hTf.1.2.1 hTg.1.1 hTg.1.2.1 hallT (Or.inl hd))
  · rintro s ⟨hsf, hsg⟩
    have hder := hTf.1.2.2.1.eval_derivative_ne_zero hsf
    let t := -(T g).derivative.eval s / (T f).derivative.eval s
    have hlt : (C t * f).natDegree < g.natDegree := (natDegree_C_mul_le t f).trans_lt (by lia)
    have hne : C t * f + g ≠ 0 :=
      ne_zero_of_natDegree_gt (hlt.trans_eq (natDegree_add_eq_right_of_natDegree_lt hlt).symm)
    have hs : HasSimpleRoots (C t * T f + T g) := by
      simpa [map_C_mul] using (hmap t 1 (by simpa using hne)).2.2
    apply hs.eval_derivative_ne_zero (r := s)
    · simp only [Polynomial.IsRoot.def] at hsf hsg ⊢
      simp [hsf, hsg]
    · simp only [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, t,
        div_mul_cancel₀ _ hder, neg_add_cancel]

/-- The strict-interlacing and root-disjointness conclusions iterate along an
operator recurrence, starting from two negative-simple consecutive terms. -/
theorem strictInterl_iterate_of_negative_simple
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {P : ℕ → ℝ[X]}
    (hrec : ∀ n, P (n + 1) = T (P n))
    (hP0 : IsNegativeSimple (P 0))
    (hP1 : IsNegativeSimple (P 1))
    (hbase : StrictInterl (P 0) (P 1))
    (hbase_cop : ∀ r, ¬ ((P 0).IsRoot r ∧ (P 1).IsRoot r))
    (hT₁ : MapsNegativeSimpleBySucc T)
    (hT₂ : MapsAffineNegativeSimple T) :
    ∀ n, StrictInterl (P n) (P (n + 1)) ∧
      ∀ r, ¬ ((P n).IsRoot r ∧ (P (n + 1)).IsRoot r) := by
  have hmain : ∀ n, IsNegativeSimple (P n) ∧ IsNegativeSimple (P (n + 1)) ∧
      StrictInterl (P n) (P (n + 1)) ∧ ∀ r, ¬ ((P n).IsRoot r ∧ (P (n + 1)).IsRoot r) := by
    intro n
    induction n with
    | zero => exact ⟨hP0, hP1, hbase, hbase_cop⟩
    | succ n ih =>
      refine ⟨ih.2.1, by simpa [hrec (n + 1)] using (hT₁ ih.2.1).1, ?_⟩
      simpa [hrec n, hrec (n + 1)] using strictInterl_map_of_negative_simple_pencil ih.2.2.1
        (by simpa [hrec n] using (hT₁ ih.1).2) ih.2.2.2 ih.1 ih.2.1 hT₁ hT₂
  exact fun n => (hmain n).2.2

/-- Multiplication by `X + 1` does not satisfy H1: it creates a double root. -/
example :
    ¬ MapsNegativeSimpleBySucc (LinearMap.mulLeft ℝ (X + C (1 : ℝ))) := by
  intro hT
  have hq : IsNegativeSimple (X + C (1 : ℝ)) := by
    refine ⟨X_add_C_ne_zero 1, ?_, ?_, hasPosLeadingCoeff_X_add_C 1, ?_⟩
    · simpa [sub_eq_add_neg] using (isRealRooted_X_sub_C (-1 : ℝ)).2
    · exact hasSimpleRoots_of_natDegree_le_one (X_add_C_ne_zero 1) (by simp)
    · intro r hr
      rw [roots_X_add_C] at hr
      have hroot : r = -1 := by simpa using hr
      rw [hroot]
      norm_num
  have hsimple := (hT hq).1.2.2.1
  change HasSimpleRoots ((X + C 1) * (X + C 1)) at hsimple
  have hroot : ((X + C 1) * (X + C 1) : ℝ[X]).IsRoot (-1) := by simp [Polynomial.IsRoot.def]
  have hder : ((X + C 1) * (X + C 1) : ℝ[X]).derivative.eval (-1) = 0 := by
    simp [Polynomial.derivative_mul]
  exact hsimple.eval_derivative_ne_zero hroot hder

end RealRooted
