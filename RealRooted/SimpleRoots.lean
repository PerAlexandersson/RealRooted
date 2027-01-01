module

public import RealRooted.Basic
public import RealRooted.Basic.ProperPosition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import RealRooted.Basic.PolynomialFacts
import RealRooted.Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Simple real roots

The elementary root-multiplicity interface for a real polynomial with no
repeated real roots, and the implicit-function branch through a simple root of a
one-parameter polynomial family (`exists_hasDerivAt_isRoot_of_contDiffAt`, with the affine
pencil case `exists_hasDerivAt_isRoot_add_C_mul`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

variable {p : ℝ[X]}

/-- A polynomial has simple roots if every real root has multiplicity `1`. -/
def HasSimpleRoots (p : ℝ[X]) : Prop :=
  ∀ r : ℝ, p.IsRoot r → p.rootMultiplicity r = 1

/-- A polynomial has simple roots away from one exceptional point. -/
def HasSimpleRootsExcept (p : ℝ[X]) (a : ℝ) : Prop :=
  ∀ r : ℝ, r ≠ a → p.IsRoot r → p.rootMultiplicity r = 1

@[simp] lemma not_hasSimpleRoots_zero : ¬ HasSimpleRoots 0 := by
  simp [HasSimpleRoots]

@[grind <=]
lemma HasSimpleRoots.ne_zero (hp : HasSimpleRoots p) : p ≠ 0 := by
  rintro rfl
  simp at hp

/-- A nonzero split polynomial with simple real roots. -/
def IsSimpleRealRooted (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.Splits ∧ HasSimpleRoots p

/-- Simplicity already supplies the nonzero part of simple real-rootedness. -/
theorem isSimpleRealRooted_iff_splits_and_hasSimpleRoots {p : ℝ[X]} :
    IsSimpleRealRooted p ↔ p.Splits ∧ HasSimpleRoots p :=
  ⟨fun h => h.2, fun h => ⟨h.2.ne_zero, h⟩⟩

/-- A strictly interlacing pair with no common real root has simple real roots in
both entries. -/
theorem StrictInterl.hasSimpleRoots_of_no_common_root
    {f g : ℝ[X]} (hstrictInterl : StrictInterl f g)
    (hno : ∀ r : ℝ, ¬ (f.IsRoot r ∧ g.IsRoot r)) :
    HasSimpleRoots f ∧ HasSimpleRoots g := by
  refine ⟨fun r hroot ↦ ?_, fun r hroot ↦ ?_⟩
  · have := (hstrictInterl.rootMultiplicity_bounds r).1
    have := (Polynomial.rootMultiplicity_pos hstrictInterl.1.1).mpr hroot
    have : g.rootMultiplicity r = 0 := rootMultiplicity_eq_zero fun hr ↦ hno r ⟨hroot, hr⟩
    lia
  · have := (hstrictInterl.rootMultiplicity_bounds r).2
    have := (Polynomial.rootMultiplicity_pos hstrictInterl.2.1.1).mpr hroot
    have : f.rootMultiplicity r = 0 := rootMultiplicity_eq_zero fun hr ↦ hno r ⟨hr, hroot⟩
    lia

/-- A coprime strictly interlacing pair has simple real roots in both entries. -/
theorem StrictInterl.hasSimpleRoots_of_isCoprime {f g : ℝ[X]} (hstrictInterl : StrictInterl f g)
    (hcop : IsCoprime f g) :
    HasSimpleRoots f ∧ HasSimpleRoots g :=
  hstrictInterl.hasSimpleRoots_of_no_common_root fun _ hr ↦
    hcop.not_isRoot_right hr.1 hr.2

lemma HasSimpleRoots.hasSimpleRootsExcept (hp : HasSimpleRoots p) (a : ℝ) :
    HasSimpleRootsExcept p a :=
  fun r _ hr => hp r hr

/-- A polynomial with simple roots away from one exceptional point is nonzero. -/
lemma HasSimpleRootsExcept.ne_zero {a : ℝ} {p : ℝ[X]}
    (hp : HasSimpleRootsExcept p a) :
    p ≠ 0 := by
  intro hp0
  have hmult := hp (a + 1) (by linarith)
    (by simp [hp0, Polynomial.IsRoot.def])
  simp [hp0] at hmult

/-- At a simple real root, the derivative does not vanish. -/
lemma HasSimpleRoots.eval_derivative_ne_zero
    (hsimple : HasSimpleRoots p) {r : ℝ} (hr : p.IsRoot r) :
    p.derivative.eval r ≠ 0 := by
  intro hder0
  have hder_root : p.derivative.IsRoot r := by simp_all
  have hmult : 1 < p.rootMultiplicity r :=
    (one_lt_rootMultiplicity_iff_isRoot hsimple.ne_zero).2 ⟨hr, hder_root⟩
  rw [hsimple r hr] at hmult
  lia

/-- A polynomial with simple real roots has no duplicate entries in its root
multiset. -/
lemma HasSimpleRoots.roots_nodup (hsimple : HasSimpleRoots p) :
    p.roots.Nodup := by
  refine Multiset.nodup_iff_count_le_one.mpr ?_
  intro r
  rw [count_roots (a := r) p]
  by_cases hr : p.IsRoot r
  · simp [hsimple r hr]
  · have hmult0 : p.rootMultiplicity r = 0 := by simp_all
    lia

/-- Simple roots are preserved by an invertible real affine substitution. -/
theorem HasSimpleRoots.comp_C_mul_X_add_C (hsimple : HasSimpleRoots p)
    {a b : ℝ} (ha : a ≠ 0) :
    HasSimpleRoots (p.comp (C a * X + C b)) := by
  intro r hr
  rw [Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _
    (isUnit_iff_ne_zero.mpr ha)]
  apply hsimple
  rw [Polynomial.IsRoot.def] at hr ⊢
  simpa using hr

/-- Multiplying by a nonzero scalar preserves simple real roots. -/
theorem HasSimpleRoots.C_mul {p : ℝ[X]} {c : ℝ}
    (hp : HasSimpleRoots p) (hc : c ≠ 0) :
    HasSimpleRoots (C c * p) := by
  intro x hx
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hcp_ne : C c * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hp_ne
  rw [Polynomial.rootMultiplicity_mul hcp_ne, Polynomial.rootMultiplicity_C]
  have hroot_p : p.IsRoot x := by simpa [Polynomial.IsRoot.def, eval_mul, eval_C, hc] using hx
  rw [hp x hroot_p]

/-- A nonzero polynomial with a duplicate-free root multiset has simple real
roots. -/
lemma HasSimpleRoots.of_roots_nodup {p : ℝ[X]}
    (hp : p ≠ 0) (hnd : p.roots.Nodup) :
    HasSimpleRoots p := by
  intro r hr
  have hpos : 0 < p.rootMultiplicity r := (rootMultiplicity_pos hp).2 hr
  have hle : p.rootMultiplicity r ≤ 1 := by
    rw [← count_roots]
    exact Multiset.nodup_iff_count_le_one.mp hnd r
  lia

/-- Every nonzero polynomial of degree at most one has only simple roots. -/
theorem hasSimpleRoots_of_natDegree_le_one {p : ℝ[X]}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ 1) :
    HasSimpleRoots p := by
  intro r hr
  have hpos : 0 < p.rootMultiplicity r :=
    (rootMultiplicity_pos hp).mpr hr
  have hle : p.rootMultiplicity r ≤ p.natDegree :=
    Polynomial.rootMultiplicity_le_natDegree p r
  lia

/-- Multiplying by `X` preserves simple real roots when zero was not already a
root. -/
lemma HasSimpleRoots.X_mul (hsimple : HasSimpleRoots p)
    (hzero : ¬ p.IsRoot 0) :
    HasSimpleRoots (X * p) := by
  have hXp : X * p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hsimple.ne_zero
  apply HasSimpleRoots.of_roots_nodup hXp
  rw [Polynomial.roots_mul hXp, Polynomial.roots_X]
  refine Multiset.nodup_add.mpr ⟨by simp, hsimple.roots_nodup, ?_⟩
  rw [Multiset.singleton_disjoint]
  exact fun hzeroRoot => hzero ((Polynomial.mem_roots hsimple.ne_zero).mp hzeroRoot)

/-- At a simple real root the root multiset carries exactly one copy. -/
lemma HasSimpleRoots.roots_count_eq_one (hsimple : HasSimpleRoots p)
    {c : ℝ} (hc : p.IsRoot c) :
    p.roots.count c = 1 := by
  rw [count_roots (a := c) p]
  exact hsimple c hc

/-- The sorted root list of a polynomial with simple real roots is strictly
sorted. -/
lemma HasSimpleRoots.roots_sort_sortedLT (hsimple : HasSimpleRoots p) :
    (p.roots.sort (· ≤ ·)).SortedLT := by
  have hsorted : (p.roots.sort (· ≤ ·)).SortedLE := by
    simpa using (Multiset.pairwise_sort (s := p.roots) (r := (· ≤ ·))).sortedLE
  have hnodup : (p.roots.sort (· ≤ ·)).Nodup := by
    apply Multiset.coe_nodup.mp
    simpa using hsimple.roots_nodup
  exact hsorted.sortedLT_of_nodup hnodup

section ImplicitRoot

open scoped ContDiff Topology

/-- **Implicit root branch.**  Let `p : ℝ → ℝ[X]` be a family whose joint evaluation
`(b, x) ↦ (p b).eval x` is `C¹` at `(a, r)`, and let `τ` be the parameter derivative of
`b ↦ (p b).eval r` at `a`.  A simple root `r` of `p a` continues to a differentiable root
branch `ρ` of `p b` near `a`, with `ρ a = r` and velocity `-τ / (p a)'(r)`. -/
theorem exists_hasDerivAt_isRoot_of_contDiffAt {p : ℝ → ℝ[X]} {a r τ : ℝ}
    (hF : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => (p z.1).eval z.2) (a, r))
    (hτ : HasDerivAt (fun b => (p b).eval r) τ a) (hr : (p a).IsRoot r)
    (hregular : (p a).derivative.eval r ≠ 0) :
    ∃ ρ : ℝ → ℝ, HasDerivAt ρ (-τ / (p a).derivative.eval r) a ∧ ρ a = r ∧
      ∀ᶠ b in 𝓝 a, (p b).IsRoot (ρ b) := by
  have hfull := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hA : fderiv ℝ (fun z : ℝ × ℝ => (p z.1).eval z.2) (a, r) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ ((p a).derivative.eval r) :=
    (hfull.comp r (hasFDerivAt_prodMk_right a r)).unique ((p a).hasFDerivAt r)
  have hB : fderiv ℝ (fun z : ℝ × ℝ => (p z.1).eval z.2) (a, r) ∘L
      ContinuousLinearMap.inl ℝ ℝ ℝ = ContinuousLinearMap.toSpanSingleton ℝ τ :=
    (hfull.comp a (hasFDerivAt_prodMk_left a r)).unique (by exact hτ.hasFDerivAt)
  have hAinv : (fderiv ℝ (fun z : ℝ × ℝ => (p z.1).eval z.2) (a, r) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hA]
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hregular), ?_⟩
    ext
    simp [mul_comm]
  refine ⟨hF.implicitFunction one_ne_zero hAinv, ?_,
    hF.implicitFunction_apply_self one_ne_zero hAinv, ?_⟩
  · convert (hF.hasStrictFDerivAt_implicitFunction one_ne_zero hAinv).hasFDerivAt.hasDerivAt
      using 1
    rw [neg_apply, ContinuousLinearMap.comp_apply, hB, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, neg_div, neg_inj, eq_comm, hAinv.inverse_apply_eq, hA]
    simp [hregular]
  · filter_upwards [hF.eventually_apply_implicitFunction one_ne_zero hAinv] with b hb
    exact hb.trans hr

/-- **Implicit root of an affine pencil.**  A simple root `r` of `P` continues to a
differentiable root branch `ρ` of `P + C s * Q` near `s = 0`, with `ρ 0 = r` and velocity
`-Q(r) / P'(r)`. -/
theorem exists_hasDerivAt_isRoot_add_C_mul {P Q : ℝ[X]} {r : ℝ}
    (hroot : P.IsRoot r) (hregular : P.derivative.eval r ≠ 0) :
    ∃ ρ : ℝ → ℝ, HasDerivAt ρ (-Q.eval r / P.derivative.eval r) 0 ∧ ρ 0 = r ∧
      ∀ᶠ s in 𝓝 0, (P + C s * Q).IsRoot (ρ s) := by
  have hF : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => (P + C z.1 * Q).eval z.2) (0, r) := by
    simp only [eval_add, eval_mul, eval_C]
    exact (((Polynomial.contDiff_aeval P 1).comp contDiff_snd).add
      (contDiff_fst.mul ((Polynomial.contDiff_aeval Q 1).comp contDiff_snd))).contDiffAt
  have hτ : HasDerivAt (fun s => (P + C s * Q).eval r) (Q.eval r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Q.eval r)).const_add (P.eval r)
  simpa using exists_hasDerivAt_isRoot_of_contDiffAt (p := fun s => P + C s * Q) hF hτ
    (by simpa using hroot) (by simpa using hregular)

end ImplicitRoot

end RealRooted
