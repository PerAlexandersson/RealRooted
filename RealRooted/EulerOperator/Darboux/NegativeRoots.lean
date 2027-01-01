module

public import RealRooted.EulerOperator.Darboux.Basic
import RealRooted.MaWang.DerivativeStep
public import RealRooted.SimpleRoots
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
import RealRooted.Linear
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Darboux operators on polynomials with simple negative roots

For `a > 0` the Darboux operator `D_{a,-b}(f) = x (1 - x) f' + (a + b x) f` raises the degree of
a polynomial of degree `d < b` with simple negative roots and nonnegative coefficients by one,
keeps all of these properties, and strictly interlaces with its input.  This is the common
first-order step behind the Jacobi–Stirling insertions (Ma–Wang, Lemma 2) and the multiset
Eulerian–Narayana factorization (Zhang–Zhao, Lemma 2.8).  The unit-interval counterpart is
`RealRooted.EulerOperator.Darboux.Interlacing`.

The invariant `SimpleNegRooted f d` is equivalent to `IsRealRootedIn (Set.Iio 0) f` together with
simple roots, a positive leading coefficient and degree `d`
(`simpleNegRooted_iff_isRealRootedIn`).  The first-order steps `u f + v f'` with `v < 0` at the
roots of `f` share one argument (`SimpleNegRooted.of_eq_mul_add_mul_derivative`); it gives the
Darboux step and the shifted Euler step `σ + θ` (`SimpleNegRooted.eulerShift`).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The invariant `f` has degree `d`, positive leading coefficient, nonnegative coefficients,
positive constant term, and simple real roots; in particular all roots of `f` are negative. -/
structure SimpleNegRooted (f : ℝ[X]) (d : ℕ) : Prop where
  natDegree_eq : f.natDegree = d
  pos : HasPosLeadingCoeff f
  nonneg : HasNonnegCoeffs f
  coeff_zero_pos : 0 < f.coeff 0
  splits : f.Splits
  simple : HasSimpleRoots f

namespace SimpleNegRooted

variable {f : ℝ[X]} {d : ℕ}

theorem isRoot_neg (hf : SimpleNegRooted f d) {r : ℝ} (hr : f.IsRoot r) : r < 0 := by
  refine lt_of_le_of_ne (isRoot_nonpos_of_hasNonnegCoeffs hf.nonneg hf.pos.ne_zero hr) ?_
  rintro rfl
  have := hf.coeff_zero_pos
  rw [coeff_zero_eq_eval_zero, hr.eq_zero] at this
  exact lt_irrefl _ this

theorem of_eq {e : ℕ} (hf : SimpleNegRooted f d) (h : d = e) : SimpleNegRooted f e :=
  h ▸ hf

theorem one : SimpleNegRooted (1 : ℝ[X]) 0 :=
  ⟨by simp, by simp [HasPosLeadingCoeff], fun k => by rw [coeff_one]; split_ifs <;> norm_num,
    by simp, Splits.one, fun r hr => absurd hr (by simp)⟩

/-- A linear factor `X + β` with `β > 0`. -/
theorem X_add_C {β : ℝ} (hβ : 0 < β) : SimpleNegRooted (X + C β) 1 :=
  ⟨natDegree_X_add_C _, hasPosLeadingCoeff_X_add_C _, hasNonnegCoeffs_X_add_C hβ.le,
    by simpa using hβ, Splits.X_add_C _,
    hasSimpleRoots_of_natDegree_le_one (X_add_C_ne_zero _) (natDegree_X_add_C _).le⟩

end SimpleNegRooted

/-- The invariant in terms of root location: `f` is rooted in `(-∞, 0)` with simple roots,
positive leading coefficient and degree `d`.  The nonnegative coefficients and the positive
constant term follow from the negative roots. -/
theorem simpleNegRooted_iff_isRealRootedIn {f : ℝ[X]} {d : ℕ} :
    SimpleNegRooted f d ↔
      IsRealRootedIn (Set.Iio 0) f ∧ HasSimpleRoots f ∧ HasPosLeadingCoeff f ∧
        f.natDegree = d := by
  refine ⟨fun hf => ⟨⟨hf.pos.ne_zero, hf.splits, fun r hr => hf.isRoot_neg
    (isRoot_of_mem_roots hr)⟩, hf.simple, hf.pos, hf.natDegree_eq⟩, fun ⟨hr, hs, hpos, hd⟩ => ?_⟩
  have hnn : HasNonnegCoeffs f := ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos
    hr.splits).2 ⟨hpos, fun r h => (hr.mem_of_mem_roots h).le⟩).1
  refine ⟨hd, hpos, hnn, (hnn 0).lt_of_ne fun h0 => ?_, hr.splits, hs⟩
  exact lt_irrefl (0 : ℝ) (hr.mem_of_isRoot (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero, h0]))

namespace SimpleNegRooted

variable {f : ℝ[X]} {d : ℕ}

theorem C_mul (hf : SimpleNegRooted f d) {c : ℝ} (hc : 0 < c) :
    SimpleNegRooted (C c * f) d := by
  obtain ⟨hr, hs, hpos, hd⟩ := simpleNegRooted_iff_isRealRootedIn.1 hf
  exact simpleNegRooted_iff_isRealRootedIn.2 ⟨hr.C_mul hc.ne', hs.C_mul hc.ne',
    hasPosLeadingCoeff_C_mul hc hpos, by rw [natDegree_C_mul hc.ne', hd]⟩

/-- **First-order step.**  Let `F = u f + v f'` with `v < 0` at every root of `f`.  If `F` has
degree `e` with `d ≤ e ≤ d + 1`, positive leading coefficient, nonnegative coefficients and
positive constant term, then `F` keeps the invariant in degree `e` and `f` strictly interlaces
`F`, with no common root. -/
theorem of_eq_mul_add_mul_derivative (hf : SimpleNegRooted f d) {F u v : ℝ[X]} {e : ℕ}
    (hrec : F = u * f + v * f.derivative) (hdeg : F.natDegree = e) (hde : d ≤ e)
    (hed : e ≤ d + 1) (hpos : HasPosLeadingCoeff F) (hnn : HasNonnegCoeffs F)
    (h0 : 0 < F.coeff 0) (hv : ∀ r, f.IsRoot r → v.eval r < 0) :
    SimpleNegRooted F e ∧ StrictInterl f F ∧ ∀ r, f.IsRoot r → ¬ F.IsRoot r := by
  have hinterl : StrictInterl f F := by
    subst hrec
    exact MaWang.strictInterl_derivative_of_nonpos_of_splits hf.splits
      (by rw [hdeg, hf.natDegree_eq]; exact hde) (by rw [hdeg, hf.natDegree_eq]; exact hed)
      hpos hf.pos fun r hr => (hv r hr).le
  have hno : ∀ r, f.IsRoot r → ¬ F.IsRoot r := fun r hr hFr => by
    simp only [hrec, IsRoot.def, eval_add, eval_mul, hr.eq_zero, mul_zero, zero_add] at hFr
    exact mul_ne_zero (hv r hr).ne (hf.simple.eval_derivative_ne_zero hr) hFr
  exact ⟨⟨hdeg, hpos, hnn, h0, hinterl.2.1.2,
    (hinterl.hasSimpleRoots_of_no_common_root fun r hr => hno r hr.1 hr.2).2⟩, hinterl, hno⟩

/-- **Darboux step.**  If `a > 0` and `deg f < b`, then
`D_{a,-b}(f) = x (1 - x) f' + (a + b x) f` keeps the invariant in degree `deg f + 1` and
strictly interlaces with `f`, with no common root. -/
theorem darbouxOperator (hf : SimpleNegRooted f d) {a b : ℝ} (ha : 0 < a) (hb : (d : ℝ) < b) :
    SimpleNegRooted (darbouxOperator a (-b) f) (d + 1) ∧
      StrictInterl f (darbouxOperator a (-b) f) ∧
      ∀ r, f.IsRoot r → ¬ (darbouxOperator a (-b) f).IsRoot r := by
  set F := RealRooted.darbouxOperator a (-b) f with hF
  have hcoeff_gt : ∀ k, d < k → f.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (hf.natDegree_eq ▸ hk)
  have hcoeff : ∀ k : ℕ,
      F.coeff (k + 1) = (k + 1 + a) * f.coeff (k + 1) + (b - k) * f.coeff k := fun k => by
    rw [hF, coeff_darbouxOperator_succ]
    ring
  have hcoeff0 : F.coeff 0 = a * f.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, hF, darbouxOperator_eval_zero]
  have htop_pos : 0 < F.coeff (d + 1) := by
    rw [hcoeff, hcoeff_gt (d + 1) (by lia), mul_zero, zero_add]
    refine mul_pos (by linarith) ?_
    simpa [HasPosLeadingCoeff, leadingCoeff, hf.natDegree_eq] using hf.pos
  have hdeg : F.natDegree = d + 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_le_iff_coeff_eq_zero).mpr fun j hj => ?_) htop_pos.ne'
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by lia⟩
    simp [hcoeff, hcoeff_gt (k + 1) (by lia), hcoeff_gt k (by lia)]
  have hrec : F = (C a + C b * X) * f + X * (1 - X) * f.derivative := by
    rw [hF, RealRooted.darbouxOperator, map_neg]
    ring
  refine hf.of_eq_mul_add_mul_derivative hrec hdeg (Nat.le_succ d) le_rfl
    (by rwa [HasPosLeadingCoeff, leadingCoeff, hdeg]) (fun k => ?_)
    (by rw [hcoeff0]; exact mul_pos ha hf.coeff_zero_pos) fun r hr => ?_
  · rcases k with _ | k
    · exact hcoeff0 ▸ mul_nonneg ha.le (hf.nonneg 0)
    rw [hcoeff]
    rcases le_or_gt k d with hk | hk
    · exact add_nonneg (mul_nonneg (by positivity) (hf.nonneg _))
        (mul_nonneg (sub_nonneg.2 (hb.le.trans' (by exact_mod_cast hk))) (hf.nonneg _))
    · simp [hcoeff_gt (k + 1) (by lia), hcoeff_gt k hk]
  · simpa using mul_neg_of_neg_of_pos (hf.isRoot_neg hr)
      (sub_pos.2 ((hf.isRoot_neg hr).trans one_pos))

/-- **Shifted Euler step.**  For `σ > 0`, `σ + θ` keeps the invariant in the same degree and
`f` strictly interlaces `σ f + X f'`, with no common root.  For `σ = 1` this is `θ + 1`. -/
theorem eulerShift (hf : SimpleNegRooted f d) {σ : ℝ} (hσ : 0 < σ) :
    SimpleNegRooted (eulerShift σ f) d ∧ StrictInterl f (eulerShift σ f) ∧
      ∀ r, f.IsRoot r → ¬ (eulerShift σ f).IsRoot r := by
  have htop : (RealRooted.eulerShift σ f).coeff d = (d + σ) * f.leadingCoeff := by
    rw [coeff_eulerShift, leadingCoeff, hf.natDegree_eq]
  have hdeg : (RealRooted.eulerShift σ f).natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
      rw [coeff_eulerShift, coeff_eq_zero_of_natDegree_lt (hf.natDegree_eq ▸ hk), mul_zero])
      (htop ▸ mul_ne_zero (by positivity) hf.pos.ne')
  refine hf.of_eq_mul_add_mul_derivative (u := C σ) (v := X)
    (by rw [RealRooted.eulerShift, add_comm]) hdeg le_rfl (Nat.le_succ d)
    (by rw [HasPosLeadingCoeff, leadingCoeff, hdeg, htop]; exact mul_pos (by positivity) hf.pos)
    (fun k => by rw [coeff_eulerShift]; exact mul_nonneg (by positivity) (hf.nonneg k))
    (by rw [coeff_eulerShift, Nat.cast_zero, zero_add]; exact mul_pos hσ hf.coeff_zero_pos)
    fun r hr => by rw [eval_X]; exact hf.isRoot_neg hr

end SimpleNegRooted

end RealRooted
