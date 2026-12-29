module

public import RealRooted.Toeplitz.TrinomialRows
public import RealRooted.Mathlib.Analysis.Complex.Hurwitz
public import Mathlib.Algebra.Polynomial.UnitTrinomial
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Lagrange
import RealRooted.Toeplitz.TrinomialDominantPair
import RealRooted.Toeplitz.TrinomialRoots
import RealRooted.Toeplitz.TrinomialCoprimeRows
import RealRooted.Toeplitz.TrinomialLocalization
import RealRooted.Toeplitz.BandedRoots
import RealRooted.Toeplitz.BandedCollision
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZerosDominant
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Backward accumulation of zeros of coprime trinomial rows

Let `0 < ℓ < k` be coprime and let `A, B` be polynomials whose signed invariant
`W = (-1)^(k-ℓ) B^k / A^ℓ` is nonconstant. Every zero of a nonzero row of
`1 / (1 + B t^ℓ + A t^k)` away from `A B = 0` is a liminf limit of zeros of the later rows
(`isLimitOfZeros_of_row_eval_eq_zero`). Consequently, for real `A, B`, eventual
real-rootedness implies that every nonzero row with real zeros on `A B = 0` splits
(`row_splits_of_eventually_real`). This is the backward-propagation consequence in the
second comment of RealRooted issue #2153.

The rows are finite exponential sums of the reciprocal denominator roots
(`row_eq_sum_of_factorization`). For the universal family `1 + b u^ℓ + u^k` we apply
Sokal's finite-sum theorem (*Chromatic roots are dense in the whole complex plane*,
arXiv:cond-mat/0012369v3, Theorem 1.5) at real points with simple roots, using the dominant
pair from `TrinomialDominantPair` and the proportional-branch obstruction from
`BandedCollision`. Points with multiple outer roots are reached by closure. A rescaling
and the open mapping theorem for `W` transfer the result to `A, B`. The finite-row
containment `W < 0` is Bøgvad--Ndikubwayo--Shapiro, arXiv:2001.09248v2, Theorem 1.2,
formalized in `TrinomialCoprimeRows`.
-/

public section

open Polynomial Filter Topology Metric

noncomputable section

namespace RealRooted.Trinomial

/-! ### The residue formula -/

private theorem geometric_mul_sub {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    PowerSeries.mk (fun n => z⁻¹ ^ n) *
      ((X - C z : K[X]) : PowerSeries K) = PowerSeries.C (-z) := by
  have h := congrArg (PowerSeries.rescale z⁻¹) (PowerSeries.mk_one_mul_one_sub_eq_one K)
  have he : PowerSeries.rescale z⁻¹ (PowerSeries.mk 1) =
      PowerSeries.mk (fun n => z⁻¹ ^ n) := by
    ext n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one]
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, he] at h
  have hf : ((X - C z : K[X]) : PowerSeries K) =
      PowerSeries.C (-z) * (1 - PowerSeries.C z⁻¹ * PowerSeries.X) := by
    simp only [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, mul_sub,
      mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hz, map_neg, map_one]
    ring
  rw [hf, mul_left_comm, h, mul_one]

private theorem coeff_invOfUnit_eq_sum {K ι : Type*} [Field K]
    (p : K[X]) (hp : p.coeff 0 = 1) (s : Finset ι) (z : ι → K)
    (hs : s.Nonempty) (hz : Set.InjOn z s) (a : K)
    (hfactor : p = C a * Lagrange.nodal s z) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (p : PowerSeries K) 1) =
      ∑ i ∈ s, -(z i * p.derivative.eval (z i))⁻¹ * (z i)⁻¹ ^ n := by
  classical
  have ha : a ≠ 0 := by
    rintro rfl
    simp [hfactor] at hp
  have hzn (i : ι) (hi : i ∈ s) : z i ≠ 0 := by
    intro h
    have hr : p.eval (z i) = 0 := by simp [hfactor, Lagrange.eval_nodal_at_node hi]
    simp [h, ← Polynomial.coeff_zero_eq_eval_zero, hp] at hr
  have hd (i : ι) : p.derivative.eval (z i) =
      a * (Lagrange.nodal s z).derivative.eval (z i) := by simp [hfactor]
  have hb (i : ι) (hi : i ∈ s) :
      C (p.derivative.eval (z i))⁻¹ * (C a * Lagrange.nodal (s.erase i) z) =
        Lagrange.basis s z i := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
      ← Lagrange.nodal_erase_eq_nodal_div hi,
      Lagrange.nodalWeight_eq_eval_derivative_nodal hi, hd]
    simp only [mul_inv_rev, ← mul_assoc, ← map_mul]
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  let F : PowerSeries K := ∑ i ∈ s,
    PowerSeries.C (-(z i * p.derivative.eval (z i))⁻¹) *
      PowerSeries.mk (fun n => (z i)⁻¹ ^ n)
  have hmul : F * (p : PowerSeries K) = 1 := by
    simp only [F, Finset.sum_mul]
    have he (i : ι) (hi : i ∈ s) :
        PowerSeries.C (-(z i * p.derivative.eval (z i))⁻¹) *
            PowerSeries.mk (fun n => (z i)⁻¹ ^ n) * (p : PowerSeries K) =
          ((Lagrange.basis s z i : K[X]) : PowerSeries K) := by
      have hp' : p = (X - C (z i)) * (C a * Lagrange.nodal (s.erase i) z) := by
        rw [hfactor, Lagrange.nodal_eq_mul_nodal_erase hi]
        ring
      conv_lhs => arg 2; rw [hp']
      rw [Polynomial.coe_mul, ← mul_assoc,
        mul_assoc (PowerSeries.C _), geometric_mul_sub (z i) (hzn i hi),
        ← map_mul]
      rw [show -(z i * p.derivative.eval (z i))⁻¹ * -z i = (p.derivative.eval (z i))⁻¹ by
        field_simp [hzn i hi], ← Polynomial.coe_C, ← Polynomial.coe_mul, hb i hi]
    rw [Finset.sum_congr rfl he]
    simpa [map_sum] using congrArg Polynomial.coeToPowerSeries.ringHom
      (Lagrange.sum_basis hz hs)
  have heq : F = PowerSeries.invOfUnit (p : PowerSeries K) 1 :=
    left_inv_eq_right_inv hmul (PowerSeries.mul_invOfUnit _ _ (by simpa using hp))
  rw [← heq]
  simp only [F, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

/-- The trinomial denominator is the power series of the polynomial `trinomial`. -/
theorem coe_trinomial {R : Type*} [CommRing R] (ℓ k : ℕ) (a b : R) :
    ((trinomial 0 ℓ k 1 b a : R[X]) : PowerSeries R) = denominator ℓ k a b := by
  simp [trinomial_def, denominator]

/-- **Residue formula.** If the denominator `1 + b t^ℓ + a t^k` has distinct roots `u i`,
then each numerator-one row is the finite exponential sum of the reciprocal roots with
coefficients `-(u D'(u))⁻¹`. -/
theorem row_eq_sum_of_factorization {K ι : Type*} [Field K] [CharZero K] {ℓ k : ℕ}
    (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (a b : K) (s : Finset ι) (u : ι → K) (hs : s.Nonempty)
    (hu : Set.InjOn u s) (c : K) (hf : trinomial 0 ℓ k 1 b a = C c * Lagrange.nodal s u)
    (n : ℕ) :
    row ℓ k a b n =
      ∑ i ∈ s, -((ℓ : K) * b * u i ^ ℓ + (k : K) * a * u i ^ k)⁻¹ * (u i)⁻¹ ^ n := by
  have h := coeff_invOfUnit_eq_sum (trinomial 0 ℓ k 1 b a)
    (trinomial_trailing_coeff' (Nat.pos_of_ne_zero hℓ) hℓk) s u hs hu c hf n
  rw [coe_trinomial] at h
  simp only [row, rowSeries, h, mul_eval_derivative_trinomial]

/-! ### The universal family at a simple-root parameter -/

private theorem one_add_X_pow_sub (ℓ k : ℕ) (t : ℂ) :
    (1 + X ^ k : ℂ[X]) - C t * X ^ ℓ = trinomial 0 ℓ k 1 (-t) 1 := by
  simp only [trinomial_def, C_neg, map_one, pow_zero, one_mul, mul_one, neg_mul]
  ring

/-- **BKW at a simple-root parameter.** If the universal denominator `1 - t₀ u^ℓ + u^k`
has `k` distinct roots and two of them tie for the smallest modulus, then `t₀` is a liminf
limit of zeros of the rows of `1 / (1 - t u^ℓ + u^k)`. The proportionality obstruction for
coprime lags gives Sokal's nondegeneracy condition (arXiv:cond-mat/0012369v3,
Theorem 1.5). -/
theorem isLimitOfZeros_row_of_simple_roots {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k)
    (hcop : ℓ.Coprime k) {t₀ : ℂ} (w : Fin k → ℂ) (hinj : Function.Injective w)
    (hf : trinomial 0 ℓ k 1 (-t₀) 1 = ∏ i, (X - C (w i)))
    {i j : Fin k} (hij : i ≠ j) (hmini : ∀ m, ‖w i‖ ≤ ‖w m‖)
    (hminj : ∀ m, ‖w j‖ ≤ ‖w m‖) :
    Complex.IsLimitOfZeros (fun n t => row ℓ k (1 : ℂ) (-t) n) t₀ := by
  classical
  set Q : ℂ[X] := 1 + X ^ k with hQ
  have hk : k ≠ 0 := by lia
  have hN : Q.natDegree = k := by rw [hQ, add_comm, ← C_1, natDegree_X_pow_add_C]
  have hlc : Q.leadingCoeff = 1 := by
    rw [hQ, add_comm, ← C_1, leadingCoeff_X_pow_add_C (by lia)]
  have hQ0 : Q.coeff 0 ≠ 0 := by simp [hQ, Ne.symm hk]
  have hQk : Q.coeff k ≠ 0 := by simp [hQ, coeff_one, hk]
  obtain ⟨δ, hδ, z, hz0, hza, hzi, hzf⟩ := RealRooted.Toeplitz.exists_ball_banded_roots Q hN
    hℓk t₀ w hinj (by rw [hlc, C_1, one_mul, hQ, one_add_X_pow_sub]; exact hf)
  have hc : t₀ ∈ ball t₀ δ := mem_ball_self hδ
  have hfac (t : ℂ) (ht : t ∈ ball t₀ δ) :
      trinomial 0 ℓ k 1 (-t) 1 = C 1 * Lagrange.nodal Finset.univ (fun m => z m t) := by
    rw [← one_add_X_pow_sub, ← hQ, hzf t ht, hlc, Lagrange.nodal]
  have hroot (t : ℂ) (ht : t ∈ ball t₀ δ) (m : Fin k) : Q.eval (z m t) = t * z m t ^ ℓ :=
    RealRooted.Toeplitz.eval_banded_root_of_factorization Q t _ _ (hzf t ht) m
  have hn (t : ℂ) (ht : t ∈ ball t₀ δ) (m : Fin k) : z m t ≠ 0 :=
    RealRooted.Toeplitz.banded_root_ne_zero_of_eval Q hℓ hQ0 (hroot t ht m)
  have hd (t : ℂ) (ht : t ∈ ball t₀ δ) (m : Fin k) :
      (ℓ : ℂ) * (-t) * z m t ^ ℓ + (k : ℂ) * 1 * z m t ^ k ≠ 0 := by
    rw [← mul_eval_derivative_trinomial]
    refine mul_ne_zero (hn t ht m) ?_
    have hprod : trinomial 0 ℓ k 1 (-t) 1 = ∏ m, (X - C (z m t)) := by
      rw [hfac t ht, C_1, one_mul, Lagrange.nodal]
    have hsep : (trinomial 0 ℓ k 1 (-t) 1).Separable := by
      rw [hprod]
      exact separable_prod_X_sub_C_iff.2 (hzi t ht)
    have hr : (trinomial 0 ℓ k 1 (-t) 1).eval₂ (RingHom.id ℂ) (z m t) = 0 := by
      rw [eval₂_id, hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
    simpa [eval₂_id] using hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) hr
  let α (m : Fin k) (t : ℂ) := -((ℓ : ℂ) * (-t) * z m t ^ ℓ + (k : ℂ) * 1 * z m t ^ k)⁻¹
  let β (m : Fin k) (t : ℂ) := (z m t)⁻¹
  have hα : ∀ m ∈ Finset.univ, AnalyticOnNhd ℂ (α m) (ball t₀ δ) := fun m _ t ht =>
    ((((analyticAt_const.mul analyticAt_id.neg).mul ((hza m t ht).pow ℓ)).add
      (analyticAt_const.mul ((hza m t ht).pow k))).inv (hd t ht m)).neg
  have hβ : ∀ m ∈ Finset.univ, AnalyticOnNhd ℂ (β m) (ball t₀ δ) := fun m _ t ht =>
    (hza m t ht).inv (hn t ht m)
  have hnd : Complex.HasNondegenerateDominance Finset.univ β (ball t₀ δ) := by
    intro m _ l _ hml ω _ heq
    exfalso
    have hcl : ∀ t ∈ ball t₀ δ, z l t = ω * z m t := fun t ht => by
      have h := heq ht
      simp only [β] at h
      field_simp [hn t ht m, hn t ht l] at h
      linear_combination h
    have hS : (ball t₀ δ).Infinite := infinite_of_mem_nhds t₀ (ball_mem_nhds t₀ hδ)
    have h1 := RealRooted.Toeplitz.pow_eq_one_of_banded_roots_proportional Q hℓ hQ0 hS
      (z m) (z l) ω (fun t ht => hroot t ht m) (fun t ht => hroot t ht l) hcl
    have h2 := RealRooted.Toeplitz.pow_eq_one_of_banded_roots_proportional_coeff Q hℓ hQ0 hS
      (z m) (z l) ω (fun t ht => hroot t ht m) (fun t ht => hroot t ht l) hcl hQk
    have hω := (pow_gcd_eq_one (a := ω)).2 ⟨h1, h2⟩
    rw [Nat.Coprime.gcd_eq_one hcop, pow_one] at hω
    exact hml (hzi t₀ hc (by simp only [hcl t₀ hc, hω, one_mul])).symm
  have hdom (l : Fin k) (hmin : ∀ m, ‖w l‖ ≤ ‖w m‖) :
      ∀ m ∈ Finset.univ, ‖β m t₀‖ ≤ ‖β l t₀‖ := fun m _ => by
    simp only [β, norm_inv, hz0]
    exact inv_anti₀ (norm_pos_iff.mpr (by rw [← hz0]; exact hn t₀ hc l)) (hmin m)
  have hlim := Complex.isLimitOfZeros_finset_dominant Finset.univ α β isOpen_ball
    (convex_ball t₀ δ).isPreconnected hα hβ
    (fun m _ => ⟨t₀, hc, neg_ne_zero.mpr (inv_ne_zero (hd t₀ hc m))⟩)
    (fun m _ => ⟨t₀, hc, inv_ne_zero (hn t₀ hc m)⟩)
    hnd hc (Finset.mem_univ i) (Finset.mem_univ j) hij (hdom i hmini) (hdom j hminj)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  apply Complex.isLimitOfZeros_of_eventually_zero_imp hδ hlim
  exact Eventually.of_forall fun n t ht hzero => by
    rw [row_eq_sum_of_factorization hℓ hℓk 1 (-t) Finset.univ (fun m => z m t) hne
      (hzi t ht).injOn 1 (hfac t ht) n]
    exact hzero

/-- A complete list of the roots of a polynomial with simple roots and leading coefficient
one, indexed by `Fin` of its degree. -/
private theorem exists_fin_roots {k : ℕ} (p : ℂ[X]) (hp : p ≠ 0) (hdeg : p.natDegree = k)
    (hlc : p.leadingCoeff = 1) (hsimple : ∀ w, p.IsRoot w → ¬ p.derivative.IsRoot w) :
    ∃ w : Fin k → ℂ, Function.Injective w ∧ p = ∏ i, (X - C (w i)) ∧
      ∀ z, p.IsRoot z → ∃ i, w i = z := by
  classical
  have hnd : p.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun z => by
    rw [count_roots]
    by_contra h
    have hz := (one_lt_rootMultiplicity_iff_isRoot hp).mp (not_le.mp h)
    exact hsimple z hz.1 hz.2
  have hcard : p.roots.card = k := IsAlgClosed.card_roots_eq_natDegree.trans hdeg
  set s := p.roots.toFinset with hs
  have hsk : s.card = k := by rw [hs, Multiset.toFinset_card_of_nodup hnd, hcard]
  let e : s ≃ Fin k := s.equivFinOfCardEq hsk
  refine ⟨fun i => (e.symm i : ℂ), fun i j h => e.symm.injective (Subtype.ext h), ?_, ?_⟩
  · have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (hcard.trans hdeg.symm)
    rw [hlc, C_1, one_mul] at hprod
    rw [← hprod, ← Multiset.toFinset_val p.roots |>.trans hnd.dedup, ← hs,
      ← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort s]
    exact (Fintype.prod_equiv e.symm _ _ fun _ => rfl).symm
  · intro z hz
    have hzs : z ∈ s := Multiset.mem_toFinset.2 ((mem_roots hp).2 hz)
    exact ⟨e ⟨z, hzs⟩, by simp⟩

/-- **BKW for the universal family at signed real points.** Let `0 < ℓ < k` be coprime
and let `β₀` be real with `(-1)^(k-ℓ) β₀^k < 0` (and below the critical value when
`ℓ = 1`). Then `β₀` is a liminf limit of zeros of the rows of `1 / (1 + b u^ℓ + u^k)` as
functions of `b`. Multiple outer roots are handled by approximating with nearby real points
with simple roots and closing up. -/
theorem isLimitOfZeros_row_one {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (hcop : ℓ.Coprime k)
    {β₀ : ℝ} (hsign : (-1) ^ (k - ℓ) * β₀ ^ k < 0)
    (hcrit : ℓ = 1 → |β₀| ^ k < (k : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ^ (k - 1)) :
    Complex.IsLimitOfZeros (fun n b => row ℓ k (1 : ℂ) b n) β₀ := by
  classical
  have hk : k ≠ 0 := by lia
  set Q : ℂ[X] := 1 + X ^ k with hQ
  have hQ0 : Q.coeff 0 ≠ 0 := by simp [hQ, Ne.symm hk]
  have hT := RealRooted.Toeplitz.finite_banded_multipleRoot_parameters Q hℓ hQ0
  have hB : {β : ℝ | -(β : ℂ) ∈ {t : ℂ | ∃ w : ℂ, (Q - C t * X ^ ℓ).eval w = 0 ∧
      (Q - C t * X ^ ℓ).derivative.eval w = 0}}.Finite :=
    hT.preimage fun x _ y _ h => Complex.ofReal_injective (neg_injective h)
  set crit : ℝ := (k : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ^ (k - 1)
  have hev : ∀ᶠ β in 𝓝 β₀, (-1) ^ (k - ℓ) * β ^ k < 0 ∧ (ℓ = 1 → |β| ^ k < crit) := by
    refine ((by fun_prop : Continuous fun β : ℝ => (-1) ^ (k - ℓ) * β ^ k).continuousAt
      |>.eventually_lt continuousAt_const hsign).and ?_
    by_cases h1 : ℓ = 1
    · filter_upwards [(by fun_prop : Continuous fun β : ℝ => |β| ^ k).continuousAt
        |>.eventually_lt continuousAt_const (hcrit h1)] with β hβ _ using hβ
    · exact Eventually.of_forall fun _ h => absurd h h1
  apply (Complex.isClosed_isLimitOfZeros _).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη, hηgood⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨β, hβI, hβB⟩ := ((Set.Ioo_infinite (show β₀ - min η ε < β₀ + min η ε by
    linarith [lt_min hη hε])).sdiff hB).nonempty
  have hdist : dist β β₀ < min η ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hβI.1, hβI.2]
  obtain ⟨hsignβ, hcritβ⟩ := hηgood (hdist.trans_le (min_le_left η ε))
  refine ⟨(β : ℂ), ?_, ?_⟩
  swap
  · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, ← Real.dist_eq]
    exact hdist.trans_le (min_le_right η ε)
  set p : ℂ[X] := trinomial 0 ℓ k 1 (β : ℂ) 1 with hp
  have hpQ : Q - C (-(β : ℂ)) * X ^ ℓ = p := by
    rw [hQ, one_add_X_pow_sub, neg_neg]
  have hsimple : ∀ w, p.IsRoot w → ¬ p.derivative.IsRoot w := fun w hw hd =>
    hβB ⟨w, by rw [hpQ]; exact hw, by rw [hpQ]; exact hd⟩
  have hpdeg : p.natDegree = k := trinomial_natDegree (Nat.pos_of_ne_zero hℓ) hℓk one_ne_zero
  obtain ⟨w, hwi, hwf, hwall⟩ := exists_fin_roots p
    (ne_zero_of_natDegree_gt (n := 0) (by rw [hpdeg]; lia)) hpdeg
    (trinomial_leadingCoeff (Nat.pos_of_ne_zero hℓ) hℓk one_ne_zero) hsimple
  obtain ⟨z, hz, hzim, -, hzdom⟩ :=
    exists_dominant_conj_pair_of_signed hℓ hℓk hcop hsignβ hcritβ
  have hzs : p.IsRoot (star z) := by
    simpa [hp, IsRoot.def, trinomial_def] using congrArg (starRingEnd ℂ) hz.eq_zero
  obtain ⟨i, hi⟩ := hwall z hz
  obtain ⟨j, hj⟩ := hwall _ hzs
  have hne : z ≠ star z := fun h => hzim (by
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith)
  have hnorm : ‖star z‖ = ‖z‖ := by rw [Complex.star_def, Complex.norm_conj]
  have hmin (m : Fin k) : ‖z‖ ≤ ‖w m‖ := by
    have hm : p.IsRoot (w m) := by
      rw [IsRoot.def, hwf, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
    by_cases h1 : w m = z
    · rw [h1]
    by_cases h2 : w m = star z
    · rw [h2, hnorm]
    exact (hzdom _ hm h1 h2).le
  have hU := isLimitOfZeros_row_of_simple_roots hℓ hℓk hcop (t₀ := -(β : ℂ)) w hwi
    (by rw [neg_neg]; exact hwf) (fun h => hne (hi.symm.trans ((congrArg w h).trans hj)))
    (fun m => hi ▸ hmin m) (fun m => by rw [hj, hnorm]; exact hmin m)
  intro δ hδ
  filter_upwards [hU δ hδ] with n ⟨t, ht, h0⟩
  refine ⟨-t, ?_, h0⟩
  rw [mem_ball, dist_eq_norm] at ht ⊢
  rwa [show -t - (β : ℂ) = -(t - -(β : ℂ)) by ring, norm_neg]

/-- **Backward accumulation at a signed point.** Let `0 < ℓ < k` be coprime and `A, B`
complex polynomials. At a point `x₀` with `A(x₀) ≠ 0` where the signed invariant
`W = (-1)^(k-ℓ) B^k / A^ℓ` takes a negative real value (below the critical value when
`ℓ = 1`) and is not locally constant, `x₀` is a liminf limit of zeros of the rows of
`1 / (1 + B t^ℓ + A t^k)`. The proof rescales to the universal family and uses the open
mapping theorem for `W`. -/
theorem isLimitOfZeros_row_eval {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (hcop : ℓ.Coprime k)
    (A B : ℂ[X]) {x₀ : ℂ} (hA : A.eval x₀ ≠ 0) {w₀ : ℝ} (hw₀ : w₀ < 0)
    (hW : (-1 : ℂ) ^ (k - ℓ) * B.eval x₀ ^ k / A.eval x₀ ^ ℓ = w₀)
    (hcrit : ℓ = 1 → -w₀ < (k : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ^ (k - 1))
    (hnc : ¬∀ᶠ x in 𝓝 x₀, (-1 : ℂ) ^ (k - ℓ) * B.eval x ^ k / A.eval x ^ ℓ = w₀) :
    Complex.IsLimitOfZeros (fun n x => (row ℓ k A B n).eval x) x₀ := by
  classical
  have hk : k ≠ 0 := by lia
  set Wf : ℂ → ℂ := fun x => (-1 : ℂ) ^ (k - ℓ) * B.eval x ^ k / A.eval x ^ ℓ with hWf
  obtain ⟨c₀, β₀, -, -, hβ⟩ := exists_scale hℓ hℓk hcop hA hw₀ hW
  have hsign : (-1) ^ (k - ℓ) * β₀ ^ k < 0 := hβ ▸ hw₀
  have hU := isLimitOfZeros_row_one hℓ hℓk hcop hsign fun h1 => by
    have : |(-1 : ℝ) ^ (k - ℓ) * β₀ ^ k| = |β₀| ^ k := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, pow_abs]
    rw [← this, hβ, abs_of_neg hw₀]
    exact hcrit h1
  have hpoly (P : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun x => P.eval x) x :=
    AnalyticOnNhd.eval_polynomial P x (Set.mem_univ x)
  have hWa : AnalyticAt ℂ Wf x₀ :=
    (analyticAt_const.mul ((hpoly B x₀).pow k)).div ((hpoly A x₀).pow ℓ) (pow_ne_zero ℓ hA)
  have hmap := hWa.eventually_constant_or_nhds_le_map_nhds.resolve_left (by
    simpa only [hWf, hW] using hnc)
  have hAev : ∀ᶠ x in 𝓝 x₀, A.eval x ≠ 0 := (hpoly A x₀).continuousAt.eventually_ne hA
  have hpc : Continuous fun b : ℂ => (-1 : ℂ) ^ (k - ℓ) * b ^ k := by fun_prop
  have hp0 : (-1 : ℂ) ^ (k - ℓ) * (β₀ : ℂ) ^ k = Wf x₀ := by
    simp only [hWf]
    rw [hW, ← hβ]
    push_cast
    ring
  intro ε hε
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp
    (hmap (image_mem_map (inter_mem (ball_mem_nhds x₀ hε) hAev)))
  obtain ⟨η', hη', hη'c⟩ := Metric.continuous_iff.mp hpc β₀ η hη
  filter_upwards [hU η' hη'] with n ⟨b, hb, hb0⟩
  obtain ⟨x, ⟨hxε, hxA⟩, hxW⟩ := hηsub (show (-1 : ℂ) ^ (k - ℓ) * b ^ k ∈ ball (Wf x₀) η by
    rw [mem_ball, ← hp0]
    exact hη'c b hb)
  refine ⟨x, hxε, ?_⟩
  have hxA' : A.eval x ≠ 0 := hxA
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (A.eval x)⁻¹ (Nat.pos_of_ne_zero hk)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hk] at hc
    exact inv_ne_zero hxA' hc.symm
  have hsgn : (-1 : ℂ) ^ (k - ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb'k : (B.eval x * c ^ ℓ) ^ k = b ^ k := by
    have h := hxW
    simp only [hWf] at h
    rw [mul_pow, ← pow_mul, mul_comm ℓ k, pow_mul, hc, inv_pow]
    rw [mul_div_assoc] at h
    exact (mul_left_cancel₀ hsgn h).symm.trans (by rw [div_eq_mul_inv]) |>.symm
  have hrow' : row ℓ k (1 : ℂ) (B.eval x * c ^ ℓ) n = 0 := by
    by_cases hb' : b = 0
    · rw [hb', zero_pow hk] at hb'k
      rw [pow_eq_zero_iff hk |>.mp hb'k]
      rwa [hb'] at hb0
    · obtain ⟨θ, hθk, hθℓ⟩ := exists_pow_eq_of_pow_eq_one hcop (by lia)
        (show ((B.eval x * c ^ ℓ) / b) ^ k = 1 by
          rw [div_pow, hb'k, div_self (pow_ne_zero k hb')])
      have h := row_rescale hℓ hk (1 : ℂ) b θ n
      rw [one_mul, hθk, hθℓ, mul_div_cancel₀ _ hb', hb0, mul_zero] at h
      exact h
  have hres := row_rescale hℓ hk (A.eval x) (B.eval x) c n
  rw [hc, mul_inv_cancel₀ hxA', hrow'] at hres
  have hev := map_row (evalRingHom x) hℓ hk A B n
  simp only [coe_evalRingHom] at hev
  rw [hev]
  exact (mul_eq_zero.mp hres.symm).resolve_left (pow_ne_zero n hc0)

/-- A globally nonconstant signed invariant is not locally constant at any point where `A`
does not vanish. -/
theorem not_eventually_invariant_eq {ℓ k : ℕ} (A B : ℂ[X])
    (hnc : ∀ c : ℂ, C ((-1 : ℂ) ^ (k - ℓ)) * B ^ k ≠ C c * A ^ ℓ) {x₀ : ℂ}
    (hA : A.eval x₀ ≠ 0) (w : ℂ) :
    ¬∀ᶠ x in 𝓝 x₀, (-1 : ℂ) ^ (k - ℓ) * B.eval x ^ k / A.eval x ^ ℓ = w := by
  intro h
  have hAev : ∀ᶠ x in 𝓝 x₀, A.eval x ≠ 0 := A.continuous.continuousAt.eventually_ne hA
  have hroot : {x | (C ((-1 : ℂ) ^ (k - ℓ)) * B ^ k - C w * A ^ ℓ).IsRoot x} ∈ 𝓝 x₀ := by
    filter_upwards [h, hAev] with x hx hxA
    rw [div_eq_iff (pow_ne_zero ℓ hxA)] at hx
    simp only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_pow]
    linear_combination hx
  exact hnc w (sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds x₀ hroot)))

/-- **Backward accumulation, issue #2153.** Let `0 < ℓ < k` be coprime and let `A, B` be
complex polynomials with nonconstant signed invariant `(-1)^(k-ℓ) B^k / A^ℓ`. Every zero
`x₀` of a nonzero row of `1 / (1 + B t^ℓ + A t^k)` with `A(x₀) B(x₀) ≠ 0` is a liminf limit
of zeros of the later rows. The zeros on `A B = 0` are treated separately. -/
theorem isLimitOfZeros_of_row_eval_eq_zero {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k)
    (hcop : ℓ.Coprime k) (A B : ℂ[X])
    (hnc : ∀ c : ℂ, C ((-1 : ℂ) ^ (k - ℓ)) * B ^ k ≠ C c * A ^ ℓ) {n : ℕ}
    (hne : row ℓ k A B n ≠ 0) {x₀ : ℂ} (hA : A.eval x₀ ≠ 0) (hB : B.eval x₀ ≠ 0)
    (hz : (row ℓ k A B n).eval x₀ = 0) :
    Complex.IsLimitOfZeros (fun m x => (row ℓ k A B m).eval x) x₀ := by
  obtain ⟨w₀, hw₀, hW⟩ := eval₂_row_zero_signedInvariant_neg (RingHom.id ℂ) hℓ hℓk hcop A B
    hne hA hB hz
  refine isLimitOfZeros_row_eval hℓ hℓk hcop A B hA hw₀ hW (fun h1 => ?_)
    (not_eventually_invariant_eq A B hnc hA _)
  subst h1
  have hz' : row 1 k (A.eval x₀) (B.eval x₀) n = 0 := by
    have hm := map_row (evalRingHom x₀) one_ne_zero (show k ≠ 0 by lia) A B n
    simp only [coe_evalRingHom] at hm
    rw [← hm]
    exact hz
  obtain ⟨w, -, hwc, hweq⟩ := row_zero_invariant_mem_Ico (by lia) hA hz'
  have hsgn : (-1 : ℂ) ^ k = -(-1) ^ (k - 1) := by
    rw [show (-1 : ℂ) ^ k = (-1) ^ (k - 1) * (-1) by
      rw [← pow_succ, Nat.sub_add_cancel (by lia)]]
    ring
  have hW' : (-1 : ℂ) ^ (k - 1) * B.eval x₀ ^ k / A.eval x₀ ^ 1 = w₀ := hW
  have hww : ((w₀ : ℝ) : ℂ) = ((-w : ℝ) : ℂ) := by
    rw [← hW', Complex.ofReal_neg, ← hweq, pow_one, hsgn]
    ring
  rw [Complex.ofReal_injective hww, neg_neg]
  exact hwc

/-- **Eventual real-rootedness propagates backwards.** Let `0 < ℓ < k` be coprime and let
`A, B` be real polynomials with nonconstant signed invariant. If all complex zeros of all
sufficiently late rows of `1 / (1 + B t^ℓ + A t^k)` are real, then every nonzero row whose
zeros on `A B = 0` are real splits over `ℝ`. -/
theorem row_splits_of_eventually_real {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k)
    (hcop : ℓ.Coprime k) (A B : ℝ[X])
    (hnc : ∀ c : ℂ, C ((-1 : ℂ) ^ (k - ℓ)) * (B.map Complex.ofRealHom) ^ k ≠
      C c * (A.map Complex.ofRealHom) ^ ℓ)
    (hlate : ∀ᶠ m in atTop, ∀ z : ℂ,
      (row ℓ k A B m).eval₂ Complex.ofRealHom z = 0 → z.im = 0)
    {n : ℕ} (hne : row ℓ k A B n ≠ 0)
    (hexception : ∀ z : ℂ,
      (A.eval₂ Complex.ofRealHom z = 0 ∨ B.eval₂ Complex.ofRealHom z = 0) →
      (row ℓ k A B n).eval₂ Complex.ofRealHom z = 0 → z.im = 0) :
    (row ℓ k A B n).Splits := by
  have hk : k ≠ 0 := by lia
  have hmap (m : ℕ) : row ℓ k (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) m =
      (row ℓ k A B m).map Complex.ofRealHom :=
    (map_row (mapRingHom Complex.ofRealHom) hℓ hk A B m).symm
  refine Polynomial.splits_of_all_roots_real fun z hz => ?_
  rw [eval_map] at hz
  by_cases hex : A.eval₂ Complex.ofRealHom z = 0 ∨ B.eval₂ Complex.ofRealHom z = 0
  · exact hexception z hex hz
  push Not at hex
  have hlim := isLimitOfZeros_of_row_eval_eq_zero hℓ hℓk hcop _ _ hnc
    (by rw [hmap]; exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).2 hne)
    (by rw [eval_map]; exact hex.1) (by rw [eval_map]; exact hex.2)
    (by rw [hmap, eval_map]; exact hz)
  by_contra him
  have hε : 0 < |z.im| := abs_pos.mpr him
  obtain ⟨m, ⟨v, hv, hv0⟩, hreal⟩ := ((hlim _ hε).and hlate).exists
  have hvim := hreal v (by simpa only [hmap, eval_map] using hv0)
  rw [mem_ball, dist_eq_norm] at hv
  have := Complex.abs_im_le_norm (v - z)
  rw [Complex.sub_im, hvim, zero_sub, abs_neg] at this
  linarith

end RealRooted.Trinomial
