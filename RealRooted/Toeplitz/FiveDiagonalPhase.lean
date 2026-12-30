module

public import RealRooted.Toeplitz.FiveDiagonalCentral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import RealRooted.Toeplitz.FiveDiagonalSchur
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The phase of the central roots of balanced five-diagonal symbols

Let `Q` be a real quartic with `Q(0) ≠ 0` and let `Λ = bandedLimitSet (Q.map ofRealHom) 2` be the
limiting spectrum of the balanced five-diagonal Toeplitz symbol `Q(z) / z²`. This file continues
issue #2157 after `RealRooted.Toeplitz.FiveDiagonalCentral`: it proves the global part of
Lemma 8 of the manuscript and assembles the real-limit implication on a real interval of `Λ`.

## Main results

* `isCompact_bandedLimitSet`: the limiting spectrum of every banded symbol is compact (closed
  as a set of limits of zeros, bounded by Gershgorin, `norm_le_of_eval_charpoly_eq_zero`).
* `exists_conj_factor_of_mem_interior`: **Lemma 7, root form.** At an interior point `x` of
  `Λ ∩ ℝ` (with `Λ ⊆ ℝ`, `Q` not symmetrizable) the roots of `Q - x X²` are `a, c, u, conj u`
  with real `a, c`, `Im u > 0` and `|a| < |u| < |c|`.
* `strictMonoOn_or_strictAntiOn_arg`: **Lemma 8, monotonicity.** On an open interval
  `(α, β) ⊆ Λ` the argument `θ(t) = arg u(t)` of the upper central root is strictly monotone.
* `image_arg_eq_Ioo` and `tendsto_arg_of_mem_Ioo`: **Lemma 8, range and endpoint limits.** If,
  moreover, the endpoints `α`, `β` are not interior points of `Λ ∩ ℝ`, then `θ` maps `(α, β)`
  onto `(0, π)` and tends to `0` at one endpoint and to `π` at the other.
* `splits_charpoly_bandedSymbol_of_mem_Ioo`: **the real-limit implication on an interval.**
  Under the same hypotheses every finite section `T_n(Q(z)/z²)` has `n` simple real
  eigenvalues, all in `(α, β)`; `splits_charpoly_of_bandedLimitSet_eq_Icc` restates this for
  `Λ = [m, M]`.

## Implementation notes

Strict monotonicity combines the local Lemma 8 (`im_logDeriv_ne_zero_of_mem_interior`, which
gives `θ'(t) ≠ 0`) with Darboux's theorem. For the range, a supremum or infimum of `θ` inside
`(0, π)` is approached along a sequence; a compactness argument either produces an interior
extremum, where `θ' = 0`, or a limit configuration at an endpoint. In the latter case the roots
stay bounded, a subsequence of the root data converges, and Lemmas 5 and 6 show that the limit
is again a nonreal central pair with strict modulus gaps; such a configuration persists to all
nearby real parameters, so the endpoint would be interior to `Λ ∩ ℝ`.

The assembly inverts `θ` (continuity of the inverse from strict monotonicity) and feeds the
resulting root parametrization to `splits_charpoly_bandedSymbol_of_schurParam`. Ullman's
connectedness theorem, which identifies `(α, β)` with the interior of `Λ`, enters here as a
hypothesis; for real `Λ` it is discharged in `FiveDiagonalUllman`.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz

/-! ### Compactness of the limiting spectrum -/

/-- The nonzero coefficients of the banded symbol `Q(z) / z^r` sit in `[-r, deg Q - r]`. -/
private theorem mem_Icc_of_bandedSymbol_ne_zero (Q : ℂ[X]) (r : ℕ) {m : ℤ}
    (hm : bandedSymbol Q r m ≠ 0) :
    m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r) := by
  unfold bandedSymbol at hm
  split_ifs at hm with h
  · exact absurd rfl hm
  · rw [Finset.mem_Icc]
    refine ⟨by lia, ?_⟩
    by_contra h'
    exact hm (coeff_eq_zero_of_natDegree_lt (by lia))

/-- **Gershgorin bound.** Every zero of every section charpoly of `Q(z) / z^r` has modulus at
most the total mass of the symbol. -/
theorem norm_le_of_eval_charpoly_eq_zero (Q : ℂ[X]) (r n : ℕ) {w : ℂ}
    (hw : (laurentSection (bandedSymbol Q r) n).charpoly.eval w = 0) :
    ‖w‖ ≤ ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖ := by
  set b := bandedSymbol Q r
  set M := ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖b m‖ with hM
  by_contra hlt
  push Not at hlt
  rw [Matrix.eval_charpoly] at hw
  refine det_ne_zero_of_sum_row_lt_diag (fun k => ?_) hw
  have hrow : ∑ j : Fin n, ‖b ((k : ℤ) - (j : ℤ))‖ ≤ M := by
    have hinj : Set.InjOn (fun j : Fin n => (k : ℤ) - (j : ℤ)) (Finset.univ : Finset (Fin n)) :=
      fun i _ j _ h => Fin.ext (by simp only at h; lia)
    have himg := Finset.sum_image (f := fun m => ‖b m‖) hinj
    have hfil := Finset.sum_filter_of_ne (s := Finset.univ.image fun j : Fin n => (k : ℤ) - j)
      (f := fun m => ‖b m‖) (p := fun m => b m ≠ 0) (fun m _ h => by simpa using h)
    rw [← himg, ← hfil]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => norm_nonneg _
    exact mem_Icc_of_bandedSymbol_ne_zero Q r (Finset.mem_filter.1 hm).2
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => ‖b ((k : ℤ) - (j : ℤ))‖)
    (Finset.mem_univ k)
  simp only [sub_self] at hsplit
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖(Matrix.scalar (Fin n) w - laurentSection b n) k j‖ =
      ∑ j ∈ Finset.univ.erase k, ‖b ((k : ℤ) - (j : ℤ))‖ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [laurentSection, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hjk]
  have hdiag : ‖(Matrix.scalar (Fin n) w - laurentSection b n) k k‖ = ‖w - b 0‖ := by
    simp [laurentSection, Matrix.scalar_apply]
  rw [hoff, hdiag]
  have := norm_sub_norm_le w (b 0)
  linarith

/-- **Compactness of the limiting spectrum.** The limiting spectrum of any banded symbol
`Q(z) / z^r` is compact: it is closed as a set of limits of zeros, and bounded by the
Gershgorin bound `norm_le_of_eval_charpoly_eq_zero`. -/
theorem isCompact_bandedLimitSet (Q : ℂ[X]) (r : ℕ) : IsCompact (bandedLimitSet Q r) := by
  set M := ∑ m ∈ Finset.Icc (-(r : ℤ)) ((Q.natDegree : ℤ) - r), ‖bandedSymbol Q r m‖
  refine Metric.isCompact_of_isClosed_isBounded (Complex.isClosed_isLimitOfZeros _)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset fun t ht => ?_)
  rw [mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  obtain ⟨n, w, hw, hw0⟩ := (ht (‖t‖ - M) (by linarith)).exists
  have h1 := norm_le_of_eval_charpoly_eq_zero Q r n hw0
  rw [mem_ball, dist_eq_norm] at hw
  have h2 := norm_sub_norm_le t w
  rw [norm_sub_rev] at hw
  linarith


/-! ### Root bookkeeping -/

/-- Four distinct entries give an injective vector. Copied from
`RealRooted.Toeplitz.FiveDiagonalCrossing`, where it is private. -/
private theorem injective_vec4 {α : Type*} {a b c d : α} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d)
    (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- A root of `Q - t X²` appears in any factorization. Copied from
`RealRooted.Toeplitz.FiveDiagonalCrossing`, where it is private. -/
private theorem exists_eq_of_isRoot (Q : ℂ[X]) (t : ℂ) {a : ℂ} (ha : a ≠ 0) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) (z : ℂ) (hz : Q.eval z = t * z ^ 2) :
    ∃ j, w j = z := by
  have h := congrArg (eval z) hf
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hz, sub_self, eval_prod] at h
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h.symm).resolve_left ha)
  exact ⟨j, (sub_eq_zero.1 hj).symm⟩

/-- Roots of `P - t X²` are nonzero when `P(0) ≠ 0`. Copied from
`RealRooted.Toeplitz.FiveDiagonalCentral`, where it is private. -/
private theorem ne_zero_of_eval_eq {P : ℂ[X]} (hP0 : P.coeff 0 ≠ 0) {t z : ℂ}
    (h : P.eval z = t * z ^ 2) : z ≠ 0 := by
  rintro rfl
  apply hP0
  rw [coeff_zero_eq_eval_zero, h]
  ring

/-- Real polynomials commute with complex conjugation. -/
private theorem eval_conj (Q : ℝ[X]) (z : ℂ) :
    (Q.map Complex.ofRealHom).eval (conj z) = conj ((Q.map Complex.ofRealHom).eval z) := by
  change (Q.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((Q.map (algebraMap ℝ ℂ)).eval z)
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact aeval_conj Q z

/-- Cauchy-type bound for the roots of `P - t X²`, for a quartic `P`. -/
private theorem norm_le_of_eval_eq (P : ℂ[X]) (hN : P.natDegree = 4) {T : ℝ} {t z : ℂ}
    (ht : ‖t‖ ≤ T) (h : P.eval z = t * z ^ 2) :
    ‖z‖ ≤ max 1 ((T + ‖P.coeff 0‖ + ‖P.coeff 1‖ + ‖P.coeff 2‖ + ‖P.coeff 3‖) / ‖P.coeff 4‖) := by
  have h4 : P.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hev : P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 + P.coeff 3 * z ^ 3 +
      P.coeff 4 * z ^ 4 := by
    rw [eval_eq_sum_range, hN]
    simp [Finset.sum_range_succ]
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact le_max_of_le_left hz
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ (norm_pos_iff.2 h4)]
  have key : P.coeff 4 * z ^ 4 = t * z ^ 2 - P.coeff 0 - P.coeff 1 * z - P.coeff 2 * z ^ 2 -
      P.coeff 3 * z ^ 3 := by
    rw [← h, hev]
    ring
  have hn := congrArg norm key
  have e1 := norm_sub_le (t * z ^ 2 - P.coeff 0 - P.coeff 1 * z - P.coeff 2 * z ^ 2)
    (P.coeff 3 * z ^ 3)
  have e2 := norm_sub_le (t * z ^ 2 - P.coeff 0 - P.coeff 1 * z) (P.coeff 2 * z ^ 2)
  have e3 := norm_sub_le (t * z ^ 2 - P.coeff 0) (P.coeff 1 * z)
  have e4 := norm_sub_le (t * z ^ 2) (P.coeff 0)
  simp only [norm_mul, norm_pow] at hn e1 e2 e3 e4
  set y := ‖z‖
  have hy3 : 0 < y ^ 3 := by positivity
  have h23 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hz.le (by norm_num)
  have h13 : y ≤ y ^ 3 := by
    simpa using pow_le_pow_right₀ hz.le (show 1 ≤ 3 by norm_num)
  have h03 : 1 ≤ y ^ 3 := one_le_pow₀ hz.le
  have k1 : ‖t‖ * y ^ 2 ≤ T * y ^ 3 :=
    mul_le_mul ht h23 (by positivity) ((norm_nonneg _).trans ht)
  have k2 : ‖P.coeff 0‖ ≤ ‖P.coeff 0‖ * y ^ 3 := le_mul_of_one_le_right (norm_nonneg _) h03
  have k3 : ‖P.coeff 1‖ * y ≤ ‖P.coeff 1‖ * y ^ 3 := mul_le_mul_of_nonneg_left h13 (norm_nonneg _)
  have k4 : ‖P.coeff 2‖ * y ^ 2 ≤ ‖P.coeff 2‖ * y ^ 3 :=
    mul_le_mul_of_nonneg_left h23 (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ hy3
  nlinarith

/-- The configuration of Lemma 7 at a real parameter `t`: the roots of `P - t X²` are two
real roots `a`, `c` and a conjugate pair `u`, `conj u` with `Im u > 0`, and
`|a| < |u| < |c|`. -/
private def ConjFactor (P : ℂ[X]) (t a c u : ℂ) : Prop :=
  P - C t * X ^ 2 = C P.leadingCoeff * ((X - C a) * (X - C c) * (X - C u) * (X - C (conj u))) ∧
    a.im = 0 ∧ c.im = 0 ∧ 0 < u.im ∧ ‖a‖ < ‖u‖ ∧ ‖u‖ < ‖c‖

/-- The roots of `P - t X²` in a `ConjFactor` configuration. -/
private theorem eq_of_conjFactor {P : ℂ[X]} (hP : P.leadingCoeff ≠ 0) {t a c u z : ℂ}
    (h : ConjFactor P t a c u) (hz : P.eval z = t * z ^ 2) :
    z = a ∨ z = c ∨ z = u ∨ z = conj u := by
  have h0 := congrArg (eval z) h.1
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hz, sub_self] at h0
  rcases mul_eq_zero.1 h0.symm with h1 | h1
  · exact absurd h1 hP
  rcases mul_eq_zero.1 h1 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h1 | h1
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h1))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h1)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.1 h1)))

/-- In a `ConjFactor` configuration, `u` is the only root in the upper half plane. -/
private theorem eq_of_conjFactor_of_im_pos {P : ℂ[X]} (hP : P.leadingCoeff ≠ 0) {t a c u z : ℂ}
    (h : ConjFactor P t a c u) (hz : P.eval z = t * z ^ 2) (hzi : 0 < z.im) : z = u := by
  have ha := h.2.1
  have hc := h.2.2.1
  have hu := h.2.2.2.1
  rcases eq_of_conjFactor hP h hz with e | e | e | e
  · rw [e] at hzi
    linarith
  · rw [e] at hzi
    linarith
  · exact e
  · rw [e, Complex.conj_im] at hzi
    linarith

/-- The sorted root vector of a `ConjFactor` configuration. -/
private theorem sorted_of_conjFactor {P : ℂ[X]} {t a c u : ℂ} (h : ConjFactor P t a c u) :
    P - C t * X ^ 2 = C P.leadingCoeff * ∏ i, (X - C ((![a, u, conj u, c] : Fin 4 → ℂ) i)) ∧
      Monotone fun i => ‖(![a, u, conj u, c] : Fin 4 → ℂ) i‖ := by
  obtain ⟨hf, -, -, -, hau, huc⟩ := h
  refine ⟨?_, Fin.monotone_iff_le_succ.2 fun i => ?_⟩
  · rw [hf, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    ring
  · fin_cases i <;> simp [hau.le, huc.le]

/-- A `ConjFactor` configuration is a central tie, so the parameter lies in `Λ`. -/
private theorem mem_of_conjFactor {P : ℂ[X]} (hPN : P.natDegree = 4) (hP0 : P.coeff 0 ≠ 0)
    {t a c u : ℂ} (h : ConjFactor P t a c u) : t ∈ bandedLimitSet P 2 := by
  obtain ⟨hf, hmono⟩ := sorted_of_conjFactor h
  exact (mem_bandedLimitSet_two_iff P hPN hP0 t _ hf hmono).2 (by simp)


/-- The four entries of a `ConjFactor` configuration are roots. -/
private theorem eval_of_conjFactor {P : ℂ[X]} {t a c u z : ℂ} (h : ConjFactor P t a c u)
    (hz : z = a ∨ z = c ∨ z = u) : P.eval z = t * z ^ 2 := by
  have h0 := congrArg (eval z) h.1
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h0
  rcases hz with rfl | rfl | rfl <;> simp only [sub_self, mul_zero, zero_mul] at h0 <;>
    linear_combination h0

/-- A `ConjFactor` configuration is determined by the parameter. -/
private theorem conjFactor_unique {P : ℂ[X]} (hP : P.leadingCoeff ≠ 0) {t a c u a' c' u' : ℂ}
    (h : ConjFactor P t a c u) (h' : ConjFactor P t a' c' u') : u' = u ∧ c' = c := by
  have hu : u' = u := eq_of_conjFactor_of_im_pos hP h
    (eval_of_conjFactor h' (Or.inr (Or.inr rfl))) h'.2.2.2.1
  refine ⟨hu, ?_⟩
  have hgt : ‖u‖ < ‖c'‖ := hu ▸ h'.2.2.2.2.2
  have hau := h.2.2.2.2.1
  rcases eq_of_conjFactor hP h (eval_of_conjFactor h' (Or.inr (Or.inl rfl))) with e | e | e | e
  · rw [e] at hgt
    linarith
  · exact e
  · rw [e] at hgt
    exact absurd hgt (lt_irrefl _)
  · rw [e, Complex.norm_conj] at hgt
    exact absurd hgt (lt_irrefl _)

/-- **Local branches at a `ConjFactor` configuration.** Near a real parameter `x` where the
roots of `P - x X²` are `a, c, u, conj u` as in `ConjFactor`, there are continuous root branches
`G 0`, `G 1`, `G 3` through `a`, `u`, `c`, the branch through `u` has the implicit derivative,
and the configuration persists at all nearby real parameters. -/
private theorem local_branches (P : ℂ[X]) (hPN : P.natDegree = 4) (hP0 : P.coeff 0 ≠ 0)
    (hPc : ∀ z, P.eval (conj z) = conj (P.eval z)) (x : ℝ) {a c u : ℂ}
    (h : ConjFactor P x a c u) :
    ∃ G : Fin 4 → ℂ → ℂ, (∀ i, ContinuousAt (G i) x) ∧ G 0 x = a ∧ G 1 x = u ∧ G 3 x = c ∧
      HasDerivAt (G 1) (u ^ 2 / (P.derivative.eval u - 2 * x * u)) x ∧
      ∀ᶠ t : ℝ in 𝓝 x, ConjFactor P t (G 0 t) (G 3 t) (G 1 t) := by
  obtain ⟨hf', hmono⟩ := sorted_of_conjFactor h
  obtain ⟨-, ha, hc, hu, hau, huc⟩ := h
  set w : Fin 4 → ℂ := ![a, u, conj u, c] with hw
  have hne {z y : ℂ} (h : z.im ≠ y.im) : z ≠ y := fun e => h (by rw [e])
  have hcu : (conj u).im < 0 := by rw [Complex.conj_im]; linarith
  have hinj : Function.Injective w :=
    injective_vec4 (hne (by rw [ha]; exact hu.ne)) (hne (by rw [ha]; exact hcu.ne'))
      (fun e => by rw [e] at hau; linarith) (hne (by linarith)) (hne (by rw [hc]; exact hu.ne'))
      (hne (by rw [hc]; exact hcu.ne))
  have hroot (i : Fin 4) : P.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf'
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  obtain ⟨G, V, hV, hGc, hGx, hGinj, hGr, hGd⟩ :=
    exists_root_branches P hPN x w hinj (fun i => ne_zero_of_eval_eq hP0 (hroot i)) hf'
  have hGca (i : Fin 4) : ContinuousAt (G i) x := (hGc i).continuousAt hV
  have hconjV : (starRingEnd ℂ) ⁻¹' V ∈ 𝓝 (x : ℂ) := by
    have h := Complex.continuous_conj.continuousAt (x := (x : ℂ))
    rw [ContinuousAt, Complex.conj_ofReal] at h
    exact h hV
  have hσ (j : Fin 4) :
      ∀ᶠ z in 𝓝 (x : ℂ), conj (G ((![0, 2, 1, 3] : Fin 4 → Fin 4) j) (conj z)) = G j z := by
    refine eventually_eq_root_branch P hPN hinj hV hGc hGx hGinj hGr
      (h := fun z => conj (G ((![0, 2, 1, 3] : Fin 4 → Fin 4) j) (conj z))) ?_ ?_ ?_
    · refine Complex.continuous_conj.continuousAt.comp (ContinuousAt.comp (g := G _) ?_
        Complex.continuous_conj.continuousAt)
      rw [Complex.conj_ofReal]
      exact hGca _
    · simp only [Complex.conj_ofReal, hGx]
      fin_cases j
      · simp [hw, Complex.conj_eq_iff_im.2 ha]
      · simp [hw]
      · simp [hw]
      · simp [hw, Complex.conj_eq_iff_im.2 hc]
    · filter_upwards [hconjV] with z hz
      rw [hPc, hGr _ hz, map_mul, map_pow, Complex.conj_conj]
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ V ∧
      (∀ j, conj (G ((![0, 2, 1, 3] : Fin 4 → Fin 4) j) (conj z)) = G j z) ∧
      ‖G 0 z‖ < ‖G 1 z‖ ∧ ‖G 1 z‖ < ‖G 3 z‖ ∧ 0 < (G 1 z).im := by
    refine Filter.Eventually.and hV ((eventually_all.2 hσ).and (((hGca 0).norm.eventually_lt
      (hGca 1).norm (by simpa [hGx, hw] using hau)).and (((hGca 1).norm.eventually_lt (hGca 3).norm
      (by simpa [hGx, hw] using huc)).and (continuousAt_const.eventually_lt
      (Complex.continuous_im.continuousAt.comp (hGca 1)) (by simpa [hGx, hw] using hu)))))
  refine ⟨G, hGca, by simp [hGx, hw], by simp [hGx, hw], by simp [hGx, hw],
    by simpa [hw] using hGd 1, ?_⟩
  filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually hev] with t
    ⟨htV, hcj, h01, h13, him⟩
  have hcj' (j : Fin 4) := hcj j
  simp only [Complex.conj_ofReal] at hcj'
  have h2 : G 2 t = conj (G 1 t) := by simpa using (hcj' 2).symm
  have hfac := eq_prod_of_roots P hPN t _ (hGinj t htV) (hGr t htV)
  rw [Fin.prod_univ_four, h2] at hfac
  refine ⟨by rw [hfac]; ring, ?_, ?_, him, h01, h13⟩
  · exact Complex.conj_eq_iff_im.1 (by simpa using hcj' 0)
  · exact Complex.conj_eq_iff_im.1 (by simpa using hcj' 3)


/-- `ConjFactor` form of Lemma 7 at an interior point of `Λ ∩ ℝ`. -/
private theorem conjFactor_of_mem_interior (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2) :
    ∃ a c u : ℂ, ConjFactor (Q.map Complex.ofRealHom) x a c u := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hlc : P.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by rw [hPN]; norm_num))
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hPN two_pos (x : ℂ)
  obtain ⟨h1, hw2, hlow, hhigh⟩ :=
    central_pair_of_mem_interior Q hN hQ0 hreal hsym x hε hx w hf hmono
  have h12 : ‖w 1‖ = ‖w 2‖ := by rw [hw2, Complex.norm_conj]
  have hroot (i : Fin 4) : P.eval (w i) = x * w i ^ 2 := by
    have h := congrArg (eval (w i)) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at h
    linear_combination h
  have hreal_of (i : Fin 4) (hi : ∀ j, ‖w j‖ = ‖w i‖ → j = i) : (w i).im = 0 := by
    obtain ⟨j, hj⟩ := exists_eq_of_isRoot P x hlc w hf (conj (w i))
      (by rw [hP, eval_conj, ← hP, hroot, map_mul, map_pow, Complex.conj_ofReal])
    have hji := hi j (by rw [hj, Complex.norm_conj])
    rw [hji] at hj
    exact Complex.conj_eq_iff_im.1 hj.symm
  have n20 : ‖w 2‖ ≠ ‖w 0‖ := by rw [← h12]; exact hlow.ne'
  have n30 : ‖w 3‖ ≠ ‖w 0‖ := (by linarith : ‖w 0‖ < ‖w 3‖).ne'
  have n13 : ‖w 1‖ ≠ ‖w 3‖ := by rw [h12]; exact hhigh.ne
  have h0 : (w 0).im = 0 := hreal_of 0 fun j hj => by
    fin_cases j
    · rfl
    · exact absurd hj hlow.ne'
    · exact absurd hj n20
    · exact absurd hj n30
  have h3 : (w 3).im = 0 := hreal_of 3 fun j hj => by
    fin_cases j
    · exact absurd hj n30.symm
    · exact absurd hj n13
    · exact absurd hj hhigh.ne
    · rfl
  rcases lt_or_gt_of_ne h1 with hneg | hpos
  · refine ⟨w 0, w 3, w 2, ?_, h0, h3, ?_, h12 ▸ hlow, hhigh⟩
    · rw [hf, Fin.prod_univ_four, hw2, Complex.conj_conj]
      ring
    · rw [hw2, Complex.conj_im]
      linarith
  · refine ⟨w 0, w 3, w 1, ?_, h0, h3, hpos, hlow, h12 ▸ hhigh⟩
    rw [hf, Fin.prod_univ_four, hw2]
    ring

/-- **Lemma 7, root form.** If `Λ ⊆ ℝ`, `Q` is not symmetrizable and `x` is an interior point of
`Λ ∩ ℝ`, then `Q - x X² = q₄ (X - a) (X - c) (X - u) (X - conj u)` with real `a`, `c`,
`Im u > 0` and `|a| < |u| < |c|`. -/
theorem exists_conj_factor_of_mem_interior (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2) :
    ∃ a c : ℝ, ∃ u : ℂ, Q.map Complex.ofRealHom - C (x : ℂ) * X ^ 2 =
        C (Q.map Complex.ofRealHom).leadingCoeff *
          ((X - C (a : ℂ)) * (X - C (c : ℂ)) * (X - C u) * (X - C (conj u))) ∧
      0 < u.im ∧ |a| < ‖u‖ ∧ ‖u‖ < |c| := by
  obtain ⟨a, c, u, hf, ha, hc, hu, hau, huc⟩ :=
    conjFactor_of_mem_interior Q hN hQ0 hreal hsym x hε hx
  have ea : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [ha])
  have ec : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc])
  refine ⟨a.re, c.re, u, by rw [← ea, ← ec]; exact hf, hu, ?_, ?_⟩
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← ea]
    exact hau
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← ec]
    exact huc

/-- The phase of the upper central root has a nonzero derivative at each interior point. -/
private theorem hasDerivAt_arg (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (u : ℝ → ℂ)
    (hu : ∀ t ∈ Set.Ioo α β, (Q.map Complex.ofRealHom).eval (u t) = t * u t ^ 2 ∧ 0 < (u t).im)
    {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    ∃ d : ℝ, HasDerivAt (fun t => Complex.arg (u t)) d x ∧ d ≠ 0 := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hlc : P.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by rw [hPN]; norm_num))
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hε : 0 < min (x - α) (β - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have hxI : ∀ t : ℝ, |t - x| < min (x - α) (β - x) → (t : ℂ) ∈ bandedLimitSet P 2 :=
    fun t ht => hI t ⟨by linarith [abs_lt.1 (ht.trans_le (min_le_left _ _))],
      by linarith [abs_lt.1 (ht.trans_le (min_le_right _ _))]⟩
  obtain ⟨a, c, v, h⟩ := conjFactor_of_mem_interior Q hN hQ0 hreal hsym x hε hxI
  have hvx : u x = v := eq_of_conjFactor_of_im_pos hlc h (hu x hx).1 (hu x hx).2
  obtain ⟨G, -, -, hG1, -, hGd, hev⟩ := local_branches P hPN hP0 (eval_conj Q) x h
  have heq : ∀ᶠ t in 𝓝 x, u t = G 1 t := by
    filter_upwards [hev, Ioo_mem_nhds hx.1 hx.2] with t ht htI
    exact eq_of_conjFactor_of_im_pos hlc ht (hu t htI).1 (hu t htI).2
  have hv0 : v ≠ 0 := fun e => by
    have := h.2.2.2.1
    rw [e, Complex.zero_im] at this
    exact lt_irrefl _ this
  have hd1 : HasDerivAt (fun t : ℝ => G 1 t)
      (v ^ 2 / (P.derivative.eval v - 2 * x * v)) x := hGd.comp_ofReal
  have hd2 := hd1.clog_real (by rw [hG1, Complex.mem_slitPlane_iff]; exact Or.inr h.2.2.2.1.ne')
  have hd3 := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x hd2
  simp only [Function.comp_def, Complex.imCLM_apply, Complex.log_im, hG1] at hd3
  refine ⟨_, hd3.congr_of_eventuallyEq (by
    filter_upwards [heq] with t ht
    rw [ht]), ?_⟩
  obtain ⟨hf, hmono⟩ := sorted_of_conjFactor h
  have hne := im_logDeriv_ne_zero_of_mem_interior Q hN hQ0 hreal hsym x hε hxI _ hf hmono
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hne
  rw [← hP] at hne
  convert hne using 2
  field_simp

/-- **Lemma 8: strictly monotone phase.** Let `Λ ⊆ ℝ`, `Q` not symmetrizable, and let the open
interval `(α, β)` lie in `Λ`. If `u t` is a root of `Q - t X²` in the upper half plane for each
`t ∈ (α, β)` (by Lemma 7 it is the upper central root, and it is unique), then its argument
`θ(t) = arg (u t)` is strictly monotone on `(α, β)`.

At every point `θ` is differentiable with `θ' ≠ 0` (`im_logDeriv_ne_zero_of_mem_interior`),
so Darboux's theorem gives a constant sign of `θ'`. -/
theorem strictMonoOn_or_strictAntiOn_arg (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (u : ℝ → ℂ)
    (hu : ∀ t ∈ Set.Ioo α β, (Q.map Complex.ofRealHom).eval (u t) = t * u t ^ 2 ∧ 0 < (u t).im) :
    StrictMonoOn (fun t => Complex.arg (u t)) (Set.Ioo α β) ∨
      StrictAntiOn (fun t => Complex.arg (u t)) (Set.Ioo α β) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo α β) :
      HasDerivAt (fun t => Complex.arg (u t)) (deriv (fun t => Complex.arg (u t)) x) x ∧
        deriv (fun t => Complex.arg (u t)) x ≠ 0 := by
    obtain ⟨d, hd, hd0⟩ := hasDerivAt_arg Q hN hQ0 hreal hsym hI u hu hx
    rw [hd.deriv]
    exact ⟨hd, hd0⟩
  have hcont : ContinuousOn (fun t => Complex.arg (u t)) (Set.Ioo α β) :=
    fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo α β)
    (fun x hx => (hd x hx).1.hasDerivWithinAt) (m := 0) (fun x hx => (hd x hx).2) with h | h
  · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Ioo α β) hcont (by rwa [interior_Ioo]))
  · exact Or.inl (strictMonoOn_of_deriv_pos (convex_Ioo α β) hcont (by rwa [interior_Ioo]))


/-! ### Lemma 8: the endpoints -/

/-- A point of the upper half plane has argument in `(0, π)`. -/
private theorem arg_mem_Ioo {z : ℂ} (hz : 0 < z.im) : Complex.arg z ∈ Set.Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  linarith

/-- **Endpoint step of Lemma 8.** Let `e` be a real point that is not interior to `Λ ∩ ℝ`, and
let real parameters `s n → e` carry `ConjFactor` configurations whose upper roots have
arguments tending to `L ∈ (0, π)`. Then the limiting configuration at `e` is again a nonreal
central pair with strict gaps (Lemmas 5 and 6 exclude equal moduli), so the real points near
`e` all lie in `Λ`, which is absurd. -/
private theorem false_of_tendsto_endpoint (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {e : ℝ}
    (he : ∀ δ > 0, ∃ t : ℝ, |t - e| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (s : ℕ → ℝ) (a c u : ℕ → ℂ) (hs : Tendsto s atTop (𝓝 e))
    (hfac : ∀ n, ConjFactor (Q.map Complex.ofRealHom) (s n) (a n) (c n) (u n)) {L : ℝ}
    (hL0 : 0 < L) (hLπ : L < Real.pi)
    (harg : Tendsto (fun n => Complex.arg (u n)) atTop (𝓝 L)) : False := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  -- the roots stay bounded
  obtain ⟨T, hT⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto s hs)
  set K := max 1 ((T + ‖P.coeff 0‖ + ‖P.coeff 1‖ + ‖P.coeff 2‖ + ‖P.coeff 3‖) / ‖P.coeff 4‖)
  have hK {n : ℕ} {z : ℂ} (hz : z = a n ∨ z = c n ∨ z = u n) : ‖z‖ ≤ K := by
    refine norm_le_of_eval_eq P hPN ?_ (eval_of_conjFactor (hfac n) hz)
    rw [Complex.norm_real]
    exact hT _ ⟨n, rfl⟩
  have hyK (n : ℕ) : (![a n, c n, u n] : Fin 3 → ℂ) ∈ closedBall (0 : Fin 3 → ℂ) K := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)]
    intro i
    fin_cases i
    · exact hK (Or.inl rfl)
    · exact hK (Or.inr (Or.inl rfl))
    · exact hK (Or.inr (Or.inr rfl))
  obtain ⟨v, -, φ, hφ, hv⟩ := tendsto_subseq_of_bounded isBounded_closedBall hyK
  have hcomp (i : Fin 3) :
      Tendsto (fun n => (![a (φ n), c (φ n), u (φ n)] : Fin 3 → ℂ) i) atTop (𝓝 (v i)) :=
    ((continuous_apply i).tendsto v).comp hv
  have ha' : Tendsto (fun n => a (φ n)) atTop (𝓝 (v 0)) := by simpa using hcomp 0
  have hc' : Tendsto (fun n => c (φ n)) atTop (𝓝 (v 1)) := by simpa using hcomp 1
  have hu' : Tendsto (fun n => u (φ n)) atTop (𝓝 (v 2)) := by simpa using hcomp 2
  have hs' : Tendsto (fun n => (s (φ n) : ℂ)) atTop (𝓝 (e : ℂ)) :=
    (Complex.continuous_ofReal.tendsto e).comp (hs.comp hφ.tendsto_atTop)
  -- the limiting factorization
  have hlim : P - C (e : ℂ) * X ^ 2 = C P.leadingCoeff *
      ((X - C (v 0)) * (X - C (v 1)) * (X - C (v 2)) * (X - C (conj (v 2)))) := by
    refine Polynomial.funext fun z => ?_
    have h3 (n : ℕ) : P.eval z - s (φ n) * z ^ 2 = P.leadingCoeff *
        ((z - a (φ n)) * (z - c (φ n)) * (z - u (φ n)) * (z - conj (u (φ n)))) := by
      have h0 := congrArg (eval z) (hfac (φ n)).1
      simpa only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] using h0
    have h1 : Tendsto (fun n => P.eval z - s (φ n) * z ^ 2) atTop
        (𝓝 (P.eval z - e * z ^ 2)) := tendsto_const_nhds.sub (hs'.mul_const _)
    have h2 : Tendsto (fun n => P.leadingCoeff *
        ((z - a (φ n)) * (z - c (φ n)) * (z - u (φ n)) * (z - conj (u (φ n))))) atTop
        (𝓝 (P.leadingCoeff * ((z - v 0) * (z - v 1) * (z - v 2) * (z - conj (v 2))))) :=
      tendsto_const_nhds.mul ((((tendsto_const_nhds.sub ha').mul
        (tendsto_const_nhds.sub hc')).mul (tendsto_const_nhds.sub hu')).mul
        (tendsto_const_nhds.sub ((Complex.continuous_conj.tendsto _).comp hu')))
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    exact tendsto_nhds_unique h1 (h2.congr fun n => (h3 n).symm)
  -- the limiting roots
  have him0 : (v 0).im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ha')
    (tendsto_const_nhds.congr fun n => ((hfac (φ n)).2.1).symm)
  have him1 : (v 1).im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hc')
    (tendsto_const_nhds.congr fun n => ((hfac (φ n)).2.2.1).symm)
  have hv2root : P.eval (v 2) = e * v 2 ^ 2 := by
    have h0 := congrArg (eval (v 2)) hlim
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_self, mul_zero, zero_mul] at h0
    linear_combination h0
  have hv20 : v 2 ≠ 0 := ne_zero_of_eval_eq hP0 hv2root
  have him2 : 0 < (v 2).im := by
    have h1 : Tendsto (fun n => ‖u (φ n)‖ * Real.sin (Complex.arg (u (φ n)))) atTop
        (𝓝 (‖v 2‖ * Real.sin L)) :=
      hu'.norm.mul ((Real.continuous_sin.tendsto L).comp (harg.comp hφ.tendsto_atTop))
    simp only [Complex.norm_mul_sin_arg] at h1
    rw [tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hu') h1]
    exact mul_pos (norm_pos_iff.2 hv20) (Real.sin_pos_of_pos_of_lt_pi hL0 hLπ)
  have hle0 : ‖v 0‖ ≤ ‖v 2‖ :=
    le_of_tendsto_of_tendsto' ha'.norm hu'.norm fun n => (hfac (φ n)).2.2.2.2.1.le
  have hle1 : ‖v 2‖ ≤ ‖v 1‖ :=
    le_of_tendsto_of_tendsto' hu'.norm hc'.norm fun n => (hfac (φ n)).2.2.2.2.2.le
  -- strict gaps, by Lemmas 5 and 6
  have e0 : ((v 0).re : ℂ) = v 0 := Complex.ext (by simp) (by simp [him0])
  have e1 : ((v 1).re : ℂ) = v 1 := Complex.ext (by simp) (by simp [him1])
  have hn0 : ‖v 0‖ = |(v 0).re| := by rw [← Real.norm_eq_abs, ← Complex.norm_real, e0]
  have hn1 : ‖v 1‖ = |(v 1).re| := by rw [← Real.norm_eq_abs, ← Complex.norm_real, e1]
  have hnr (h : ∃ t ∈ bandedLimitSet P 2, t.im ≠ 0) : False := by
    obtain ⟨t, ht, him⟩ := h
    exact him (hreal t ht)
  have hfour (h0 : ‖v 0‖ = ‖v 2‖) (h1 : ‖v 2‖ = ‖v 1‖) : False := by
    refine hsym ⟨‖v 2‖, norm_pos_iff.2 hv20, symmetrizable_of_four_equal_moduli Q hN e
      ![v 0, v 1, v 2, conj (v 2)] ?_ (norm_pos_iff.2 hv20) (fun i => ?_) hreal⟩
    · rw [← hP, hlim, Fin.prod_univ_four]
      rfl
    · fin_cases i
      · exact h0
      · exact h1.symm
      · rfl
      · exact Complex.norm_conj _
  have hlt0 : ‖v 0‖ < ‖v 2‖ := by
    refine lt_of_le_of_ne hle0 fun h0 => ?_
    by_cases h1 : ‖v 2‖ = ‖v 1‖
    · exact hfour h0 h1
    · refine hnr (exists_im_ne_zero_mem_bandedLimitSet_of_triple Q hN hQ0 e (v 2) (v 0).re
        (v 1).re ?_ him2.ne' (by rw [← h0, hn0]) (by rw [← hn0, ← hn1, h0]; exact Ne.symm h1))
      rw [← hP, hlim, e0, e1]
      ring
  have hlt1 : ‖v 2‖ < ‖v 1‖ := by
    refine lt_of_le_of_ne hle1 fun h1 => ?_
    refine hnr (exists_im_ne_zero_mem_bandedLimitSet_of_triple Q hN hQ0 e (v 2) (v 1).re
      (v 0).re ?_ him2.ne' (by rw [h1, hn1]) (by rw [← hn0, ← hn1, ← h1]; exact hlt0.ne))
    rw [← hP, hlim, e0, e1]
    ring
  -- the configuration persists past `e`
  obtain ⟨G, -, -, -, -, -, hev⟩ := local_branches P hPN hP0 (eval_conj Q) e
    (a := v 0) (c := v 1) (u := v 2) ⟨hlim, him0, him1, him2, hlt0, hlt1⟩
  obtain ⟨δ, hδ, hδΛ⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t, ht, htΛ⟩ := he δ hδ
  exact htΛ (mem_of_conjFactor hPN hP0 (hδΛ (by rwa [Real.dist_eq])))


/-- Points of an open interval in `Λ` are interior points of `Λ ∩ ℝ`. -/
private theorem forall_mem_of_mem_Ioo {S : Set ℂ} {α β x : ℝ}
    (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ S) (hx : x ∈ Set.Ioo α β) :
    ∃ ε > 0, ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ S :=
  ⟨min (x - α) (β - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun t ht =>
    hI t ⟨by linarith [abs_lt.1 (ht.trans_le (min_le_left _ _))],
      by linarith [abs_lt.1 (ht.trans_le (min_le_right _ _))]⟩⟩

/-- `ConjFactor` at a point of an open interval in `Λ`, with the given upper root. -/
private theorem conjFactor_of_mem_Ioo (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (u : ℝ → ℂ)
    (hu : ∀ t ∈ Set.Ioo α β, (Q.map Complex.ofRealHom).eval (u t) = t * u t ^ 2 ∧ 0 < (u t).im)
    {x : ℝ} (hx : x ∈ Set.Ioo α β) :
    ∃ a c : ℂ, ConjFactor (Q.map Complex.ofRealHom) x a c (u x) := by
  have hlc : (Q.map Complex.ofRealHom).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_map]
    exact Complex.ofReal_ne_zero.2 (leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN))
  obtain ⟨ε, hε, hxI⟩ := forall_mem_of_mem_Ioo hI hx
  obtain ⟨a, c, v, h⟩ := conjFactor_of_mem_interior Q hN hQ0 hreal hsym x hε hxI
  rw [← eq_of_conjFactor_of_im_pos hlc h (hu x hx).1 (hu x hx).2] at h
  exact ⟨a, c, h⟩

/-- A limit `L ∈ (0, π)` of phases along a sequence in `(α, β)` is attained inside `(α, β)`,
when neither endpoint is interior to `Λ ∩ ℝ`. -/
private theorem exists_eq_of_tendsto_arg (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hα : ∀ δ > 0, ∃ t : ℝ, |t - α| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hβ : ∀ δ > 0, ∃ t : ℝ, |t - β| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (u : ℝ → ℂ)
    (hu : ∀ t ∈ Set.Ioo α β, (Q.map Complex.ofRealHom).eval (u t) = t * u t ^ 2 ∧ 0 < (u t).im)
    (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Set.Ioo α β) {L : ℝ} (hL0 : 0 < L) (hLπ : L < Real.pi)
    (hθ : Tendsto (fun n => Complex.arg (u (s n))) atTop (𝓝 L)) :
    ∃ x ∈ Set.Ioo α β, Complex.arg (u x) = L := by
  obtain ⟨x, hx, φ, hφ, hsφ⟩ :=
    isCompact_Icc.tendsto_subseq fun n => Set.Ioo_subset_Icc_self (hs n)
  have hθφ := hθ.comp hφ.tendsto_atTop
  choose a c hac using fun n => conjFactor_of_mem_Ioo Q hN hQ0 hreal hsym hI u hu (hs n)
  have hend {e : ℝ} (he : ∀ δ > 0, ∃ t : ℝ, |t - e| < δ ∧
      (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2) (hxe : x = e) : False :=
    false_of_tendsto_endpoint Q hN hQ0 hreal hsym he (s ∘ φ) (a ∘ φ) (c ∘ φ)
      (fun n => u (s (φ n))) (hxe ▸ hsφ) (fun n => hac (φ n)) hL0 hLπ hθφ
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact (hend hα h.symm).elim
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact (hend hβ h').elim
  refine ⟨x, ⟨h, h'⟩, tendsto_nhds_unique ?_ hθφ⟩
  obtain ⟨d, hd, -⟩ := hasDerivAt_arg Q hN hQ0 hreal hsym hI u hu ⟨h, h'⟩
  exact (hd.continuousAt.tendsto).comp hsφ

/-- **Lemma 8: the phase runs over `(0, π)`.** Let `Λ ⊆ ℝ`, `Q` not symmetrizable, and let
`(α, β)` be an open interval in `Λ` whose endpoints are not interior points of `Λ ∩ ℝ` (for
example, a connected component of the interior of `Λ ∩ ℝ`). If `u t` is a root of `Q - t X²`
in the upper half plane for each `t ∈ (α, β)`, then `t ↦ arg (u t)` maps `(α, β)` onto
`(0, π)`; by `strictMonoOn_or_strictAntiOn_arg` it is a strictly monotone bijection.

An extremal value in `(0, π)` would be approached either at an interior point, where it would
be a local extremum and contradict `θ' ≠ 0`, or at an endpoint, where the limiting nonreal
central pair would persist beyond the endpoint (`false_of_tendsto_endpoint`). -/
theorem image_arg_eq_Ioo (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hαβ : α < β)
    (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hα : ∀ δ > 0, ∃ t : ℝ, |t - α| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hβ : ∀ δ > 0, ∃ t : ℝ, |t - β| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (u : ℝ → ℂ)
    (hu : ∀ t ∈ Set.Ioo α β, (Q.map Complex.ofRealHom).eval (u t) = t * u t ^ 2 ∧ 0 < (u t).im) :
    (fun t => Complex.arg (u t)) '' Set.Ioo α β = Set.Ioo 0 Real.pi := by
  set θ : ℝ → ℝ := fun t => Complex.arg (u t) with hθ
  have hsub : θ '' Set.Ioo α β ⊆ Set.Ioo 0 Real.pi := by
    rintro _ ⟨t, ht, rfl⟩
    exact arg_mem_Ioo (hu t ht).2
  have hd (x : ℝ) (hx : x ∈ Set.Ioo α β) := hasDerivAt_arg Q hN hQ0 hreal hsym hI u hu hx
  have hcont : ContinuousOn θ (Set.Ioo α β) := fun x hx => by
    obtain ⟨d, hd, -⟩ := hd x hx
    exact hd.continuousAt.continuousWithinAt
  have hne : (θ '' Set.Ioo α β).Nonempty := (Set.nonempty_Ioo.2 hαβ).image θ
  have hbdd : BddAbove (θ '' Set.Ioo α β) := ⟨Real.pi, fun _ hy => (hsub hy).2.le⟩
  have hbdd' : BddBelow (θ '' Set.Ioo α β) := ⟨0, fun _ hy => (hsub hy).1.le⟩
  have hattain {L : ℝ} (hL0 : 0 < L) (hLπ : L < Real.pi) (y : ℕ → ℝ)
      (hy : Tendsto y atTop (𝓝 L)) (hyS : ∀ n, y n ∈ θ '' Set.Ioo α β) :
      ∃ x ∈ Set.Ioo α β, θ x = L := by
    choose s hs hsy using hyS
    exact exists_eq_of_tendsto_arg Q hN hQ0 hreal hsym hI hα hβ u hu s hs hL0 hLπ
      (hy.congr fun n => (hsy n).symm)
  have hsup : sSup (θ '' Set.Ioo α β) = Real.pi := by
    refine le_antisymm (csSup_le hne fun _ hy => (hsub hy).2.le) (not_lt.1 fun hlt => ?_)
    obtain ⟨y, -, hyt, hyS⟩ := exists_seq_tendsto_sSup hne hbdd
    obtain ⟨x, hx, hxS⟩ := hattain ((hsub hne.some_mem).1.trans_le (le_csSup hbdd hne.some_mem))
      hlt y hyt hyS
    obtain ⟨d, hdd, hd0⟩ := hd x hx
    refine hd0 (IsLocalMax.hasDerivAt_eq_zero ?_ hdd)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    change θ t ≤ θ x
    rw [hxS]
    exact le_csSup hbdd ⟨t, ht, rfl⟩
  have hinf : sInf (θ '' Set.Ioo α β) = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (le_csInf hne fun _ hy => (hsub hy).1.le)
    obtain ⟨y, -, hyt, hyS⟩ := exists_seq_tendsto_sInf hne hbdd'
    obtain ⟨x, hx, hxS⟩ := hattain hlt
      ((csInf_le hbdd' hne.some_mem).trans_lt (hsub hne.some_mem).2) y hyt hyS
    obtain ⟨d, hdd, hd0⟩ := hd x hx
    refine hd0 (IsLocalMin.hasDerivAt_eq_zero ?_ hdd)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    change θ x ≤ θ t
    rw [hxS]
    exact csInf_le hbdd' ⟨t, ht, rfl⟩
  refine Set.Subset.antisymm hsub fun y hy => ?_
  obtain ⟨p, hp, hyp⟩ := exists_lt_of_lt_csSup hne (hsup ▸ hy.2)
  obtain ⟨q, hq, hqy⟩ := exists_lt_of_csInf_lt hne (hinf ▸ hy.1)
  exact ((isPreconnected_Ioo.image θ hcont).Icc_subset hq hp) ⟨hqy.le, hyp.le⟩

/-- **Lemma 8: endpoint limits.** In the situation of `image_arg_eq_Ioo`, the phase
`θ(t) = arg (u t)` tends to `0` at one endpoint of `(α, β)` and to `π` at the other. -/
theorem tendsto_arg_of_mem_Ioo (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hαβ : α < β)
    (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hα : ∀ δ > 0, ∃ t : ℝ, |t - α| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hβ : ∀ δ > 0, ∃ t : ℝ, |t - β| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (u : ℝ → ℂ)
    (hu : ∀ t ∈ Set.Ioo α β, (Q.map Complex.ofRealHom).eval (u t) = t * u t ^ 2 ∧ 0 < (u t).im) :
    (Tendsto (fun t => Complex.arg (u t)) (𝓝[>] α) (𝓝 0) ∧
        Tendsto (fun t => Complex.arg (u t)) (𝓝[<] β) (𝓝 Real.pi)) ∨
      (Tendsto (fun t => Complex.arg (u t)) (𝓝[>] α) (𝓝 Real.pi) ∧
        Tendsto (fun t => Complex.arg (u t)) (𝓝[<] β) (𝓝 0)) := by
  have him := image_arg_eq_Ioo Q hN hQ0 hreal hsym hαβ hI hα hβ u hu
  have hne := Set.nonempty_Ioo.2 hαβ
  have hbdd : BddAbove ((fun t => Complex.arg (u t)) '' Set.Ioo α β) := by
    rw [him]
    exact bddAbove_Ioo
  have hbdd' : BddBelow ((fun t => Complex.arg (u t)) '' Set.Ioo α β) := by
    rw [him]
    exact bddBelow_Ioo
  rcases strictMonoOn_or_strictAntiOn_arg Q hN hQ0 hreal hsym hI u hu with h | h
  · have h1 := h.monotoneOn.tendsto_nhdsWithin_Ioo_right hne hbdd'
    have h2 := h.monotoneOn.tendsto_nhdsWithin_Ioo_left hne hbdd
    rw [him, csInf_Ioo Real.pi_pos] at h1
    rw [him, csSup_Ioo Real.pi_pos] at h2
    exact Or.inl ⟨h1, h2⟩
  · have h1 := h.antitoneOn.tendsto_nhdsWithin_Ioo_right hne hbdd
    have h2 := h.antitoneOn.tendsto_nhdsWithin_Ioo_left hne hbdd'
    rw [him, csSup_Ioo Real.pi_pos] at h1
    rw [him, csInf_Ioo Real.pi_pos] at h2
    exact Or.inr ⟨h1, h2⟩


/-! ### The balanced real-limit implication on an interval -/

/-- **The balanced five-diagonal real-limit implication, non-symmetrizable case, on an
interval.** Let `Q` be a real quartic with `Q(0) ≠ 0` such that `Λ ⊆ ℝ` and `Q` is not
symmetrizable. Let `(α, β)` be an open interval in `Λ` whose endpoints are not interior points
of `Λ ∩ ℝ`. Then every finite section `T_n(Q(z)/z²)` has `n` simple real eigenvalues, all in
`(α, β)`.

Lemmas 7 and 8 (`exists_conj_factor_of_mem_interior`, `strictMonoOn_or_strictAntiOn_arg`,
`image_arg_eq_Ioo`) turn the inverse of the phase into the Schur parametrization required by
`splits_charpoly_bandedSymbol_of_schurParam`. By Ullman's theorem `Λ` is connected, so `(α, β)`
is the interior of `Λ` (Theorem 1 of the manuscript); here the interval is a hypothesis, and
`FiveDiagonalUllman` removes it for real `Λ`. -/
theorem splits_charpoly_bandedSymbol_of_mem_Ioo (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {α β : ℝ} (hαβ : α < β)
    (hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hα : ∀ δ > 0, ∃ t : ℝ, |t - α| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (hβ : ∀ δ > 0, ∃ t : ℝ, |t - β| < δ ∧ (t : ℂ) ∉ bandedLimitSet (Q.map Complex.ofRealHom) 2)
    (n : ℕ) :
    (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.roots.Nodup ∧
      ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, α < z ∧ z < β := by
  set P := Q.map Complex.ofRealHom with hP
  have hPN : P.natDegree = 4 := by rw [hP, natDegree_map]; exact hN
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_map, Complex.ofRealHom_eq_coe]
    exact_mod_cast hQ0
  have hq4 : Q.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hlc4 : P.leadingCoeff = ((Q.coeff 4 : ℝ) : ℂ) := by
    rw [hP, leadingCoeff_map, leadingCoeff, hN]
    rfl
  have hlc : P.leadingCoeff ≠ 0 := by rw [hlc4]; exact_mod_cast hq4
  set I := Set.Ioo α β with hIdef
  have hex (t : ℝ) : ∃ a c u : ℂ, t ∈ I → ConjFactor P t a c u := by
    by_cases ht : t ∈ I
    · obtain ⟨ε, hε, hxI⟩ := forall_mem_of_mem_Ioo hI ht
      obtain ⟨a, c, u, h⟩ := conjFactor_of_mem_interior Q hN hQ0 hreal hsym t hε hxI
      exact ⟨a, c, u, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h ht⟩
  choose A Cc U hU using hex
  have hu : ∀ t ∈ I, P.eval (U t) = t * U t ^ 2 ∧ 0 < (U t).im := fun t ht =>
    ⟨eval_of_conjFactor (hU t ht) (Or.inr (Or.inr rfl)), (hU t ht).2.2.2.1⟩
  set θ : ℝ → ℝ := fun t => Complex.arg (U t) with hθ
  have himg : θ '' I = Set.Ioo 0 Real.pi := image_arg_eq_Ioo Q hN hQ0 hreal hsym hαβ hI hα hβ U hu
  have hmono := strictMonoOn_or_strictAntiOn_arg Q hN hQ0 hreal hsym hI U hu
  have hinj : Set.InjOn θ I := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  set J := Set.Ioo 0 Real.pi with hJ
  have hJimg {φ : ℝ} (hφ : φ ∈ J) : ∃ t ∈ I, θ t = φ := by
    rw [← himg] at hφ
    exact hφ
  set x : ℝ → ℝ := Function.invFunOn θ I with hx
  have hxmem {φ : ℝ} (hφ : φ ∈ J) : x φ ∈ I := Function.invFunOn_mem (hJimg hφ)
  have hθx {φ : ℝ} (hφ : φ ∈ J) : θ (x φ) = φ := Function.invFunOn_eq (hJimg hφ)
  have hθJ {t : ℝ} (ht : t ∈ I) : θ t ∈ J := himg ▸ ⟨t, ht, rfl⟩
  have hxθ {t : ℝ} (ht : t ∈ I) : x (θ t) = t := hinj (hxmem (hθJ ht)) ht (hθx (hθJ ht))
  -- monotonicity of the inverse
  have hxmono : StrictMonoOn x J ∨ StrictAntiOn x J := by
    rcases hmono with h | h
    · refine Or.inl fun a ha b hb hab => lt_of_not_ge fun hle => ?_
      have : θ (x b) ≤ θ (x a) := h.monotoneOn (hxmem hb) (hxmem ha) hle
      rw [hθx ha, hθx hb] at this
      linarith
    · refine Or.inr fun a ha b hb hab => lt_of_not_ge fun hle => ?_
      have : θ (x b) ≤ θ (x a) := h.antitoneOn (hxmem ha) (hxmem hb) hle
      rw [hθx ha, hθx hb] at this
      linarith
  -- continuity of the inverse
  have hxcont {φ0 : ℝ} (hφ0 : φ0 ∈ J) : ContinuousAt x φ0 := by
    have h0 := hxmem hφ0
    rcases hxmono with h | h
    · exact h.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hφ0.1 hφ0.2)
        (mem_of_superset (Ioo_mem_nhds h0.1 h0.2) fun t ht => ⟨θ t, hθJ ht, hxθ ht⟩)
    · have hneg : StrictMonoOn (fun φ => -x φ) J := fun a ha b hb hab => neg_lt_neg (h ha hb hab)
      have hc := hneg.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hφ0.1 hφ0.2)
        (mem_of_superset (Ioo_mem_nhds (neg_lt_neg h0.2) (neg_lt_neg h0.1)) fun y hy => by
          have hyI : -y ∈ I := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          exact ⟨θ (-y), hθJ hyI, by simp only; rw [hxθ hyI, neg_neg]⟩)
      simpa using hc.neg
  -- continuity of the roots on `(α, β)`
  have hcont {t0 : ℝ} (ht0 : t0 ∈ I) :
      ContinuousAt (fun t => U t) t0 ∧ ContinuousAt (fun t => Cc t) t0 := by
    obtain ⟨G, hGc, -, -, -, -, hev⟩ := local_branches P hPN hP0 (eval_conj Q) t0 (hU t0 ht0)
    have heq : ∀ᶠ t in 𝓝 t0, U t = G 1 t ∧ Cc t = G 3 t := by
      filter_upwards [hev, Ioo_mem_nhds ht0.1 ht0.2] with t ht htI
      exact conjFactor_unique hlc ht (hU t htI)
    refine ⟨((hGc 1).comp Complex.continuous_ofReal.continuousAt).congr ?_,
      ((hGc 3).comp Complex.continuous_ofReal.continuousAt).congr ?_⟩
    · filter_upwards [heq] with t ht
      exact ht.1.symm
    · filter_upwards [heq] with t ht
      exact ht.2.symm
  -- the Schur parametrization
  set r : ℝ → ℝ := fun φ => ‖U (x φ)‖ with hr
  set a : ℝ → ℝ := fun φ => (A (x φ)).re / r φ with ha
  set c : ℝ → ℝ := fun φ => (Cc (x φ)).re / r φ with hc
  have hrpos {φ : ℝ} (hφ : φ ∈ J) : 0 < r φ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := (hU _ (hxmem hφ)).2.2.2.1
    rw [h0, Complex.zero_im] at this
    exact lt_irrefl _ this
  have hA {φ : ℝ} (hφ : φ ∈ J) : (((A (x φ)).re : ℝ) : ℂ) = A (x φ) :=
    Complex.ext (by simp) (by simp [(hU _ (hxmem hφ)).2.1])
  have hC {φ : ℝ} (hφ : φ ∈ J) : (((Cc (x φ)).re : ℝ) : ℂ) = Cc (x φ) :=
    Complex.ext (by simp) (by simp [(hU _ (hxmem hφ)).2.2.1])
  have hnA {φ : ℝ} (hφ : φ ∈ J) : ‖A (x φ)‖ = |(A (x φ)).re| := by
    conv_lhs => rw [← hA hφ]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnC {φ : ℝ} (hφ : φ ∈ J) : ‖Cc (x φ)‖ = |(Cc (x φ)).re| := by
    conv_lhs => rw [← hC hφ]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have ha1 : ∀ φ ∈ J, |a φ| < 1 := fun φ hφ => by
    rw [ha, abs_div, abs_of_pos (hrpos hφ), div_lt_one (hrpos hφ), ← hnA hφ]
    exact (hU _ (hxmem hφ)).2.2.2.2.1
  have hc1 : ∀ φ ∈ J, 1 < |c φ| := fun φ hφ => by
    rw [hc, abs_div, abs_of_pos (hrpos hφ), one_lt_div (hrpos hφ), ← hnC hφ]
    exact (hU _ (hxmem hφ)).2.2.2.2.2
  have hccont : ContinuousOn c J := fun φ hφ =>
    ((Complex.continuous_re.continuousAt.comp ((hcont (hxmem hφ)).2.comp (hxcont hφ))).div
      ((hcont (hxmem hφ)).1.comp (hxcont hφ)).norm (hrpos hφ).ne').continuousWithinAt
  have hroot : ∀ φ ∈ J, P - C (x φ : ℂ) * X ^ 2 =
      C ((Q.coeff 4 : ℝ) : ℂ) * ((X - C ((r φ : ℂ) * a φ)) * (X - C ((r φ : ℂ) * c φ)) *
        (X - C ((r φ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) *
        (X - C ((r φ : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I)))) := fun φ hφ => by
    have hr0 : (r φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hrpos hφ).ne'
    have h1 : (r φ : ℂ) * (a φ : ℂ) = A (x φ) := by
      rw [← hA hφ, ha]
      push_cast
      field_simp
    have h2 : (r φ : ℂ) * (c φ : ℂ) = Cc (x φ) := by
      rw [← hC hφ, hc]
      push_cast
      field_simp
    have h3 : (r φ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = U (x φ) := by
      have e : Complex.arg (U (x φ)) = φ := hθx hφ
      calc (r φ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
          ‖U (x φ)‖ * Complex.exp ((Complex.arg (U (x φ)) : ℂ) * Complex.I) := by rw [e]
        _ = U (x φ) := Complex.norm_mul_exp_arg_mul_I _
    have h4 : (r φ : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I) = conj (U (x φ)) := by
      rw [← h3, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
    rw [h1, h2, h3, h4, ← hlc4]
    exact (hU _ (hxmem hφ)).1
  -- the two grid points lie in `(0, π)`
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hg1 : Real.pi / (n + 2) ∈ J := ⟨div_pos Real.pi_pos hn2, by
    rw [div_lt_iff₀ hn2]
    nlinarith [Real.pi_pos]⟩
  have hg2 : ((n : ℝ) + 1) * Real.pi / (n + 2) ∈ J := ⟨by positivity, by
    rw [div_lt_iff₀ hn2]
    nlinarith [Real.pi_pos]⟩
  rcases hxmono with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := splits_charpoly_bandedSymbol_of_schurParam Q (Q.coeff 4) hq4 n
      x a c r h hccont ha1 hc1 (fun φ hφ => hrpos hφ) hroot
    exact ⟨h1, h2, h3, fun z hz => ⟨(hxmem hg1).1.trans (h4 z hz).1,
      (h4 z hz).2.trans (hxmem hg2).2⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := splits_charpoly_bandedSymbol_of_schurParam_anti Q (Q.coeff 4) hq4
      n x a c r h hccont ha1 hc1 (fun φ hφ => hrpos hφ) hroot
    exact ⟨h1, h2, h3, fun z hz => ⟨(hxmem hg2).1.trans (h4 z hz).1,
      (h4 z hz).2.trans (hxmem hg1).2⟩⟩


/-- **Theorem 1 of the manuscript, non-symmetrizable case, assuming the interval shape of
`Λ`.** If the limiting spectrum of the real quartic symbol `Q(z)/z²` is a nondegenerate real
interval `[m, M]` and `Q` is not symmetrizable, then every finite section has `n` simple real
eigenvalues, all in `(m, M)`. The interval shape is what Ullman's connectedness theorem, the
compactness `isCompact_bandedLimitSet` and the nondegeneracy argument of the manuscript provide;
the unconditional version is `splits_charpoly_of_im_eq_zero` in `FiveDiagonalUllman`. -/
theorem splits_charpoly_of_bandedLimitSet_eq_Icc (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {m M : ℝ} (hmM : m < M)
    (hΛ : bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M) (n : ℕ) :
    (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
      (laurentSection (bandedSymbol Q 2) n).charpoly.roots.Nodup ∧
      ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, m < z ∧ z < M := by
  have hmem (t : ℝ) : (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2 ↔ t ∈ Set.Icc m M := by
    rw [hΛ]
    exact ⟨fun ⟨s, hs, hst⟩ => Complex.ofReal_injective hst ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
  refine splits_charpoly_bandedSymbol_of_mem_Ioo Q hN hQ0 ?_ hsym hmM
    (fun t ht => (hmem t).2 (Set.Ioo_subset_Icc_self ht)) (fun δ hδ => ?_) (fun δ hδ => ?_) n
  · rw [hΛ]
    rintro _ ⟨s, -, rfl⟩
    exact Complex.ofReal_im s
  · refine ⟨m - δ / 2, by rw [abs_of_neg (by linarith)]; linarith, fun h => ?_⟩
    linarith [((hmem _).1 h).1]
  · refine ⟨M + δ / 2, by rw [abs_of_pos (by linarith)]; linarith, fun h => ?_⟩
    linarith [((hmem _).1 h).2]

end RealRooted.Toeplitz
