module

public import Mathlib.Algebra.Polynomial.UnitTrinomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
import RealRooted.Toeplitz.TrinomialRoots
import RealRooted.ConjugateProduct.DegreeGapRouche
import RealRooted.Mathlib.Analysis.Complex.Polynomial.SchurCohn
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import TauCeti.Analysis.Complex.ZeroMultiplicity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD

/-!
# Dominant smallest roots of signed coprime trinomials

Let `0 < ℓ < k` be coprime. For the denominator `1 + b t^ℓ + a t^k` with signed invariant
`W = (-1)^(k-ℓ) b^k / a^ℓ` a negative real number, we prove that there are exactly two
distinct simple roots of smallest modulus, with a strict gap to the remaining roots
(`exists_dominant_pair`). This is the dominant-pair lemma of the second comment of
RealRooted issue #2153 (unpublished note *Dominant roots on the signed trinomial curve*,
2026-10-29). For `ℓ = 1` the lemma additionally needs `|W| < k^k / (k-1)^(k-1)`:
`1 - 3t + t^2` has `W = -9` and two positive roots. At row zeros this bound is supplied by
`TrinomialLocalization.row_zero_invariant_mem_Ico`.

After rescaling to `1 + β u^ℓ + u^k` with `β` real (`exists_scale`), a root `z` of minimal
modulus is shown to be nonreal. A negative-power real root lies outside the unit disc,
contradicting `prod_norm_roots_eq_one`. A positive-power real root `x` satisfies
`|β| |x|^ℓ = 1 + |x|^k`, and the Rouché count `le_countP_roots_norm_le` puts at least `ℓ`
roots in the closed disc of radius `|x|`, while only the at most double root `x` lies there.
The count allows equality on the circle, so the double-root boundary case needs no separate
continuity argument. Simplicity and the conjugate pair come from `TrinomialRoots`.

We also prove the equal-modulus statement for `b = 0`
(`roots_nodup_card_norm_of_zero_middle`) and the constant-quotient obstruction for
proportional roots (`eq_one_of_isRoot_mul`, `mul_pow_ne_of_invariant_ne`).
-/

public section

open Polynomial Filter Topology Metric

noncomputable section

namespace RealRooted.Trinomial

private theorem countP_le_countP_of_imp {s : Multiset ℂ} {P Q : ℂ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ z ∈ s, P z → Q z) :
    s.countP P ≤ s.countP Q := by
  rw [Multiset.countP_congr rfl (p' := fun z => P z ∧ Q z)
    (fun z hz => propext (and_iff_left_of_imp (h z hz)).symm),
    Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right s fun z hz => hz.2)

private theorem coeff_zero_trinomial {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (b a : ℂ) :
    (trinomial 0 ℓ k 1 b a).coeff 0 = 1 :=
  trinomial_trailing_coeff' (Nat.pos_of_ne_zero hℓ) hℓk

private theorem trinomial_ne_zero {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (b a : ℂ) :
    trinomial 0 ℓ k 1 b a ≠ 0 := fun h => by
  simpa [h] using coeff_zero_trinomial hℓ hℓk b a

private theorem eval_trinomial (ℓ k : ℕ) (b a z : ℂ) :
    (trinomial 0 ℓ k 1 b a).eval z = 1 + b * z ^ ℓ + a * z ^ k := by
  simp [trinomial_def]

/-- **Rouché count.** If the middle monomial of `1 + b u^ℓ + u^k` weakly dominates the
other two on the circle of radius `r`, then at least `ℓ` roots, counted with multiplicity,
lie in the closed disc of radius `r`. Equality on the circle is allowed: we perturb `b`
outward and compare the perturbed and original trinomials on a slightly larger circle. -/
theorem le_countP_roots_norm_le {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) {b : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hdom : 1 + r ^ k ≤ ‖b‖ * r ^ ℓ) :
    ℓ ≤ (trinomial 0 ℓ k 1 b 1).roots.countP fun z => ‖z‖ ≤ r := by
  classical
  set p : ℂ[X] := trinomial 0 ℓ k 1 b 1 with hp
  have hk : k ≠ 0 := by lia
  have hr0 : 0 < r := lt_of_le_of_ne hr fun h => by
    subst h
    norm_num [zero_pow hk, zero_pow hℓ] at hdom
  have hb : 0 < ‖b‖ := by
    by_contra h
    rw [le_antisymm (not_lt.mp h) (norm_nonneg b), zero_mul] at hdom
    linarith [pow_pos hr0 k]
  have hp0 : p ≠ 0 := trinomial_ne_zero hℓ hℓk b 1
  obtain ⟨R, hrR, hR⟩ : ∃ R, r < R ∧ ∀ z ∈ p.roots, r < ‖z‖ → R < ‖z‖ := by
    have hev : ∀ᶠ R in 𝓝[>] r, ∀ z ∈ p.roots.toFinset, r < ‖z‖ → R < ‖z‖ :=
      (eventually_all_finset _).2 fun z _ => by
        by_cases h : r < ‖z‖
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with R hR _ using hR
        · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨R, hR, hRr⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨R, hRr, fun z hz => hR z (Multiset.mem_toFinset.2 hz)⟩
  have hR0 : 0 < R := hr0.trans hrR
  have hsph : ∀ z : ℂ, ‖z‖ = R → p.eval z ≠ 0 := fun z hz h0 =>
    (hR z ((mem_roots hp0).2 h0) (hz ▸ hrR)).ne hz.symm
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ z : ℂ, ‖z‖ = R → m ≤ ‖p.eval z‖ := by
    obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hR0.le) p.continuous.norm.continuousOn
    exact ⟨‖p.eval w₀‖, norm_pos_iff.2 (hsph w₀ (by simpa using hw₀)),
      fun z hz => isMinOn_iff.1 hmin z (by simpa using hz)⟩
  set δ : ℝ := m / (2 * (‖b‖ * R ^ ℓ)) with hδ
  have hδ0 : 0 < δ := by positivity
  set y : ℂ := -(b * (1 + δ)) with hy
  have hynorm : ‖y‖ = ‖b‖ * (1 + δ) := by
    rw [hy, norm_neg, norm_mul, show (1 + (δ : ℂ)) = ((1 + δ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hynorm]; positivity)
  set q : ℂ[X] := (1 + X ^ k) - C y * X ^ ℓ with hq
  have hdeg : (X ^ ℓ : ℂ[X]).natDegree < (1 + X ^ k : ℂ[X]).natDegree := by
    rw [natDegree_X_pow, add_comm, ← C_1, natDegree_X_pow_add_C]
    exact hℓk
  have h1 := count_roots_norm_lt_sub_C_mul (A := 1 + X ^ k) (B := X ^ ℓ)
    (pow_ne_zero _ X_ne_zero) hdeg hy0 (r := r) fun z hz => by
      simp only [eval_add, eval_one, eval_pow, eval_X, norm_mul, norm_pow, hz, hynorm]
      calc ‖1 + z ^ k‖ ≤ 1 + r ^ k := by
            simpa [norm_pow, hz] using norm_add_le (1 : ℂ) (z ^ k)
        _ ≤ ‖b‖ * r ^ ℓ := hdom
        _ < ‖b‖ * (1 + δ) * r ^ ℓ := by nlinarith [pow_pos hr0 ℓ, mul_pos hb hδ0]
  have hX : ((X ^ ℓ : ℂ[X]).roots.countP fun z => ‖z‖ < r) = ℓ := by
    rw [roots_X_pow, Multiset.countP_nsmul, Multiset.countP_eq_card.2 (by simp [hr0]),
      Multiset.card_singleton, mul_one]
  have h1' : (q.roots.countP fun z => ‖z‖ < r) = ℓ := h1.trans hX
  have hq0 : q ≠ 0 := fun h => hℓ (by
    rw [h, roots_zero, Multiset.countP_zero] at h1'
    exact h1'.symm)
  have hzm (f : ℂ[X]) (hf : f ≠ 0) :
      TauCeti.IsZeroMultiplicity (fun z => f.eval z) (fun z => f.roots.count z) := by
    simpa only [count_roots] using TauCeti.isZeroMultiplicity_eval_rootMultiplicity hf
  have h2 := (hzm p hp0).countP_dist_lt_eq_of_norm_sub_lt (hzm q hq0) (c := 0) (r := R)
    fun w hw => by
      have hwR : ‖w‖ = R := by simpa using hw
      have hdiff : q.eval w - p.eval w = b * δ * w ^ ℓ := by
        simp only [hq, hp, eval_trinomial, eval_sub, eval_add, eval_one, eval_mul, eval_C,
          eval_pow, eval_X, hy]
        ring
      rw [hdiff, norm_mul, norm_mul, norm_pow, hwR, Complex.norm_of_nonneg hδ0.le]
      calc ‖b‖ * δ * R ^ ℓ = m / 2 := by
            rw [hδ]
            field_simp
        _ < m := half_lt_self hm
        _ ≤ ‖p.eval w‖ := hmle w hwR
  calc ℓ = q.roots.countP fun z => ‖z‖ < r := h1'.symm
    _ ≤ q.roots.countP fun z => dist z 0 < R :=
        countP_le_countP_of_imp fun z _ hz => by rw [dist_zero_right]; exact hz.trans hrR
    _ = p.roots.countP fun z => dist z 0 < R := h2
    _ ≤ p.roots.countP fun z => ‖z‖ ≤ r := countP_le_countP_of_imp fun z hz hzR => by
        rw [dist_zero_right] at hzR
        by_contra h
        exact (hR z hz (not_le.mp h)).not_gt hzR

/-- The moduli of the roots of `1 + b u^ℓ + u^k`, with multiplicity, have product one. -/
theorem prod_norm_roots_eq_one {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (b : ℂ) :
    ((trinomial 0 ℓ k 1 b 1).roots.map fun z => ‖z‖).prod = 1 := by
  have h := norm_eval_eq_mul_prod (trinomial 0 ℓ k 1 b 1) 0
  rw [trinomial_leadingCoeff (Nat.pos_of_ne_zero hℓ) hℓk one_ne_zero, eval_trinomial,
    zero_pow hℓ, zero_pow (by lia : k ≠ 0)] at h
  simpa using h.symm

private theorem one_lt_prod_of_one_lt {s : Multiset ℝ} (hs : s ≠ 0)
    (h : ∀ x ∈ s, 1 < x) : 1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    by_cases hs' : s = 0
    · simpa [hs'] using ha
    · have := ih hs' fun x hx => h x (Multiset.mem_cons_of_mem hx)
      nlinarith

private theorem isRoot_ofReal_iff {ℓ k : ℕ} {b x : ℝ} :
    (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot (x : ℂ) ↔ 1 + b * x ^ ℓ + x ^ k = 0 := by
  rw [IsRoot.def, eval_trinomial, one_mul]
  exact_mod_cast Iff.rfl

/-- The core minimal-modulus argument for a real normalized trinomial. Real roots with
negative `k`th power must lie outside the unit disc, and real roots with positive `k`th
power are excluded by the Rouché count unless `ℓ ≥ 3`. -/
private theorem exists_dominant_root_core {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k)
    (hcop : ℓ.Coprime k) {b : ℝ} (hb : b ≠ 0)
    (hneg : ∀ x : ℝ, x ^ k < 0 → 1 + b * x ^ ℓ + x ^ k = 0 → 1 < |x|)
    (hpos : ∀ x : ℝ, 0 < x ^ k → 1 + b * x ^ ℓ + x ^ k = 0 → 3 ≤ ℓ) :
    ∃ z : ℂ, (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot z ∧ z.im ≠ 0 ∧
      (trinomial 0 ℓ k 1 (b : ℂ) 1).rootMultiplicity z = 1 ∧
      ∀ w, (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot w → w ≠ z → w ≠ star z → ‖z‖ < ‖w‖ := by
  classical
  set p : ℂ[X] := trinomial 0 ℓ k 1 (b : ℂ) 1 with hp
  have hk : k ≠ 0 := by lia
  have hp0 : p ≠ 0 := trinomial_ne_zero hℓ hℓk _ _
  have hcard : p.roots.card = k := IsAlgClosed.card_roots_eq_natDegree.trans
    (trinomial_natDegree (Nat.pos_of_ne_zero hℓ) hℓk one_ne_zero)
  have hroots : p.roots ≠ 0 := fun h => hk (by rw [h, Multiset.card_zero] at hcard; lia)
  obtain ⟨z, hz, hmin⟩ := p.roots.toFinset.exists_min_image (fun w => ‖w‖)
    (Multiset.toFinset_nonempty.2 hroots)
  rw [Multiset.mem_toFinset, mem_roots hp0] at hz
  have hmin' : ∀ w, p.IsRoot w → ‖z‖ ≤ ‖w‖ := fun w hw =>
    hmin w (by rw [Multiset.mem_toFinset, mem_roots hp0]; exact hw)
  have hzim : z.im ≠ 0 := by
    intro him
    set x := z.re
    have hzx : z = (x : ℂ) := Complex.ext rfl (by simpa using him)
    have hx : 1 + b * x ^ ℓ + x ^ k = 0 := isRoot_ofReal_iff.1 (hzx ▸ hz)
    have hx0 : x ≠ 0 := by
      rintro h
      rw [h, zero_pow hℓ, zero_pow hk] at hx
      norm_num at hx
    have hzn : ‖z‖ = |x| := by rw [hzx, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne (pow_ne_zero k hx0) with hxk | hxk
    · have h1 := hneg x hxk hx
      have hlt := one_lt_prod_of_one_lt (s := p.roots.map fun w => ‖w‖)
        (by simpa using hroots) fun r hr => by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hr
          linarith [hmin' w (isRoot_of_mem_roots hw)]
      rw [prod_norm_roots_eq_one hℓ hℓk] at hlt
      exact lt_irrefl _ hlt
    · have h3 := hpos x hxk hx
      have hdom : 1 + ‖z‖ ^ k ≤ ‖(b : ℂ)‖ * ‖z‖ ^ ℓ := by
        rw [hzn, Complex.norm_real, Real.norm_eq_abs, pow_abs, abs_of_pos hxk, pow_abs,
          ← abs_mul, show b * x ^ ℓ = -(1 + x ^ k) by linarith, abs_neg,
          abs_of_pos (by linarith)]
      have hcount := le_countP_roots_norm_le hℓ hℓk (norm_nonneg z) hdom
      have hle : (p.roots.countP fun w => ‖w‖ ≤ ‖z‖) ≤ p.rootMultiplicity z := by
        rw [← count_roots, Multiset.count_eq_card_filter_eq, ← Multiset.countP_eq_card_filter]
        refine countP_le_countP_of_imp fun w hw hwz => ?_
        have hwr := isRoot_of_mem_roots hw
        rcases eq_or_conj_of_isRoot_of_norm_eq hℓ hk hcop hb hwr hz
            (le_antisymm hwz (hmin' w hwr)) with h | h
        · exact h.symm
        · rw [h, hzx, Complex.star_def, Complex.conj_ofReal]
      have hmul : p.rootMultiplicity z ≤ 2 := by
        by_cases hd : p.derivative.IsRoot z
        · exact (rootMultiplicity_eq_two_of_isRoot_derivative hℓ hℓk hz hd).le
        · have := (one_lt_rootMultiplicity_iff_isRoot hp0).not.mpr fun h => hd h.2
          lia
      lia
  refine ⟨z, hz, hzim, rootMultiplicity_eq_one_of_im_ne_zero hℓ hℓk hcop hb hz hzim,
    fun w hw hwz hwz' => lt_of_le_of_ne (hmin' w hw) fun heq => ?_⟩
  rcases eq_or_conj_of_isRoot_of_norm_eq hℓ hk hcop hb hw hz heq.symm with h | h
  · exact hwz h
  · exact hwz' h

private theorem neg_one_pow_eq_neg {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hk : Odd k) :
    (-1 : ℝ) ^ ℓ = -(-1) ^ (k - ℓ) := by
  have h1 : (-1 : ℝ) ^ (k - ℓ) * (-1) ^ ℓ = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hℓk, hk.neg_one_pow]
  have h2 : ((-1 : ℝ) ^ (k - ℓ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ℝ) ^ (k - ℓ) * h1 - (-1 : ℝ) ^ ℓ * h2

/-- Under the signed condition, a real point with negative `k`th power has positive middle
term. -/
private theorem mul_pow_pos_of_signed {ℓ k : ℕ} (hℓk : ℓ ≤ k) {b x : ℝ}
    (hsign : (-1) ^ (k - ℓ) * b ^ k < 0) (hxk : x ^ k < 0) : 0 < b * x ^ ℓ := by
  have hk : Odd k := by
    by_contra h
    exact ((Nat.not_odd_iff_even.mp h).pow_nonneg x).not_gt hxk
  have hy : (b * x ^ ℓ) ^ k = -((-1) ^ (k - ℓ) * b ^ k) * (-(x ^ k)) ^ ℓ := by
    rw [neg_pow (x ^ k), neg_one_pow_eq_neg hℓk hk, mul_pow, ← pow_mul, mul_comm ℓ k, pow_mul]
    have h2 : ((-1 : ℝ) ^ (k - ℓ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (-(b ^ k * (x ^ k) ^ ℓ)) * h2
  exact hk.pow_pos_iff.mp (hy ▸ mul_pos (by linarith) (pow_pos (by linarith) ℓ))

/-- Under the signed condition, real roots with negative `k`th power lie outside the unit
circle. -/
private theorem one_lt_abs_of_signed {ℓ k : ℕ} (hℓk : ℓ ≤ k) {b x : ℝ}
    (hsign : (-1) ^ (k - ℓ) * b ^ k < 0) (hxk : x ^ k < 0)
    (hx : 1 + b * x ^ ℓ + x ^ k = 0) : 1 < |x| := by
  have hpos := mul_pow_pos_of_signed hℓk hsign hxk
  have hk1 : 1 < |x| ^ k := by
    rw [pow_abs, abs_of_neg hxk]
    linarith
  by_contra h
  exact (pow_le_one₀ (abs_nonneg x) (not_lt.mp h)).not_gt hk1

/-- **Dominant smallest conjugate pair, lags `ℓ ≥ 2`.** Let `0 < ℓ < k` be coprime and
let `b` be real with `(-1)^(k-ℓ) b^k < 0`. Then `1 + b u^ℓ + u^k` has a nonreal simple
root `z` such that every root other than `z` and its conjugate has strictly larger
modulus. This is the dominant-pair lemma of the second comment of issue #2153. -/
theorem exists_dominant_conj_pair {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ < k)
    (hcop : ℓ.Coprime k) {b : ℝ} (hsign : (-1) ^ (k - ℓ) * b ^ k < 0) :
    ∃ z : ℂ, (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot z ∧ z.im ≠ 0 ∧
      (trinomial 0 ℓ k 1 (b : ℂ) 1).rootMultiplicity z = 1 ∧
      ∀ w, (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot w → w ≠ z → w ≠ star z → ‖z‖ < ‖w‖ := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by lia), mul_zero] at hsign
    exact lt_irrefl _ hsign
  refine exists_dominant_root_core (by lia) hℓk hcop hb
    (fun x hxk hx => one_lt_abs_of_signed hℓk.le hsign hxk hx) fun x hxk hx => ?_
  by_contra h3
  obtain rfl : ℓ = 2 := by lia
  have hk : Odd k := Nat.coprime_two_left.mp hcop
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by lia)] at hxk
    exact lt_irrefl _ hxk
  have hbneg : b < 0 := by
    have : b * x ^ 2 < 0 := by linarith
    exact neg_of_mul_neg_left this (sq_nonneg x)
  have hk2 : Odd (k - 2) := by
    obtain ⟨m, rfl⟩ := hk
    exact ⟨m - 1, by lia⟩
  rw [hk2.neg_one_pow] at hsign
  linarith [hk.pow_neg hbneg]

/-- The arithmetic-geometric mean bound `k^k s ≤ (k-1)^(k-1) (1+s)^k` for `s ≥ 0`, proved by
Bernoulli's inequality. Equality holds at `s = 1/(k-1)`. -/
private theorem crit_mul_le {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    (k : ℝ) ^ k * s ≤ ((k - 1 : ℕ) : ℝ) ^ (k - 1) * (1 + s) ^ k := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_sub (by lia : 1 ≤ k), Nat.cast_one]
  set u : ℝ := ((k - 1) * s - 1) / k with hu
  have hu2 : -2 ≤ u := by
    rw [hu, le_div_iff₀ (by linarith)]
    nlinarith
  have hb := one_add_mul_le_pow hu2 k
  have e1 : 1 + (k : ℝ) * u = (k - 1) * s := by
    rw [hu]
    field_simp
    ring
  have e2 : 1 + u = (k - 1) * (1 + s) / k := by
    rw [hu]
    field_simp
    ring
  have hp : ((k : ℝ) - 1) ^ k = (k - 1) * (k - 1) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by lia : 1 ≤ k)]
  rw [e1, e2, div_pow, le_div_iff₀ (by positivity), mul_pow, hp] at hb
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < k - 1)
  linarith

/-- **Dominant smallest conjugate pair, lag one.** For `ℓ = 1` the signed condition alone does
not suffice: `1 - 3u + u^2` has two positive roots. Below the critical value
`|b|^k < k^k / (k-1)^(k-1)` there is again a nonreal simple root `z` such that every root
other than `z` and its conjugate has strictly larger modulus. -/
theorem exists_dominant_conj_pair_one {k : ℕ} (hk : 2 ≤ k) {b : ℝ}
    (hsign : (-1) ^ (k - 1) * b ^ k < 0)
    (hcrit : |b| ^ k < (k : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ^ (k - 1)) :
    ∃ z : ℂ, (trinomial 0 1 k 1 (b : ℂ) 1).IsRoot z ∧ z.im ≠ 0 ∧
      (trinomial 0 1 k 1 (b : ℂ) 1).rootMultiplicity z = 1 ∧
      ∀ w, (trinomial 0 1 k 1 (b : ℂ) 1).IsRoot w → w ≠ z → w ≠ star z → ‖z‖ < ‖w‖ := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by lia), mul_zero] at hsign
    exact lt_irrefl _ hsign
  refine exists_dominant_root_core one_ne_zero (by lia) (Nat.coprime_one_left k) hb
    (fun x hxk hx => one_lt_abs_of_signed (by lia) hsign hxk hx) fun x hxk hx => ?_
  exfalso
  have hK1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < k - 1)
  have habs : |b| * |x| = 1 + x ^ k := by
    rw [← abs_mul, show b * x = -(1 + x ^ k) by linarith [pow_one x], abs_neg,
      abs_of_pos (by linarith)]
  have hpow : |b| ^ k * x ^ k = (1 + x ^ k) ^ k := by
    rw [← habs, mul_pow, pow_abs x, abs_of_pos hxk]
  have h := crit_mul_le hk hxk.le
  rw [← hpow] at h
  have h' : (k : ℝ) ^ k ≤ ((k - 1 : ℕ) : ℝ) ^ (k - 1) * |b| ^ k :=
    le_of_mul_le_mul_right (by linarith) hxk
  rw [lt_div_iff₀ (pow_pos hK1 _)] at hcrit
  linarith

/-- **Dominant smallest conjugate pair, all coprime lags.** The common form of
`exists_dominant_conj_pair` and `exists_dominant_conj_pair_one`: the critical bound is only
assumed when `ℓ = 1`. -/
theorem exists_dominant_conj_pair_of_signed {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k)
    (hcop : ℓ.Coprime k) {b : ℝ} (hsign : (-1) ^ (k - ℓ) * b ^ k < 0)
    (hcrit : ℓ = 1 → |b| ^ k < (k : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ^ (k - 1)) :
    ∃ z : ℂ, (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot z ∧ z.im ≠ 0 ∧
      (trinomial 0 ℓ k 1 (b : ℂ) 1).rootMultiplicity z = 1 ∧
      ∀ w, (trinomial 0 ℓ k 1 (b : ℂ) 1).IsRoot w → w ≠ z → w ≠ star z → ‖z‖ < ‖w‖ := by
  rcases Nat.lt_or_ge ℓ 2 with h | h
  · obtain rfl : ℓ = 1 := by lia
    exact exists_dominant_conj_pair_one (by lia) hsign (hcrit rfl)
  · exact exists_dominant_conj_pair h hℓk hcop hsign

private theorem exists_real_pow_eq {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r ∨ Odd k) :
    ∃ β : ℝ, β ^ k = r := by
  rcases le_or_gt 0 r with h | h
  · exact ⟨r ^ (k⁻¹ : ℝ), Real.rpow_inv_natCast_pow h hk⟩
  · have hodd := hr.resolve_left (not_lt.mpr h.le)
    refine ⟨-((-r) ^ (k⁻¹ : ℝ)), ?_⟩
    rw [hodd.neg_pow, Real.rpow_inv_natCast_pow (by linarith) hk, neg_neg]

/-- For coprime lags, every `k`th root of unity is the `ℓ`th power of a `k`th root of unity. -/
theorem exists_pow_eq_of_pow_eq_one {M : Type*} [Monoid M] {ℓ k : ℕ} (hcop : ℓ.Coprime k)
    (hk : 1 < k) {δ : M} (hδ : δ ^ k = 1) : ∃ η : M, η ^ k = 1 ∧ η ^ ℓ = δ := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hk
  refine ⟨δ ^ m, by rw [← pow_mul, mul_comm m k, pow_mul, hδ, one_pow], ?_⟩
  rw [← pow_mul, mul_comm m ℓ, ← Nat.mod_add_div (ℓ * m) k, hm, pow_add, pow_mul, hδ,
    one_pow, mul_one, pow_one]

/-- **Normalization of a signed trinomial.** If the signed invariant is a negative real number,
a rescaling `t = c u` turns `1 + b t^ℓ + a t^k` into `1 + β u^ℓ + u^k` with `β` real; the
rescaled invariant is `(-1)^(k-ℓ) β^k = w`. Coprimality lets us rotate `c` so that `β` is
real. -/
theorem exists_scale {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (hcop : ℓ.Coprime k) {a b : ℂ}
    (ha : a ≠ 0) {w : ℝ} (hw : w < 0) (hW : (-1 : ℂ) ^ (k - ℓ) * b ^ k / a ^ ℓ = w) :
    ∃ c : ℂ, ∃ β : ℝ, a * c ^ k = 1 ∧ b * c ^ ℓ = β ∧ (-1) ^ (k - ℓ) * β ^ k = w := by
  have hk : 1 < k := by lia
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by lia : 0 < k)
  set r : ℝ := (-1) ^ (k - ℓ) * w with hr
  have hsq : ((-1 : ℝ) ^ (k - ℓ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hγ : (b * c₀ ^ ℓ) ^ k = (r : ℂ) := by
    have hsqC : ((-1 : ℂ) ^ (k - ℓ)) ^ 2 = 1 := by exact_mod_cast hsq
    rw [mul_pow, ← pow_mul, mul_comm ℓ k, pow_mul, hc₀, hr]
    push_cast
    rw [← hW, inv_pow, mul_div_assoc', ← mul_assoc, ← sq, hsqC, one_mul, div_eq_mul_inv]
  have hr0 : r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hw.ne
  have hpar : 0 < r ∨ Odd k := by
    rcases lt_or_gt_of_ne hr0 with h | h
    · refine Or.inr (Nat.coprime_two_left.mp ?_)
      have hev : Even (k - ℓ) := by
        by_contra hodd
        rw [hr, (Nat.not_even_iff_odd.mp hodd).neg_one_pow] at h
        linarith
      by_contra hk2
      rw [Nat.coprime_two_left, Nat.not_odd_iff_even] at hk2
      have hℓ2 : Even ℓ := ((Nat.even_sub hℓk.le).mp hev).mp hk2
      exact absurd (Nat.coprime_two_left.mp ((Nat.coprime_comm.mp
        (Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp hℓ2) hcop)).symm))
        (Nat.not_odd_iff_even.mpr hk2)
    · exact Or.inl h
  obtain ⟨β, hβ⟩ := exists_real_pow_eq (by lia) hpar
  have hγ0 : b * c₀ ^ ℓ ≠ 0 := fun h => hr0 (by
    rw [h, zero_pow (by lia)] at hγ
    exact_mod_cast hγ.symm)
  set δ : ℂ := (β : ℂ) / (b * c₀ ^ ℓ) with hδ
  have hδk : δ ^ k = 1 := by
    rw [hδ, div_pow, hγ, ← Complex.ofReal_pow, hβ, div_self (by exact_mod_cast hr0)]
  obtain ⟨η, hηk, hηℓ⟩ := exists_pow_eq_of_pow_eq_one hcop hk hδk
  refine ⟨c₀ * η, β, ?_, ?_, ?_⟩
  · rw [mul_pow, hηk, mul_one, hc₀, mul_inv_cancel₀ ha]
  · rw [mul_pow, hηℓ, ← mul_assoc, hδ, mul_div_cancel₀ _ hγ0]
  · rw [hβ, hr, ← mul_assoc, ← sq, hsq, one_mul]

/-- **Dominant smallest pair for the scalar trinomial.** Let `0 < ℓ < k` be coprime and
`a ≠ 0`. If the signed invariant `W = (-1)^(k-ℓ) b^k / a^ℓ` is a negative real number
(below the critical value `k^k/(k-1)^(k-1)` in absolute value when `ℓ = 1`), then
`1 + b t^ℓ + a t^k` has exactly two distinct simple roots of smallest modulus, with a strict
gap to the remaining roots. This is the dominant-pair lemma of issue #2153. -/
theorem exists_dominant_pair {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k) (hcop : ℓ.Coprime k)
    {a b : ℂ} (ha : a ≠ 0) {w : ℝ} (hw : w < 0)
    (hW : (-1 : ℂ) ^ (k - ℓ) * b ^ k / a ^ ℓ = w)
    (hcrit : ℓ = 1 → -w < (k : ℝ) ^ k / ((k - 1 : ℕ) : ℝ) ^ (k - 1)) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ (trinomial 0 ℓ k 1 b a).IsRoot z₁ ∧
      (trinomial 0 ℓ k 1 b a).IsRoot z₂ ∧
      (trinomial 0 ℓ k 1 b a).rootMultiplicity z₁ = 1 ∧
      (trinomial 0 ℓ k 1 b a).rootMultiplicity z₂ = 1 ∧ ‖z₁‖ = ‖z₂‖ ∧
      ∀ v, (trinomial 0 ℓ k 1 b a).IsRoot v → v ≠ z₁ → v ≠ z₂ → ‖z₁‖ < ‖v‖ := by
  obtain ⟨c, β, hac, hbc, hβ⟩ := exists_scale hℓ hℓk hcop ha hw hW
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by lia), mul_zero] at hac
    exact zero_ne_one hac
  have hsign : (-1) ^ (k - ℓ) * β ^ k < 0 := hβ ▸ hw
  obtain ⟨z, hz, hzim, hzm, hzdom⟩ := exists_dominant_conj_pair_of_signed hℓ hℓk hcop hsign
    fun h1 => by
      have hk : |β| ^ k = -w := by
        have : |(-1 : ℝ) ^ (k - ℓ) * β ^ k| = |β| ^ k := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, pow_abs]
        rw [← this, hβ, abs_of_neg hw]
      exact hk ▸ hcrit h1
  have hcomp : trinomial 0 ℓ k 1 b a = (trinomial 0 ℓ k 1 (β : ℂ) 1).comp (C c⁻¹ * X + C 0) := by
    refine Polynomial.funext fun t => ?_
    rw [eval_comp, eval_trinomial, eval_trinomial]
    simp only [eval_add, eval_mul, eval_C, eval_X, add_zero, mul_pow, inv_pow]
    rw [← hbc]
    field_simp
    linear_combination t ^ k * hac
  have hroot (u : ℂ) : (trinomial 0 ℓ k 1 b a).IsRoot (c * u) ↔
      (trinomial 0 ℓ k 1 (β : ℂ) 1).IsRoot u := by
    rw [hcomp, IsRoot.def, eval_comp]
    simp [inv_mul_cancel_left₀ hc]
  have hmult (u : ℂ) : (trinomial 0 ℓ k 1 b a).rootMultiplicity (c * u) =
      (trinomial 0 ℓ k 1 (β : ℂ) 1).rootMultiplicity u := by
    rw [hcomp, rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (Ne.isUnit (inv_ne_zero hc)),
      add_zero, inv_mul_cancel_left₀ hc]
  have hzs : (trinomial 0 ℓ k 1 (β : ℂ) 1).IsRoot (star z) := by
    simpa [IsRoot.def, eval_trinomial] using congrArg (starRingEnd ℂ) hz.eq_zero
  have hne : z ≠ star z := fun h => hzim (by
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith)
  refine ⟨c * z, c * star z, fun h => hne (mul_left_cancel₀ hc h), (hroot z).2 hz,
    (hroot _).2 hzs, (hmult z).trans hzm, ?_, ?_, fun v hv hv₁ hv₂ => ?_⟩
  · rw [hmult]
    exact rootMultiplicity_eq_one_of_im_ne_zero hℓ hℓk hcop (by
      rintro rfl
      rw [zero_pow (by lia), mul_zero] at hsign
      exact lt_irrefl _ hsign) hzs (by simpa using hzim)
  · rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
  · have hv' : (trinomial 0 ℓ k 1 (β : ℂ) 1).IsRoot (c⁻¹ * v) :=
      (hroot _).1 (by rwa [mul_inv_cancel_left₀ hc])
    have hlt := hzdom _ hv' (fun h => hv₁ (by rw [← h, mul_inv_cancel_left₀ hc]))
      (fun h => hv₂ (by rw [← h, mul_inv_cancel_left₀ hc]))
    rw [norm_mul, norm_inv] at hlt
    rw [norm_mul]
    calc ‖c‖ * ‖z‖ < ‖c‖ * (‖c‖⁻¹ * ‖v‖) := mul_lt_mul_of_pos_left hlt (norm_pos_iff.2 hc)
      _ = ‖v‖ := mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hc) _

/-- **Equal moduli when `B = 0`.** If the middle coefficient vanishes, the `k` roots of
`1 + a t^k` are simple and all have modulus `‖a‖^(-1/k)`. -/
theorem roots_nodup_card_norm_of_zero_middle {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hℓk : ℓ < k)
    {a : ℂ} (ha : a ≠ 0) :
    (trinomial 0 ℓ k 1 0 a).roots.Nodup ∧ (trinomial 0 ℓ k 1 0 a).roots.card = k ∧
      ∀ z ∈ (trinomial 0 ℓ k 1 0 a).roots, ‖z‖ ^ k * ‖a‖ = 1 := by
  classical
  have hp0 := trinomial_ne_zero hℓ hℓk 0 a
  have hroot (z : ℂ) (hz : z ∈ (trinomial 0 ℓ k 1 0 a).roots) : a * z ^ k = -1 := by
    have := (isRoot_of_mem_roots hz).eq_zero
    rw [eval_trinomial] at this
    linear_combination this
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun z => ?_,
    IsAlgClosed.card_roots_eq_natDegree.trans
      (trinomial_natDegree (Nat.pos_of_ne_zero hℓ) hℓk ha), fun z hz => ?_⟩
  · rw [count_roots]
    by_contra h
    have hz := (one_lt_rootMultiplicity_iff_isRoot hp0).mp (not_le.mp h)
    have hz' := hroot z ((mem_roots hp0).2 hz.1)
    have hd := mul_eval_derivative_trinomial ℓ k a 0 z
    rw [hz.2.eq_zero, mul_zero, mul_zero, zero_mul, zero_add, mul_assoc, hz'] at hd
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by lia : k ≠ 0)
    exact hk0 (by linear_combination hd)
  · have h := congrArg norm (hroot z hz)
    rw [norm_mul, norm_pow, norm_neg, norm_one] at h
    linarith

/-- **Nondegeneracy of proportional roots.** If `u` and `c u` are roots of
`1 + b t^ℓ + a t^k` at two parameter values where `a u^k` differs, and the lags are
coprime, then `c = 1`. This is the constant-quotient step of issue #2153. -/
theorem eq_one_of_isRoot_mul {K : Type*} [Field K] {ℓ k : ℕ} (hcop : ℓ.Coprime k)
    {a₁ b₁ a₂ b₂ u₁ u₂ c : K}
    (h₁ : (trinomial 0 ℓ k 1 b₁ a₁).IsRoot u₁) (h₁' : (trinomial 0 ℓ k 1 b₁ a₁).IsRoot (c * u₁))
    (h₂ : (trinomial 0 ℓ k 1 b₂ a₂).IsRoot u₂) (h₂' : (trinomial 0 ℓ k 1 b₂ a₂).IsRoot (c * u₂))
    (hne : a₁ * u₁ ^ k ≠ a₂ * u₂ ^ k) : c = 1 := by
  have e (a b u : K) (h : (trinomial 0 ℓ k 1 b a).IsRoot u)
      (h' : (trinomial 0 ℓ k 1 b a).IsRoot (c * u)) :
      (1 - c ^ ℓ) + (c ^ k - c ^ ℓ) * (a * u ^ k) = 0 := by
    have hz : 1 + b * u ^ ℓ + a * u ^ k = 0 := by
      simpa [IsRoot.def, trinomial_def] using h
    have hz' : 1 + b * (c * u) ^ ℓ + a * (c * u) ^ k = 0 := by
      simpa [IsRoot.def, trinomial_def] using h'
    linear_combination hz' - c ^ ℓ * hz
  have hck : c ^ k = c ^ ℓ := by
    have : (c ^ k - c ^ ℓ) * (a₁ * u₁ ^ k - a₂ * u₂ ^ k) = 0 := by
      linear_combination e a₁ b₁ u₁ h₁ h₁' - e a₂ b₂ u₂ h₂ h₂'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne))
  have hcℓ : c ^ ℓ = 1 := by
    have := e a₁ b₁ u₁ h₁ h₁'
    rw [hck, sub_self, zero_mul, add_zero] at this
    exact (sub_eq_zero.mp this).symm
  have h := (pow_gcd_eq_one (a := c)).2 ⟨hcℓ, hck.trans hcℓ⟩
  rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at h

/-- Two roots of `1 + b t^ℓ + a t^k` at parameters with distinct signed invariants have
distinct values of `a u^k`. -/
theorem mul_pow_ne_of_invariant_ne {K : Type*} [Field K] {ℓ k : ℕ} (hℓ : ℓ ≠ 0) (hk : k ≠ 0)
    {a₁ b₁ a₂ b₂ u₁ u₂ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (h₁ : (trinomial 0 ℓ k 1 b₁ a₁).IsRoot u₁) (h₂ : (trinomial 0 ℓ k 1 b₂ a₂).IsRoot u₂)
    (hW : (-1) ^ (k - ℓ) * b₁ ^ k / a₁ ^ ℓ ≠ (-1) ^ (k - ℓ) * b₂ ^ k / a₂ ^ ℓ) :
    a₁ * u₁ ^ k ≠ a₂ * u₂ ^ k := by
  have hinv (a b u : K) (ha : a ≠ 0) (h : (trinomial 0 ℓ k 1 b a).IsRoot u) :
      u ≠ 0 ∧ b * u ^ ℓ = -(1 + a * u ^ k) ∧
        b ^ k / a ^ ℓ = (b * u ^ ℓ) ^ k / (a * u ^ k) ^ ℓ := by
    have hz : 1 + b * u ^ ℓ + a * u ^ k = 0 := by
      simpa [IsRoot.def, trinomial_def] using h
    have hu : u ≠ 0 := by
      rintro rfl
      simp [zero_pow hℓ, zero_pow hk] at hz
    refine ⟨hu, by linear_combination hz, ?_⟩
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ k]
    field_simp
  intro heq
  obtain ⟨-, hb₁, hW₁⟩ := hinv a₁ b₁ u₁ ha₁ h₁
  obtain ⟨-, hb₂, hW₂⟩ := hinv a₂ b₂ u₂ ha₂ h₂
  apply hW
  rw [mul_div_assoc, mul_div_assoc, hW₁, hW₂, hb₁, hb₂, heq]

end RealRooted.Trinomial
