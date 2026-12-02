/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.Analysis.Complex.Polynomial.SchurCohn
public import RealRooted.CombinatorialExamples.CombClustering
public import Mathlib.Algebra.Polynomial.OfFn
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Schur certificates and inverse-series bounds for comb clustering

We identify the descending coefficient algorithm in the unpublished cap-five proof
in [RealRooted #2648](https://github.com/PerAlexandersson/RealRooted/issues/2648)
with `Polynomial.schurTransform`, and reuse the general Schur–Cohn theorem.
Four strict comparisons certify the quartic pole bound; arbitrary positive row
normalizations preserve the certificate.

For a normalized quartic passing the certificate, we prove the inverse-series
coefficient majorant, its convergence to the reciprocal evaluation on the closed
unit disk, and the lower bound on every partial sum of order at least 100.
These implications do not supply the parameter-box branch certificate or the
winding and root-counting argument.
-/

@[expose] public section

open Polynomial ComplexConjugate

namespace RealRooted.CombClustering

/-- A polynomial specified by its real coefficients in descending order. -/
noncomputable def schurPolynomial (d : ℕ) (b : ℕ → ℝ) : ℂ[X] :=
  Polynomial.ofFn (d + 1) fun i => (b (d - i.val) : ℂ)

/-- The coefficient update in the real Schur reduction. -/
def schurStep (d : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  b 0 * b j - b d * b (d - j)

/-- Coefficients of the descending-order polynomial. -/
theorem coeff_schurPolynomial (d : ℕ) (b : ℕ → ℝ) {j : ℕ} (hj : j ≤ d) :
    (schurPolynomial d b).coeff j = (b (d - j) : ℂ) := by
  exact ofFn_coeff_eq_val_of_lt _ (by lia)

/-- A nonzero leading entry gives the specified degree. -/
theorem natDegree_schurPolynomial (d : ℕ) (b : ℕ → ℝ) (hb : b 0 ≠ 0) :
    (schurPolynomial d b).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := ofFn_natDegree_lt (R := ℂ) (n := d + 1) (by lia)
      (fun i => (b (d - i.val) : ℂ))
    exact Nat.le_of_lt_succ this
  · rw [coeff_schurPolynomial d b le_rfl, Nat.sub_self]
    exact_mod_cast hb

/-- The leading coefficient is the first entry. -/
theorem leadingCoeff_schurPolynomial (d : ℕ) (b : ℕ → ℝ) (hb : b 0 ≠ 0) :
    (schurPolynomial d b).leadingCoeff = (b 0 : ℂ) := by
  rw [leadingCoeff, natDegree_schurPolynomial d b hb,
    coeff_schurPolynomial d b le_rfl, Nat.sub_self]

/-- The real coefficient reduction agrees with the complex Schur transform. -/
theorem schurTransform_schurPolynomial (d : ℕ) (b : ℕ → ℝ) (hb : b 0 ≠ 0) :
    (schurPolynomial (d + 1) b).schurTransform =
      schurPolynomial d (schurStep (d + 1) b) := by
  ext j
  by_cases hj : j ≤ d
  · rw [schurTransform, coeff_divX, coeff_sub, coeff_C_mul, coeff_C_mul,
      leadingCoeff_schurPolynomial _ _ hb,
      coeff_schurPolynomial _ _ (by lia), coeff_schurPolynomial _ _ (by lia),
      conjReverse, coeff_reverse, natDegree_map,
      natDegree_schurPolynomial _ _ hb, revAt_le (by lia), coeff_map,
      coeff_schurPolynomial _ _ (by lia), coeff_schurPolynomial _ _ hj]
    simp only [Complex.conj_ofReal, schurStep, Complex.ofReal_sub,
      Complex.ofReal_mul]
    congr 1 <;> congr 1 <;> lia
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
    · exact lt_of_le_of_lt (Nat.le_of_lt_succ (ofFn_natDegree_lt (by lia) _)) (by lia)
    · have hdeg : (schurPolynomial (d + 1) b).schurTransform.natDegree ≤ d := by
        rw [schurTransform]
        calc
          _ ≤ (schurPolynomial (d + 1) b).natDegree - 1 := by
            rw [natDegree_divX_eq_natDegree_tsub_one]
            exact Nat.sub_le_sub_right ((natDegree_sub_le _ _).trans
              (max_le (natDegree_C_mul_le _ _)
                ((natDegree_C_mul_le _ _).trans (natDegree_conjReverse_le _)))) 1
          _ = d := by rw [natDegree_schurPolynomial _ _ hb]; lia
      exact lt_of_le_of_lt hdeg (by lia)

/-- A descending Schur certificate consists solely of strict real inequalities. -/
def SchurCertificate : (d : ℕ) → (ℕ → ℝ) → Prop
  | 0, b => 0 < b 0
  | d + 1, b => |b (d + 1)| < b 0 ∧ SchurCertificate d (schurStep (d + 1) b)

/-- Soundness of the descending coefficient algorithm, at every degree. -/
theorem SchurCertificate.isSchurStable {d : ℕ} {b : ℕ → ℝ}
    (h : SchurCertificate d b) : (schurPolynomial d b).IsSchurStable := by
  induction d generalizing b with
  | zero =>
    have hb : b 0 ≠ 0 := ne_of_gt h
    have heq : schurPolynomial 0 b = C (b 0 : ℂ) := by
      rw [eq_C_of_natDegree_eq_zero (natDegree_schurPolynomial 0 b hb),
        coeff_schurPolynomial 0 b le_rfl, Nat.sub_self]
    rw [heq]
    refine ⟨C_ne_zero.mpr (by exact_mod_cast hb), ?_⟩
    intro z hz
    have hz' : (b 0 : ℂ) = 0 := by simpa only [eval_C] using hz.eq_zero
    exact (hb (Complex.ofReal_eq_zero.mp hz')).elim
  | succ d ih =>
    obtain ⟨hlt, hstep⟩ := h
    have hb : 0 < b 0 := lt_of_le_of_lt (abs_nonneg _) hlt
    apply (Polynomial.isSchurStable_iff (by
      rw [natDegree_schurPolynomial _ _ hb.ne']; lia)).2
    refine ⟨?_, ?_⟩
    · rw [leadingCoeff_schurPolynomial _ _ hb.ne',
        coeff_schurPolynomial _ _ (by lia), Nat.sub_zero,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hb]
      exact hlt
    · rw [schurTransform_schurPolynomial _ _ hb.ne']
      exact ih hstep

/-- A scaled reciprocal of a real polynomial in a fixed degree box. -/
theorem schurPolynomial_eq_reflect (d : ℕ) (q : ℝ[X]) (R : ℝ)
    (hq : q.natDegree ≤ d) :
    schurPolynomial d (fun j => q.coeff j * R ^ j) =
      reflect d ((q.map Complex.ofRealHom).comp (C (R : ℂ) * X)) := by
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_schurPolynomial _ _ hj, coeff_reflect, revAt_le hj]
    simp only [comp_C_mul_X_coeff, coeff_map, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  · rw [schurPolynomial, ofFn_coeff_eq_zero_of_ge _ (by lia), coeff_reflect,
      revAt_eq_self_of_lt (by lia), comp_C_mul_X_coeff, coeff_map,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by lia)), map_zero, zero_mul]

/-- A descending Schur certificate excludes every zero from the closed disk of radius `R`. -/
theorem SchurCertificate.lt_norm_of_isRoot {d : ℕ} {q : ℝ[X]} {R : ℝ}
    (h : SchurCertificate d (fun j => q.coeff j * R ^ j))
    (hq : q.natDegree ≤ d) (hR : 0 < R) {z : ℂ}
    (hz : (q.map Complex.ofRealHom).IsRoot z) : R < ‖z‖ := by
  have hq0 : 0 < q.coeff 0 := by
    cases d with
    | zero => simpa only [SchurCertificate, pow_zero, mul_one] using h
    | succ d =>
      have := lt_of_le_of_lt (abs_nonneg _) h.1
      simpa only [pow_zero, mul_one] using this
  have hz0 : z ≠ 0 := by
    intro heq
    have he := hz.eq_zero
    rw [heq, ← coeff_zero_eq_eval_zero, coeff_map] at he
    exact hq0.ne' (Complex.ofReal_eq_zero.mp he)
  let w : ℂ := z / (R : ℂ)
  have hw : w ≠ 0 := div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr hR.ne')
  let : Invertible w := invertibleOfNonzero hw
  have he : (((q.map Complex.ofRealHom).comp (C (R : ℂ) * X)).eval w) = 0 := by
    rw [eval_comp, eval_mul, eval_C, eval_X]
    have heq : (R : ℂ) * w = z := by dsimp [w]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    rw [heq]
    exact hz.eq_zero
  have hd : ((q.map Complex.ofRealHom).comp (C (R : ℂ) * X)).natDegree ≤ d := by
    calc
      _ ≤ (q.map Complex.ofRealHom).natDegree * (C (R : ℂ) * X).natDegree :=
        natDegree_comp_le
      _ ≤ q.natDegree * 1 := by
        rw [natDegree_map]
        exact Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (by simp))
      _ ≤ d := by simpa only [Nat.mul_one] using hq
  have hroot : (schurPolynomial d (fun j => q.coeff j * R ^ j)).IsRoot w⁻¹ := by
    rw [schurPolynomial_eq_reflect d q R hq]
    exact (eval₂_reflect_eq_zero_iff (RingHom.id ℂ) w d _ hd).2 he
  have hn := h.isSchurStable.2 w⁻¹ hroot
  rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hw)] at hn
  dsimp [w] at hn
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hn
  simpa only [one_mul] using (lt_div_iff₀ hR).mp hn

/-- The quartic Schur certificate supplies the lower bound used in the phase argument. -/
theorem SchurCertificate.norm_inv_eval_quartic {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (3 / 5 : ℝ) ^ 4 ≤ ‖((q.map Complex.ofRealHom).eval z)⁻¹‖ := by
  have hfar : ∀ r ∈ (q.map Complex.ofRealHom).roots, (3 / 2 : ℝ) ≤ ‖0 - r‖ := by
    intro r hr
    rw [zero_sub, norm_neg]
    exact (h.lt_norm_of_isRoot hq (by norm_num) (isRoot_of_mem_roots hr)).le
  have hdeg : (q.map Complex.ofRealHom).natDegree ≤ 4 := by
    simpa only [natDegree_map] using hq
  have he := norm_eval_le_pow_mul_norm_eval_of_forall_le_norm_sub
    (μ := (0 : ℂ)) (t := z) (by norm_num : (0 : ℝ) < 3 / 2) hdeg hfar
  rw [← coeff_zero_eq_eval_zero, coeff_map, hzero, map_one, norm_one, mul_one,
    sub_zero] at he
  have hu : ‖(q.map Complex.ofRealHom).eval z‖ ≤ (5 / 3 : ℝ) ^ 4 := by
    calc
      _ ≤ (1 + ‖z‖ / (3 / 2)) ^ 4 := he
      _ ≤ (1 + 1 / (3 / 2 : ℝ)) ^ 4 := by gcongr
      _ = (5 / 3 : ℝ) ^ 4 := by norm_num
  have hn : 0 < ‖(q.map Complex.ofRealHom).eval z‖ := by
    apply norm_pos_iff.mpr
    intro heq
    have := h.lt_norm_of_isRoot hq (by norm_num) (z := z) heq
    linarith
  rw [norm_inv]
  calc
    (3 / 5 : ℝ) ^ 4 = ((5 / 3 : ℝ) ^ 4)⁻¹ := by norm_num
    _ ≤ _ := inv_anti₀ hn hu

private theorem reflect_prod_linear (s : Multiset ℂ) :
    reflect s.card (s.map fun a => (X : ℂ[X]) - C a).prod =
      (s.map fun a => (1 : ℂ[X]) - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
      show s.card + 1 = 1 + s.card by lia,
      reflect_mul _ _ (by simp) (natDegree_multiset_prod_X_sub_C_eq_card s).le,
      reflect_sub, reflect_one_X, reflect_C, pow_one, ih,
      Multiset.map_cons, Multiset.prod_cons]

/-- The reciprocal roots provide a normalized linear factorization, even below degree `d`. -/
theorem SchurCertificate.exists_factorization {d : ℕ} {q : ℝ[X]} {R : ℝ}
    (h : SchurCertificate d (fun j => q.coeff j * R ^ j))
    (hq : q.natDegree ≤ d) (hzero : q.coeff 0 = 1) (hR : 0 < R) :
    ∃ s : Multiset ℂ, s.card = d ∧ (∀ a ∈ s, ‖a‖ < R⁻¹) ∧
      q.map Complex.ofRealHom = (s.map fun a => (1 : ℂ[X]) - C a * X).prod := by
  let p := schurPolynomial d (fun j => q.coeff j)
  have hdeg : p.natDegree = d := natDegree_schurPolynomial d _ (by rw [hzero]; norm_num)
  have hm : p.Monic := by
    change p.leadingCoeff = 1
    rw [leadingCoeff_schurPolynomial _ _ (by rw [hzero]; norm_num), hzero]
    rfl
  have hp : p = reflect d (q.map Complex.ofRealHom) := by
    simpa only [one_pow, mul_one, Complex.ofReal_one, C_1, one_mul, comp_X] using
      schurPolynomial_eq_reflect d q 1 hq
  refine ⟨p.roots, (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hdeg, ?_, ?_⟩
  · intro a ha
    by_cases ha0 : a = 0
    · rw [ha0, norm_zero]
      exact inv_pos.mpr hR
    have he : (reflect d (q.map Complex.ofRealHom)).eval a = 0 := by
      rw [← hp]
      exact (isRoot_of_mem_roots ha).eq_zero
    let : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
    have heq : (q.map Complex.ofRealHom).eval a⁻¹ = 0 := by
      apply (eval₂_reflect_eq_zero_iff (RingHom.id ℂ) a⁻¹ d _ (by
        simpa only [natDegree_map] using hq)).1
      simpa only [invOf_eq_inv, inv_inv, eval₂_id] using he
    have hn := h.lt_norm_of_isRoot hq hR (z := a⁻¹) heq
    rw [norm_inv] at hn
    exact (lt_inv_comm₀ (norm_pos_iff.mpr ha0) hR).mpr hn
  · calc
      q.map Complex.ofRealHom = reflect d p := by rw [hp, reflect_reflect]
      _ = reflect p.roots.card (p.roots.map fun a => (X : ℂ[X]) - C a).prod := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hdeg,
          prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
            (IsAlgClosed.card_roots_eq_natDegree (p := p))]
      _ = _ := reflect_prod_linear p.roots

private theorem norm_coeff_mul_le {f g : PowerSeries ℂ} {F G : PowerSeries ℝ}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ PowerSeries.coeff n F)
    (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ PowerSeries.coeff n G) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ PowerSeries.coeff n (F * G) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.antidiagonal n,
        ‖PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      rw [norm_mul]
      exact mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hf x.1))

private theorem norm_coeff_prod_geometric {ρ : ℝ} (s : Multiset ℂ)
    (hs : ∀ a ∈ s, ‖a‖ ≤ ρ) (n : ℕ) :
    ‖PowerSeries.coeff n (s.map fun a => PowerSeries.mk (a ^ ·)).prod‖ ≤
      PowerSeries.coeff n ((PowerSeries.mk (ρ ^ ·)) ^ s.card) := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero,
      PowerSeries.coeff_one]; split_ifs <;> norm_num
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact norm_coeff_mul_le (fun j => by
      simp only [PowerSeries.coeff_mk, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hs a (Multiset.mem_cons_self a s)) j)
      (fun j => ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha)) j) n

private theorem geometric_mul_linear (a : ℂ) :
    PowerSeries.mk (a ^ ·) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_mk,
    Pi.one_apply, mul_one] using h

private theorem prod_geometric_mul (s : Multiset ℂ) :
    (s.map fun a => PowerSeries.mk (a ^ ·)).prod *
      (s.map fun a => (1 : PowerSeries ℂ) - PowerSeries.C a * PowerSeries.X).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    calc
      _ = (PowerSeries.mk (a ^ ·) * (1 - PowerSeries.C a * PowerSeries.X)) *
          ((s.map fun a => PowerSeries.mk (a ^ ·)).prod *
            (s.map fun a => (1 : PowerSeries ℂ) - PowerSeries.C a * PowerSeries.X).prod) :=
        by ring
      _ = 1 := by rw [geometric_mul_linear, ih, one_mul]

/-- The quartic Schur certificate implies the geometric coefficient majorant at every index. -/
theorem SchurCertificate.norm_coeff_inv_quartic {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) (n : ℕ) :
    ‖PowerSeries.coeff n ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹)‖ ≤
      quarticMajorant n := by
  obtain ⟨s, hcard, hs, hfactor⟩ := h.exists_factorization hq hzero (by norm_num)
  have hfactorPS : (q.map Complex.ofRealHom : PowerSeries ℂ) =
      (s.map fun a => (1 : PowerSeries ℂ) - PowerSeries.C a * PowerSeries.X).prod := by
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [hfactor, map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
  have hinv : (q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹ =
      (s.map fun a => PowerSeries.mk (a ^ ·)).prod := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one (by
      rw [Polynomial.constantCoeff_coe, coeff_map, hzero, map_one]
      norm_num)).2
    rw [hfactorPS]
    exact prod_geometric_mul s
  rw [hinv]
  have hb := norm_coeff_prod_geometric s (ρ := (2 / 3 : ℝ))
    (fun a ha => le_of_lt (by simpa using hs a ha)) n
  rw [hcard] at hb
  have heq : (PowerSeries.mk ((2 / 3 : ℝ) ^ ·)) ^ 4 =
      PowerSeries.rescale (2 / 3 : ℝ) ((PowerSeries.mk 1) ^ (3 + 1)) := by
    rw [map_pow, PowerSeries.rescale_mk]
    simp only [Pi.one_apply, mul_one]
  rw [heq, PowerSeries.coeff_rescale, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mk] at hb
  simpa only [quarticMajorant, Nat.add_comm 3 n, mul_comm] using hb

/-- Positive row rescaling, including the dyadic normalization in the certificate, is harmless. -/
theorem schurCertificate_scale_iff (d : ℕ) (b : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    SchurCertificate d (fun j => c * b j) ↔ SchurCertificate d b := by
  induction d generalizing b c with
  | zero => exact mul_pos_iff_of_pos_left hc
  | succ d ih =>
    have heq : schurStep (d + 1) (fun j => c * b j) =
        fun j => c ^ 2 * schurStep (d + 1) b j := by
      funext j
      simp only [schurStep]
      ring
    simp only [SchurCertificate, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc, heq,
      ih _ (sq_pos_of_pos hc)]

/-- The final linear Schur test automatically makes the terminal constant positive. -/
theorem schurCertificate_one_iff (b : ℕ → ℝ) :
    SchurCertificate 1 b ↔ |b 1| < b 0 := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    change 0 < b 0 * b 0 - b 1 * b 1
    have hb : 0 < b 0 := lt_of_le_of_lt (abs_nonneg _) h
    have hs := mul_self_lt_mul_self (abs_nonneg (b 1)) h
    nlinarith [sq_abs (b 1)]

/-- At degree four the four strict comparisons are the entire Schur certificate. -/
theorem schurCertificate_four_iff (b : ℕ → ℝ) :
    let b₃ := schurStep 4 b
    let b₂ := schurStep 3 b₃
    let b₁ := schurStep 2 b₂
    SchurCertificate 4 b ↔ |b 4| < b 0 ∧ |b₃ 3| < b₃ 0 ∧
      |b₂ 2| < b₂ 0 ∧ |b₁ 1| < b₁ 0 := by
  change (|b 4| < b 0 ∧ |schurStep 4 b 3| < schurStep 4 b 0 ∧
    |schurStep 3 (schurStep 4 b) 2| < schurStep 3 (schurStep 4 b) 0 ∧
    SchurCertificate 1 (schurStep 2 (schurStep 3 (schurStep 4 b)))) ↔ _
  rw [schurCertificate_one_iff]

/-- The majorant also bounds the real inverse-series coefficients. -/
theorem SchurCertificate.abs_coeff_inv_quartic {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) (n : ℕ) :
    |PowerSeries.coeff n ((q : PowerSeries ℝ)⁻¹)| ≤ quarticMajorant n := by
  have hinv : PowerSeries.map Complex.ofRealHom ((q : PowerSeries ℝ)⁻¹) =
      (q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by
      rw [Polynomial.constantCoeff_coe, coeff_map, hzero, map_one]
      norm_num)).2
    rw [Polynomial.polynomial_map_coe, ← map_mul,
      PowerSeries.inv_mul_cancel _ (by rw [Polynomial.constantCoeff_coe, hzero]; norm_num),
      map_one]
  have hb := h.norm_coeff_inv_quartic hq hzero n
  rw [← hinv, PowerSeries.coeff_map] at hb
  change ‖Complex.ofReal (PowerSeries.coeff n ((q : PowerSeries ℝ)⁻¹))‖ ≤ _ at hb
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hb

/-- The inverse-series tail is smaller than one hundredth for every `n ≥ 100`. -/
theorem SchurCertificate.abs_coeff_inv_tail {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) {n : ℕ} (hn : 100 ≤ n) :
    (∑' j, |PowerSeries.coeff (n + 1 + j) ((q : PowerSeries ℝ)⁻¹)|) < 1 / 100 := by
  have hb (j : ℕ) := h.abs_coeff_inv_quartic hq hzero (n + 1 + j)
  have hs : Summable fun j => quarticMajorant (n + 1 + j) := by
    simpa only [Nat.add_comm (n + 1)] using
      (summable_nat_add_iff (n + 1)).mpr hasSum_quarticMajorant.summable
  have ha := Summable.of_nonneg_of_le (fun j => abs_nonneg _) hb hs
  exact lt_of_le_of_lt (ha.tsum_le_tsum hb hs) (quarticMajorant_tail hn).1

private theorem summable_norm_coeff_inv {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun j => ‖PowerSeries.coeff j
      ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹) * z ^ j‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hasSum_quarticMajorant.summable
  intro j
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖PowerSeries.coeff j ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹)‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using h.norm_coeff_inv_quartic hq hzero j

/-- On the closed unit disk, the inverse formal series sums to the reciprocal evaluation. -/
theorem SchurCertificate.hasSum_coeff_inv_quartic {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun j => PowerSeries.coeff j
      ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹) * z ^ j)
      ((q.map Complex.ofRealHom).eval z)⁻¹ := by
  let p := q.map Complex.ofRealHom
  let g (j : ℕ) := PowerSeries.coeff j ((p : PowerSeries ℂ)⁻¹) * z ^ j
  have hgs : Summable (fun j => ‖g j‖) := summable_norm_coeff_inv h hq hzero hz
  have hps : HasSum (fun j => p.coeff j * z ^ j) (p.eval z) := by
    rw [eval_eq_sum]
    exact hasSum_sum_of_ne_finset_zero fun j hj => by
      rw [notMem_support_iff.mp hj, zero_mul]
  have hpn : Summable (fun j => ‖p.coeff j * z ^ j‖) := by
    exact (hasSum_sum_of_ne_finset_zero (s := p.support) (fun j hj => by
      rw [notMem_support_iff.mp hj, zero_mul, norm_zero])).summable
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hpn hgs
  rw [hps.tsum_eq] at hmul
  have hconv (n : ℕ) :
      (∑ kl ∈ Finset.antidiagonal n, p.coeff kl.1 * z ^ kl.1 * g kl.2) =
        if n = 0 then 1 else 0 := by
    calc
      _ = PowerSeries.coeff n ((p : PowerSeries ℂ) * (p : PowerSeries ℂ)⁻¹) * z ^ n := by
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl => ?_
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add, Polynomial.coeff_coe]
        dsimp [g]
        ring
      _ = _ := by
        rw [PowerSeries.mul_inv_cancel _ (by
          rw [Polynomial.constantCoeff_coe, coeff_map, hzero, map_one]
          norm_num), PowerSeries.coeff_one]
        split_ifs with hn
        · rw [hn, pow_zero, one_mul]
        · rw [zero_mul]
  simp_rw [hconv] at hmul
  simp only [tsum_ite_eq] at hmul
  have hpz : p.eval z ≠ 0 := by
    intro heq
    have := h.lt_norm_of_isRoot hq (by norm_num) (z := z) heq
    linarith
  have heq : (∑' j, g j) = (p.eval z)⁻¹ := by
    apply mul_left_cancel₀ hpz
    rw [hmul, mul_inv_cancel₀ hpz]
  exact heq ▸ hgs.of_norm.hasSum

/-- The inverse-series partial sums stay uniformly away from zero, at every `n ≥ 100`. -/
theorem SchurCertificate.norm_sum_coeff_inv_quartic {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {n : ℕ} (hn : 100 ≤ n) :
    1 / 10 < ‖∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j
      ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹) * z ^ j‖ := by
  let g (j : ℕ) := PowerSeries.coeff j
    ((q.map Complex.ofRealHom : PowerSeries ℂ)⁻¹) * z ^ j
  have hgn : Summable (fun j => ‖g j‖) := summable_norm_coeff_inv h hq hzero hz
  have hgs := hgn.of_norm
  have hb (j : ℕ) : ‖g j‖ ≤ quarticMajorant j := by
    dsimp [g]
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz)
      (norm_nonneg _)).trans (by simpa only [mul_one] using h.norm_coeff_inv_quartic hq hzero j)
  have ht : ‖∑' j, g (j + (n + 1))‖ < 1 / 100 := by
    have htail := (summable_nat_add_iff (n + 1)).mpr hgn
    have hmajor : Summable fun j => quarticMajorant (j + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr hasSum_quarticMajorant.summable
    calc
      _ ≤ ∑' j, ‖g (j + (n + 1))‖ := norm_tsum_le_tsum_norm htail
      _ ≤ ∑' j, quarticMajorant (j + (n + 1)) :=
        htail.tsum_le_tsum (fun j => hb _) hmajor
      _ < 1 / 100 := by simpa only [Nat.add_comm] using (quarticMajorant_tail hn).1
  have heq := hgs.sum_add_tsum_nat_add (n + 1)
  have hev := (h.hasSum_coeff_inv_quartic hq hzero hz).tsum_eq
  change (∑' j, g j) = _ at hev
  rw [hev] at heq
  have hlow := h.norm_inv_eval_quartic hq hzero hz
  rw [← heq] at hlow
  have hadd := norm_add_le (∑ j ∈ Finset.range (n + 1), g j) (∑' j, g (j + (n + 1)))
  change 1 / 10 < ‖∑ j ∈ Finset.range (n + 1), g j‖
  norm_num at hlow
  linarith

/-- The sine correction in the consecutive-phase identity has the required uniform bound. -/
theorem SchurCertificate.abs_sine_correction {q : ℝ[X]}
    (h : SchurCertificate 4 (fun j => q.coeff j * (3 / 2 : ℝ) ^ j))
    (hq : q.natDegree ≤ 4) (hzero : q.coeff 0 = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (n : ℕ) :
    |PowerSeries.coeff (n + 1) ((q : PowerSeries ℝ)⁻¹) *
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j ((q : PowerSeries ℝ)⁻¹) *
        Real.sin (((j : ℝ) - n) * θ)| ≤
      81 * n * quarticMajorant (n + 1) * Real.sin θ := by
  let a (j : ℕ) := PowerSeries.coeff j ((q : PowerSeries ℝ)⁻¹)
  have hsin := Real.sin_nonneg_of_mem_Icc hθ
  have hb (j : ℕ) : |a j| ≤ quarticMajorant j := h.abs_coeff_inv_quartic hq hzero j
  have hnonneg (j : ℕ) : 0 ≤ quarticMajorant j := (abs_nonneg _).trans (hb j)
  have hs : (∑ j ∈ Finset.range (n + 1), |a j|) ≤ 81 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), quarticMajorant j :=
        Finset.sum_le_sum fun j _ => hb j
      _ ≤ ∑' j, quarticMajorant j :=
        hasSum_quarticMajorant.summable.sum_le_tsum _ (fun j _ => hnonneg j)
      _ = 81 := hasSum_quarticMajorant.tsum_eq
  have ht (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      |Real.sin (((j : ℝ) - n) * θ)| ≤ (n : ℝ) * Real.sin θ := by
    have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    have heq : ((j : ℝ) - n) * θ = -((n - j : ℕ) : ℝ) * θ := by
      rw [Nat.cast_sub hjn]
      ring
    calc
      _ = |ToeplitzPerturbation.chebUPred (Real.cos θ) (n - j)| * Real.sin θ := by
        rw [heq, neg_mul, Real.sin_neg, abs_neg,
          ← ToeplitzPerturbation.chebUPred_mul_sin, abs_mul, abs_of_nonneg hsin]
      _ ≤ ((n - j : ℕ) : ℝ) * Real.sin θ :=
        mul_le_mul_of_nonneg_right
          (ToeplitzPerturbation.abs_chebUPred_le (Real.abs_cos_le_one θ) _) hsin
      _ ≤ (n : ℝ) * Real.sin θ := by gcongr; exact Nat.sub_le n j
  have hc : |∑ j ∈ Finset.range (n + 1), a j * Real.sin (((j : ℝ) - n) * θ)| ≤
      81 * n * Real.sin θ := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), |a j * Real.sin (((j : ℝ) - n) * θ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), |a j| * ((n : ℝ) * Real.sin θ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ht j hj) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (n + 1), |a j|) * ((n : ℝ) * Real.sin θ) :=
        (Finset.sum_mul ..).symm
      _ ≤ 81 * n * Real.sin θ := by nlinarith [mul_nonneg (Nat.cast_nonneg n) hsin]
  change |a (n + 1) * _| ≤ _
  rw [abs_mul]
  calc
    _ ≤ quarticMajorant (n + 1) * (81 * n * Real.sin θ) :=
      mul_le_mul (hb (n + 1)) hc (abs_nonneg _) (hnonneg _)
    _ = _ := by ring

end RealRooted.CombClustering
