module

public import RealRooted.Interlacing.QuadraticDifferentialOrbit
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Polynomial
import RealRooted.Interlacing.QuadraticPFInterlacing
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex

/-!
# Limiting Newton sums of a quadratic differential orbit

For the orbit `P 0 = 1`, `P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` of
`rhoGammaOperator`, RealRooted issue #2110 (§B) studies the signed Newton sums
`S_k(n) = ∑_j (-r_j) ^ k = (-1) ^ k * newtonSum (P n) k` of the complex roots `r_j` of row `n`.
We prove:

* `IsQuadraticDifferentialOrbit.exists_newtonSum_eq_eval`: for every `k`, `newtonSum (P n) k`
  is a polynomial in `n` of degree at most `k + 1`, whose coefficient at `n ^ (k + 1)` is the
  `γ`-independent number `quadraticOrbitLimitNewtonSum ρ k = (-1) ^ k m_k`;
* `IsQuadraticDifferentialOrbit.tendsto_signedNewtonSum_div`: `S_k(n) / n ^ (k + 1) → m_k`;
* `quadraticOrbitLimitNewtonSum_series_identity`: the triangular identity of the issue,
  in the differentiated form `((t M)' - 1) G = -t G'`, `G = 1 + ρ t M + t² M²`;
* `quadraticOrbitLimitMoment_one`, `quadraticOrbitLimitMoment_two`: `m₁ = ρ / 2` and
  `m₂ = 2 (ρ ^ 2 - 1) / 3`;
* `IsQuadraticDifferentialOrbit.nonreal_root_of_limitMoment_neg`: for `ρ, γ ≥ 0`, a negative
  limiting moment forces nonreal zeros in all sufficiently large rows.

The proof follows the issue.  With `R_n` the reversed row and `L_n = ∑ newtonSum (P n) k t ^ k`,
Newton's identities read `R_n L_n = n R_n - t R_n'`, and the recurrence becomes
`R_{n+1} = R_n G_n` with `G_n = 1 + t (γ + ρ L_n) + t² (L_n² - L_n - t L_n')`.  The logarithmic
derivative gives `(L_{n+1} - L_n - 1) G_n = -t G_n'`; comparing coefficients and discrete
antidifferentiation give the polynomial growth and the leading coefficients.

The analytic part of the issue (the inverse series and Pringsheim's theorem, giving a negative
`m_k` throughout `ρ < 2 sin (π / 4 + 1 / 2)`) is not formalized here.
-/

public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted

/-- `f` agrees on `ℕ` with a real polynomial of degree at most `d` whose `d`-th coefficient
is `c`. -/
private def PolyLead (f : ℕ → ℝ) (d : ℕ) (c : ℝ) : Prop :=
  ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ Q.coeff d = c ∧ ∀ n : ℕ, f n = Q.eval (n : ℝ)

private lemma PolyLead.const (c : ℝ) : PolyLead (fun _ => c) 0 c :=
  ⟨C c, by simp, by simp, fun _ => by simp⟩

private lemma PolyLead.natCast : PolyLead (fun n => (n : ℝ)) 1 1 :=
  ⟨X, natDegree_X_le, coeff_X_one, fun _ => by simp⟩

private lemma PolyLead.zero (d : ℕ) : PolyLead (fun _ => 0) d 0 :=
  ⟨0, by simp, by simp, fun _ => by simp⟩

private lemma PolyLead.lift {f : ℕ → ℝ} {d : ℕ} {c : ℝ} (h : PolyLead f d c) :
    PolyLead f (d + 1) 0 := by
  obtain ⟨Q, hQ, -, hf⟩ := h
  exact ⟨Q, hQ.trans (Nat.le_succ d), coeff_eq_zero_of_natDegree_lt (by lia), hf⟩

private lemma PolyLead.congr {f g : ℕ → ℝ} {d e : ℕ} {c c' : ℝ} (h : PolyLead f d c)
    (hfg : ∀ n, f n = g n) (hd : d = e) (hc : c = c') : PolyLead g e c' := by
  subst hd hc
  obtain ⟨Q, hQ, hc, hf⟩ := h
  exact ⟨Q, hQ, hc, fun n => (hfg n).symm.trans (hf n)⟩

private lemma PolyLead.add {f g : ℕ → ℝ} {d : ℕ} {a b : ℝ} (hf : PolyLead f d a)
    (hg : PolyLead g d b) : PolyLead (fun n => f n + g n) d (a + b) := by
  obtain ⟨Q, hQ, ha, hfQ⟩ := hf
  obtain ⟨R, hR, hb, hgR⟩ := hg
  exact ⟨Q + R, natDegree_add_le_of_degree_le hQ hR, by rw [coeff_add, ha, hb],
    fun n => by rw [eval_add, ← hfQ, ← hgR]⟩

private lemma PolyLead.const_mul {f : ℕ → ℝ} {d : ℕ} {a : ℝ} (hf : PolyLead f d a) (r : ℝ) :
    PolyLead (fun n => r * f n) d (r * a) := by
  obtain ⟨Q, hQ, ha, hfQ⟩ := hf
  exact ⟨C r * Q, (natDegree_C_mul_le r Q).trans hQ, by rw [coeff_C_mul, ha],
    fun n => by rw [eval_mul, eval_C, ← hfQ]⟩

private lemma PolyLead.mul {f g : ℕ → ℝ} {d e : ℕ} {a b : ℝ} (hf : PolyLead f d a)
    (hg : PolyLead g e b) : PolyLead (fun n => f n * g n) (d + e) (a * b) := by
  obtain ⟨Q, hQ, ha, hfQ⟩ := hf
  obtain ⟨R, hR, hb, hgR⟩ := hg
  exact ⟨Q * R, natDegree_mul_le_of_le hQ hR, by rw [coeff_mul_add_eq_of_natDegree_le hQ hR,
    ha, hb], fun n => by rw [eval_mul, ← hfQ, ← hgR]⟩

private lemma PolyLead.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {d : ℕ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, PolyLead (f i) d (a i)) :
    PolyLead (fun n => ∑ i ∈ s, f i n) d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyLead.zero d
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The forward difference of `X ^ (d + 1)` has degree at most `d` and top coefficient
`d + 1`. -/
private lemma natDegree_and_coeff_X_add_one_pow_sub (d : ℕ) :
    ((X + 1 : ℝ[X]) ^ (d + 1) - X ^ (d + 1)).natDegree ≤ d ∧
      ((X + 1 : ℝ[X]) ^ (d + 1) - X ^ (d + 1)).coeff d = (d : ℝ) + 1 := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, ?_⟩
  · rw [coeff_sub, coeff_X_add_one_pow, coeff_X_pow]
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
    · simp [Nat.choose_eq_zero_of_lt h, h.ne']
    · subst h
      simp
  · simp [coeff_X_add_one_pow, coeff_X_pow, Nat.choose_succ_self_right]

/-- Every real polynomial of degree at most `d` is a forward difference of a polynomial of
degree at most `d + 1`, with the expected top coefficient. -/
private lemma exists_comp_X_add_one_sub (d : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree ≤ d) :
    ∃ F : ℝ[X], F.natDegree ≤ d + 1 ∧ F.coeff (d + 1) = Q.coeff d / (d + 1) ∧
      F.comp (X + 1) - F = Q := by
  induction d generalizing Q with
  | zero =>
      replace hQ := eq_C_of_natDegree_le_zero hQ
      refine ⟨C (Q.coeff 0) * X, (natDegree_C_mul_le _ _).trans natDegree_X_le, by simp, ?_⟩
      simp only [mul_comp, C_comp, X_comp]
      conv_rhs => rw [hQ]
      ring
  | succ d ih =>
      set c := Q.coeff (d + 1) / (d + 1 + 1)
      have hD := natDegree_and_coeff_X_add_one_pow_sub (d + 1)
      set R := Q - C c * ((X + 1) ^ (d + 2) - X ^ (d + 2))
      have hR : R.natDegree ≤ d := by
        refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
        rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
        · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h),
            coeff_eq_zero_of_natDegree_lt (hD.1.trans_lt h)]
          ring
        · subst h
          rw [coeff_sub, coeff_C_mul, hD.2]
          simp only [c]
          push_cast
          field_simp
          ring
      obtain ⟨F, hF, hFc, hFeq⟩ := ih R hR
      refine ⟨C c * X ^ (d + 2) + F, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((natDegree_C_mul_X_pow_le c _).trans (by lia))
          (hF.trans (by lia))
      · rw [coeff_add, coeff_C_mul_X_pow, coeff_eq_zero_of_natDegree_lt (hF.trans_lt (by lia))]
        simp only [c]
        push_cast
        simp
      · rw [add_comp, mul_comp, C_comp, X_pow_comp]
        linear_combination hFeq

/-- Discrete antidifferentiation raises the degree by one and divides the top coefficient by
the new degree. -/
private lemma PolyLead.of_sub {f g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hg : PolyLead g d c)
    (hfg : ∀ n, f (n + 1) - f n = g n) : PolyLead f (d + 1) (c / (d + 1)) := by
  obtain ⟨Q, hQ, hc, hgQ⟩ := hg
  obtain ⟨F, hF, hFc, hFeq⟩ := exists_comp_X_add_one_sub d Q hQ
  refine ⟨F + C (f 0 - F.eval 0), natDegree_add_le_of_degree_le hF (by simp), ?_, fun n => ?_⟩
  · simp [hFc, hc]
  · induction n with
    | zero => simp
    | succ n ih =>
        have h := congrArg (eval (n : ℝ)) hFeq
        rw [eval_sub, eval_comp] at h
        simp only [eval_add, eval_X, eval_one, eval_C] at h ih ⊢
        push_cast
        linarith [hfg n, hgQ n]

/-! ### Reversed rows and Newton series -/

open scoped PowerSeries

/-- The Euler operator `X d/dX` on formal power series. -/
private def euler (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.X * d⁄dX f

private lemma coeff_euler (f : ℝ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (euler f) = k * PowerSeries.coeff k f := by
  rcases k with _ | k
  · simp [euler]
  · rw [euler, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma euler_mul (f g : ℝ⟦X⟧) : euler (f * g) = euler f * g + f * euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

private lemma euler_C_sub (c : ℝ) (f : ℝ⟦X⟧) : euler (PowerSeries.C c - f) = -euler f := by
  simp [euler]

/-- The reversal `∑_{j ≤ n} p_{n - j} t ^ j` of a polynomial, as a power series. -/
private def revSeries (p : ℝ[X]) (n : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun j => if j ≤ n then p.coeff (n - j) else 0

private lemma coeff_revSeries_of_add_eq (p : ℝ[X]) {n i j : ℕ} (h : i + j = n) :
    PowerSeries.coeff j (revSeries p n) = p.coeff i := by
  simp [revSeries, show j ≤ n by lia, show n - j = i by lia]

private lemma coeff_revSeries_of_lt (p : ℝ[X]) {n j : ℕ} (h : n < j) :
    PowerSeries.coeff j (revSeries p n) = 0 := by
  simp [revSeries, show ¬j ≤ n by lia]

/-- The generating series `∑ p_k t ^ k` of the Newton sums. -/
private def newtonSeries (p : ℝ[X]) : ℝ⟦X⟧ := PowerSeries.mk (newtonSum p)

private lemma newtonSum_zero_eq (p : ℝ[X]) : newtonSum p 0 = p.natDegree := by
  have hs := IsAlgClosed.splits (p.map Complex.ofRealHom)
  simp [newtonSum, complexNewtonSum, Multiset.powerSum, complexRoots,
    ← hs.natDegree_eq_card_roots]

private lemma filter_not_mem_Ioo_antidiagonal (k : ℕ) :
    (Finset.antidiagonal k).filter (fun a : ℕ × ℕ => ¬a.1 ∈ Set.Ioo 0 k) =
      {(0, k), (k, 0)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  lia

/-- Newton's identities as one power-series identity: `R L = n R - θ R`, where `R` is the
reversed monic polynomial and `L` its Newton series. -/
private lemma revSeries_mul_newtonSeries_of_monic {p : ℝ[X]} (hp : p.Monic) :
    revSeries p p.natDegree * newtonSeries p =
      PowerSeries.C (p.natDegree : ℝ) * revSeries p p.natDegree -
        euler (revSeries p p.natDegree) := by
  have he : ∀ j, (-1 : ℝ) ^ j * monicElementaryCoeff p j =
      PowerSeries.coeff j (revSeries p p.natDegree) := by
    intro j
    rw [monicElementaryCoeff, revSeries, PowerSeries.coeff_mk]
    split_ifs
    · rw [← mul_assoc, ← mul_pow]
      norm_num
    · simp
  ext k
  rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_C_mul, coeff_euler]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [newtonSeries, newtonSum_zero_eq, revSeries, hp.coeff_natDegree]
  have hN := newtonSum_eq_monicElementaryCoeff_sub_sum hp k hk
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k),
    filter_not_mem_Ioo_antidiagonal k, Finset.sum_pair (by simp [hk.ne'])]
  have hsum : ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
      PowerSeries.coeff a.1 (revSeries p p.natDegree) * PowerSeries.coeff a.2 (newtonSeries p) =
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : ℝ) ^ a.1 * monicElementaryCoeff p a.1 * newtonSum p a.2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← he, newtonSeries, PowerSeries.coeff_mk]
  have hk' : (-1 : ℝ) ^ (k + 1) * k * monicElementaryCoeff p k =
      -(k * PowerSeries.coeff k (revSeries p p.natDegree)) := by
    rw [← he, pow_succ]
    ring
  have h0 : PowerSeries.coeff 0 (revSeries p p.natDegree) = 1 := by
    rw [coeff_revSeries_of_add_eq p (add_zero p.natDegree), hp.coeff_natDegree]
  rw [hsum, newtonSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, newtonSum_zero_eq, h0]
  linear_combination hN + hk'

private lemma coeff_rhoGammaOperator (ρ γ : ℝ) (p : ℝ[X]) (i : ℕ) :
    (rhoGammaOperator ρ γ p).coeff i =
      (ρ * i + γ) * p.coeff i + (X * p).coeff i + i * (i + 1) * p.coeff (i + 1) := by
  rw [rhoGammaOperator_eq]
  rcases i with _ | i
  · simp [coeff_derivative, mul_assoc]
  · simp [coeff_derivative, coeff_X_mul, mul_assoc]
    ring

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- The reversed rows satisfy the reversed recurrence
`R_{n+1} = R + t (γ R + ρ (n R - θR)) + t² (n (n - 1) R - 2 (n - 1) θR + θ²R - θR)`. -/
private lemma IsQuadraticDifferentialOrbit.revSeries_succ
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) :
    revSeries (P (n + 1)) (n + 1) = revSeries (P n) n +
      PowerSeries.X * (PowerSeries.C γ * revSeries (P n) n + PowerSeries.C ρ *
        (PowerSeries.C (n : ℝ) * revSeries (P n) n - euler (revSeries (P n) n))) +
      PowerSeries.X ^ 2 * (PowerSeries.C ((n : ℝ) * (n - 1)) * revSeries (P n) n -
        PowerSeries.C (2 * ((n : ℝ) - 1)) * euler (revSeries (P n) n) +
        euler (euler (revSeries (P n) n)) - euler (revSeries (P n) n)) := by
  have hshape := hP.monic_and_natDegree_eq n
  have htop : (P n).coeff n = 1 := by simpa only [hshape.2] using hshape.1.coeff_natDegree
  have habove : (P n).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (hshape.2.trans_lt (Nat.lt_succ_self n))
  have htop' : (P (n + 1)).coeff (n + 1) = 1 := by
    have h := hP.monic_and_natDegree_eq (n + 1)
    simpa only [h.2] using h.1.coeff_natDegree
  ext j
  rcases j with _ | _ | j
  · rw [coeff_revSeries_of_add_eq _ (add_zero (n + 1)), htop', map_add, map_add,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul',
      coeff_revSeries_of_add_eq _ (add_zero n), htop]
    simp
  · rw [coeff_revSeries_of_add_eq _ (rfl : n + 1 = n + 1), hP.2 n, coeff_rhoGammaOperator]
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_euler, PowerSeries.coeff_X_pow_mul', coeff_revSeries_of_add_eq _ (add_zero n),
      htop, habove]
    rcases n with _ | n
    · simp [coeff_revSeries_of_lt _ (Nat.lt_succ_self 0)]
    · rw [coeff_X_mul, coeff_revSeries_of_add_eq _ (rfl : n + 1 = n + 1)]
      simp
      ring
  · have h2le : 2 ≤ j + 1 + 1 := by lia
    have h2 : j + 1 + 1 - 2 = j := by lia
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_euler, PowerSeries.coeff_X_pow_mul', h2le, ite_true, h2]
    by_cases hj : j + 1 ≤ n
    · obtain ⟨i, rfl⟩ : ∃ i, n = i + j + 1 := ⟨n - j - 1, by lia⟩
      rw [coeff_revSeries_of_add_eq _ (show i + (j + 1 + 1) = i + j + 1 + 1 by lia), hP.2,
        coeff_rhoGammaOperator, coeff_revSeries_of_add_eq _ (show i + (j + 1) = i + j + 1 by lia),
        coeff_revSeries_of_add_eq _ (show i + 1 + j = i + j + 1 by lia)]
      rcases i with _ | i
      · rw [coeff_revSeries_of_lt _ (show 0 + j + 1 < j + 1 + 1 by lia)]
        simp
        ring
      · rw [coeff_X_mul, coeff_revSeries_of_add_eq _ (show i + (j + 1 + 1) = i + 1 + j + 1 by lia)]
        push_cast
        ring
    · rw [coeff_revSeries_of_lt _ (show n + 1 < j + 1 + 1 by lia),
        coeff_revSeries_of_lt _ (show n < j + 1 + 1 by lia),
        coeff_revSeries_of_lt _ (show n < j + 1 by lia)]
      rcases (Nat.lt_succ_iff.1 (Nat.lt_of_not_le hj)).lt_or_eq with h | h
      · rw [coeff_revSeries_of_lt _ (show n < j by lia)]
        ring
      · have hjn : j = n := by lia
        subst hjn
        ring

/-- The ratio series `G = 1 + t (γ + ρ L) + t² (L² - L - θL)` of `P_{n+1} / (x P_n)` in
`t = 1 / x`, written through the Newton series `L` of `P_n`. -/
private def ratioSeries (ρ γ : ℝ) (L : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  1 + PowerSeries.X * (PowerSeries.C γ + PowerSeries.C ρ * L) +
    PowerSeries.X ^ 2 * (L ^ 2 - L - euler L)

private lemma IsQuadraticDifferentialOrbit.revSeries_mul_newtonSeries
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) :
    revSeries (P n) n * newtonSeries (P n) =
      PowerSeries.C (n : ℝ) * revSeries (P n) n - euler (revSeries (P n) n) := by
  have h := revSeries_mul_newtonSeries_of_monic (hP.monic_and_natDegree_eq n).1
  rwa [(hP.monic_and_natDegree_eq n).2] at h

private lemma IsQuadraticDifferentialOrbit.euler_revSeries
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) :
    euler (revSeries (P n) n) =
      (PowerSeries.C (n : ℝ) - newtonSeries (P n)) * revSeries (P n) n := by
  linear_combination hP.revSeries_mul_newtonSeries n

/-- The reversed rows satisfy `R_{n+1} = R_n G_n`. -/
private lemma IsQuadraticDifferentialOrbit.revSeries_succ_eq_mul
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) :
    revSeries (P (n + 1)) (n + 1) =
      revSeries (P n) n * ratioSeries ρ γ (newtonSeries (P n)) := by
  have hθ := hP.euler_revSeries n
  have hθθ : euler (euler (revSeries (P n) n)) =
      (PowerSeries.C (n : ℝ) - newtonSeries (P n)) ^ 2 * revSeries (P n) n -
        euler (newtonSeries (P n)) * revSeries (P n) n := by
    rw [hθ, euler_mul, euler_C_sub, hθ]
    ring
  rw [hP.revSeries_succ n, hθθ, hθ]
  simp only [ratioSeries, map_mul, map_sub, map_one, map_ofNat, map_natCast]
  ring

/-- **Logarithmic-derivative recurrence.**  With `L_n` the Newton series of row `n` and `G_n`
its ratio series, `(L_{n+1} - L_n - 1) G_n = -θ G_n`. -/
private lemma IsQuadraticDifferentialOrbit.newtonSeries_succ_mul_ratio
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (n : ℕ) :
    (newtonSeries (P (n + 1)) - newtonSeries (P n) - 1) *
        ratioSeries ρ γ (newtonSeries (P n)) =
      -euler (ratioSeries ρ γ (newtonSeries (P n))) := by
  have h1 := hP.revSeries_mul_newtonSeries (n + 1)
  rw [hP.revSeries_succ_eq_mul n, euler_mul, hP.euler_revSeries n] at h1
  have hR0 : revSeries (P n) n ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    have hshape := hP.monic_and_natDegree_eq n
    have htop : (P n).coeff n = 1 := by simpa only [hshape.2] using hshape.1.coeff_natDegree
    rw [coeff_revSeries_of_add_eq _ (add_zero n), map_zero, htop] at h0
    exact one_ne_zero h0
  have key : revSeries (P n) n * ((newtonSeries (P (n + 1)) - newtonSeries (P n) - 1) *
      ratioSeries ρ γ (newtonSeries (P n)) + euler (ratioSeries ρ γ (newtonSeries (P n)))) =
      0 := by
    push_cast at h1
    simp only [map_add, map_one] at h1
    linear_combination h1
  linear_combination (mul_eq_zero.1 key).resolve_left hR0

/-! ### The limiting Newton sums -/

/-- The leading ratio series `1 + ρ t M + t² M²`. -/
private def leadRatio (ρ : ℝ) (M : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  1 + PowerSeries.X * (PowerSeries.C ρ * M) + PowerSeries.X ^ 2 * M ^ 2

/-- The leading difference series `(t M)' - 1 = M + θ M - 1`. -/
private def leadDiff (M : ℝ⟦X⟧) : ℝ⟦X⟧ := M + euler M - 1

/-- The signed limiting Newton sums `μ_k = lim_n newtonSum (P n) k / n ^ (k + 1)` of a
quadratic differential orbit, defined by the triangular recursion of RealRooted issue #2110:
with `M = ∑ μ_k t ^ k`, the coefficient of `t ^ (k + 1)` in
`((t M)' - 1) (1 + ρ t M + t² M²) = -t (1 + ρ t M + t² M²)'` determines `μ_(k + 1)`. -/
def quadraticOrbitLimitNewtonSum (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let M := PowerSeries.mk fun i => if i ≤ k then quadraticOrbitLimitNewtonSum ρ i else 0
    (-((k : ℝ) + 1) * PowerSeries.coeff (k + 1) (leadRatio ρ M) -
      ∑ q ∈ Finset.antidiagonal k,
        PowerSeries.coeff q.1 (leadDiff M) * PowerSeries.coeff (q.2 + 1) (leadRatio ρ M)) /
      ((k : ℝ) + 2)

private lemma coeff_mul_congr {A B A' B' : ℝ⟦X⟧} {k : ℕ}
    (hA : ∀ i ≤ k, PowerSeries.coeff i A = PowerSeries.coeff i A')
    (hB : ∀ i ≤ k, PowerSeries.coeff i B = PowerSeries.coeff i B') {i : ℕ} (hi : i ≤ k) :
    PowerSeries.coeff i (A * B) = PowerSeries.coeff i (A' * B') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [hA q.1 (by lia), hB q.2 (by lia)]

private lemma coeff_leadRatio_congr (ρ : ℝ) {M M' : ℝ⟦X⟧} {k : ℕ}
    (hM : ∀ i ≤ k, PowerSeries.coeff i M = PowerSeries.coeff i M') {i : ℕ} (hi : i ≤ k + 1) :
    PowerSeries.coeff i (leadRatio ρ M) = PowerSeries.coeff i (leadRatio ρ M') := by
  rcases i with _ | i
  · simp [leadRatio]
  · simp only [leadRatio, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', hM i (by lia)]
    split_ifs
    · rw [sq, sq, coeff_mul_congr hM hM (by lia)]
    · rfl

private lemma quadraticOrbitLimitNewtonSum_succ (ρ : ℝ) (k : ℕ) :
    quadraticOrbitLimitNewtonSum ρ (k + 1) =
      (-((k : ℝ) + 1) * PowerSeries.coeff (k + 1)
          (leadRatio ρ (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ))) -
        ∑ q ∈ Finset.antidiagonal k,
          PowerSeries.coeff q.1 (leadDiff (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ))) *
            PowerSeries.coeff (q.2 + 1)
              (leadRatio ρ (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)))) /
        ((k : ℝ) + 2) := by
  have hM : ∀ i ≤ k, PowerSeries.coeff i (PowerSeries.mk fun i =>
      if i ≤ k then quadraticOrbitLimitNewtonSum ρ i else 0) =
      PowerSeries.coeff i (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) := by
    intro i hi
    simp [hi]
  rw [quadraticOrbitLimitNewtonSum, coeff_leadRatio_congr ρ hM le_rfl]
  congr 2
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [coeff_leadRatio_congr ρ hM (by lia)]
  simp only [leadDiff, map_add, map_sub, coeff_euler, hM q.1 (by lia)]

/-- The leading series satisfies `((t M)' - 1) (1 + ρ t M + t² M²) = -θ (1 + ρ t M + t² M²)`. -/
private lemma leadDiff_mul_leadRatio (ρ : ℝ) :
    leadDiff (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) *
        leadRatio ρ (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) =
      -euler (leadRatio ρ (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ))) := by
  ext k
  rcases k with _ | k
  · simp [leadDiff, leadRatio, euler, quadraticOrbitLimitNewtonSum]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', map_neg, coeff_euler]
    have h := quadraticOrbitLimitNewtonSum_succ ρ k
    have h0 : PowerSeries.coeff 0
        (leadRatio ρ (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ))) = 1 := by
      simp [leadRatio]
    have hD : PowerSeries.coeff (k + 1)
        (leadDiff (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ))) =
          ((k : ℝ) + 2) * quadraticOrbitLimitNewtonSum ρ (k + 1) := by
      simp [leadDiff, coeff_euler]
      ring
    rw [h0, hD, h]
    field_simp
    push_cast
    ring

/-- The zeroth limiting Newton sum is one: `newtonSum (P n) 0 = n`. -/
theorem quadraticOrbitLimitNewtonSum_zero (ρ : ℝ) : quadraticOrbitLimitNewtonSum ρ 0 = 1 := by
  rw [quadraticOrbitLimitNewtonSum]

/-- The limiting root moments `m_k = (-1) ^ k μ_k` of RealRooted issue #2110: for the orbit,
`S_k(n) = ∑_j (-r_j) ^ k = m_k n ^ (k + 1) + O(n ^ k)`. -/
def quadraticOrbitLimitMoment (ρ : ℝ) (k : ℕ) : ℝ := (-1) ^ k * quadraticOrbitLimitNewtonSum ρ k

private lemma quadraticOrbitLimitNewtonSum_one (ρ : ℝ) :
    quadraticOrbitLimitNewtonSum ρ 1 = -(ρ / 2) := by
  rw [quadraticOrbitLimitNewtonSum_succ]
  simp [leadRatio, leadDiff, coeff_euler, PowerSeries.coeff_X_pow_mul',
    quadraticOrbitLimitNewtonSum_zero]
  ring

/-- The first limiting moment is `m₁ = ρ / 2`. -/
theorem quadraticOrbitLimitMoment_one (ρ : ℝ) : quadraticOrbitLimitMoment ρ 1 = ρ / 2 := by
  rw [quadraticOrbitLimitMoment, quadraticOrbitLimitNewtonSum_one]
  ring

/-- The second limiting moment is `m₂ = 2 (ρ ^ 2 - 1) / 3`. -/
theorem quadraticOrbitLimitMoment_two (ρ : ℝ) :
    quadraticOrbitLimitMoment ρ 2 = 2 * (ρ ^ 2 - 1) / 3 := by
  rw [quadraticOrbitLimitMoment, quadraticOrbitLimitNewtonSum_succ]
  simp [leadRatio, leadDiff, coeff_euler, Finset.Nat.antidiagonal_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, quadraticOrbitLimitNewtonSum_one,
    quadraticOrbitLimitNewtonSum_zero]
  ring

/-- **The triangular identity of issue #2110, differentiated form.**  The generating series
`M = ∑ μ_k t ^ k` of the signed limiting Newton sums satisfies
`(M + t M' - 1) G = -t G'` with `G = 1 + ρ t M + t² M²`.  Equivalently,
`log G = -∑_{k ≥ 1} (k + 1) / k * μ_k t ^ k`, which is the identity
`log (1 + ρ z L + z² L²) = ∑ (-1) ^ (k - 1) (k + 1) / k * m_k z ^ k` of the issue. -/
theorem quadraticOrbitLimitNewtonSum_series_identity (ρ : ℝ) :
    (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ) +
        PowerSeries.X * d⁄dX (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) - 1) *
      (1 + PowerSeries.C ρ * PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ) +
        PowerSeries.X ^ 2 * PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ) ^ 2) =
      -(PowerSeries.X * d⁄dX (1 + PowerSeries.C ρ * PowerSeries.X *
          PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ) +
        PowerSeries.X ^ 2 * PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ) ^ 2)) := by
  have h := leadDiff_mul_leadRatio ρ
  simp only [leadDiff, leadRatio, euler] at h
  have e : PowerSeries.C ρ * PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ) =
      PowerSeries.X * (PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) := by
    ring
  rw [e]
  exact h

/-! ### Polynomial growth of the Newton sums -/

/-- The family `A n` has, in each coefficient `i ≤ K`, a polynomial dependence on `n` of degree
at most `i + a` whose top coefficient is the `i`-th coefficient of `α`. -/
private def Graded (A : ℕ → ℝ⟦X⟧) (a : ℕ) (α : ℝ⟦X⟧) (K : ℕ) : Prop :=
  ∀ i ≤ K, PolyLead (fun n => PowerSeries.coeff i (A n)) (i + a) (PowerSeries.coeff i α)

private lemma Graded.congr {A B : ℕ → ℝ⟦X⟧} {a K : ℕ} {α β : ℝ⟦X⟧} (h : Graded A a α K)
    (hAB : ∀ n, A n = B n) (hαβ : α = β) : Graded B a β K := fun i hi =>
  (h i hi).congr (fun n => by rw [hAB]) rfl (by rw [hαβ])

private lemma Graded.mono {A : ℕ → ℝ⟦X⟧} {a K K' : ℕ} {α : ℝ⟦X⟧} (h : Graded A a α K)
    (hK : K' ≤ K) : Graded A a α K' := fun i hi => h i (hi.trans hK)

private lemma Graded.C (c : ℝ) (K : ℕ) :
    Graded (fun _ => PowerSeries.C c) 0 (PowerSeries.C c) K := by
  intro i _
  rcases i with _ | i
  · simpa using PolyLead.const c
  · simpa [PowerSeries.coeff_C] using PolyLead.zero (i + 1 + 0)

private lemma Graded.lift {A : ℕ → ℝ⟦X⟧} {a K : ℕ} {α : ℝ⟦X⟧} (h : Graded A a α K) :
    Graded A (a + 1) 0 K := fun i hi => by
  simpa [← add_assoc] using (h i hi).lift

private lemma Graded.add {A B : ℕ → ℝ⟦X⟧} {a K : ℕ} {α β : ℝ⟦X⟧} (hA : Graded A a α K)
    (hB : Graded B a β K) : Graded (fun n => A n + B n) a (α + β) K := fun i hi => by
  simpa using (hA i hi).add (hB i hi)

private lemma Graded.C_mul {A : ℕ → ℝ⟦X⟧} {a K : ℕ} {α : ℝ⟦X⟧} (h : Graded A a α K)
    (c : ℝ) : Graded (fun n => PowerSeries.C c * A n) a (PowerSeries.C c * α) K :=
  fun i hi => by simpa using (h i hi).const_mul c

private lemma Graded.sub {A B : ℕ → ℝ⟦X⟧} {a K : ℕ} {α β : ℝ⟦X⟧} (hA : Graded A a α K)
    (hB : Graded B a β K) : Graded (fun n => A n - B n) a (α - β) K :=
  (hA.add (hB.C_mul (-1))).congr (fun n => by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])

private lemma Graded.map_euler {A : ℕ → ℝ⟦X⟧} {a K : ℕ} {α : ℝ⟦X⟧} (h : Graded A a α K) :
    Graded (fun n => euler (A n)) a (euler α) K := fun i hi => by
  simpa [coeff_euler] using (h i hi).const_mul i

private lemma Graded.mul {A B : ℕ → ℝ⟦X⟧} {a b K : ℕ} {α β : ℝ⟦X⟧} (hA : Graded A a α K)
    (hB : Graded B b β K) : Graded (fun n => A n * B n) (a + b) (α * β) K := by
  intro i hi
  simp only [PowerSeries.coeff_mul]
  refine PolyLead.sum _ fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  exact ((hA q.1 (by lia)).mul (hB q.2 (by lia))).congr (fun _ => rfl) (by lia) rfl

private lemma Graded.X_mul {A : ℕ → ℝ⟦X⟧} {a K : ℕ} {α : ℝ⟦X⟧} (h : Graded A (a + 1) α K) :
    Graded (fun n => PowerSeries.X * A n) a (PowerSeries.X * α) (K + 1) := by
  intro i hi
  rcases i with _ | i
  · simpa using PolyLead.zero (0 + a)
  · simpa [PowerSeries.coeff_succ_X_mul, add_right_comm i 1 a, add_assoc] using
      h i (by lia)

/-- If the Newton series are graded up to `K`, the ratio series are graded up to `K + 1`, with
leading series `1 + ρ t M + t² M²`. -/
private lemma Graded.ratio {L : ℕ → ℝ⟦X⟧} {K : ℕ} {M : ℝ⟦X⟧} (ρ γ : ℝ)
    (hL : Graded L 1 M K) :
    Graded (fun n => ratioSeries ρ γ (L n)) 0 (leadRatio ρ M) (K + 1) := by
  have h1 : Graded (fun n => PowerSeries.C γ + PowerSeries.C ρ * L n) 1
      (0 + PowerSeries.C ρ * M) K := ((Graded.C γ K).lift).add (hL.C_mul ρ)
  have h2 : Graded (fun n => L n * L n - L n - euler (L n)) 2 (M * M - 0 - 0) K :=
    ((hL.mul hL).sub hL.lift).sub hL.map_euler.lift
  refine (((Graded.C 1 (K + 1)).add h1.X_mul).add (h2.X_mul.X_mul.mono (by lia))).congr
    (fun n => ?_) ?_
  · simp only [ratioSeries, map_one]
    ring
  · simp only [leadRatio, map_one]
    ring

variable (hP : IsQuadraticDifferentialOrbit P ρ γ)
include hP

/-- The Newton series and their forward differences are graded to every order. -/
private lemma IsQuadraticDifferentialOrbit.graded_newtonSeries (k : ℕ) :
    Graded (fun n => newtonSeries (P n)) 1 (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) k ∧
      Graded (fun n => newtonSeries (P (n + 1)) - newtonSeries (P n) - 1) 0
        (leadDiff (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ))) k := by
  set M := PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)
  have hcoeff0 : ∀ n, PowerSeries.coeff 0 (newtonSeries (P n)) = n := fun n => by
    rw [newtonSeries, PowerSeries.coeff_mk, newtonSum_zero_eq, (hP.monic_and_natDegree_eq n).2]
  induction k with
  | zero =>
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain rfl : i = 0 := by lia
        refine PolyLead.natCast.congr (fun n => (hcoeff0 n).symm) rfl ?_
        simp [M, quadraticOrbitLimitNewtonSum]
      · obtain rfl : i = 0 := by lia
        refine (PolyLead.zero 0).congr (fun n => ?_) rfl ?_
        · simp only [map_sub, hcoeff0, map_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
          push_cast
          simp
        · simp [M, leadDiff, euler, quadraticOrbitLimitNewtonSum]
  | succ k ih =>
      obtain ⟨hL, hD⟩ := ih
      have hG := hL.ratio ρ γ
      -- the coefficient `k + 1` of the forward difference
      have hDk : PolyLead (fun n => PowerSeries.coeff (k + 1)
          (newtonSeries (P (n + 1)) - newtonSeries (P n) - 1)) (k + 1)
          (PowerSeries.coeff (k + 1) (leadDiff M)) := by
        have hsum := PolyLead.sum (Finset.antidiagonal k) (d := k + 1)
          (f := fun q n => PowerSeries.coeff q.1
              (newtonSeries (P (n + 1)) - newtonSeries (P n) - 1) *
            PowerSeries.coeff (q.2 + 1) (ratioSeries ρ γ (newtonSeries (P n))))
          (a := fun q => PowerSeries.coeff q.1 (leadDiff M) *
            PowerSeries.coeff (q.2 + 1) (leadRatio ρ M)) fun q hq => by
          rw [Finset.mem_antidiagonal] at hq
          exact ((hD q.1 (by lia)).mul (hG (q.2 + 1) (by lia))).congr (fun _ => rfl)
            (by lia) rfl
        have hmain := ((hG (k + 1) le_rfl).const_mul (-((k : ℝ) + 1))).add
          (hsum.const_mul (-1))
        refine hmain.congr (fun n => ?_) (by lia) ?_
        · have h := congrArg (PowerSeries.coeff (k + 1)) (hP.newtonSeries_succ_mul_ratio n)
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', map_neg,
            coeff_euler] at h
          have h0 : PowerSeries.coeff 0 (ratioSeries ρ γ (newtonSeries (P n))) = 1 := by
            simp [ratioSeries]
          rw [h0] at h
          push_cast at h ⊢
          linear_combination -h
        · have hD' : PowerSeries.coeff (k + 1) (leadDiff M) =
              ((k : ℝ) + 2) * quadraticOrbitLimitNewtonSum ρ (k + 1) := by
            simp [M, leadDiff, coeff_euler]
            ring
          rw [hD', quadraticOrbitLimitNewtonSum_succ]
          field_simp
          ring
      have hLk : PolyLead (fun n => PowerSeries.coeff (k + 1) (newtonSeries (P n))) (k + 1 + 1)
          (PowerSeries.coeff (k + 1) M) := by
        refine (hDk.of_sub fun n => ?_).congr (fun _ => rfl) rfl ?_
        · simp [PowerSeries.coeff_one]
        · simp only [M, leadDiff, map_sub, map_add, coeff_euler, PowerSeries.coeff_mk,
            PowerSeries.coeff_one]
          push_cast
          field_simp
          ring
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases (Nat.le_succ_iff.1 hi) with hi | rfl
        · exact hL i hi
        · exact hLk
      · rcases (Nat.le_succ_iff.1 hi) with hi | rfl
        · exact hD i hi
        · exact hDk

/-- **Limiting Newton sums (issue #2110, §B).**  Along a quadratic differential orbit, the
`k`-th Newton sum is a polynomial in the rank `n` of degree at most `k + 1`, with coefficient
`μ_k` at `n ^ (k + 1)`; this leading coefficient does not depend on `γ`. -/
theorem IsQuadraticDifferentialOrbit.exists_newtonSum_eq_eval (k : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k + 1 ∧ Q.coeff (k + 1) = quadraticOrbitLimitNewtonSum ρ k ∧
      ∀ n : ℕ, newtonSum (P n) k = Q.eval (n : ℝ) := by
  obtain ⟨Q, hQ, hc, hf⟩ := (hP.graded_newtonSeries k).1 k le_rfl
  refine ⟨Q, hQ, by rw [hc, PowerSeries.coeff_mk], fun n => ?_⟩
  simpa [newtonSeries] using hf n

/-- The signed Newton sums `S_k(n) = ∑_j (-r_j) ^ k` of issue #2110 are polynomials in `n` of
degree at most `k + 1` with leading coefficient `m_k`. -/
theorem IsQuadraticDifferentialOrbit.exists_signedNewtonSum_eq_eval (k : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k + 1 ∧ Q.coeff (k + 1) = quadraticOrbitLimitMoment ρ k ∧
      ∀ n : ℕ, (-1) ^ k * newtonSum (P n) k = Q.eval (n : ℝ) := by
  obtain ⟨Q, hQ, hc, hf⟩ := hP.exists_newtonSum_eq_eval k
  refine ⟨C ((-1) ^ k) * Q, (natDegree_C_mul_le _ _).trans hQ, ?_, fun n => ?_⟩
  · rw [coeff_C_mul, hc, quadraticOrbitLimitMoment]
  · rw [eval_mul, eval_C, hf n]

omit hP in
private lemma tendsto_eval_div_pow {Q : ℝ[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) :
    Tendsto (fun n : ℕ => Q.eval (n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 (Q.coeff d)) := by
  set R := Q - C (Q.coeff d) * X ^ d
  have hR : R.degree < (X ^ d : ℝ[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro m hm
    have hm' : d ≤ m := by exact_mod_cast hm
    rcases hm'.lt_or_eq with h | rfl
    · simp [R, coeff_X_pow, h.ne', coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h)]
    · simp [R]
  have h := ((div_tendsto_atTop_zero_of_degree_lt hR).const_add (Q.coeff d)).comp
    tendsto_natCast_atTop_atTop
  rw [add_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [Function.comp_apply, R, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

/-- **Limiting moments.**  `S_k(n) / n ^ (k + 1) → m_k` for every `k`, independently of `γ`. -/
theorem IsQuadraticDifferentialOrbit.tendsto_signedNewtonSum_div (k : ℕ) :
    Tendsto (fun n : ℕ => (-1) ^ k * newtonSum (P n) k / (n : ℝ) ^ (k + 1)) atTop
      (𝓝 (quadraticOrbitLimitMoment ρ k)) := by
  obtain ⟨Q, hQ, hc, hf⟩ := hP.exists_signedNewtonSum_eq_eval k
  rw [← hc]
  exact (tendsto_eval_div_pow hQ).congr fun n => by rw [hf n]

private lemma IsQuadraticDifferentialOrbit.hasNonnegCoeffs (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) :
    HasNonnegCoeffs (P n) := by
  induction n with
  | zero => rw [hP.1]; exact hasNonnegCoeffs_one
  | succ n ih => rw [hP.2]; exact ih.rhoGammaOperator hρ hγ

/-- **Negative limiting moment forces eventual nonreal zeros (issue #2110, end of §D).**
For `ρ, γ ≥ 0`, if some limiting moment `m_k` is negative, then every sufficiently large row has
a nonreal zero: a real-rooted row has nonpositive roots, hence `S_k(n) ≥ 0`. -/
theorem IsQuadraticDifferentialOrbit.nonreal_root_of_limitMoment_neg (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) {k : ℕ} (hk : quadraticOrbitLimitMoment ρ k < 0) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ z : ℂ, ((P n).map Complex.ofRealHom).eval z = 0 ∧ z.im ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hP.tendsto_signedNewtonSum_div k).eventually_lt_const hk)
  refine ⟨N, fun n hn => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsplit : (P n).Splits := Polynomial.splits_of_all_roots_real hcon
  have hnonneg : 0 ≤ (-1) ^ k * newtonSum (P n) k := by
    rw [newtonSum_eq_roots_powerSum hsplit, Multiset.powerSum, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [← neg_pow]
    exact pow_nonneg (neg_nonneg.2
      (roots_nonpos_of_hasNonnegCoeffs (hP.hasNonnegCoeffs hρ hγ n) r hr)) k
  have := div_nonneg hnonneg (pow_nonneg (Nat.cast_nonneg n) (k + 1))
  linarith [hN n hn]

end RealRooted
