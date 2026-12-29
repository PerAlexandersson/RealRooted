module

public import RealRooted.MultivariateStability.MorrisDominance
public import Mathlib.RingTheory.Derivation.Basic
import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries.Derivation
public import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries.Coeff
public import RealRooted.MultivariateStability.MorrisSpecialization
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# The eigenvalue equation of the Morris constant term

We prove Liu--Zhang, arXiv:2609.15201v3, Lemma 5.3 (kernel identity), Lemma 5.4
(adjoint identity) and Proposition 5.5 (eigenvalue equation)
`D_q F_{m,q} = (2q - 2m + 1) m (m - 1) F_{m,q}` for the fixed-order constant term
`F_{m,q}` of `MorrisConstantTerm`, for all `m` and `q`. With Lemma 5.2 this gives
Theorem 5.6: for `q ≥ 2m - 2` the image of `F_{m,q}` over `ℝ` is the normalized stable
eigenfunction of Theorem 4.12, hence real stable; consequently the two-variable constant
term `H_m(y, w)` of Proposition 5.7 is real stable (RealRooted issue #2017).

All derivatives are Euler derivations `θᵢ = zᵢ ∂/∂zᵢ` of a field. On symmetric
polynomials, `D_q` becomes `∑ᵢ (θᵢ + 2Aᵢθᵢ - θᵢ²)` with `Aᵢ = ∑_{j ≠ i} zᵢ / (zᵢ - zⱼ)`
(`morrisEulerOp`). Lemmas 5.3 and 5.4 are proved for this Euler form, the latter for every
Laurent series, not only symmetric polynomials. The kernel identity is used in one field
containing both alphabets: `b` generates the tower `ℚ((b₁))⋯((b_q))`, and `z` the tower
over it. Evaluation at the tower variables is injective (`eval₂_X_injective`), which
transports the eigenvalue equation back to `ℚ[b₁, …, b_q]`.
-/

@[expose] public section

noncomputable section

namespace RealRooted.LiuZhang

open Finset

/-! ### The Euler form of the Morris operator -/

section EulerOperator

variable {ι 𝔽 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝔽]

/-- The weight `Aᵢ = ∑_{j ≠ i} xᵢ / (xᵢ - xⱼ)` of Liu--Zhang, proof of Lemma 5.4. -/
def morrisLogWeight (x : ι → 𝔽) (i : ι) : 𝔽 :=
  ∑ j ∈ univ.erase i, x i / (x i - x j)

/-- The Euler form `∑ᵢ (θᵢ G + 2 Aᵢ θᵢ G - θᵢ² G)` of the Morris operator, the
right side of (ct:theta-operator) in Liu--Zhang, proof of Lemma 5.4. -/
def morrisEulerOp (x : ι → 𝔽) (δ : ι → Derivation ℤ 𝔽 𝔽) (G : 𝔽) : 𝔽 :=
  ∑ i, (δ i G + 2 * morrisLogWeight x i * δ i G - δ i (δ i G))

/-- The diagonal term `xᵢ / (xᵢ - xᵢ) = 0` may be added to `Aᵢ`. -/
theorem morrisLogWeight_eq_sum (x : ι → 𝔽) (i : ι) :
    morrisLogWeight x i = ∑ j, x i / (x i - x j) := by
  rw [morrisLogWeight, ← sum_erase_add _ _ (mem_univ i), sub_self, div_zero, add_zero]

private theorem two_mul_sum_logWeight_mul (x g : ι → 𝔽) :
    2 * ∑ i, morrisLogWeight x i * g i = ∑ i, ∑ j, (x i * g i - x j * g j) / (x i - x j) := by
  have h : ∑ i, ∑ j, x j * g j / (x i - x j) = -∑ i, ∑ j, x i * g i / (x i - x j) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← neg_sub (x i), div_neg]
  simp only [sub_div, sum_sub_distrib]
  rw [h, sub_neg_eq_add, ← two_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [morrisLogWeight_eq_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- `2 ∑ᵢ Aᵢ = n(n - 1)` for distinct `x₁, …, xₙ`, since `Aᵢ + Aⱼ` pairs to one. -/
theorem two_mul_sum_morrisLogWeight {x : ι → 𝔽} (hx : Function.Injective x) :
    2 * ∑ i, morrisLogWeight x i =
      ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : 𝔽) := by
  have h := two_mul_sum_logWeight_mul x fun _ => 1
  simp only [mul_one] at h
  rw [h]
  have hpt (i j : ι) : (x i - x j) / (x i - x j) = 1 - if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [div_self (sub_ne_zero.mpr (hx.ne hij)), hij]
  simp only [hpt, sum_sub_distrib, sum_const, card_univ, sum_ite_eq, mem_univ, ↓reduceIte,
    nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · push_cast [Nat.cast_sub hpos]
    ring

private theorem derivation_prod_eq (D : Derivation ℤ 𝔽 𝔽) {α : Type*} (s : Finset α)
    (f : α → 𝔽) (hf : ∀ a ∈ s, f a ≠ 0) :
    D (∏ a ∈ s, f a) = (∏ a ∈ s, f a) * ∑ a ∈ s, D (f a) / f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz,
      ih fun b hb => hf b (mem_insert_of_mem hb), smul_eq_mul, smul_eq_mul]
    field_simp
    ring

private theorem derivation_prod_eq_zero (D : Derivation ℤ 𝔽 𝔽) {α : Type*} (s : Finset α)
    (f : α → 𝔽) (hf : ∀ a ∈ s, D (f a) = 0) : D (∏ a ∈ s, f a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih fun b hb => hf b (mem_insert_of_mem hb),
      hf a (mem_insert_self a s), smul_zero, smul_zero, add_zero]

/-- Multiplying by a constant of every `δᵢ` commutes with the Euler form. -/
theorem morrisEulerOp_mul_of_eq_zero (x : ι → 𝔽) (δ : ι → Derivation ℤ 𝔽 𝔽) {W : 𝔽}
    (hW : ∀ i, δ i W = 0) (G : 𝔽) :
    morrisEulerOp x δ (W * G) = W * morrisEulerOp x δ G := by
  have h (i : ι) (H : 𝔽) : δ i (W * H) = W * δ i H := by
    rw [Derivation.leibniz, hW, smul_zero, add_zero, smul_eq_mul]
  simp only [morrisEulerOp, mul_sum, h]
  exact sum_congr rfl fun i _ => by ring

/-- Liu--Zhang, Lemma 5.4, abstract form: if every `Φ ∘ δᵢ` vanishes and
`δᵢ W = -2 Aᵢ W`, then `Φ(W · morrisEulerOp G) = n(n - 1) Φ(W G)`. No symmetry of `G`
is needed. -/
theorem map_mul_morrisEulerOp {M : Type*} [AddCommGroup M] (Φ : 𝔽 →+ M) {x : ι → 𝔽}
    (hx : Function.Injective x) (δ : ι → Derivation ℤ 𝔽 𝔽) (hΦ : ∀ i H, Φ (δ i H) = 0)
    {W : 𝔽} (hW : ∀ i, δ i W = -2 * morrisLogWeight x i * W) (G : 𝔽) :
    Φ (W * morrisEulerOp x δ G) =
      (Fintype.card ι * (Fintype.card ι - 1)) • Φ (W * G) := by
  have key (i : ι) : W * (δ i G + 2 * morrisLogWeight x i * δ i G - δ i (δ i G)) =
      δ i (W * G - W * δ i G) + 2 * morrisLogWeight x i * (W * G) := by
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, hW]
    simp only [smul_eq_mul]
    ring
  rw [morrisEulerOp, mul_sum, sum_congr rfl fun i _ => key i, map_sum]
  simp only [map_add, hΦ, zero_add]
  rw [← map_sum, ← sum_mul, ← mul_sum, two_mul_sum_morrisLogWeight hx, ← nsmul_eq_mul,
    map_nsmul]

private theorem sum_lt_ite_split {m : ℕ} (x : Fin m → 𝔽) (i : Fin m) :
    ∑ a, ∑ b with a < b,
        ((if i = a then x a else 0) - (if i = b then x b else 0)) / (x a - x b) =
      ∑ j, x i / (x i - x j) := by
  have hpt (a b : Fin m) : (if a < b then
      ((if i = a then x a else 0) - (if i = b then x b else 0)) / (x a - x b) else 0) =
      (if i = a then (if a < b then x i / (x i - x b) else 0) else 0) +
        (if i = b then (if a < b then x i / (x i - x a) else 0) else 0) := by
    by_cases hab : a < b
    · by_cases hia : i = a
      · subst hia
        simp [hab, hab.ne]
      · by_cases hib : i = b
        · subst hib
          simp only [hab, hia, ↓reduceIte, zero_sub, zero_add]
          rw [neg_div, ← div_neg, neg_sub]
        · simp [hab, hia, hib]
    · simp [hab]
  simp only [sum_filter, hpt, sum_add_distrib]
  rw [sum_comm (f := fun a b => if i = a then (if a < b then x i / (x i - x b) else 0) else 0)]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h
    simp
  · simp [h, h.not_gt]

/-- The Vandermonde weight `W = Δ(x)⁻²` satisfies `δᵢ W = -2 Aᵢ W` when `δᵢ xⱼ = δᵢⱼ xⱼ`.
This is (ct:weight-derivative) in Liu--Zhang, proof of Lemma 5.4. -/
theorem derivation_inv_vandermonde_sq {m : ℕ} {x : Fin m → 𝔽} (hx : Function.Injective x)
    (δ : Fin m → Derivation ℤ 𝔽 𝔽) (hδ : ∀ i j, δ i (x j) = if i = j then x j else 0)
    (i : Fin m) :
    δ i ((∏ a, ∏ b with a < b, (x a - x b)) ^ 2)⁻¹ =
      -2 * morrisLogWeight x i * ((∏ a, ∏ b with a < b, (x a - x b)) ^ 2)⁻¹ := by
  have hP (a : Fin m) : ∏ b with a < b, (x a - x b) ≠ 0 :=
    prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (hx.ne (mem_filter.mp hb).2.ne)
  have hV : ∏ a, ∏ b with a < b, (x a - x b) ≠ 0 := prod_ne_zero_iff.mpr fun a _ => hP a
  have hinner (a : Fin m) : δ i (∏ b with a < b, (x a - x b)) / ∏ b with a < b, (x a - x b) =
      ∑ b with a < b, ((if i = a then x a else 0) - (if i = b then x b else 0)) /
        (x a - x b) := by
    rw [derivation_prod_eq _ _ _ fun b hb => sub_ne_zero.mpr (hx.ne (mem_filter.mp hb).2.ne),
      mul_div_cancel_left₀ _ (hP a)]
    simp only [map_sub, hδ]
  have hdV : δ i (∏ a, ∏ b with a < b, (x a - x b)) =
      morrisLogWeight x i * ∏ a, ∏ b with a < b, (x a - x b) := by
    rw [derivation_prod_eq _ _ _ fun a _ => hP a, mul_comm]
    simp only [hinner]
    rw [sum_lt_ite_split, morrisLogWeight_eq_sum]
  rw [Derivation.leibniz_inv, Derivation.leibniz_pow, hdV]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- On a symmetric polynomial, a Morris operator `D_q` evaluated in a field becomes the
Euler form `morrisEulerOp`, provided each `δᵣ` acts as `xᵣ ∂/∂xᵣ` on evaluations. This is
(ct:theta-operator) in Liu--Zhang, proof of Lemma 5.4. -/
theorem map_morrisD_of_isSymmetric {q : ℕ} {R : Type*} [CommRing R]
    (ev : MvPolynomial (Fin q) R →+* 𝔽) {x : Fin q → 𝔽} (hxev : ∀ r, ev (MvPolynomial.X r) = x r)
    (hx : Function.Injective x) (δ : Fin q → Derivation ℤ 𝔽 𝔽)
    (hδ : ∀ r P, δ r (ev P) = x r * ev (MvPolynomial.pderiv r P))
    {P : MvPolynomial (Fin q) R} (hP : P.IsSymmetric) :
    ev (morrisD q P) = morrisEulerOp x δ (ev P) := by
  have hA (r : Fin q) : ev (MvPolynomial.X r ^ 2 *
      MvPolynomial.pderiv r (MvPolynomial.pderiv r P)) = δ r (δ r (ev P)) - δ r (ev P) := by
    rw [hδ r P, Derivation.leibniz, hδ, ← hxev r, hδ r (MvPolynomial.X r),
      MvPolynomial.pderiv_X_self, map_one, map_mul, map_pow, hxev]
    simp only [smul_eq_mul]
    ring
  have hB (r t : Fin q) (h : r ≠ t) :
      ev (MvPolynomial.squaredPDerivDividedDifference r t h P) =
        (x r * δ r (ev P) - x t * δ t (ev P)) / (x r - x t) := by
    rw [eq_div_iff (sub_ne_zero.mpr (hx.ne h)), mul_comm]
    have := congrArg ev (MvPolynomial.X_sub_X_mul_squaredPDerivDividedDifference_of_isSymmetric
      hP r t h)
    simp only [map_mul, map_sub, map_pow, hxev] at this
    rw [this, hδ, hδ]
    ring
  have hB' (r t : Fin q) : ev (if hij : r ≠ t then
      MvPolynomial.squaredPDerivDividedDifference r t hij P else 0) =
        (x r * δ r (ev P) - x t * δ t (ev P)) / (x r - x t) := by
    by_cases h : r = t
    · subst h
      simp
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceDIte]
      exact hB r t h
  rw [morrisD_apply, map_sub, morrisB_eq_morrisBOrdered_of_isSymmetric hP, morrisBOrdered_apply,
    morrisA_apply, map_sum, map_sum]
  simp only [map_sum, hB', hA]
  rw [← two_mul_sum_logWeight_mul, morrisEulerOp, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

end EulerOperator

/-! ### The kernel identity -/

section Kernel

variable {ι κ 𝔽 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Field 𝔽]

private theorem kernel_deriv (x : ι → 𝔽) (y : κ → 𝔽) (hf : ∀ r i, 1 + x r * y i ≠ 0)
    (δ : ι → Derivation ℤ 𝔽 𝔽) (hδx : ∀ r t, δ r (x t) = if r = t then x t else 0)
    (hδy : ∀ r i, δ r (y i) = 0) (r : ι) :
    δ r (∏ t, ∏ i, (1 + x t * y i)) =
      (∏ t, ∏ i, (1 + x t * y i)) * ∑ i, x r * y i / (1 + x r * y i) := by
  have hfac (t : ι) (i : κ) : δ r (1 + x t * y i) = if r = t then x t * y i else 0 := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hδy, hδx, smul_zero,
      zero_add, smul_eq_mul]
    split_ifs <;> ring
  have hrow (t : ι) : δ r (∏ i, (1 + x t * y i)) / ∏ i, (1 + x t * y i) =
      if r = t then ∑ i, x r * y i / (1 + x r * y i) else 0 := by
    rw [derivation_prod_eq _ _ _ fun i _ => hf t i,
      mul_div_cancel_left₀ _ (prod_ne_zero_iff.mpr fun i _ => hf t i)]
    simp only [hfac]
    by_cases h : r = t
    · subst h
      simp only [↓reduceIte]
    · simp [h]
  rw [derivation_prod_eq _ _ _ fun t _ => prod_ne_zero_iff.mpr fun i _ => hf t i]
  simp only [hrow, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem kernel_half (x : ι → 𝔽) (y : κ → 𝔽) (hx : Function.Injective x)
    (hf : ∀ r i, 1 + x r * y i ≠ 0) (δ : ι → Derivation ℤ 𝔽 𝔽)
    (hδx : ∀ r t, δ r (x t) = if r = t then x t else 0) (hδy : ∀ r i, δ r (y i) = 0)
    (u : ι → κ → 𝔽) (hu : ∀ r i, u r i = x r * y i / (1 + x r * y i)) :
    morrisEulerOp x δ (∏ r, ∏ i, (1 + x r * y i)) = (∏ r, ∏ i, (1 + x r * y i)) *
      (2 * ((Fintype.card ι : 𝔽) - 1) * ∑ r, ∑ i, u r i - ∑ r, (∑ i, u r i) ^ 2 -
        ∑ i, (∑ r, u r i) ^ 2 + 2 * ∑ r, ∑ i, u r i ^ 2) := by
  set Kp := ∏ r, ∏ i, (1 + x r * y i) with hK
  have hK1 (r : ι) : δ r Kp = Kp * ∑ i, u r i := by
    rw [hK, kernel_deriv x y hf δ hδx hδy r]
    simp only [hu]
  have hu' (r : ι) (i : κ) : δ r (u r i) = u r i - u r i ^ 2 := by
    have hfi := hf r i
    rw [hu, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero, zero_add,
      Derivation.leibniz, hδy, hδx]
    simp only [↓reduceIte, smul_eq_mul]
    field_simp
    ring
  have hK3 (r : ι) : δ r (δ r Kp) =
      Kp * ((∑ i, u r i) ^ 2 + ∑ i, u r i - ∑ i, u r i ^ 2) := by
    rw [hK1, Derivation.leibniz, hK1, map_sum]
    simp only [hu', smul_eq_mul, sum_sub_distrib]
    ring
  have hterm (r : ι) : δ r Kp + 2 * morrisLogWeight x r * δ r Kp - δ r (δ r Kp) =
      Kp * (2 * (morrisLogWeight x r * ∑ i, u r i) + ∑ i, u r i ^ 2 - (∑ i, u r i) ^ 2) := by
    rw [hK3, hK1]
    ring
  have hpair (r t : ι) : (x r * ∑ i, u r i - x t * ∑ i, u t i) / (x r - x t) =
      ∑ i, (u r i + u t i - u r i * u t i) -
        if r = t then ∑ i, (2 * u r i - u r i ^ 2) else 0 := by
    by_cases h : r = t
    · subst h
      simp only [sub_self, zero_div, ↓reduceIte]
      rw [eq_comm, sub_eq_zero]
      exact sum_congr rfl fun i _ => by ring
    · simp only [h, ↓reduceIte, sub_zero]
      rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      have h1 := hf r i
      have h2 := hf t i
      have h3 := sub_ne_zero.mpr (hx.ne h)
      have h1' : 1 + y i * x r ≠ 0 := by rwa [mul_comm]
      have h2' : 1 + y i * x t ≠ 0 := by rwa [mul_comm]
      rw [hu, hu]
      field_simp
      ring
  have hsq : ∑ r, ∑ t, ∑ i, u r i * u t i = ∑ i, (∑ r, u r i) ^ 2 := by
    calc ∑ r, ∑ t, ∑ i, u r i * u t i = ∑ r, ∑ i, ∑ t, u r i * u t i :=
          sum_congr rfl fun r _ => sum_comm
      _ = ∑ i, ∑ r, ∑ t, u r i * u t i := sum_comm
      _ = _ := by simp only [sq, sum_mul_sum]
  have hS2 : 2 * ∑ r, morrisLogWeight x r * ∑ i, u r i =
      2 * (Fintype.card ι : 𝔽) * ∑ r, ∑ i, u r i - ∑ i, (∑ r, u r i) ^ 2 -
        (2 * ∑ r, ∑ i, u r i - ∑ r, ∑ i, u r i ^ 2) := by
    rw [two_mul_sum_logWeight_mul]
    simp only [hpair, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_add_distrib,
      sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hsq]
    ring
  rw [morrisEulerOp, sum_congr rfl fun r _ => hterm r, ← mul_sum, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, hS2]
  ring

/-- Liu--Zhang, Lemma 5.3, in a field containing both alphabets. Let `δᵣ` and `εᵢ` be
derivations with `δᵣ xₜ = δᵣₜ xₜ`, `δᵣ yᵢ = 0`, `εᵢ yⱼ = δᵢⱼ yⱼ` and `εᵢ xᵣ = 0`, and let
`K = ∏ᵣ ∏ᵢ (1 + xᵣ yᵢ)`. Then `D^{(x)} K - D^{(y)} K = 2(q - m) E_x K`, with both Morris
operators in Euler form. -/
theorem morrisEulerOp_kernel [DecidableEq κ] (x : ι → 𝔽) (y : κ → 𝔽) (hx : Function.Injective x)
    (hy : Function.Injective y) (hf : ∀ r i, 1 + x r * y i ≠ 0)
    (δ : ι → Derivation ℤ 𝔽 𝔽) (ε : κ → Derivation ℤ 𝔽 𝔽)
    (hδx : ∀ r t, δ r (x t) = if r = t then x t else 0) (hδy : ∀ r i, δ r (y i) = 0)
    (hεy : ∀ i j, ε i (y j) = if i = j then y j else 0) (hεx : ∀ i r, ε i (x r) = 0) :
    morrisEulerOp x δ (∏ r, ∏ i, (1 + x r * y i)) =
      morrisEulerOp y ε (∏ r, ∏ i, (1 + x r * y i)) +
        2 * ((Fintype.card ι : 𝔽) - Fintype.card κ) *
          ∑ r, δ r (∏ r, ∏ i, (1 + x r * y i)) := by
  set u : ι → κ → 𝔽 := fun r i => x r * y i / (1 + x r * y i) with hu
  have hK : ∏ i, ∏ r, (1 + y i * x r) = ∏ r, ∏ i, (1 + x r * y i) := by
    rw [prod_comm]
    exact prod_congr rfl fun r _ => prod_congr rfl fun i _ => by ring
  have h1 := kernel_half x y hx hf δ hδx hδy u fun r i => rfl
  have h2 := kernel_half y x hy (fun i r => by rw [mul_comm]; exact hf r i) ε hεy hεx
    (fun i r => u r i) fun i r => by simp only [hu]; ring
  rw [hK] at h2
  have c1 : ∑ i, ∑ r, u r i = ∑ r, ∑ i, u r i := sum_comm
  have c2 : ∑ i, ∑ r, u r i ^ 2 = ∑ r, ∑ i, u r i ^ 2 := sum_comm
  have hsum : ∑ r, δ r (∏ r, ∏ i, (1 + x r * y i)) =
      (∏ r, ∏ i, (1 + x r * y i)) * ∑ r, ∑ i, u r i := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => kernel_deriv x y hf δ hδx hδy r
  rw [h1, h2, c1, c2, hsum]
  ring

end Kernel

/-! ### The eigenvalue equation -/

section EigenEquation

open IteratedLaurentSeries

/-- The coefficient of `z^d` in a polynomial evaluated at the tower variables is the
coefficient of `X^d`. -/
theorem coeffAt_eval₂_X {K : Type*} [Field K] (q : ℕ) (P : MvPolynomial (Fin q) K)
    (d : Fin q →₀ ℕ) : coeffAt q (fun r => (d r : ℤ)) (P.eval₂ (C q) (X q)) = P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : e.prod (fun r k => X (R := K) q r ^ k) =
        IteratedLaurentSeries.monomial q (fun r => (e r : ℤ)) := by
      rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, IteratedLaurentSeries.monomial]
      simp only [zpow_natCast]
    rw [MvPolynomial.eval₂_monomial, hmon, coeffAt_C_mul,
      ← mul_one (IteratedLaurentSeries.monomial q _), coeffAt_monomial_mul, coeffAt_one,
      MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h
      simp
    · have hne : (fun r => (d r : ℤ)) - (fun r => (e r : ℤ)) ≠ 0 := fun h' =>
        h (Finsupp.ext fun r => by
          have := congrFun h' r
          simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
          exact this.symm)
      simp [h, hne]
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add, map_add, hP, hQ, AddMonoidAlgebra.coeff_add]
    rfl

/-- The tower variables are algebraically independent: evaluation at them is injective. -/
theorem eval₂_X_injective {K : Type*} [Field K] (q : ℕ) :
    Function.Injective fun P : MvPolynomial (Fin q) K => P.eval₂ (C q) (X q) := by
  intro P Q h
  have h' : P.eval₂ (C q) (X q) = Q.eval₂ (C q) (X q) := h
  ext d
  rw [← coeffAt_eval₂_X, ← coeffAt_eval₂_X, h']

/-- The kernel `∏ (1 + b_r zᵢ)` in the tower over `ℚ((b₁))⋯((b_q))`. -/
private def bzKernel (m q : ℕ) : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m :=
  ∏ r : Fin q, ∏ i : Fin m, (1 + C m (X q r) * X m i)

/-- The weight `Δₘ(z)⁻²` in the tower over `ℚ((b₁))⋯((b_q))`. -/
private def bzWeight (m q : ℕ) : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m :=
  ((morrisVandermonde (IteratedLaurentSeries ℚ q) m) ^ 2)⁻¹

private theorem one_add_C_mul_X_ne_zero {K : Type*} [Field K] (m : ℕ) (c : K) (i : Fin m) :
    1 + C m c * X m i ≠ 0 := by
  intro h
  have := congrArg (constantTerm m) h
  rw [map_add, ← map_one (C m), constantTerm_C, constantTerm_C_mul, constantTerm_X, mul_zero,
    add_zero, map_zero] at this
  exact one_ne_zero this

private theorem liftDeriv_bzWeight (m q : ℕ) (r : Fin q) :
    liftDeriv (eulerDeriv q r) m (bzWeight m q) = 0 := by
  have hV : liftDeriv (eulerDeriv q r) m (morrisVandermonde (IteratedLaurentSeries ℚ q) m) = 0 :=
    derivation_prod_eq_zero _ _ _ fun a _ => derivation_prod_eq_zero _ _ _ fun b _ => by
      rw [map_sub, liftDeriv_X, liftDeriv_X, sub_zero]
  rw [bzWeight, Derivation.leibniz_inv, Derivation.leibniz_pow, hV, smul_zero, smul_zero,
    smul_zero]

private theorem morrisLogWeight_C (m q : ℕ) (r : Fin q) :
    morrisLogWeight (fun t => C (R := IteratedLaurentSeries ℚ q) m (X q t)) r =
      C m (morrisLogWeight (X q) r) := by
  simp only [morrisLogWeight, map_sum, map_div₀, map_sub]

private theorem morrisEulerOp_constantTerm (m q : ℕ)
    (H : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m) :
    morrisEulerOp (X q) (eulerDeriv q) (constantTerm m H) =
      constantTerm m (morrisEulerOp (fun t => C m (X q t))
        (fun t => liftDeriv (eulerDeriv q t) m) H) := by
  simp only [morrisEulerOp, map_sum, map_add, map_sub, morrisLogWeight_C]
  refine sum_congr rfl fun r _ => ?_
  have h2C : (2 : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m) *
      C m (morrisLogWeight (X q) r) = C m (2 * morrisLogWeight (X q) r) := by
    rw [map_mul, map_ofNat]
  rw [h2C, constantTerm_C_mul, constantTerm_liftDeriv, constantTerm_liftDeriv,
    constantTerm_liftDeriv]

private theorem kernel_tower (m q : ℕ) :
    morrisEulerOp (fun t => C m (X q t)) (fun t => liftDeriv (eulerDeriv q t) m)
        (bzKernel m q) =
      morrisEulerOp (X m) (eulerDeriv m) (bzKernel m q) +
        2 * ((q : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m) -
          (m : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m)) *
          ∑ r, liftDeriv (eulerDeriv q r) m (bzKernel m q) := by
  have h := morrisEulerOp_kernel (fun t => C (R := IteratedLaurentSeries ℚ q) m (X q t)) (X m)
    (fun a b h => X_injective q ((C (R := IteratedLaurentSeries ℚ q) m).injective h))
    (X_injective m)
    (fun r i => one_add_C_mul_X_ne_zero m _ i) (fun t => liftDeriv (eulerDeriv q t) m)
    (eulerDeriv m)
    (fun r t => by
      simp only [liftDeriv_C, eulerDeriv_X]
      split_ifs
      · rfl
      · exact map_zero _)
    (fun r i => liftDeriv_X _ m i) (fun i j => eulerDeriv_X m i j)
    (fun i r => eulerDeriv_C m i _)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

private theorem constantTerm_bzWeight_mul_morrisEulerOp (m q : ℕ) :
    constantTerm m (bzWeight m q * morrisEulerOp (X m) (eulerDeriv m) (bzKernel m q)) =
      ((m * (m - 1) : ℕ) : IteratedLaurentSeries ℚ q) *
        constantTerm m (bzWeight m q * bzKernel m q) := by
  have hW (i : Fin m) : eulerDeriv m i (bzWeight m q) =
      -2 * morrisLogWeight (X m) i * bzWeight m q :=
    derivation_inv_vandermonde_sq (X_injective m) (eulerDeriv m) (fun i j => eulerDeriv_X m i j) i
  rw [map_mul_morrisEulerOp (constantTerm m) (X_injective m) (eulerDeriv m)
    (fun i H => constantTerm_eulerDeriv m i H) hW, Fintype.card_fin, nsmul_eq_mul]

private theorem eval₂_morrisConstantTermPolynomial_tower (m q : ℕ) :
    (morrisConstantTermPolynomial m q).eval₂ (C q) (X q) =
      constantTerm m (bzWeight m q * bzKernel m q) :=
  eval₂_morrisConstantTermPolynomial (C q) m q (X q)

private theorem constantTerm_euler_term (m q : ℕ) :
    constantTerm m (bzWeight m q * (2 * ((q : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m)
        - (m : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m)) *
          ∑ r, liftDeriv (eulerDeriv q r) m (bzKernel m q))) =
      C q (2 * ((q : ℚ) - m) * ((m * (m - 1) : ℕ) : ℚ)) *
        (morrisConstantTermPolynomial m q).eval₂ (C q) (X q) := by
  have hc : (2 * ((q : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m) -
      (m : IteratedLaurentSeries (IteratedLaurentSeries ℚ q) m))) =
      C m (2 * ((q : IteratedLaurentSeries ℚ q) - (m : IteratedLaurentSeries ℚ q))) := by
    simp only [map_mul, map_sub, map_natCast, map_ofNat]
  have hW (r : Fin q) : bzWeight m q * liftDeriv (eulerDeriv q r) m (bzKernel m q) =
      liftDeriv (eulerDeriv q r) m (bzWeight m q * bzKernel m q) := by
    rw [Derivation.leibniz, liftDeriv_bzWeight, smul_zero, add_zero, smul_eq_mul]
  have hE : ∑ r, X q r * (MvPolynomial.pderiv r (morrisConstantTermPolynomial m q)).eval₂
      (C q) (X q) = C q ((m * (m - 1) : ℕ) : ℚ) *
        (morrisConstantTermPolynomial m q).eval₂ (C q) (X q) := by
    have h := (isHomogeneous_morrisConstantTermPolynomial m q).eulerOperator_eq_C_mul
    rw [MvPolynomial.eulerOperator] at h
    have h' := congrArg (fun P : MvPolynomial (Fin q) ℚ => P.eval₂ (C q) (X q)) h
    simpa only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_C] using h'
  rw [hc, mul_left_comm, mul_sum, sum_congr rfl fun r _ => hW r, constantTerm_C_mul, map_sum]
  simp only [constantTerm_liftDeriv, ← eval₂_morrisConstantTermPolynomial_tower, eulerDeriv_eval₂]
  rw [hE]
  simp only [map_mul, map_sub, map_natCast, map_ofNat]
  ring

/-- Liu--Zhang, Proposition 5.5: the fixed-order Morris constant term is an eigenfunction,
`D_q F_{m,q} = (2q - 2m + 1) m (m - 1) F_{m,q}`. It holds for all `m` and `q`. -/
theorem morrisD_morrisConstantTermPolynomial (m q : ℕ) :
    morrisD q (morrisConstantTermPolynomial m q) =
      ((2 * (q : ℚ) - 2 * m + 1) * m * (m - 1)) • morrisConstantTermPolynomial m q := by
  apply eval₂_X_injective (K := ℚ) q
  simp only
  set F := morrisConstantTermPolynomial m q with hF
  have h1 : F.eval₂ (C q) (X q) = (MvPolynomial.eval₂Hom (C q) (X q)) F := rfl
  have h1' (P : MvPolynomial (Fin q) ℚ) :
      P.eval₂ (C q) (X q) = (MvPolynomial.eval₂Hom (C q) (X q)) P := rfl
  have hD := map_morrisD_of_isSymmetric (MvPolynomial.eval₂Hom (C q) (X q))
    (fun r => MvPolynomial.eval₂Hom_X' _ _ r) (X_injective q) (eulerDeriv q)
    (fun r P => by rw [← h1', ← h1', eulerDeriv_eval₂])
    (isSymmetric_morrisConstantTermPolynomial m q)
  rw [h1', hD, ← h1', eval₂_morrisConstantTermPolynomial_tower, morrisEulerOp_constantTerm,
    morrisEulerOp_mul_of_eq_zero _ _ (fun r => liftDeriv_bzWeight m q r)]
  rw [kernel_tower, mul_add, map_add, constantTerm_bzWeight_mul_morrisEulerOp,
    constantTerm_euler_term, ← eval₂_morrisConstantTermPolynomial_tower,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← hF,
    ← map_natCast (C q), ← add_mul, ← map_add]
  congr 2
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp
  · push_cast [Nat.cast_sub hpos]
    ring

end EigenEquation

/-! ### Identification with the stable eigenfunction -/

section Identification

private theorem X_sub_X_mul_left_injective {σ R : Type*} [CommRing R] (i j : σ) (hij : i ≠ j) :
    Function.Injective (fun P : MvPolynomial σ R => (MvPolynomial.X i - MvPolynomial.X j) * P) := by
  classical
  intro P Q hPQ
  apply (MvPolynomial.asPolynomial (R := R) i).injective
  apply (Polynomial.monic_X_sub_C (MvPolynomial.X ⟨j, hij.symm⟩)).isRegular.left
  simpa only [map_mul, map_sub, MvPolynomial.asPolynomial_X_self,
    MvPolynomial.asPolynomial_X_of_ne i j hij.symm] using
      congrArg (MvPolynomial.asPolynomial (R := R) i) hPQ

private theorem map_swapDividedDifference {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {q : ℕ} (i j : Fin q) (hij : i ≠ j) (P : MvPolynomial (Fin q) R) :
    MvPolynomial.map f (MvPolynomial.swapDividedDifference i j hij P) =
      MvPolynomial.swapDividedDifference i j hij (MvPolynomial.map f P) := by
  apply X_sub_X_mul_left_injective (R := S) i j hij
  have h := congrArg (MvPolynomial.map f)
    (MvPolynomial.X_sub_X_mul_swapDividedDifference i j hij P)
  simp only [map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_rename] at h
  simp only
  rw [h, MvPolynomial.X_sub_X_mul_swapDividedDifference]

/-- A coefficient ring homomorphism commutes with the Morris operator `D_q`. -/
theorem map_morrisD {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {q : ℕ}
    (P : MvPolynomial (Fin q) R) :
    MvPolynomial.map f (morrisD q P) = morrisD q (MvPolynomial.map f P) := by
  have hs (i j : Fin q) (hij : i ≠ j) :
      MvPolynomial.map f (MvPolynomial.squaredPDerivDividedDifference i j hij P) =
        MvPolynomial.squaredPDerivDividedDifference i j hij (MvPolynomial.map f P) := by
    simp only [MvPolynomial.squaredPDerivDividedDifference, LinearMap.comp_apply,
      MvPolynomial.squaredPDeriv_apply, map_swapDividedDifference, map_mul, map_pow,
      MvPolynomial.map_X, MvPolynomial.pderiv_map]
  have hA : MvPolynomial.map f (morrisA q P) = morrisA q (MvPolynomial.map f P) := by
    simp only [morrisA_apply, map_sum, map_mul, map_pow, MvPolynomial.map_X,
      MvPolynomial.pderiv_map]
  have hB : MvPolynomial.map f (morrisB q P) = morrisB q (MvPolynomial.map f P) := by
    rw [morrisB_apply, morrisB_apply, map_nsmul, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact hs i j h.ne
    · exact map_zero _
  rw [morrisD_apply, morrisD_apply, map_sub, hA, hB]

private theorem partitionRow_eq_part {N : ℕ} (mu : N.Partition) (i : ℕ) :
    partitionRow mu i = mu.part i := by
  rw [partitionRow, ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  by_cases hi : i < (YoungDiagram.ofPartition mu).rowLens.length
  · rw [List.getD_eq_getElem _ _ hi, YoungDiagram.get_rowLens]
    rfl
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    symm
    apply Nat.eq_zero_of_not_pos
    intro hpos
    exact hi (by
      rw [YoungDiagram.length_rowLens]
      exact YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr hpos))

private theorem morrisLambda_part_eq (m i : ℕ) : (morrisLambda m).part i = m - 1 - i / 2 := by
  rw [morrisLambda_part]
  have h : (univ.filter fun a : Fin m => i < morrisStaircaseExp m a) =
      univ.filter fun a : Fin m => (a : ℕ) < m - 1 - i / 2 := by
    refine filter_congr fun a _ => ?_
    simp only [morrisStaircaseExp]
    lia
  rw [h, Fin.card_filter_val_lt]
  lia

private theorem two_mul_sum_range_sub (c : ℤ) (n : ℕ) :
    2 * ∑ i ∈ range n, (c - i) = n * (2 * c - n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_range_two_mul_sub (n : ℕ) :
    ∑ j ∈ range n, 2 * ((n : ℤ) - j) = n * (n + 1) := by
  have h := two_mul_sum_range_sub (n : ℤ) n
  rw [mul_sum] at h
  rw [h]
  ring

/-- The diagonal eigenvalue of `λ = (m-1, m-1, …, 1, 1)` is `(2q - 2m + 1) m (m - 1)`,
the scalar of Liu--Zhang Proposition 5.5, whenever `q ≥ 2m - 2`. -/
theorem morrisEigenvalue_morrisLambda {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    morrisEigenvalue q (morrisLambda m) = (2 * q - 2 * m + 1) * m * (m - 1) := by
  rw [morrisEigenvalue]
  simp only [partitionRow_eq_part, morrisLambda_part_eq]
  rw [sum_comm' (t' := range (m - 1)) (s' := fun j => range (2 * (m - 1 - j))) (fun i j => by
    simp only [mem_range]
    lia), mul_sum]
  have hterm (j : ℕ) (hj : j ∈ range (m - 1)) :
      2 * ∑ i ∈ range (2 * (m - 1 - j)), ((q : ℤ) + 1 - (i : ℕ) - 1 - (j : ℕ) - 1) =
        (2 * q - 2 * m + 1) * (2 * ((m - 1 : ℕ) - j)) := by
    have hj' := mem_range.mp hj
    rw [sum_congr rfl fun i _ => (by ring : ((q : ℤ) + 1 - (i : ℕ) - 1 - (j : ℕ) - 1) =
      ((q : ℤ) - 1 - j) - i), two_mul_sum_range_sub]
    push_cast [Nat.cast_sub (by lia : j ≤ m - 1), Nat.cast_sub (by lia : 1 ≤ m)]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_range_two_mul_sub]
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp
  · push_cast [Nat.cast_sub hpos]
    ring

/-- Proposition 5.5 over `ℝ`, with the diagonal eigenvalue of `λ` from Theorem 4.12. -/
theorem morrisD_map_morrisConstantTermPolynomial {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    morrisD q (MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q)) =
      (morrisEigenvalue q (morrisLambda m) : ℝ) •
        MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q) := by
  rw [← map_morrisD, morrisD_morrisConstantTermPolynomial, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, morrisEigenvalue_morrisLambda hq,
    eq_ratCast]
  congr 2
  push_cast
  ring

/-- Liu--Zhang, Theorem 5.6, identification: for `q ≥ 2m - 2`, every normalized
`λ`-eigenfunction of `D_q` in the dominance downset of `λ = (m-1, m-1, …, 1, 1)` is the
image of the fixed-order constant term `F_{m,q}`. -/
theorem eq_map_morrisConstantTermPolynomial {m q : ℕ} (hq : 2 * (m - 1) ≤ q)
    (P : MorrisDownsetSpace q (morrisLambda m))
    (hP : morrisD q (P : MvPolynomial (Fin q) ℝ) =
        (morrisEigenvalue q (morrisLambda m) : ℝ) • (P : MvPolynomial (Fin q) ℝ) ∧
      morrisDownsetTopCoeff (morrisLambda m) (card_parts_morrisLambda_le hq) P = 1) :
    (P : MvPolynomial (Fin q) ℝ) =
      MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q) := by
  obtain ⟨Q, _, huniq⟩ := existsUnique_morrisEigenfunction (morrisLambda m)
    (card_parts_morrisLambda_le hq) fun i _ => morrisLambda_part_sub_part_succ_le m i
  have hF := huniq ⟨_, map_morrisConstantTermPolynomial_mem_downset hq⟩
    ⟨morrisD_map_morrisConstantTermPolynomial hq, morrisDownsetTopCoeff_morrisConstantTerm hq⟩
  rw [huniq P hP, ← hF]

/-- Liu--Zhang, Theorem 5.6: for `q ≥ 2m - 2`, the fixed-order Morris constant term
`F_{m,q}` is real stable. -/
theorem MvRealStable.morrisConstantTermPolynomial {m q : ℕ} (hq : 2 * (m - 1) ≤ q) :
    MvRealStable (MvPolynomial.map (algebraMap ℚ ℝ) (morrisConstantTermPolynomial m q)) :=
  MvRealStable.morrisEigenfunction (morrisLambda m) (card_parts_morrisLambda_le hq)
    (fun i _ => morrisLambda_part_sub_part_succ_le m i)
    ⟨_, map_morrisConstantTermPolynomial_mem_downset hq⟩
    ⟨morrisD_map_morrisConstantTermPolynomial hq, morrisDownsetTopCoeff_morrisConstantTerm hq⟩

private theorem mvRealStable_pow {σ : Type*} {P : MvPolynomial σ ℝ} (hP : MvRealStable P)
    (n : ℕ) : MvRealStable (P ^ n) := by
  induction n with
  | zero => simpa using (MvRealStable.one (sigma := σ))
  | succ n ih => simpa only [pow_succ] using MvRealStable.mul ih hP

/-- Liu--Zhang, Proposition 5.7, stability: the two-variable constant term `H_m(y, w)`
is real stable. -/
theorem MvRealStable.morrisBivariateConstantTermPolynomial (m : ℕ) :
    MvRealStable (MvPolynomial.map (algebraMap ℚ ℝ) (morrisBivariateConstantTermPolynomial m)) := by
  rw [morrisBivariateConstantTermPolynomial_eq, map_mul, map_pow, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_X, MvPolynomial.map_rename]
  exact MvRealStable.mul (mvRealStable_pow (MvRealStable.mul (MvRealStable.X 0)
    (MvRealStable.X 1)) m) (MvRealStable.rename
      (MvRealStable.morrisConstantTermPolynomial (m := m) (q := m + m) (by lia)) _)

end Identification

end RealRooted.LiuZhang
