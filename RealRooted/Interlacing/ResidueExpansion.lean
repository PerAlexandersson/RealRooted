module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.Interlacing.Residue
import RealRooted.Interlacing.Multiplicity
import RealRooted.MaWang.Weak.DerivativeSign

/-!
# Positive partial fractions of interlacing pairs

Let `g ≪ f` (`StrictInterl g f`) with positive leading coefficients. Then the quotient `g / f`
has a partial-fraction expansion with only simple poles and nonnegative coefficients:
`g / f = c + ∑_{r ∈ s} ρ_r / (X - r)` with `c ≥ 0`, `ρ_r > 0`, and `s` a set of roots of `f`
(`StrictInterl.exists_residue_expansion`). The roots of `f` may be repeated and may be shared
with `g`: repeated roots of `f` are roots of `g` with multiplicity at least one less, so after
cancelling common factors only simple poles remain. In polynomial form the identity reads
`g = c f + ∑_{r ∈ s} ρ_r (f / (X - r))`.

The proof cancels common roots one at a time (`StrictInterl.cofactor_of_common_root`). Once
`f` has simple roots, Lagrange interpolation (`lagInterp_eq_g`) gives the residues
`g(r) / f'(r)`, which are nonnegative by `StrictInterl.eval_mul_eval_derivative_nonneg`.

When the roots of `f` are negative, `1 / (X - r)` is a positive multiple of `1 / (1 + λ X)`
with `λ = -1 / r > 0`. This gives the ratio representation
`g(t) / f(t) = c₀ + ∑_ℓ c_ℓ / (1 + λ_ℓ t)` with `c ≥ 0`, `λ > 0` and
`∑ c = g(0) / f(0)` (`StrictInterl.exists_ratio_repr_of_roots_neg`,
`StrictInterl.eval_div_eq_ratio_repr`). This is the positive-residue ratio witness of
issue #2485.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Multiplying a polynomial with root `r'` by `X - r` commutes with removing the factor
`X - r'`. -/
private theorem X_sub_C_mul_divByMonic {f : ℝ[X]} {r' : ℝ} (hr' : f.IsRoot r') (r : ℝ) :
    (X - C r) * (f /ₘ (X - C r')) = ((X - C r) * f) /ₘ (X - C r') := by
  conv_rhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr hr', mul_left_comm]
  rw [mul_divByMonic_cancel_left _ (monic_X_sub_C r')]

/-- The residue expansion when the right polynomial has simple roots (common roots with the
left polynomial are allowed; they carry zero residue and are dropped). -/
private theorem residue_expansion_of_nodup {f g : ℝ[X]} (h : StrictInterl g f)
    (hg : HasPosLeadingCoeff g) (hf : HasPosLeadingCoeff f) (hnd : f.roots.Nodup) :
    ∃ (c : ℝ) (s : Finset ℝ) (ρ : ℝ → ℝ), 0 ≤ c ∧ (∀ r ∈ s, f.IsRoot r ∧ 0 < ρ r) ∧
      g = C c * f + ∑ r ∈ s, C (ρ r) * (f /ₘ (X - C r)) := by
  have hf₀ : f ≠ 0 := hf.ne_zero
  have hg₀ : g ≠ 0 := hg.ne_zero
  set c : ℝ := if g.natDegree = f.natDegree then g.leadingCoeff / f.leadingCoeff else 0
  have hc : 0 ≤ c := by
    simp only [c]
    split_ifs
    exacts [div_nonneg hg.le hf.le, le_rfl]
  have hR : (g - C c * f).degree < f.natDegree := by
    by_cases hdeg : g.natDegree = f.natDegree
    · simpa [c, hdeg] using degree_sub_c₀_mul_lt hf₀ hg₀ hdeg hf
    · have hsucc : f.natDegree = g.natDegree + 1 := h.natDegree_eq_or_eq_succ.resolve_left
        (Ne.symm hdeg)
      simp only [c, hdeg, ite_false, C_0, zero_mul, sub_zero]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by lia : g.natDegree < _))
  set ρ : ℝ → ℝ := fun r => g.eval r / f.derivative.eval r
  refine ⟨c, f.roots.toFinset.filter (fun r => 0 < ρ r), ρ, hc, fun r hr => ?_, ?_⟩
  · rw [Finset.mem_filter, Multiset.mem_toFinset] at hr
    exact ⟨isRoot_of_mem_roots hr.1, hr.2⟩
  rw [Finset.sum_filter_of_ne fun r hr hne => ?_]
  swap
  · have hroot := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
    have h0 := h.eval_mul_eval_derivative_nonneg hg hf hroot
    have hρ : 0 ≤ ρ r := by
      rcases lt_trichotomy (f.derivative.eval r) 0 with hd | hd | hd
      · exact div_nonneg_of_nonpos (by nlinarith) hd.le
      · simp [ρ, hd]
      · exact div_nonneg (by nlinarith) hd.le
    rcases hρ.lt_or_eq with hlt | heq
    · exact hlt
    · simp [← heq] at hne
  by_cases h1 : f.natDegree = 0
  · have hR0 : g - C c * f = 0 := by
      rw [h1] at hR
      exact degree_eq_bot.mp (by simpa using hR)
    rw [Multiset.toFinset_eq_empty.mpr (by
      rw [eq_C_of_natDegree_eq_zero h1, roots_C]), Finset.sum_empty]
    linear_combination hR0
  · have hlag := lagInterp_eq_g h.2.1.2 hnd (by lia) hR
    rw [lagInterp] at hlag
    have hsum : ∑ r ∈ f.roots.toFinset, C ((g - C c * f).eval r / f.derivative.eval r) *
        (f /ₘ (X - C r)) = ∑ r ∈ f.roots.toFinset, C (ρ r) * (f /ₘ (X - C r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hroot := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
      simp [ρ, hroot.eq_zero]
    rw [hsum] at hlag
    linear_combination -hlag

/-- **Positive partial fractions of an interlacing pair.** If `g ≪ f` with positive leading
coefficients, then `g / f = c + ∑_{r ∈ s} ρ_r / (X - r)` with `c ≥ 0`, every `r ∈ s` a root of
`f`, and every `ρ_r > 0`. Written as a polynomial identity:
`g = c f + ∑_{r ∈ s} ρ_r (f / (X - r))`. The roots of `f` may be repeated and shared with `g`;
the poles that remain after cancellation are simple. -/
theorem StrictInterl.exists_residue_expansion {f g : ℝ[X]} (h : StrictInterl g f)
    (hg : HasPosLeadingCoeff g) (hf : HasPosLeadingCoeff f) :
    ∃ (c : ℝ) (s : Finset ℝ) (ρ : ℝ → ℝ), 0 ≤ c ∧ (∀ r ∈ s, f.IsRoot r ∧ 0 < ρ r) ∧
      g = C c * f + ∑ r ∈ s, C (ρ r) * (f /ₘ (X - C r)) := by
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
  induction n generalizing f g with
  | zero =>
    refine residue_expansion_of_nodup h hg hf ?_
    rw [eq_C_of_natDegree_eq_zero hn, roots_C]
    exact Multiset.nodup_zero
  | succ n ih =>
    by_cases hnd : f.roots.Nodup
    · exact residue_expansion_of_nodup h hg hf hnd
    obtain ⟨r, hrf, hrg⟩ := exists_common_root_of_not_nodup h hnd
    have hrf := isRoot_of_mem_roots hrf
    have hrg := isRoot_of_mem_roots hrg
    have hn' : (f /ₘ (X - C r)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, hn]
      lia
    obtain ⟨c, s, ρ, hc, hs, heq⟩ := ih (h.cofactor_of_common_root hrf hrg)
      (hg.divByMonic_X_sub_C hrg) (hf.divByMonic_X_sub_C hrf) hn'
    have hff : (X - C r) * (f /ₘ (X - C r)) = f := mul_divByMonic_eq_iff_isRoot.mpr hrf
    have hgg : (X - C r) * (g /ₘ (X - C r)) = g := mul_divByMonic_eq_iff_isRoot.mpr hrg
    refine ⟨c, s, ρ, hc, fun r' hr' => ⟨?_, (hs r' hr').2⟩, ?_⟩
    · rw [← hff, IsRoot, eval_mul, (hs r' hr').1.eq_zero, mul_zero]
    · rw [← hgg, heq, mul_add, Finset.mul_sum, mul_left_comm, hff]
      congr 1
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [mul_left_comm, X_sub_C_mul_divByMonic (hs r' hr').1, hff]

/-- **Positive ratio representation.** Let `p ≪ q` with positive leading coefficients, where
all roots of `q` are negative. Then there are `c₀ ≥ 0`, finitely many `λ > 0` with weights
`c_λ > 0`, and polynomials `Q_λ = q / (1 + λ X)`, such that `p = c₀ q + ∑_λ c_λ Q_λ`, and
`(c₀ + ∑_λ c_λ) q(0) = p(0)`. -/
theorem StrictInterl.exists_ratio_repr_of_roots_neg {p q : ℝ[X]} (h : StrictInterl p q)
    (hp : HasPosLeadingCoeff p) (hq : HasPosLeadingCoeff q) (hneg : ∀ r ∈ q.roots, r < 0) :
    ∃ (c₀ : ℝ) (Λ : Finset ℝ) (c : ℝ → ℝ) (Q : ℝ → ℝ[X]), 0 ≤ c₀ ∧
      (∀ l ∈ Λ, 0 < l ∧ 0 < c l ∧ q = (1 + C l * X) * Q l) ∧
      p = C c₀ * q + ∑ l ∈ Λ, C (c l) * Q l ∧
      (c₀ + ∑ l ∈ Λ, c l) * q.eval 0 = p.eval 0 := by
  obtain ⟨c₀, s, ρ, hc₀, hs, heq⟩ := h.exists_residue_expansion hp hq
  have hr : ∀ r ∈ s, r < 0 := fun r hr' =>
    hneg r ((mem_roots hq.ne_zero).mpr (hs r hr').1)
  have hinj : Set.InjOn (fun r : ℝ => -r⁻¹) s := fun x _ y _ hxy => by
    simpa using hxy
  set Q : ℝ → ℝ[X] := fun l => C l⁻¹ * (q /ₘ (X - C (-l⁻¹)))
  set c : ℝ → ℝ := fun l => ρ (-l⁻¹) * l
  have hQ : ∀ r ∈ s, q = (1 + C (-r⁻¹) * X) * Q (-r⁻¹) := fun r hr' => by
    have hr0 : r ≠ 0 := (hr r hr').ne
    have hcoef : -r⁻¹ * -r = 1 := by field_simp
    have hlin : (1 + C (-r⁻¹) * X) * C (-r) = X - C r := by
      calc (1 + C (-r⁻¹) * X) * C (-r) = C (-r⁻¹ * -r) * X - C r := by
            rw [C_mul, map_neg C r]
            ring
        _ = X - C r := by rw [hcoef, C_1, one_mul]
    simp only [Q, inv_neg, inv_inv, neg_neg]
    rw [← mul_assoc, hlin, mul_divByMonic_eq_iff_isRoot.mpr (hs r hr').1]
  have hterm : ∀ r ∈ s, C (ρ r) * (q /ₘ (X - C r)) = C (c (-r⁻¹)) * Q (-r⁻¹) := fun r hr' => by
    have hr0 : r ≠ 0 := (hr r hr').ne
    simp only [c, Q, inv_neg, inv_inv, neg_neg, ← mul_assoc, ← C_mul]
    congr 2
    field_simp
  refine ⟨c₀, s.image fun r => -r⁻¹, c, Q, hc₀, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image]
    rintro l ⟨r, hr', rfl⟩
    refine ⟨by simpa using hr r hr', ?_, hQ r hr'⟩
    simpa [c] using mul_pos (hs r hr').2 (inv_pos.mpr (neg_pos.mpr (hr r hr')))
  · rw [Finset.sum_image hinj, heq]
    exact congrArg _ (Finset.sum_congr rfl hterm)
  · have hQ0 : ∀ r ∈ s, (Q (-r⁻¹)).eval 0 = q.eval 0 := fun r hr' => by
      conv_rhs => rw [hQ r hr']
      simp
    conv_rhs => rw [heq]
    rw [Finset.sum_image hinj, add_mul, Finset.sum_mul, eval_add, eval_finsetSum, eval_mul,
      eval_C]
    congr 1
    refine Finset.sum_congr rfl fun r hr' => ?_
    rw [hterm r hr', eval_mul, eval_C, hQ0 r hr']

/-- **Positive ratio representation, rational form.** Let `p ≪ q` with positive leading
coefficients, where all roots of `q` are negative. Then
`p(t) / q(t) = c₀ + ∑_λ c_λ / (1 + λ t)` wherever `q(t) ≠ 0`, with `c₀ ≥ 0`, finitely many
`λ > 0`, weights `c_λ > 0`, and `c₀ + ∑_λ c_λ = p(0) / q(0)`. -/
theorem StrictInterl.eval_div_eq_ratio_repr {p q : ℝ[X]} (h : StrictInterl p q)
    (hp : HasPosLeadingCoeff p) (hq : HasPosLeadingCoeff q) (hneg : ∀ r ∈ q.roots, r < 0) :
    ∃ (c₀ : ℝ) (Λ : Finset ℝ) (c : ℝ → ℝ), 0 ≤ c₀ ∧ (∀ l ∈ Λ, 0 < l ∧ 0 < c l) ∧
      c₀ + ∑ l ∈ Λ, c l = p.eval 0 / q.eval 0 ∧
      ∀ t, q.eval t ≠ 0 → p.eval t / q.eval t = c₀ + ∑ l ∈ Λ, c l / (1 + l * t) := by
  obtain ⟨c₀, Λ, c, Q, hc₀, hΛ, heq, h0⟩ := h.exists_ratio_repr_of_roots_neg hp hq hneg
  have hq0 : q.eval 0 ≠ 0 := fun h0' =>
    (hneg 0 ((mem_roots hq.ne_zero).mpr h0')).false
  refine ⟨c₀, Λ, c, hc₀, fun l hl => ⟨(hΛ l hl).1, (hΛ l hl).2.1⟩,
    by rw [eq_div_iff hq0, h0], fun t ht => ?_⟩
  have hev : ∀ l ∈ Λ, (Q l).eval t = q.eval t / (1 + l * t) := fun l hl => by
    have hqt := congrArg (eval t) (hΛ l hl).2.2
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_X] at hqt
    have hne : 1 + l * t ≠ 0 := fun h0' => ht (by rw [hqt, h0', zero_mul])
    rw [eq_div_iff hne, hqt, mul_comm]
  rw [div_eq_iff ht, heq, eval_add, eval_mul, eval_C, eval_finsetSum, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [eval_mul, eval_C, hev l hl]
  have hne : 1 + l * t ≠ 0 := fun h0' => ht (by
    rw [(hΛ l hl).2.2, eval_mul]
    simp [h0'])
  field_simp

end RealRooted
