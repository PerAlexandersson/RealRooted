module

public import RealRooted.HermiteBiehler.Basic
import RealRooted.HermiteBiehler.Forward
import RealRooted.HermiteBiehler.LogDerivative
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Derivative steps through the logarithmic derivative

For `F = L S + c Q S'` with `c ≥ 0`, a zero `z` of `F` in the open upper half-plane is a zero
of `L / Q + c S' / S`.  If `S` splits and is nonconstant, the logarithmic derivative `S' / S`
has negative imaginary part there (`RealRooted.logDeriv_complexify_im_neg`), so `F` splits as
soon as `L` splits and `L / Q` maps the open upper half-plane into the closed lower half-plane
(`LogDerivativeStep.splits_step`).  Nothing is assumed about the location of the roots of `S`,
so an induction along `P (n + 1) = L n P n + c n Q (P n)'` can start at any row.

A factor `F` of the starting row which divides all later rows changes `L n` into
`L n + c n Q F' / F` (`LogDerivativeStep.splits_of_factor_tail`); this is how a condition that
fails for the first rows can hold later.  A common sign `s` of `c n` and `L n` is harmless.

## Main results

* `LogDerivativeStep.MapsUpperToLower`: `L` splits and `L / Q` maps the open upper half-plane
  into the closed lower half-plane.
* `LogDerivativeStep.splits_step`: one step of the recurrence preserves splitting.
* `LogDerivativeStep.splits_of_factor_tail`: the induction from row `t` on, after removing a
  common factor.
* `LogDerivativeStep.splits_of_one_endpoint`, `LogDerivativeStep.splits_of_two_endpoints`:
  `Q = X - ρ` and `Q = (X - ρ) (X - σ)`, with the endpoint multiplicities of the starting row.
* `LogDerivativeStep.splits_of_multiplicity`, `LogDerivativeStep.splits_of_vanishing_weight`,
  `LogDerivativeStep.splits_of_growing_endpoint`: the multiplicity at `ρ` grows by one exactly
  when the weight at `ρ` vanishes.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowLogDerivative.lean`).
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- `(X - s) ((X - s) ^ i)' = i (X - s) ^ i`. -/
theorem X_sub_C_mul_derivative_X_sub_C_pow {R : Type*} [CommRing R] (s : R) (i : ℕ) :
    (X - C s) * derivative ((X - C s) ^ i) = C (i : R) * (X - C s) ^ i := by
  rcases i with _ | i
  · simp
  · rw [derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

end Polynomial

namespace RealRooted.LogDerivativeStep

/-- `L` splits, and the quotient `L / Q` maps the open upper half-plane into the closed lower
half-plane. -/
def MapsUpperToLower (L Q : ℝ[X]) : Prop :=
  L.Splits ∧ ∀ z : ℂ, 0 < z.im →
    (complexify Q).eval z ≠ 0 ∧ ((complexify L).eval z / (complexify Q).eval z).im ≤ 0

/-- One step: if `S` splits, `c ≥ 0` and `L / Q` maps the upper half-plane into the closed lower
half-plane, then `L S + c Q S'` splits. -/
theorem splits_step {S L Q : ℝ[X]} {c : ℝ} (hS : S.Splits) (hc : 0 ≤ c)
    (hL : MapsUpperToLower L Q) : (L * S + C c * Q * derivative S).Splits := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hL.1.mul hS
  by_cases hdegree : S.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdegree]
    simpa using hL.1.mul (Splits.C _)
  have hS0 : S ≠ 0 := by rintro rfl; simp at hdegree
  refine IsUpperHalfPlaneStable.splits_complexify fun z hz hroot => ?_
  have hne := eval_complexify_ne_zero_of_splits_of_im_pos hS hS0 hz
  have hlog := logDeriv_complexify_im_neg hS hS0 (by lia) hz
  obtain ⟨hQ, hratio⟩ := hL.2 z hz
  have hsum : (complexify L).eval z / (complexify Q).eval z +
      (c : ℂ) * ((complexify S).derivative.eval z / (complexify S).eval z) = 0 := by
    simp only [complexify, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← derivative_map, eval_add, eval_mul, eval_C, Complex.ofRealHom_eq_coe] at hroot hQ hne ⊢
    field_simp
    linear_combination hroot
  have him := congrArg Complex.im hsum
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im] at him
  nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hlog]

/-- The induction from row `t` on, after removing a common factor `F` of the rows: if
`Q F' = M F`, the condition is on `L n + c n M` instead of `L n`. -/
theorem splits_of_factor_tail {P : ℕ → ℝ[X]} {L : ℕ → ℝ[X]} {c : ℕ → ℝ} {Q F M S : ℝ[X]}
    {s : ℝ} (t : ℕ) (hs : s ≠ 0)
    (hrec : ∀ n, P (n + t + 1) = L n * P (n + t) + C (c n) * Q * derivative (P (n + t)))
    (hstart : P t = F * S) (hF : F.Splits) (hS : S.Splits) (hM : Q * derivative F = M * F)
    (hinit : ∀ n < t, (P n).Splits) (hc : ∀ n, 0 ≤ s * c n)
    (hL : ∀ n, MapsUpperToLower (C s * (L n + C (c n) * M)) Q) (n : ℕ) : (P n).Splits := by
  have all (n) : ∃ S, P (n + t) = F * S ∧ S.Splits := by
    induction n with
    | zero => exact ⟨S, by rwa [Nat.zero_add], hS⟩
    | succ n ih =>
        obtain ⟨S, h, hS⟩ := ih
        refine ⟨_, ?_, (Splits.C s⁻¹).mul (splits_step hS (hc n) (hL n))⟩
        have hone : (C s⁻¹ * C s : ℝ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hs, C_1]
        rw [show n + 1 + t = n + t + 1 by lia, hrec, h, derivative_mul, C_mul]
        linear_combination C (c n) * S * hM -
          F * ((L n + C (c n) * M) * S + C (c n) * Q * derivative S) * hone
  rcases Nat.lt_or_ge n t with h | h
  · exact hinit n h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨S, h, hS⟩ := all m
    rw [Nat.add_comm, h]
    exact hF.mul hS

private theorem sub_ofReal_ne_zero {z : ℂ} (hz : 0 < z.im) (s : ℝ) : z - s ≠ 0 := fun h =>
  hz.ne' (by simpa using congrArg Complex.im h)

/-- One endpoint: `(u + v (X - ρ)) / (X - ρ)` maps the upper half-plane into the closed lower
half-plane when `u ≥ 0`. -/
theorem mapsUpperToLower_one {ρ u v : ℝ} (hu : 0 ≤ u) :
    MapsUpperToLower (C u + C v * (X - C ρ)) (X - C ρ) := by
  refine ⟨Splits.of_natDegree_le_one (by compute_degree), fun z hz => ?_⟩
  have h := sub_ofReal_ne_zero hz ρ
  have e : (complexify (X - C ρ)).eval z = z - (ρ : ℂ) := by simp [complexify]
  refine ⟨e ▸ h, ?_⟩
  have : (complexify (C u + C v * (X - C ρ))).eval z / (complexify (X - C ρ)).eval z =
      u * (1 / (z - ρ)) + (v : ℂ) := by
    rw [e]
    simp only [complexify, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_sub, eval_C, eval_X,
      Complex.ofRealHom_eq_coe]
    field_simp
  rw [this, Complex.add_im, Complex.ofReal_im, add_zero]
  exact im_real_mul_nonpos u _ hu (inv_sub_real_im_neg ρ hz).le

/-- Two endpoints: `(u (X - σ) + v (X - ρ)) / ((X - ρ) (X - σ))` maps the upper half-plane into
the closed lower half-plane when `u, v ≥ 0`. -/
theorem mapsUpperToLower_two {ρ σ u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    MapsUpperToLower (C u * (X - C σ) + C v * (X - C ρ)) ((X - C ρ) * (X - C σ)) := by
  refine ⟨Splits.of_natDegree_le_one (by compute_degree), fun z hz => ?_⟩
  have h1 := sub_ofReal_ne_zero hz ρ
  have h2 := sub_ofReal_ne_zero hz σ
  have e : (complexify ((X - C ρ) * (X - C σ))).eval z = (z - ρ) * (z - σ) := by
    simp [complexify]
  refine ⟨e ▸ mul_ne_zero h1 h2, ?_⟩
  have : (complexify (C u * (X - C σ) + C v * (X - C ρ))).eval z /
      (complexify ((X - C ρ) * (X - C σ))).eval z =
      u * (1 / (z - ρ)) + v * (1 / (z - σ)) := by
    rw [e]
    simp only [complexify, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_sub, eval_C, eval_X,
      Complex.ofRealHom_eq_coe]
    field_simp
  rw [this, Complex.add_im]
  exact add_nonpos (im_real_mul_nonpos u _ hu (inv_sub_real_im_neg ρ hz).le)
    (im_real_mul_nonpos v _ hv (inv_sub_real_im_neg σ hz).le)

/-- One endpoint: rows from `t` on are divisible by `(X - ρ) ^ i`, and the weight
`u n + c n i` at `ρ` has the sign `s` of `c n`. -/
theorem splits_of_one_endpoint {P : ℕ → ℝ[X]} {ρ : ℝ} {u v c : ℕ → ℝ} {S : ℝ[X]} {s : ℝ}
    (t i : ℕ) (hs : s ≠ 0)
    (hrec : ∀ n, P (n + t + 1) = (C (u n) + C (v n) * (X - C ρ)) * P (n + t) +
      C (c n) * (X - C ρ) * derivative (P (n + t)))
    (hstart : P t = (X - C ρ) ^ i * S) (hS : S.Splits) (hinit : ∀ n < t, (P n).Splits)
    (hc : ∀ n, 0 ≤ s * c n)
    (hu : ∀ n, 0 ≤ s * (u n + c n * i)) (n : ℕ) : (P n).Splits := by
  refine splits_of_factor_tail (M := C (i : ℝ)) t hs hrec hstart ((Splits.X_sub_C _).pow _) hS
    (X_sub_C_mul_derivative_X_sub_C_pow ρ i) hinit hc (fun n => ?_) n
  convert mapsUpperToLower_one (ρ := ρ) (v := s * v n) (hu n) using 1
  simp only [C_add, C_mul]
  ring

/-- Two endpoints: rows from `t` on are divisible by `(X - ρ) ^ i (X - σ) ^ j`, and both
endpoint weights have the sign `s` of `c n`. -/
theorem splits_of_two_endpoints {P : ℕ → ℝ[X]} {ρ σ : ℝ} {u v c : ℕ → ℝ} {S : ℝ[X]} {s : ℝ}
    (t i j : ℕ) (hs : s ≠ 0)
    (hrec : ∀ n, P (n + t + 1) = (C (u n) * (X - C σ) + C (v n) * (X - C ρ)) * P (n + t) +
      C (c n) * ((X - C ρ) * (X - C σ)) * derivative (P (n + t)))
    (hstart : P t = (X - C ρ) ^ i * (X - C σ) ^ j * S) (hS : S.Splits)
    (hinit : ∀ n < t, (P n).Splits) (hc : ∀ n, 0 ≤ s * c n)
    (hu : ∀ n, 0 ≤ s * (u n + c n * i))
    (hv : ∀ n, 0 ≤ s * (v n + c n * j)) (n : ℕ) : (P n).Splits := by
  refine splits_of_factor_tail (M := C (i : ℝ) * (X - C σ) + C (j : ℝ) * (X - C ρ)) t hs hrec
    hstart (((Splits.X_sub_C _).pow _).mul ((Splits.X_sub_C _).pow _)) hS ?_ hinit hc
    (fun n => ?_) n
  · rw [derivative_mul]
    linear_combination (X - C σ) * (X - C σ) ^ j * X_sub_C_mul_derivative_X_sub_C_pow ρ i +
      (X - C ρ) * (X - C ρ) ^ i * X_sub_C_mul_derivative_X_sub_C_pow σ j
  · convert mapsUpperToLower_two (ρ := ρ) (σ := σ) (hu n) (hv n) using 1
    simp only [C_add, C_mul]
    ring

/-- Row `n + t` is divisible by `(X - ρ) ^ μ n (X - σ) ^ j`. The multiplicity `μ` may grow by one
exactly when the weight at `ρ` vanishes, because the next row then gets another factor `X - ρ`. -/
theorem splits_of_multiplicity {P : ℕ → ℝ[X]} {ρ σ : ℝ} {u v c : ℕ → ℝ} {S : ℝ[X]} {s : ℝ}
    (t j : ℕ) (μ : ℕ → ℕ) (hs : s ≠ 0)
    (hrec : ∀ n, P (n + t + 1) = (C (u n) * (X - C σ) + C (v n) * (X - C ρ)) * P (n + t) +
      C (c n) * ((X - C ρ) * (X - C σ)) * derivative (P (n + t)))
    (hstart : P t = (X - C ρ) ^ μ 0 * (X - C σ) ^ j * S) (hS : S.Splits)
    (hinit : ∀ n < t, (P n).Splits) (hc : ∀ n, 0 ≤ s * c n)
    (hu : ∀ n, 0 ≤ s * (u n + c n * μ n))
    (hμ : ∀ n, μ (n + 1) = μ n ∨ (μ (n + 1) = μ n + 1 ∧ u n + c n * μ n = 0))
    (hv : ∀ n, 0 ≤ s * (v n + c n * j)) (n : ℕ) : (P n).Splits := by
  have hone : (C s⁻¹ * C s : ℝ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hs, C_1]
  have all (n) : ∃ S, P (n + t) = (X - C ρ) ^ μ n * (X - C σ) ^ j * S ∧ S.Splits := by
    induction n with
    | zero => exact ⟨S, by rwa [Nat.zero_add], hS⟩
    | succ n ih =>
        obtain ⟨S, h, hS⟩ := ih
        have hρ := X_sub_C_mul_derivative_X_sub_C_pow ρ (μ n)
        have hσ := X_sub_C_mul_derivative_X_sub_C_pow σ j
        rcases hμ n with hstep | ⟨hstep, hzero⟩
        · -- The multiplicity stays.
          refine ⟨_, ?_, (Splits.C s⁻¹).mul
            (splits_step hS (hc n) (mapsUpperToLower_two (ρ := ρ) (σ := σ) (hu n) (hv n)))⟩
          rw [show n + 1 + t = n + t + 1 by lia, hrec, h, derivative_mul, derivative_mul, hstep]
          simp only [C_mul, C_add] at hρ hσ ⊢
          linear_combination C (c n) * (X - C σ) * (X - C σ) ^ j * S * hρ +
            C (c n) * (X - C ρ) * (X - C ρ) ^ μ n * S * hσ -
            (X - C ρ) ^ μ n * (X - C σ) ^ j *
              (((C (u n) + C (c n) * C (μ n : ℝ)) * (X - C σ) +
                (C (v n) + C (c n) * C (j : ℝ)) * (X - C ρ)) * S +
                C (c n) * ((X - C ρ) * (X - C σ)) * derivative S) * hone
        · -- The weight is zero, so a factor splits off.
          have hL := mapsUpperToLower_one (ρ := σ) (v := 0) (hv n)
          rw [C_0, zero_mul, add_zero] at hL
          refine ⟨_, ?_, (Splits.C s⁻¹).mul (splits_step hS (hc n) hL)⟩
          have hn : (C (u n) : ℝ[X]) + C (c n) * C (μ n : ℝ) = 0 := by
            rw [← C_mul, ← C_add, hzero, C_0]
          rw [show n + 1 + t = n + t + 1 by lia, hrec, h, derivative_mul, derivative_mul, hstep,
            pow_succ]
          simp only [C_mul, C_add] at hρ hσ ⊢
          linear_combination C (c n) * (X - C σ) * (X - C σ) ^ j * S * hρ +
            C (c n) * (X - C ρ) * (X - C ρ) ^ μ n * S * hσ +
            (X - C ρ) ^ μ n * (X - C σ) ^ j * (X - C σ) * S * hn -
            (X - C ρ) ^ μ n * (X - C ρ) * (X - C σ) ^ j *
              ((C (v n) + C (c n) * C (j : ℝ)) * S + C (c n) * (X - C σ) * derivative S) * hone
  rcases Nat.lt_or_ge n t with h | h
  · exact hinit n h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨S, h, hS⟩ := all m
    rw [Nat.add_comm, h]
    exact (((Splits.X_sub_C _).pow _).mul ((Splits.X_sub_C _).pow _)).mul hS

/-- The weight at `ρ` changes sign once, `z` rows after row `t`, and vanishes there. All later rows
get another factor `X - ρ`, and the condition on the weight continues with that factor. The rows
before the change need no separate proof. -/
theorem splits_of_vanishing_weight {P : ℕ → ℝ[X]} {ρ σ : ℝ} {u v c w : ℕ → ℝ} {S : ℝ[X]}
    {s : ℝ} (t i j z : ℕ) (hs : s ≠ 0)
    (hrec : ∀ n, P (n + t + 1) = (C (u n) * (X - C σ) + C (v n) * (X - C ρ)) * P (n + t) +
      C (c n) * ((X - C ρ) * (X - C σ)) * derivative (P (n + t)))
    (hstart : P t = (X - C ρ) ^ i * (X - C σ) ^ j * S) (hS : S.Splits)
    (hinit : ∀ n < t, (P n).Splits) (hc : ∀ n, 0 ≤ s * c n)
    (hu : ∀ n, u n + c n * i = w n * (z - n)) (hw : ∀ n, 0 ≤ s * w n)
    (hlater : ∀ n, 0 ≤ s * (u (n + (z + 1)) + c (n + (z + 1)) * (i + 1 : ℕ)))
    (hv : ∀ n, 0 ≤ s * (v n + c n * j)) (n : ℕ) : (P n).Splits := by
  refine splits_of_multiplicity t j (fun n => if n ≤ z then i else i + 1) hs hrec
    (by simpa using hstart) hS hinit hc (fun n => ?_) (fun n => ?_) hv n
  · rcases Nat.lt_or_ge z n with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt h)
      simpa only [ite_eq_right h.not_ge] using hlater m
    · simp only [ite_eq_left h, hu, ← mul_assoc]
      exact mul_nonneg (hw n) (sub_nonneg.mpr (by exact_mod_cast h))
  · rcases lt_trichotomy n z with h | rfl | h
    · exact Or.inl (by simp only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)])
    · refine Or.inr ⟨by simp, ?_⟩
      simp only [le_refl, ite_true, hu, sub_self, mul_zero]
    · exact Or.inl
        (by simp only [ite_eq_right h.not_ge, ite_eq_right (Nat.lt_succ_of_lt h).not_ge])

/-- The first endpoint weight falls by `g` in each row and vanishes for the first time `z` rows
after row `t`. Each time it vanishes, all later rows get another factor `X - ρ`, which raises the
weight by `c = g k`. So the multiplicity grows by one every `k` rows. -/
theorem splits_of_growing_endpoint {P : ℕ → ℝ[X]} {ρ σ g : ℝ} {u v : ℕ → ℝ} {S : ℝ[X]} {s : ℝ}
    (t i j z k : ℕ) (hs : s ≠ 0)
    (hrec : ∀ n, P (n + t + 1) = (C (u n) * (X - C σ) + C (v n) * (X - C ρ)) * P (n + t) +
      C (g * k) * ((X - C ρ) * (X - C σ)) * derivative (P (n + t)))
    (hstart : P t = (X - C ρ) ^ i * (X - C σ) ^ j * S) (hS : S.Splits)
    (hinit : ∀ n < t, (P n).Splits) (hk : 0 < k) (hg : 0 ≤ s * g)
    (hu : ∀ n, u n = g * (z - n) - g * k * i) (hv : ∀ n, 0 ≤ s * (v n + g * k * j)) (n : ℕ) :
    (P n).Splits := by
  have hc : 0 ≤ s * (g * k) := by rw [← mul_assoc]; exact mul_nonneg hg k.cast_nonneg
  let q : ℕ → ℕ := fun n => (n + (k - 1) - z) / k
  have hq (n) :
      n ≤ z + k * q n ∧ (q (n + 1) = q n ∨ (q (n + 1) = q n + 1 ∧ n = z + k * q n)) := by
    have h1 := Nat.div_add_mod (n + (k - 1) - z) k
    have h2 := Nat.mod_lt (n + (k - 1) - z) hk
    have h3 := Nat.div_add_mod (n + 1 + (k - 1) - z) k
    have h4 := Nat.mod_lt (n + 1 + (k - 1) - z) hk
    change k * q n + _ = _ at h1
    change k * q (n + 1) + _ = _ at h3
    refine ⟨by lia, ?_⟩
    rcases lt_trichotomy (q (n + 1)) (q n) with h | h | h
    · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      lia
    · exact Or.inl h
    · have h5 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h5
      rcases (Nat.succ_le_of_lt h).eq_or_lt with h6 | h6
      · exact Or.inr ⟨h6.symm, by lia⟩
      · have h7 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h6)
        rw [Nat.mul_succ, Nat.mul_succ] at h7
        lia
  have hweight (n) : u n + g * k * (i + q n : ℕ) = g * ((z + k * q n : ℕ) - n : ℝ) := by
    rw [hu]; push_cast; ring
  have hq0 : q 0 = 0 := Nat.div_eq_of_lt (by lia)
  refine splits_of_multiplicity t j (fun n => i + q n) hs hrec (by simpa [hq0] using hstart) hS
    hinit (fun _ => hc) (fun n => ?_) (fun n => ?_) hv n
  · rw [hweight, ← mul_assoc]
    exact mul_nonneg hg (sub_nonneg.mpr (by exact_mod_cast (hq n).1))
  · rcases (hq n).2 with h | ⟨h, hzero⟩
    · exact Or.inl (by simp only [h])
    · refine Or.inr ⟨by simp only [h, Nat.add_assoc], ?_⟩
      rw [hweight, ← hzero, sub_self, mul_zero]

end RealRooted.LogDerivativeStep
