module

public import RealRooted.ExponentialRows.CubicThresholdRows
import RealRooted.ExponentialRows.CubicThresholdInverse
import RealRooted.ExponentialRows.CubicThresholdNewtonSign
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Failure of real-rootedness for the cubic rows

For `0 ≤ lam`, `0 ≤ s` and `4 s ^ 2 < 9`, the rows `cubicExponentialRow lam s n`, that is
`n! [z^n] exp (lam z + t (z + s z ^ 2 + z ^ 3))` as polynomials in `t`, fail to split over the
reals for every sufficiently large `n`.

The argument uses only that the rows are monic of degree `n`, have nonnegative coefficients, and
satisfy an order-three recurrence together with a matching identity for the derivative. Reflect
row `n`, scale the variable by `-1 / n`, and let `N` be the power series with
`U * N = U - (1 / n) X U'` for the resulting polynomial `U`. The two identities express `N`
through ratios of consecutive reflected rows. Letting `n` tend to infinity at each fixed order
gives a formal power series `M` with `X * M = D - s D ^ 2 + D ^ 3`, where
`D - 2 s D ^ 2 + 3 D ^ 3 = X`, and `M` has a negative coefficient. The coefficient of the same
order for row `n` is therefore negative for all large `n`, while for a split row with
nonnegative coefficients it is a nonnegative multiple of a power sum of the negated zeros.

Source: RealRooted #2415, comment of 29 November 2026,
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721; ported from
https://github.com/silverdolphin863/realrooted-cubic-threshold (commit e6460452).
-/

@[expose] public section

namespace RealRooted.ExponentialRows

section Limits

open PowerSeries Filter
open scoped Topology

noncomputable section

/-- The first `k` coefficients of the series `f n` converge to the corresponding
coefficients of `g` as `n` tends to infinity. For `k = 0` the condition is empty. -/
private def CoeffLimitThrough (k : ℕ) (f : ℕ → ℝ⟦X⟧) (g : ℝ⟦X⟧) : Prop :=
  ∀ i < k, Tendsto (fun n => coeff i (f n)) atTop (𝓝 (coeff i g))

private theorem through_const (k : ℕ) (p : ℝ⟦X⟧) : CoeffLimitThrough k (fun _ => p) p :=
  fun _ _ => tendsto_const_nhds

private theorem through_add {k f g p q} (hf : CoeffLimitThrough k f p)
    (hg : CoeffLimitThrough k g q) :
    CoeffLimitThrough k (fun n => f n + g n) (p + q) := by
  intro i hi
  simpa only [map_add] using (hf i hi).add (hg i hi)

private theorem through_sub {k f g p q} (hf : CoeffLimitThrough k f p)
    (hg : CoeffLimitThrough k g q) :
    CoeffLimitThrough k (fun n => f n - g n) (p - q) := by
  intro i hi
  simpa only [map_sub] using (hf i hi).sub (hg i hi)

private theorem through_mul {k f g p q} (hf : CoeffLimitThrough k f p)
    (hg : CoeffLimitThrough k g q) :
    CoeffLimitThrough k (fun n => f n * g n) (p * q) := by
  intro i hi
  simp only [coeff_mul]
  apply tendsto_finsetSum
  intro ab hab
  have hsum : ab.1 + ab.2 = i := Finset.mem_antidiagonal.mp hab
  exact (hf ab.1 (by lia)).mul (hg ab.2 (by lia))

private theorem through_C_mul {k f p} {c : ℕ → ℝ} {r : ℝ}
    (hc : Tendsto c atTop (𝓝 r)) (hf : CoeffLimitThrough k f p) :
    CoeffLimitThrough k (fun n => C (c n) * f n) (C r * p) := by
  intro i hi
  simpa only [coeff_C_mul] using hc.mul (hf i hi)

private theorem through_X_mul_succ {k f p} (hf : CoeffLimitThrough k f p) :
    CoeffLimitThrough (k + 1) (fun n => X * f n) (X * p) := by
  intro i hi
  cases i with
  | zero => simp only [coeff_zero_X_mul]; exact tendsto_const_nhds
  | succ i =>
    simpa only [coeff_succ_X_mul] using hf i (by lia)

private theorem through_X_mul {k f p} (hf : CoeffLimitThrough k f p) :
    CoeffLimitThrough k (fun n => X * f n) (X * p) := fun i hi => through_X_mul_succ hf i (by lia)

/-- The right-hand side `1 + X * (lam eps A + 2 s (1 - (j + 1) eps) A B
- X * 3 (1 - (j + 1) eps) (1 - (j + 2) eps) A B D)` of the ratio recurrence, with series
`A`, `B`, `D` and real parameters `s`, `lam`, `eps`. -/
private def ratioStep (s lam eps : ℝ) (j : ℕ) (A B D : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  1 + X * (C (lam * eps) * A + C (2 * s * (1 - (j + 1 : ℕ) * eps)) * (A * B) -
    X * (C (3 * (1 - (j + 1 : ℕ) * eps) * (1 - (j + 2 : ℕ) * eps)) * (A * B * D)))

/-- The series `A - X * s (1 - eps) A B + X ^ 2 * (1 - eps) (1 - 2 eps) A B D`. -/
private def momentStep (s eps : ℝ) (A B D : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  A - X * (C (s * (1 - eps)) * (A * B)) + X * (X * (C ((1 - eps) * (1 - 2 * eps)) * (A * B * D)))

private theorem ratio_limit {s lam : ℝ} {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    {R : ℕ → ℕ → ℝ⟦X⟧} {E : ℝ⟦X⟧}
    (hrec : ∀ j, ∀ᶠ n in atTop,
      R n j = ratioStep s lam (eps n) j (R n j) (R n (j + 1)) (R n (j + 2)))
    (hE : E = ratioStep s lam 0 0 E E E) :
    ∀ k j, CoeffLimitThrough k (fun n => R n j) E := by
  intro k
  induction k with
  | zero => intro j i hi; lia
  | succ k ih =>
    intro j
    have hc1 : Tendsto (fun n => lam * eps n) atTop (𝓝 (lam * 0)) :=
      tendsto_const_nhds.mul heps
    have hc2 : Tendsto (fun n => 2 * s * (1 - (j + 1 : ℕ) * eps n)) atTop
        (𝓝 (2 * s * (1 - (j + 1 : ℕ) * (0 : ℝ)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul heps))
    have hc3 : Tendsto
        (fun n => 3 * (1 - (j + 1 : ℕ) * eps n) * (1 - (j + 2 : ℕ) * eps n)) atTop
        (𝓝 (3 * (1 - (j + 1 : ℕ) * (0 : ℝ)) * (1 - (j + 2 : ℕ) * (0 : ℝ)))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul heps))).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul heps))
    have h12 := through_mul (ih j) (ih (j + 1))
    have h123 := through_mul h12 (ih (j + 2))
    have h := through_add (through_const (k + 1) 1)
      (through_X_mul_succ (through_sub
        (through_add (through_C_mul hc1 (ih j)) (through_C_mul hc2 h12))
        (through_X_mul (through_C_mul hc3 h123))))
    have hj : ratioStep s lam 0 j E E E = E := by
      simpa [ratioStep] using hE.symm
    intro i hi
    apply Filter.Tendsto.congr' (f₁ := fun n => coeff i
      (ratioStep s lam (eps n) j (R n j) (R n (j + 1)) (R n (j + 2))))
    · filter_upwards [hrec j] with n hn using congrArg (coeff i) hn.symm
    · rw [← hj]
      exact h i hi

private theorem moment_limit {s : ℝ} {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    {R : ℕ → ℕ → ℝ⟦X⟧} {E : ℝ⟦X⟧}
    (hR : ∀ k j, CoeffLimitThrough k (fun n => R n j) E) (k : ℕ) :
    CoeffLimitThrough k (fun n => momentStep s (eps n) (R n 0) (R n 1) (R n 2))
      (momentStep s 0 E E E) := by
  have h12 := through_mul (hR k 0) (hR k 1)
  have h123 := through_mul h12 (hR k 2)
  have h1 : Tendsto (fun n => s * (1 - eps n)) atTop (𝓝 (s * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub heps)
  have h2 : Tendsto (fun n => (1 - eps n) * (1 - 2 * eps n)) atTop (𝓝 ((1 - 0) * (1 - 2 * 0))) :=
    (tendsto_const_nhds.sub heps).mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul heps))
  exact through_add (through_sub (hR k 0) (through_X_mul (through_C_mul h1 h12)))
    (through_X_mul (through_X_mul (through_C_mul h2 h123)))

/-- If the coefficient of order `k` of `momentStep s 0 E E E` is negative, then the coefficient of
order `k` of `momentStep s (eps n) (R n 0) (R n 1) (R n 2)` is negative for all large `n`. -/
private theorem eventually_negative_moment {s lam : ℝ} {eps : ℕ → ℝ}
    (heps : Tendsto eps atTop (𝓝 0)) {R : ℕ → ℕ → ℝ⟦X⟧} {E : ℝ⟦X⟧}
    (hrec : ∀ j, ∀ᶠ n in atTop,
      R n j = ratioStep s lam (eps n) j (R n j) (R n (j + 1)) (R n (j + 2)))
    (hE : E = ratioStep s lam 0 0 E E E)
    (k : ℕ) (hk : coeff k (momentStep s 0 E E E) < 0) :
    ∀ᶠ n in atTop, coeff k (momentStep s (eps n) (R n 0) (R n 1) (R n 2)) < 0 :=
  ((moment_limit heps (ratio_limit heps hrec hE) (k + 1)) k
    (Nat.lt_succ_self k)).eventually_lt_const hk

/-- By formal reversion there is a series `E` with `E = ratioStep s lam 0 0 E E E`,
`X * E - 2 s (X * E) ^ 2 + 3 (X * E) ^ 3 = X` and constant coefficient `1`. -/
private theorem ratio_germ_exists (s lam : ℝ) :
    ∃ E : ℝ⟦X⟧, E = ratioStep s lam 0 0 E E E ∧
      X * E - C (2 * s) * (X * E) ^ 2 + 3 * (X * E) ^ 3 = X ∧ coeff 0 E = 1 := by
  let P : ℝ⟦X⟧ := X - C (2 * s) * X ^ 2 + 3 * X ^ 3
  have hP0 : P.constantCoeff = 0 := by simp [P]
  have hP1 : coeff 1 P = 1 := by
    simp only [P, map_add, map_sub, coeff_X, coeff_C_mul, coeff_X_pow, coeff_ofNat_mul]
    norm_num
  have hPunit : IsUnit (coeff 1 P) := hP1 ▸ isUnit_one
  let D := P.substInvOfIsUnit hPunit
  have hD0 : constantCoeff D = 0 := P.constantCoeff_substInvOfIsUnit hPunit
  have hds : HasSubst D := HasSubst.substInvOfIsUnit P hPunit
  have hd := P.subst_substInvOfIsUnit_right hP0 hPunit
  change P.subst D = X at hd
  have h3 : (3 : ℝ⟦X⟧) = C (3 : ℝ) := (map_ofNat C _).symm
  have hpoly : D - C (2 * s) * D ^ 2 + 3 * D ^ 3 = X := by
    simpa only [P, h3, subst_add hds, subst_sub hds, subst_mul hds, subst_pow hds, subst_C,
      subst_X hds, ← PowerSeries.C_apply] using hd
  obtain ⟨E, hE⟩ := X_dvd_iff.mpr hD0
  rw [hE] at hpoly
  have hEq : E = ratioStep s lam 0 0 E E E := by
    simp only [ratioStep, mul_zero, map_zero, zero_mul, zero_add, Nat.cast_one, sub_zero,
      mul_one, map_mul, Nat.cast_ofNat]
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    simp only [map_mul, map_ofNat] at hpoly ⊢
    linear_combination hpoly
  have hconst := congrArg (coeff 0) hEq
  simp only [ratioStep, map_add, coeff_zero_one, coeff_zero_X_mul, add_zero] at hconst
  exact ⟨E, hEq, hpoly, hconst⟩

/-- Let `0 ≤ s` and `4 s ^ 2 < 9`. If the series `R n j` satisfy the ratio recurrences for all
large `n`, then for some order `k` the coefficient of `X ^ k` in
`momentStep s (eps n) (R n 0) (R n 1) (R n 2)` is negative for all large `n`. -/
private theorem eventually_negative_coeff_of_ratio_recurrences {s lam : ℝ} (hs : 0 ≤ s)
    (hy : 4 * s ^ 2 < 9) {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    {R : ℕ → ℕ → ℝ⟦X⟧}
    (hrec : ∀ j, ∀ᶠ n in atTop,
      R n j = ratioStep s lam (eps n) j (R n j) (R n (j + 1)) (R n (j + 2))) :
    ∃ k : ℕ, ∀ᶠ n in atTop,
      coeff k (momentStep s (eps n) (R n 0) (R n 1) (R n 2)) < 0 := by
  obtain ⟨E, hE, hpoly, hE₀⟩ := ratio_germ_exists s lam
  have hD0 : constantCoeff (X * E) = 0 := by simp
  have hD1 : coeff 1 (X * E) = 1 := (coeff_succ_X_mul 0 E).trans hE₀
  let M := momentStep s 0 E E E
  have heC : constantCoeff E = 1 := by simpa only [coeff_zero_eq_constantCoeff_apply] using hE₀
  have hM0 : coeff 0 M = 1 := by simp [M, momentStep, heC]
  have hM : X * M = X * E - C s * (X * E) ^ 2 + (X * E) ^ 3 := by
    simp [M, momentStep]
    ring
  obtain ⟨k, hk⟩ := exists_coeff_neg_of_cubic_moment hs hy hD0 hD1 hM0 hpoly hM
  exact ⟨k, eventually_negative_moment heps hrec hE k hk⟩

/-- The reflection of the polynomial `p` in degree `l`, viewed as a power series, with the
variable rescaled by the factor `-e`. -/
private def reflectedRescaled (e : ℝ) (l : ℕ) (p : Polynomial ℝ) : ℝ⟦X⟧ :=
  rescale (-e) (Polynomial.reflect l p : Polynomial ℝ)

/-- The quotient `U n (j + 1) * (U n j)⁻¹` of two consecutive series in the family `U n`. -/
private def unitRatio (U : ℕ → ℕ → ℝ⟦X⟧) (n j : ℕ) := U n (j + 1) * (U n j)⁻¹

private theorem unit_tel {U : ℕ → ℕ → ℝ⟦X⟧}
    (h : ∀ n j, constantCoeff (U n j) = 1) (n j : ℕ) :
    U n j * unitRatio U n j = U n (j + 1) := by
  unfold unitRatio
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by rw [h]; norm_num), mul_one]

/-- The series `(1 - lam eps X) B - 2 s (1 - (j + 1) eps) X D
+ 3 (1 - (j + 1) eps) (1 - (j + 2) eps) X ^ 2 F`. -/
private def finiteReverseStep (s lam eps : ℝ) (j : ℕ) (B D F : ℝ⟦X⟧) :=
  (1 - C (lam * eps) * X) * B - C (2 * s * (1 - (j + 1 : ℕ) * eps)) * X * D +
    C (3 * (1 - (j + 1 : ℕ) * eps) * (1 - (j + 2 : ℕ) * eps)) * X ^ 2 * F

private theorem reverse_to_ratio {U : ℕ → ℕ → ℝ⟦X⟧} {s lam : ℝ} {eps : ℕ → ℝ}
    (hc : ∀ n j, constantCoeff (U n j) = 1)
    (hu : ∀ j, ∀ᶠ n in atTop, U n j = finiteReverseStep s lam (eps n) j
      (U n (j + 1)) (U n (j + 2)) (U n (j + 3))) :
    ∀ j, ∀ᶠ n in atTop, unitRatio U n j = ratioStep s lam (eps n) j (unitRatio U n j)
      (unitRatio U n (j + 1)) (unitRatio U n (j + 2)) := by
  intro j
  filter_upwards [hu j] with n hn
  have h0 := unit_tel hc n j
  have h1 := unit_tel hc n (j + 1)
  have h2 := unit_tel hc n (j + 2)
  change U n (j + 1) * unitRatio U n (j + 1) = U n (j + 2) at h1
  change U n (j + 2) * unitRatio U n (j + 2) = U n (j + 3) at h2
  rw [← h2, ← h1, ← h0] at hn
  apply mul_left_cancel₀ (a := U n j) (by intro hh; have hh' := hc n j; simp [hh] at hh')
  unfold ratioStep
  unfold finiteReverseStep at hn
  linear_combination -hn

/-- The series `B - s (1 - e) X D + (1 - e) (1 - 2 e) X ^ 2 F`. -/
private def finiteMomentNumerator (s e : ℝ) (B D F : ℝ⟦X⟧) :=
  B - C (s * (1 - e)) * X * D + C ((1 - e) * (1 - 2 * e)) * X ^ 2 * F

private theorem reverse_moment {U : ℕ → ℕ → ℝ⟦X⟧}
    (hc : ∀ n j, constantCoeff (U n j) = 1)
    (s : ℝ) (eps : ℕ → ℝ) (n : ℕ) :
    U n 0 * momentStep s (eps n) (unitRatio U n 0) (unitRatio U n 1) (unitRatio U n 2)
      = finiteMomentNumerator s (eps n) (U n 1) (U n 2) (U n 3) := by
  have h0 := unit_tel hc n 0
  have h1 := unit_tel hc n 1
  have h2 := unit_tel hc n 2
  change U n 0 * unitRatio U n 0 = U n 1 at h0
  change U n 1 * unitRatio U n 1 = U n 2 at h1
  change U n 2 * unitRatio U n 2 = U n 3 at h2
  rw [← h2, ← h1, ← h0]
  unfold momentStep finiteMomentNumerator
  ring

/-- If the reflected and rescaled rows satisfy the finite recurrences, then `G n` fails to split
for every sufficiently large `n`. -/
private theorem eventually_not_splits_of_reflected_recurrences (G : ℕ → Polynomial ℝ)
    {s lam : ℝ} (hs : 0 ≤ s) (hy : 4 * s ^ 2 < 9) {eps : ℕ → ℝ}
    (hε : Tendsto eps atTop (𝓝 0)) (hep : ∀ n, 0 ≤ eps n)
    (hdeg : ∀ n, (G n).natDegree = n) (hm : ∀ n, (G n).Monic)
    (hpos : ∀ n, RealRooted.HasNonnegCoeffs (G n))
    (U : ℕ → ℕ → ℝ⟦X⟧)
    (hU : ∀ n j, U n j = reflectedRescaled (eps n) (n - j) (G (n - j)))
    (hrec : ∀ j, ∀ᶠ n in atTop, U n j = finiteReverseStep s lam (eps n) j
      (U n (j + 1)) (U n (j + 2)) (U n (j + 3)))
    (hder : ∀ᶠ n in atTop, finiteMomentNumerator s (eps n) (U n 1) (U n 2) (U n 3) =
      U n 0 - C (eps n) * X * derivative (U n 0)) :
    ∀ᶠ n in atTop, ¬(G n).Splits := by
  have hunit (n j : ℕ) : constantCoeff (U n j) = 1 := by
    rw [hU, reflectedRescaled, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
      one_mul, Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    simpa only [hdeg] using (hm (n - j)).coeff_natDegree
  obtain ⟨k, hk⟩ := eventually_negative_coeff_of_ratio_recurrences hs hy hε
    (reverse_to_ratio hunit hrec)
  filter_upwards [hk, hder] with n hn hd
  intro hsplit
  have hR := reverse_moment hunit s eps n
  rw [hd] at hR
  have h0 : U n 0 =
      rescale (-(eps n)) (Polynomial.reflect (G n).natDegree (G n) : Polynomial ℝ) := by
    simpa only [reflectedRescaled, Nat.sub_zero, hdeg] using hU n 0
  rw [h0] at hR
  exact hn.not_ge (newton_coeff_nonneg_of_splits hsplit (hm n) (hpos n) (hep n) hR k)

private theorem rescale_const (e r : ℝ) : rescale e (C r) = C r := by
  ext1 i
  by_cases hi : i = 0 <;> simp [coeff_rescale, coeff_C, hi]

private theorem ref_add (e : ℝ) (l : ℕ) (f g : Polynomial ℝ) :
    reflectedRescaled e l (f + g) = reflectedRescaled e l f + reflectedRescaled e l g := by
  simp only [reflectedRescaled, Polynomial.reflect_add, Polynomial.coe_add, map_add]

private theorem ref_scale (e : ℝ) (l : ℕ) (r : ℝ) (f : Polynomial ℝ) :
    reflectedRescaled e l (Polynomial.C r * f) = C r * reflectedRescaled e l f := by
  simp only [reflectedRescaled, Polynomial.reflect_C_mul, Polynomial.coe_mul, Polynomial.coe_C,
    map_mul, rescale_const]

private theorem ref_X (e : ℝ) (l : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ l) :
    reflectedRescaled e (l + 1) (Polynomial.X * f) = reflectedRescaled e l f := by
  unfold reflectedRescaled
  rw [← pow_one Polynomial.X, Polynomial.reflect_X_pow_mul f 1 hf]

private theorem ref_extra (e : ℝ) (l : ℕ) (f : Polynomial ℝ) (hf : f.natDegree ≤ l) :
    reflectedRescaled e (l + 1) f = reflectedRescaled e l f * (C (-e) * X) := by
  simp only [reflectedRescaled, Polynomial.reflect_succ f hf, Polynomial.coe_mul,
    Polynomial.coe_X, map_mul, rescale_X]

private theorem ref_derivative (e : ℝ) (l : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ l + 1) :
    reflectedRescaled e l p.derivative = C ((l : ℝ) + 1) * reflectedRescaled e (l + 1) p -
      X * derivative (reflectedRescaled e (l + 1) p) := by
  have htheta (F : ℝ⟦X⟧) (i : ℕ) : coeff i (X * derivative F) = (i : ℝ) * coeff i F := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  ext1 i
  simp only [map_sub, coeff_C_mul, htheta, reflectedRescaled, coeff_rescale, Polynomial.coeff_coe,
    Polynomial.coeff_reflect, Polynomial.coeff_derivative]
  by_cases hi : i ≤ l
  · rw [Polynomial.revAt_le hi, Polynomial.revAt_le (by lia),
      show l - i + 1 = l + 1 - i by lia]
    have hz : ((l - i : ℕ) : ℝ) = (l : ℝ) - i := Nat.cast_sub hi
    rw [hz]
    ring
  · rw [Polynomial.revAt_eq_self_of_lt (by lia),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < i + 1), zero_mul, mul_zero]
    by_cases he : i = l + 1
    · subst i; push_cast; ring
    · rw [Polynomial.revAt_eq_self_of_lt (by lia),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by lia : p.natDegree < i)]
      ring

private theorem reflect_first {G : ℕ → Polynomial ℝ} {s lam e : ℝ} (l : ℕ)
    (dg : ∀ u, (G u).natDegree = u)
    (hr : G (l + 3) = (Polynomial.C lam + Polynomial.X) * G (l + 2) +
      Polynomial.C (2 * s * ((l : ℝ) + 2)) * Polynomial.X * G (l + 1) +
      Polynomial.C (3 * ((l : ℝ) + 2) * ((l : ℝ) + 1)) * Polynomial.X * G l) :
    reflectedRescaled e (l + 3) (G (l + 3)) =
      (1 - C (lam * e) * X) * reflectedRescaled e (l + 2) (G (l + 2)) -
      C (2 * s * ((l : ℝ) + 2) * e) * X * reflectedRescaled e (l + 1) (G (l + 1)) +
      C (3 * ((l : ℝ) + 2) * ((l : ℝ) + 1) * e ^ 2) * X ^ 2 * reflectedRescaled e l (G l) := by
  rw [hr, add_mul]
  simp only [mul_assoc, ref_add, ref_scale]
  rw [ref_X e (l + 2) _ (dg _).le, ref_X e (l + 2) _ (by rw [dg]; lia),
    ref_X e (l + 2) _ (by rw [dg]; lia)]
  rw [ref_extra e (l + 2) _ (dg _).le, ref_extra e (l + 1) (G (l + 1)) (dg _).le,
    ref_extra e (l + 1) (G l) (by rw [dg]; lia), ref_extra e l (G l) (dg _).le]
  simp only [map_mul, map_pow, map_neg]
  ring

private theorem reflect_second {G : ℕ → Polynomial ℝ} {s e : ℝ} (l : ℕ)
    (dg : ∀ u, (G u).natDegree = u)
    (hr : (G (l + 3)).derivative = Polynomial.C ((l : ℝ) + 3) * G (l + 2) +
      Polynomial.C (s * ((l : ℝ) + 3) * ((l : ℝ) + 2)) * G (l + 1) +
      Polynomial.C (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1)) * G l) :
    C ((l : ℝ) + 3) * reflectedRescaled e (l + 3) (G (l + 3)) -
        X * derivative (reflectedRescaled e (l + 3) (G (l + 3))) =
      C ((l : ℝ) + 3) * reflectedRescaled e (l + 2) (G (l + 2)) -
      C (s * ((l : ℝ) + 3) * ((l : ℝ) + 2) * e) * X * reflectedRescaled e (l + 1) (G (l + 1)) +
      C (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1) * e ^ 2) * X ^ 2 *
        reflectedRescaled e l (G l) := by
  have h := ref_derivative e (l + 2) (G (l + 3)) (dg _).le
  rw [hr] at h
  simp only [ref_add, ref_scale] at h
  rw [ref_extra e (l + 1) (G (l + 1)) (dg _).le,
    ref_extra e (l + 1) (G l) (by rw [dg]; lia), ref_extra e l (G l) (dg _).le] at h
  push_cast at h
  simp only [map_mul, map_pow, map_neg, map_add, map_ofNat, map_one] at h ⊢
  linear_combination -h

/-- The reflected rescaled series `reflectedRescaled n⁻¹ (n - j) (G (n - j))` of the
polynomial `G (n - j)`. -/
private def rowReflect (G : ℕ → Polynomial ℝ) (n j : ℕ) : ℝ⟦X⟧ :=
  reflectedRescaled (n : ℝ)⁻¹ (n - j) (G (n - j))

private theorem row_reflect_recurrence {G : ℕ → Polynomial ℝ} {s lam : ℝ}
    (dg : ∀ u, (G u).natDegree = u)
    (hr : ∀ l : ℕ, G (l + 3) = (Polynomial.C lam + Polynomial.X) * G (l + 2) +
      Polynomial.C (2 * s * ((l : ℝ) + 2)) * Polynomial.X * G (l + 1) +
      Polynomial.C (3 * ((l : ℝ) + 2) * ((l : ℝ) + 1)) * Polynomial.X * G l) :
    ∀ j, ∀ᶠ n in atTop, rowReflect G n j = finiteReverseStep s lam (n : ℝ)⁻¹ j
      (rowReflect G n (j + 1)) (rowReflect G n (j + 2)) (rowReflect G n (j + 3)) := by
  intro j
  filter_upwards [eventually_ge_atTop (j + 3)] with n hn
  let l := n - j - 3
  have hl : n = l + j + 3 := by dsimp [l]; lia
  have h1 : n - j = l + 3 := by lia
  have h2 : n - (j + 1) = l + 2 := by lia
  have h3 : n - (j + 2) = l + 1 := by lia
  have h4 : n - (j + 3) = l := by lia
  have he : (n : ℝ) * (n : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (by lia : n ≠ 0))
  have hcast : (n : ℝ) = (l : ℝ) + j + 3 := by exact_mod_cast hl
  rw [hcast] at he
  have hA : ((l : ℝ) + 2) * (n : ℝ)⁻¹ = 1 - (j + 1 : ℕ) * (n : ℝ)⁻¹ := by
    push_cast; rw [hcast]; linear_combination he
  have hB : ((l : ℝ) + 1) * (n : ℝ)⁻¹ = 1 - (j + 2 : ℕ) * (n : ℝ)⁻¹ := by
    push_cast; rw [hcast]; linear_combination he
  simp only [rowReflect, finiteReverseStep, h1, h2, h3, h4, ←hA, ←hB]
  convert reflect_first (e := (n : ℝ)⁻¹) l dg (hr l) using 1
  simp only [map_mul, map_pow]
  ring

private theorem finite_moment_numerator_scale (l : ℕ) (s : ℝ) (A B D F : ℝ⟦X⟧)
    (e : ℝ) (he : e * ((l : ℝ) + 3) = 1)
    (h : C ((l : ℝ) + 3) * A - X * derivative A =
      C ((l : ℝ) + 3) * B -
      C (s * ((l : ℝ) + 3) * ((l : ℝ) + 2) * e) * X * D +
      C (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1) * e ^ 2) * X ^ 2 * F) :
    finiteMomentNumerator s e B D F = A - C e * X * derivative A := by
  have h₁ : 1 - e = ((l : ℝ) + 2) * e := by linarith only [he]
  have h₂ : 1 - 2 * e = ((l : ℝ) + 1) * e := by linarith only [he]
  have hmid : s * (1 - e) = e * (s * ((l : ℝ) + 3) * ((l : ℝ) + 2) * e) := by
    rw [h₁]
    linear_combination -s * ((l : ℝ) + 2) * e * he
  have hend : (1 - e) * (1 - 2 * e) =
      e * (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1) * e ^ 2) := by
    rw [h₁, h₂]
    linear_combination -((l : ℝ) + 2) * ((l : ℝ) + 1) * e ^ 2 * he
  have heC : C e * C ((l : ℝ) + 3) = (1 : ℝ⟦X⟧) := by rw [← map_mul, he, map_one]
  unfold finiteMomentNumerator
  rw [hmid, hend, map_mul C e, map_mul C e]
  linear_combination -C e * h + (A - B) * heC

/-- At `n = l + 3`, rewrite the reflected derivative identity in terms of
`finiteMomentNumerator` with `eps = 1 / n`. -/
private theorem eventually_finiteMomentNumerator_of_reflect_second
    {G : ℕ → Polynomial ℝ} {s : ℝ}
    (hreflect : ∀ (l : ℕ) (e : ℝ),
      C ((l : ℝ) + 3) * reflectedRescaled e (l + 3) (G (l + 3)) -
        X * derivative (reflectedRescaled e (l + 3) (G (l + 3))) =
      C ((l : ℝ) + 3) * reflectedRescaled e (l + 2) (G (l + 2)) -
      C (s * ((l : ℝ) + 3) * ((l : ℝ) + 2) * e) * X * reflectedRescaled e (l + 1) (G (l + 1)) +
      C (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1) * e ^ 2) *
        X ^ 2 * reflectedRescaled e l (G l)) :
    let U (n j : ℕ) := reflectedRescaled ((n : ℝ)⁻¹) (n - j) (G (n - j))
    ∀ᶠ (n : ℕ) in atTop, finiteMomentNumerator s ((n : ℝ)⁻¹) (U n 1) (U n 2) (U n 3) =
      U n 0 - C ((n : ℝ)⁻¹) * X * derivative (U n 0) := by
  dsimp only
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 3 := ⟨n - 3, by lia⟩
  rw [show l + 3 - 1 = l + 2 by lia, show l + 3 - 2 = l + 1 by lia,
    show l + 3 - 3 = l by lia, Nat.sub_zero]
  push_cast
  have hne : (l : ℝ) + 3 ≠ 0 := by positivity
  exact finite_moment_numerator_scale l s _ _ _ _ _ (inv_mul_cancel₀ hne) (hreflect l _)

private theorem eventually_finiteMomentNumerator {G : ℕ → Polynomial ℝ} {s : ℝ}
    (dg : ∀ n, (G n).natDegree = n)
    (hr : ∀ l : ℕ, (G (l + 3)).derivative =
      Polynomial.C ((l : ℝ) + 3) * G (l + 2) +
      Polynomial.C (s * ((l : ℝ) + 3) * ((l : ℝ) + 2)) * G (l + 1) +
      Polynomial.C (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1)) * G l) :
    ∀ᶠ (n : ℕ) in atTop, finiteMomentNumerator s ((n : ℝ)⁻¹)
      (rowReflect G n 1) (rowReflect G n 2) (rowReflect G n 3) =
      rowReflect G n 0 - C ((n : ℝ)⁻¹) * X * derivative (rowReflect G n 0) := by
  exact eventually_finiteMomentNumerator_of_reflect_second
    (fun l e => reflect_second (e := e) l dg (hr l))

end

end Limits

section Obstruction

open Polynomial Filter

/-- Let `G n` be monic polynomials of degree `n` with nonnegative coefficients that satisfy the
order-three recurrence and the derivative identity below, with `0 ≤ s` and `4 s ^ 2 < 9`. Then
`G n` fails to split over the reals for every sufficiently large `n`. The hypotheses determine
`G n = cubicExponentialRow lam s n`; the statement is phrased for a family so that the argument
does not depend on the definition of the rows. -/
private theorem eventually_not_splits_of_cubic_recurrence {G : ℕ → ℝ[X]} {s lam : ℝ}
    (hs : 0 ≤ s) (hy : 4 * s ^ 2 < 9)
    (hdeg : ∀ n, (G n).natDegree = n) (hm : ∀ n, (G n).Monic)
    (hpos : ∀ n, HasNonnegCoeffs (G n))
    (hrec : ∀ l : ℕ, G (l + 3) = (C lam + X) * G (l + 2) +
      C (2 * s * ((l : ℝ) + 2)) * X * G (l + 1) +
      C (3 * ((l : ℝ) + 2) * ((l : ℝ) + 1)) * X * G l)
    (hder : ∀ l : ℕ, (G (l + 3)).derivative = C ((l : ℝ) + 3) * G (l + 2) +
      C (s * ((l : ℝ) + 3) * ((l : ℝ) + 2)) * G (l + 1) +
      C (((l : ℝ) + 3) * ((l : ℝ) + 2) * ((l : ℝ) + 1)) * G l) :
    ∀ᶠ n in atTop, ¬(G n).Splits := by
  apply eventually_not_splits_of_reflected_recurrences G (lam := lam) hs hy
    tendsto_inv_atTop_nhds_zero_nat (fun n => by positivity) hdeg hm hpos (rowReflect G)
    (fun _ _ => rfl)
  · exact row_reflect_recurrence hdeg hrec
  · exact eventually_finiteMomentNumerator hdeg hder

/-- For `0 ≤ lam`, `0 ≤ s` and `4 s ^ 2 < 9`, the rows `cubicExponentialRow lam s n` fail to split
over the reals for every sufficiently large `n`. -/
theorem cubicExponentialRow_eventually_not_splits {s lam : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s)
    (hy : 4 * s ^ 2 < 9) : ∀ᶠ n in atTop, ¬(cubicExponentialRow lam s n).Splits :=
  eventually_not_splits_of_cubic_recurrence (G := cubicExponentialRow lam s) hs hy
    (natDegree_cubicExponentialRow lam s) (monic_cubicExponentialRow lam s)
    (hasNonnegCoeffs_cubicExponentialRow hl hs) (cubicExponentialRow_add_three lam s)
    (derivative_cubicExponentialRow_add_three lam s)

/-- For `0 ≤ lam`, `0 ≤ s` and `4 s ^ 2 < 9`, the insertion rows of
`affineBlockWeights (lam X) (X + s X ^ 2 + X ^ 3)` fail to split over the reals for every
sufficiently large `n`. -/
theorem insertionRow_eventually_not_splits_cubic {s lam : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s)
    (hy : 4 * s ^ 2 < 9) :
    ∀ᶠ n in atTop, ¬(insertionRow (affineBlockWeights (PowerSeries.C lam * PowerSeries.X)
      (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) n).Splits := by
  filter_upwards [cubicExponentialRow_eventually_not_splits hl hs hy] with n hn
  rwa [cubicExponentialRow_eq_insertionRow] at hn

/-- For `0 ≤ lam`, `0 ≤ s` and `4 s ^ 2 < 9`, the polynomial `n! [z^n] exp (lam z + t (z + s z ^ 2
+ z ^ 3))` in the variable `t` fails to split over the reals for every sufficiently large `n`. -/
theorem factorialCoeff_exp_eventually_not_splits_cubic {s lam : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s)
    (hy : 4 * s ^ 2 < 9) :
    ∀ᶠ n in atTop, ¬(factorialCoeff ((PowerSeries.exp ℝ[X]).subst
      (PowerSeries.map C (PowerSeries.C lam * PowerSeries.X) + PowerSeries.C X * PowerSeries.map C
        (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3))) n).Splits := by
  filter_upwards [cubicExponentialRow_eventually_not_splits hl hs hy] with n hn
  rwa [cubicExponentialRow_eq_factorialCoeff] at hn

end Obstruction

end RealRooted.ExponentialRows
