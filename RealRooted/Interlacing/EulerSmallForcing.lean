module

public import RealRooted.Interlacing.EulerPolynomialForcing
import RealRooted.Interlacing.EulerQuotient
import RealRooted.Interlacing.OuterDifference

/-!
# Euler steps with small forcing

This complements `EulerAmplitudeBound.step`, whose constants require `3 ≤ κ m`. For the unit
Euler operator `κ = 1` a factor-two constant-term growth `2 f(0) ≤ g(0)` suffices, provided the
forcing occupies at most one quarter of the amplitude budget (`|e(-t)| ≤ D(t) / 4`) and
`β = 1 / 2`. The remaining margin controls all pencils `h + a f` with `|a| ≤ 3 / 2`, which
propagate the Wronskian bound.

* `EulerAmplitudeBound.root_estimate_of_small_forcing`: the root estimate;
* `EulerAmplitudeBound.step_of_small_forcing`: one step of the induction;
* `strictInterl_of_euler_small_forcing`: a seed certificate and a complete recurrence prove
  strict interlacing of all subsequent rows.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowEulerSmallForcing.lean`).
-/

public section

open Polynomial

namespace RealRooted

private theorem euler_small_residue_estimate {u v E D t : ℝ} (ht : 0 < t)
    (huv : 0 < u * v) (heq : u * v = E)
    (hslope : 2 * u ^ 2 ≤ u * v)
    (hbudget : D < u ∨ (1 / 2 : ℝ) * D ^ 2 < E) :
    D < |v| ∧ ∀ e a : ℝ, |e| ≤ D / 4 → |a| ≤ 3 / 2 →
      (e - v + a * (u / (1 + t))) * v < 0 := by
  have hu : u ≠ 0 := fun h => by simp [h] at huv
  have hv : v ≠ 0 := fun h => by simp [h] at huv
  have hau : 0 < |u| := abs_pos.mpr hu
  have hav : 0 < |v| := abs_pos.mpr hv
  have habs : |u| * |v| = u * v := by rw [← abs_mul, abs_of_pos huv]
  have hs : 2 * |u| ≤ |v| := by
    apply (mul_le_mul_iff_right₀ hau).mp
    calc
      |u| * (2 * |u|) = 2 * u ^ 2 := by nlinarith only [sq_abs u]
      _ ≤ u * v := hslope
      _ = |u| * |v| := habs.symm
  have hsq : 2 * E ≤ |v| ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hs hav.le
    rw [← heq, ← habs]
    nlinarith only [h]
  have hlarge : D < |v| := by
    rcases hbudget with hb | hb
    · have hDu : D < |u| := hb.trans_le (le_abs_self u)
      linarith
    · nlinarith only [hb, hsq, hav]
  refine ⟨hlarge, ?_⟩
  intro e a he ha
  have ht1 : 0 < 1 + t := by linarith
  have hdiv : |u / (1 + t)| ≤ |u| := by
    rw [abs_div, abs_of_pos ht1]
    exact (div_le_iff₀ ht1).mpr (by nlinarith)
  have herr : |e + a * (u / (1 + t))| < |v| := by
    calc
      _ ≤ |e| + |a * (u / (1 + t))| := abs_add_le _ _
      _ = |e| + |a| * |u / (1 + t)| := by rw [abs_mul]
      _ ≤ D / 4 + (3 / 2 : ℝ) * |u| := by gcongr
      _ < |v| := by linarith
  have hsqerr := sq_lt_sq.mpr herr
  nlinarith only [hsqerr, sq_nonneg (v - (e + a * (u / (1 + t))))]

/-- A quarter-budget forcing term leaves enough root flux for all pencils
with coefficient of absolute value at most three halves. -/
theorem EulerAmplitudeBound.root_estimate_of_small_forcing
    {I : Set ℝ} {D : ℝ → ℝ} {f g h A e : ℝ[X]}
    (hbound : EulerAmplitudeBound I (1 / 2) D f g)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hd : g.natDegree = f.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : 2 * f.eval 0 ≤ g.eval 0)
    (he : ∀ t ∈ I, |e.eval (-t)| ≤ D t / 4)
    (hrec : h = A * g + X * (1 - X) * g.derivative + e)
    {t : ℝ} (ht : 0 < t) (hIt : t ∈ I) (hr : g.IsRoot (-t)) :
    D t < |t * (1 + t) * g.derivative.eval (-t)| ∧
      ∀ a : ℝ, |a| ≤ 3 / 2 →
        (h + C a * f).eval (-t) * g.derivative.eval (-t) < 0 := by
  let u := (1 + t) * f.eval (-t)
  let v := t * (1 + t) * g.derivative.eval (-t)
  let E := t * (1 + t) ^ 2 *
    (g.derivative.eval (-t) * f.eval (-t) - g.eval (-t) * f.derivative.eval (-t))
  have hW : 0 < g.derivative.eval (-t) * f.eval (-t) := by
    simpa only [mul_comm] using
      hfg.eval_mul_derivative_pos_of_right_root_of_isCoprime hf hg hc hr
  have huv : 0 < u * v := by
    have hid : u * v = t * (1 + t) ^ 2 *
        (g.derivative.eval (-t) * f.eval (-t)) := by dsimp only [u, v]; ring
    rw [hid]
    exact mul_pos (mul_pos ht (sq_pos_of_pos (by linarith))) hW
  have heq : u * v = E := by dsimp only [u, v, E]; rw [hr.eq_zero]; ring
  have hs : 2 * f.eval (-t) ^ 2 ≤ t * (g.derivative.eval (-t) * f.eval (-t)) := by
    have hclear := hfg.eval_mul_sub_mul_wronskian_ge hf hg hd hc hfneg hf0 (-t)
    have hk : (2 : ℝ) ≤ g.eval 0 / f.eval 0 := (le_div_iff₀ hf0).mpr hg0
    have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg (f.eval (-t)))
    rw [hr.eq_zero] at hclear
    nlinarith only [hclear, hmul]
  have hslope : 2 * u ^ 2 ≤ u * v := by
    have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg (1 + t))
    dsimp only [u, v]
    nlinarith only [hmul]
  have hscalar := euler_small_residue_estimate ht huv heq hslope (hbound t hIt)
  refine ⟨hscalar.1, ?_⟩
  intro a ha
  have hsign := hscalar.2 (e.eval (-t)) a (he t hIt) ha
  have heval : (h + C a * f).eval (-t) = e.eval (-t) - v + a * f.eval (-t) := by
    rw [hrec]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one,
      hr.eq_zero, mul_zero, zero_add]
    dsimp only [v]
    ring
  have hquot : u / (1 + t) = f.eval (-t) := by
    dsimp only [u]
    exact mul_div_cancel_left₀ _ (by linarith : 1 + t ≠ 0)
  rw [hquot] at hsign
  rw [heval]
  have hfactor : 0 < t * (1 + t) := mul_pos ht (by linarith)
  have hmul : (e.eval (-t) - v + a * f.eval (-t)) * v =
      (t * (1 + t)) *
        ((e.eval (-t) - v + a * f.eval (-t)) * g.derivative.eval (-t)) := by
    dsimp only [v]
    ring
  rw [hmul] at hsign
  nlinarith only [hsign, hfactor]

/-- Factor-two constant-term growth propagates the amplitude certificate when
the forcing uses at most one quarter of its budget. -/
theorem EulerAmplitudeBound.step_of_small_forcing
    {I : Set ℝ} {D D' : ℝ → ℝ} {f g h A e : ℝ[X]}
    (hbound : EulerAmplitudeBound I (1 / 2) D f g)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hh : HasPosLeadingCoeff h)
    (hfgdeg : g.natDegree = f.natDegree + 1)
    (hghdeg : h.natDegree = g.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hgneg : ∀ r, g.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : 2 * f.eval 0 ≤ g.eval 0) (hh0 : 0 < h.eval 0)
    (hI : ∀ t ∈ I, 0 < t) (hcover : ∀ r, g.IsRoot r → -r ∈ I)
    (hD : ∀ t ∈ I, 0 ≤ D t) (hD' : ∀ t ∈ I, 0 ≤ D' t)
    (hratio : ∀ t ∈ I, (D' t) ^ 2 ≤ (3 / 2 : ℝ) * (D t) ^ 2)
    (he : ∀ t ∈ I, |e.eval (-t)| ≤ D t / 4)
    (hrec : h = A * g + X * (1 - X) * g.derivative + e) :
    StrictInterl g h ∧ IsCoprime g h ∧ HasSimpleRoots h ∧
      (∀ r, h.IsRoot r → r < 0) ∧ EulerAmplitudeBound I (1 / 2) D' g h ∧
      ∀ t ∈ I, g.IsRoot (-t) →
        D t < |t * (1 + t) * g.derivative.eval (-t)| := by
  have hsign : ∀ r, g.IsRoot r → ∀ a : ℝ, |a| ≤ 3 / 2 →
      (h + C a * f).eval r * g.derivative.eval r < 0 := by
    intro r hr
    have he' := hbound.root_estimate_of_small_forcing hfg hc hf hg hfgdeg hfneg hf0 hg0 he
      hrec (neg_pos.mpr (hgneg r hr)) (hcover r hr) (by simpa only [neg_neg] using hr)
    simpa only [neg_neg] using he'.2
  obtain ⟨hi, hcop, hs, hneg, hb, -⟩ := hbound.propagate hfg hc hf hg hh hfgdeg hghdeg
    hfneg hgneg hf0 hg0 hh0 (by norm_num) (by norm_num) hI hD hD' hratio hsign
  refine ⟨hi, hcop, hs, hneg, hb, ?_⟩
  intro t ht hr
  exact (hbound.root_estimate_of_small_forcing hfg hc hf hg hfgdeg hfneg hf0 hg0 he hrec
    (hI t ht) ht hr).1

/-- A seed certificate and a complete small-forcing Euler recurrence prove strict interlacing
of every subsequent pair of rows. The multipliers and forcing may vary arbitrarily with the
row index. -/
theorem strictInterl_of_euler_small_forcing
    (F A e : ℕ → ℝ[X]) (D : ℕ → ℝ → ℝ) (N : ℕ)
    (hpos : ∀ n, N ≤ n → HasPosLeadingCoeff (F n))
    (hzero : ∀ n, N ≤ n → 0 < (F n).eval 0)
    (hdegree : ∀ n, N ≤ n → (F (n + 1)).natDegree = (F n).natDegree + 1)
    (hrec : ∀ n, N ≤ n → F (n + 2) =
      A n * F (n + 1) + X * (1 - X) * (F (n + 1)).derivative + e n)
    (hD : ∀ n, N ≤ n → ∀ t, 0 < t → 0 ≤ D n t)
    (he : ∀ n, N ≤ n → ∀ t, 0 < t → |(e n).eval (-t)| ≤ D n t / 4)
    (hratio : ∀ n, N ≤ n → ∀ t, 0 < t →
      (D (n + 1) t) ^ 2 ≤ (3 / 2 : ℝ) * (D n t) ^ 2)
    (hgrowth : ∀ n, N ≤ n → 2 * (F n).eval 0 ≤ (F (n + 1)).eval 0)
    (hseed : StrictInterl (F N) (F (N + 1)))
    (hcop : IsCoprime (F N) (F (N + 1)))
    (hneg : ∀ r, (F N).IsRoot r → r < 0)
    (hneg' : ∀ r, (F (N + 1)).IsRoot r → r < 0)
    (hbound : EulerAmplitudeBound (Set.Ioi 0) (1 / 2) (D N) (F N) (F (N + 1))) :
    ∀ n, N ≤ n → StrictInterl (F n) (F (n + 1)) ∧
      IsCoprime (F n) (F (n + 1)) ∧
      (∀ r, (F n).IsRoot r → r < 0) ∧
      (∀ r, (F (n + 1)).IsRoot r → r < 0) ∧
      EulerAmplitudeBound (Set.Ioi 0) (1 / 2) (D n) (F n) (F (n + 1)) := by
  apply Nat.le_induction
  · exact ⟨hseed, hcop, hneg, hneg', hbound⟩
  · intro n hn ih
    obtain ⟨hi, hc, hfn, hgn, hb⟩ := ih
    obtain ⟨hi', hc', -, hhn, hb', -⟩ := hb.step_of_small_forcing hi hc
      (hpos n hn) (hpos (n + 1) (by lia)) (hpos (n + 2) (by lia))
      (hdegree n hn) (hdegree (n + 1) (by lia)) hfn hgn
      (hzero n hn) (hgrowth n hn) (hzero (n + 2) (by lia))
      (fun _ ht => ht) (fun r hr => neg_pos.mpr (hgn r hr))
      (hD n hn) (hD (n + 1) (by lia)) (hratio n hn) (he n hn) (hrec n hn)
    exact ⟨hi', hc', hgn, hhn, hb'⟩

end RealRooted
