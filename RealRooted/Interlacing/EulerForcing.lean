module

import RealRooted.Interlacing.EulerPolynomialForcing
public import RealRooted.SimpleRoots

/-!
# Strict interlacing for Euler recurrences with bounded constant forcing

Theorem 1 of the unpublished A157012 short-proof manuscript, with the referee's
corrections. The amplitude alternative combines a value bound and a Wronskian
bound. It propagates for arbitrary polynomial multipliers and budgets growing
by at most `sqrt (3 / 2)` per step.
-/

@[expose] public section

open Polynomial

namespace RealRooted

/-- The two-branch value/Wronskian bound for a forced Euler step. -/
def EulerForcingBound (f g : ℝ[X]) (D : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → D < (1 + t) * f.eval (-t) ∨
    (3 / 2 : ℝ) * D ^ 2 < t * (1 + t) ^ 2 *
      (g.derivative.eval (-t) * f.eval (-t) - g.eval (-t) * f.derivative.eval (-t))

/-- One forced Euler step preserves strict negative-root interlacing and
propagates the amplitude alternative. -/
theorem EulerForcingBound.step
    {f g h A : ℝ[X]} {D D' e : ℝ}
    (hbound : EulerForcingBound f g D)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hh : HasPosLeadingCoeff h)
    (hfgdeg : g.natDegree = f.natDegree + 1)
    (hghdeg : h.natDegree = g.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hgneg : ∀ r, g.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : 3 * f.eval 0 ≤ g.eval 0)
    (hh0 : 0 < h.eval 0)
    (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (hratio : D' ^ 2 ≤ (3 / 2 : ℝ) * D ^ 2) (he : |e| ≤ D)
    (hrec : h = A * g + X * (1 - X) * g.derivative + C e) :
    StrictInterl g h ∧ IsCoprime g h ∧ HasSimpleRoots h ∧
      (∀ r, h.IsRoot r → r < 0) ∧ EulerForcingBound g h D' := by
  have hb : EulerAmplitudeBound (Set.Ioi 0) (3 / 2) (fun _ => D) f g := hbound
  obtain ⟨hi, hcop, hs, hneg, hb', -⟩ := hb.step (e := C e) (A := A) hfg hc hf hg hh hfgdeg hghdeg
    hfneg hgneg hf0 hg0 hh0 (κ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ht => ht)
    (fun r hr => neg_pos.mpr (hgneg r hr)) (fun _ _ => hD) (fun _ _ => hD')
    (fun _ _ => hratio) (fun _ _ => by simpa only [eval_C] using he)
    (by simpa only [C_1, one_mul] using hrec)
  exact ⟨hi, hcop, hs, hneg, hb'⟩

/-- Strict interlacing for a sequence of Euler steps with bounded constant
forcing. The squared budget condition is equivalent to growth by at most
`sqrt (3 / 2)` for nonnegative budgets. Polynomial multipliers are unrestricted,
and the initial denominator may be constant. -/
theorem strictInterl_of_euler_forcing
    (F A : ℕ → ℝ[X]) (e D : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ n, N ≤ n → HasPosLeadingCoeff (F n))
    (hzero : ∀ n, N ≤ n → 0 < (F n).eval 0)
    (hdegree : ∀ n, N ≤ n → (F (n + 1)).natDegree = (F n).natDegree + 1)
    (hrec : ∀ n, N ≤ n → F (n + 2) =
      A n * F (n + 1) + X * (1 - X) * (F (n + 1)).derivative + C (e n))
    (hD : ∀ n, N ≤ n → 0 ≤ D n)
    (he : ∀ n, N ≤ n → |e n| ≤ D n)
    (hratio : ∀ n, N ≤ n → (D (n + 1)) ^ 2 ≤ (3 / 2 : ℝ) * (D n) ^ 2)
    (hgrowth : ∀ n, N ≤ n → 3 * (F n).eval 0 ≤ (F (n + 1)).eval 0)
    (hseed : StrictInterl (F N) (F (N + 1)))
    (hcop : IsCoprime (F N) (F (N + 1)))
    (hneg : ∀ r, (F N).IsRoot r → r < 0)
    (hneg' : ∀ r, (F (N + 1)).IsRoot r → r < 0)
    (hbound : EulerForcingBound (F N) (F (N + 1)) (D N)) :
    ∀ n, N ≤ n → StrictInterl (F n) (F (n + 1)) ∧
      IsCoprime (F n) (F (n + 1)) ∧
      HasSimpleRoots (F n) ∧ HasSimpleRoots (F (n + 1)) ∧
      (∀ r, (F n).IsRoot r → r < 0) ∧
      (∀ r, (F (n + 1)).IsRoot r → r < 0) ∧
      EulerForcingBound (F n) (F (n + 1)) (D n) := by
  have hstate : ∀ n, N ≤ n → StrictInterl (F n) (F (n + 1)) ∧
      IsCoprime (F n) (F (n + 1)) ∧
      (∀ r, (F n).IsRoot r → r < 0) ∧
      (∀ r, (F (n + 1)).IsRoot r → r < 0) ∧
      EulerForcingBound (F n) (F (n + 1)) (D n) := by
    apply Nat.le_induction
    · exact ⟨hseed, hcop, hneg, hneg', hbound⟩
    · intro n hn ih
      obtain ⟨hi, hc, hfn, hgn, hb⟩ := ih
      obtain ⟨hi', hc', -, hhn, hb'⟩ := hb.step hi hc
        (hpos n hn) (hpos (n + 1) (by lia)) (hpos (n + 2) (by lia))
        (hdegree n hn) (hdegree (n + 1) (by lia)) hfn hgn
        (hzero n hn) (hgrowth n hn) (hzero (n + 2) (by lia))
        (hD n hn) (hD (n + 1) (by lia)) (hratio n hn) (he n hn) (hrec n hn)
      exact ⟨hi', hc', hgn, hhn, hb'⟩
  intro n hn
  obtain ⟨hi, hc, hfn, hgn, hb⟩ := hstate n hn
  obtain ⟨hsf, hsg⟩ := hi.hasSimpleRoots_of_isCoprime hc
  exact ⟨hi, hc, hsf, hsg, hfn, hgn, hb⟩

end RealRooted
