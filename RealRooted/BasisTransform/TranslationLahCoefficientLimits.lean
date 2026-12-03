module

public import RealRooted.BasisTransform.TranslationLahPositiveMeasure
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import RealRooted.Mathlib.RingTheory.PowerSeries.FiniteSubstitution
import RealRooted.Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-!
# Coefficient limits of translation--Lah generating functions

The formal substitutions in issue #2185 involve only finitely many coefficients
at each degree. We make the passage between polynomial row coefficients and
formal EGF coefficients explicit, including simultaneous limits of the Lah time
and the logarithm of the prefactor.
-/

@[expose] public section

open Filter Topology Polynomial
open scoped PowerSeries.WithPiTopology

namespace PowerSeries.WithPiTopology

/-- Formal substitution is coefficientwise continuous when every inner series
has zero constant coefficient. -/
theorem tendsto_coeff_subst_of_constantCoeff_zero
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {ι : Type*} {l : Filter ι} {F G : ι → PowerSeries R} {f g : PowerSeries R}
    (hG : ∀ i, constantCoeff (G i) = 0) (hg : constantCoeff g = 0)
    (hF : ∀ n, Tendsto (fun i => coeff n (F i)) l (𝓝 (coeff n f)))
    (hlim : ∀ n, Tendsto (fun i => coeff n (G i)) l (𝓝 (coeff n g))) (n : ℕ) :
    Tendsto (fun i => coeff n ((F i).subst (G i))) l (𝓝 (coeff n (f.subst g))) := by
  simp_rw [coeff_subst_eq_sum_range_mul _ _ (hG _) n]
  rw [coeff_subst_eq_sum_range_mul _ _ hg n]
  exact tendsto_finsetSum _ fun j _ => (hF j).mul
    (tendsto_coeff_pow_of_coeff_tendsto hlim j n)

end PowerSeries.WithPiTopology

namespace RealRooted

noncomputable section

/-- The translation--Lah EGF with an arbitrary formal logarithm `L` of its
prefactor. The measure representation specifies the coefficients of `L`. -/
def translationLahEGFSeries (β : ℝ) (L : PowerSeries ℝ) : PowerSeries ℝ[X] :=
  ((PowerSeries.exp ℝ).subst L).map C *
    (PowerSeries.exp ℝ[X]).subst
      (PowerSeries.C X * (translationLahSubstitutionSeries β).map C)

/-- Coefficientwise convergence of rows is exactly coefficientwise convergence
of their factorial-normalized EGF coefficients. -/
theorem tendsto_polynomialRowEGF_iff
    {ι : Type*} {l : Filter ι} {P : ι → ℕ → ℝ[X]} {Q : ℕ → ℝ[X]} :
    (∀ n k, Tendsto (fun i => (PowerSeries.coeff n (polynomialRowEGF (P i))).coeff k)
      l (𝓝 ((PowerSeries.coeff n (polynomialRowEGF Q)).coeff k))) ↔
    ∀ n k, Tendsto (fun i => (P i n).coeff k) l (𝓝 ((Q n).coeff k)) := by
  simp only [coeff_polynomialRowEGF, coeff_C_mul]
  constructor
  · intro h n k
    have ht := (h n k).const_mul (n.factorial : ℝ)
    simpa only [← mul_assoc, mul_inv_cancel₀ (show (n.factorial : ℝ) ≠ 0 from
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul] using ht
  · intro h n k
    exact (h n k).const_mul _

/-- Coefficient limits of prefactor logarithms give limits of their
exponentials, viewed as series with constant polynomial coefficients. -/
private theorem tendsto_translationLah_prefactor
    {ι : Type*} {l : Filter ι} {Ls : ι → PowerSeries ℝ} {L : PowerSeries ℝ}
    (hLs : ∀ i, PowerSeries.constantCoeff (Ls i) = 0)
    (hL : PowerSeries.constantCoeff L = 0)
    (hlim : ∀ n, Tendsto (fun i => PowerSeries.coeff n (Ls i))
      l (𝓝 (PowerSeries.coeff n L))) :
    Tendsto (fun i => (((PowerSeries.exp ℝ).subst (Ls i)).map C).map
      Polynomial.coeToPowerSeries.ringHom) l
      (𝓝 ((((PowerSeries.exp ℝ).subst L).map C).map
        Polynomial.coeToPowerSeries.ringHom)) := by
  let e : ℝ[X] →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom
  have he (f : PowerSeries ℝ[X]) (j d : ℕ) :
      PowerSeries.coeff d (PowerSeries.coeff j ((MvPowerSeries.map e) f)) =
        (PowerSeries.coeff j f).coeff d := by
    change PowerSeries.coeff d (e (PowerSeries.coeff j f)) = _
    dsimp only [e]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  have hc (f : PowerSeries ℝ) (j : ℕ) :
      PowerSeries.coeff j ((MvPowerSeries.map C) f) = C (PowerSeries.coeff j f) := by
    rfl
  have hA := PowerSeries.WithPiTopology.tendsto_coeff_subst_of_constantCoeff_zero
    hLs hL (F := fun _ => PowerSeries.exp ℝ) (fun _ => tendsto_const_nhds) hlim
  have hAm : Tendsto
      (fun i => (((PowerSeries.exp ℝ).subst (Ls i)).map C).map e)
      l (𝓝 ((((PowerSeries.exp ℝ).subst L).map C).map e)) := by
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
    intro j
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
    intro d
    simp only [he, hc]
    by_cases hd : d = 0
    · simpa only [coeff_C, hd, ite_true] using hA j
    · simp only [coeff_C, ite_eq_right hd]
      exact tendsto_const_nhds
  exact hAm

/-- Simultaneous limits of the Lah parameter and prefactor logarithm pass to
every polynomial coefficient of the formal EGF. -/
theorem tendsto_translationLahEGFSeries
    {ι : Type*} {l : Filter ι} {βs : ι → ℝ} {β : ℝ}
    {Ls : ι → PowerSeries ℝ} {L : PowerSeries ℝ}
    (hLs : ∀ i, PowerSeries.constantCoeff (Ls i) = 0)
    (hL : PowerSeries.constantCoeff L = 0)
    (hβ : Tendsto βs l (𝓝 β))
    (hlim : ∀ n, Tendsto (fun i => PowerSeries.coeff n (Ls i))
      l (𝓝 (PowerSeries.coeff n L))) (n k : ℕ) :
    Tendsto (fun i => (PowerSeries.coeff n (translationLahEGFSeries (βs i) (Ls i))).coeff k)
      l (𝓝 ((PowerSeries.coeff n (translationLahEGFSeries β L)).coeff k)) := by
  let e : ℝ[X] →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom
  have he (f : PowerSeries ℝ[X]) (j d : ℕ) :
      PowerSeries.coeff d (PowerSeries.coeff j ((MvPowerSeries.map e) f)) =
        (PowerSeries.coeff j f).coeff d := by
    change PowerSeries.coeff d (e (PowerSeries.coeff j f)) = _
    dsimp only [e]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  have hc (f : PowerSeries ℝ) (j : ℕ) :
      PowerSeries.coeff j ((MvPowerSeries.map C) f) = C (PowerSeries.coeff j f) := by
    rfl
  have hB (j : ℕ) : Tendsto
      (fun i => PowerSeries.coeff j (translationLahSubstitutionSeries (βs i)))
      l (𝓝 (PowerSeries.coeff j (translationLahSubstitutionSeries β))) := by
    cases j with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_translationLahSubstitutionSeries] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
    | succ j => simpa only [coeff_translationLahSubstitutionSeries_succ] using hβ.pow j
  have hAm := tendsto_translationLah_prefactor hLs hL hlim
  have hBm : ∀ j, Tendsto
      (fun i => PowerSeries.coeff j
        ((PowerSeries.C X * (translationLahSubstitutionSeries (βs i)).map C).map e)) l
      (𝓝 (PowerSeries.coeff j
        ((PowerSeries.C X * (translationLahSubstitutionSeries β).map C).map e))) := by
    intro j
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
    intro d
    simp only [PowerSeries.map, he, PowerSeries.coeff_C_mul, hc]
    change Tendsto (fun i => (X * C
      (PowerSeries.coeff j (translationLahSubstitutionSeries (βs i)))).coeff d) l
      (𝓝 ((X * C (PowerSeries.coeff j (translationLahSubstitutionSeries β))).coeff d))
    cases d with
    | zero => simpa only [coeff_X_mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
    | succ d =>
        simp only [coeff_X_mul, coeff_C]
        by_cases hd : d = 0
        · simpa only [hd, ite_true] using hB j
        · simp only [ite_eq_right hd]
          exact tendsto_const_nhds
  have hin (b : ℝ) : PowerSeries.constantCoeff
      (PowerSeries.C X * (translationLahSubstitutionSeries b).map C) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_eq,
      PowerSeries.map, MvPowerSeries.constantCoeff_map, ← PowerSeries.constantCoeff_eq,
      constantCoeff_translationLahSubstitutionSeries, map_zero, mul_zero]
  have hz (b : ℝ) : PowerSeries.constantCoeff
      ((PowerSeries.C X * (translationLahSubstitutionSeries b).map C).map e) = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.map, MvPowerSeries.constantCoeff_map,
      ← PowerSeries.constantCoeff_eq, hin, map_zero]
  have hE := PowerSeries.WithPiTopology.tendsto_coeff_subst_of_constantCoeff_zero
    (fun i => hz (βs i)) (hz β)
    (F := fun _ => (PowerSeries.exp ℝ[X]).map e)
    (fun _ => tendsto_const_nhds) hBm
  have hEm : Tendsto
      (fun i => ((PowerSeries.exp ℝ[X]).subst
        (PowerSeries.C X * (translationLahSubstitutionSeries (βs i)).map C)).map e) l
      (𝓝 (((PowerSeries.exp ℝ[X]).subst
        (PowerSeries.C X * (translationLahSubstitutionSeries β).map C)).map e)) := by
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
    have hm (b : ℝ) :
        (((PowerSeries.exp ℝ[X]).subst
          (PowerSeries.C X * (translationLahSubstitutionSeries b).map C)).map e) =
        ((PowerSeries.exp ℝ[X]).map e).subst
          ((PowerSeries.C X * (translationLahSubstitutionSeries b).map C).map e) := by
      apply PowerSeries.map_subst
      exact PowerSeries.HasSubst.of_constantCoeff_zero' (hin b)
    simpa only [hm] using hE
  have ht := (PowerSeries.WithPiTopology.continuous_coeff _ k).continuousAt.tendsto.comp
    ((PowerSeries.WithPiTopology.continuous_coeff _ n).continuousAt.tendsto.comp
      (hAm.mul hEm))
  dsimp only [e] at he ht
  simp only [Function.comp_def, ← map_mul, PowerSeries.map, he] at ht
  change Tendsto (fun i => (PowerSeries.coeff n
    (translationLahEGFSeries (βs i) (Ls i))).coeff k) l
    (𝓝 ((PowerSeries.coeff n (translationLahEGFSeries β L)).coeff k)) at ht
  exact ht

end
end RealRooted
