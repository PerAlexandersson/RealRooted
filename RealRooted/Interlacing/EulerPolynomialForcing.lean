module

public import RealRooted.SimpleRoots
import RealRooted.Interlacing.EulerQuotient
import RealRooted.Interlacing.OuterDifference
import RealRooted.MaWang.ForcingBudget
import RealRooted.Interlacing.NegativeRoots
import RealRooted.Wronskian.Forward

/-!
# Euler steps with polynomial forcing and pointwise amplitude budgets

Theorem 1 of the unpublished A099759 short-proof manuscript, with the referee's
corrections. The forcing and multiplier are arbitrary polynomials. The budget
and the domain of the amplitude alternative may depend on the evaluation point.
The constant-forcing theorem for A157012 is a specialization.
-/

@[expose] public section

open Polynomial

namespace RealRooted

/-- The value/Wronskian alternative on a set of positive root magnitudes. -/
def EulerAmplitudeBound (I : Set ℝ) (β : ℝ) (D : ℝ → ℝ) (f g : ℝ[X]) : Prop :=
  ∀ t ∈ I, D t < (1 + t) * f.eval (-t) ∨
    β * (D t) ^ 2 < t * (1 + t) ^ 2 *
      (g.derivative.eval (-t) * f.eval (-t) - g.eval (-t) * f.derivative.eval (-t))

/-- The two branches give a strict derivative margin and control all small
pencils simultaneously. -/
private theorem euler_polynomial_residue_estimate
    {u v E D κ m β t : ℝ} (ht : 0 < t)
    (hκ : 0 < κ) (hm : 0 < m) (hβ : 0 < β)
    (hκm : 3 ≤ κ * m) (hκmβ : 4 ≤ κ ^ 2 * m * β)
    (huv : 0 < u * v) (heq : u * v = κ * E)
    (hslope : κ * m * u ^ 2 ≤ u * v)
    (hbudget : D < u ∨ β * D ^ 2 < E) :
    2 * D < |v| ∧ 3 * |u| ≤ |v| ∧
      ∀ e a : ℝ, |e| ≤ D → |a| ≤ 3 / 2 →
        (e - v + a * (u / (1 + t))) * v < 0 := by
  have hu : u ≠ 0 := fun h => by simp [h] at huv
  have hv : v ≠ 0 := fun h => by simp [h] at huv
  have habs : |u| * |v| = u * v := by rw [← abs_mul, abs_of_pos huv]
  have hau : 0 < |u| := abs_pos.mpr hu
  have hav : 0 < |v| := abs_pos.mpr hv
  have hs : κ * m * |u| ≤ |v| := by
    apply (mul_le_mul_iff_right₀ hau).mp
    calc
      |u| * (κ * m * |u|) = κ * m * u ^ 2 := by
        calc
          _ = κ * m * |u| ^ 2 := by ring
          _ = _ := by rw [sq_abs]
      _ ≤ u * v := hslope
      _ = |u| * |v| := habs.symm
  have hsq : κ ^ 2 * m * E ≤ |v| ^ 2 := by
    calc
      κ ^ 2 * m * E = κ * m * (u * v) := by rw [heq]; ring
      _ = κ * m * |u| * |v| := by rw [← habs]; ring
      _ ≤ |v| * |v| := mul_le_mul_of_nonneg_right hs hav.le
      _ = |v| ^ 2 := (sq _).symm
  have hs3 : 3 * |u| ≤ |v| :=
    (mul_le_mul_of_nonneg_right hκm hau.le).trans hs
  have hlarge : 2 * D < |v| := by
    rcases hbudget with hb | hb
    · have hDu : D < |u| := hb.trans_le (le_abs_self u)
      linarith
    · have hfac : 0 < κ ^ 2 * m :=
        (mul_pos_iff_of_pos_right hβ).mp (mul_pos (mul_pos (sq_pos_of_pos hκ) hm) hβ)
      have hfour : 4 * D ^ 2 < |v| ^ 2 := calc
        _ ≤ κ ^ 2 * m * β * D ^ 2 :=
          mul_le_mul_of_nonneg_right hκmβ (sq_nonneg D)
        _ < κ ^ 2 * m * E := by
          simpa only [mul_assoc] using mul_lt_mul_of_pos_left hb hfac
        _ ≤ |v| ^ 2 := hsq
      nlinarith only [hfour, hav]
  refine ⟨hlarge, hs3, ?_⟩
  intro e a he ha
  have ht1 : 0 < 1 + t := by linarith
  have hdiv : |u / (1 + t)| ≤ |u| := by
    rw [abs_div, abs_of_pos ht1]
    exact (div_le_iff₀ ht1).mpr (by nlinarith)
  have herr : |e + a * (u / (1 + t))| < |v| := by
    calc
      _ ≤ |e| + |a * (u / (1 + t))| := abs_add_le _ _
      _ = |e| + |a| * |u / (1 + t)| := by rw [abs_mul]
      _ ≤ D + (3 / 2 : ℝ) * |u| := by gcongr
      _ < |v| := by linarith
  have hsqerr := sq_lt_sq.mpr herr
  nlinarith [sq_abs v, sq_abs (e + a * (u / (1 + t)))]

/-- The value branch propagates when the gap between the constant-term ratio
and the Wronskian threshold is at least three halves. -/
private theorem euler_polynomial_budget_step
    {u z E E' D D' m β : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (hβ : 0 < β) (hmβ : 3 / 2 ≤ m - β)
    (hratio : D' ^ 2 ≤ (3 / 2 : ℝ) * D ^ 2)
    (hbudget : D < u ∨ β * D ^ 2 < E)
    (hcleared : m * u ^ 2 - E ≤ z * u)
    (hW : (3 / 2 : ℝ) * E < E') :
    D' < z ∨ β * D' ^ 2 < E' := by
  by_cases hE : β * D ^ 2 < E
  · right
    have hmul := mul_le_mul_of_nonneg_left hratio hβ.le
    nlinarith only [hmul, hE, hW]
  · left
    have hu : D < u := hbudget.resolve_right hE
    have hu0 : 0 < u := hD.trans_lt hu
    have hEu : E < β * u ^ 2 := by
      have hsq : D ^ 2 < u ^ 2 := by nlinarith
      exact (le_of_not_gt hE).trans_lt (mul_lt_mul_of_pos_left hsq hβ)
    have hzu : (m - β) * u < z := by nlinarith only [hcleared, hEu, hu0]
    have hD'u : D' < (3 / 2 : ℝ) * u := by
      nlinarith [sq_nonneg D, sq_nonneg (D' - 3 / 2 * u)]
    exact hD'u.trans_le ((mul_le_mul_of_nonneg_right hmβ hu0.le).trans hzu.le)

/-- A pointwise amplitude bound controls every small pencil at the covered
roots, and gives the strict quantitative derivative margin. -/
theorem EulerAmplitudeBound.root_estimate
    {I : Set ℝ} {D : ℝ → ℝ} {f g h A e : ℝ[X]} {κ m β : ℝ}
    (hbound : EulerAmplitudeBound I β D f g)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hd : g.natDegree = f.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : m * f.eval 0 ≤ g.eval 0)
    (hκ : 0 < κ) (hm : 0 < m) (hβ : 0 < β)
    (hκm : 3 ≤ κ * m) (hκmβ : 4 ≤ κ ^ 2 * m * β)
    (he : ∀ t ∈ I, |e.eval (-t)| ≤ D t)
    (hrec : h = A * g + C κ * X * (1 - X) * g.derivative + e)
    {t : ℝ} (ht : 0 < t) (hIt : t ∈ I) (hr : g.IsRoot (-t)) :
    2 * D t < |κ * t * (1 + t) * g.derivative.eval (-t)| ∧
      ∀ a : ℝ, |a| ≤ 3 / 2 →
        (h + C a * f).eval (-t) * g.derivative.eval (-t) < 0 := by
  let u := (1 + t) * f.eval (-t)
  let v := κ * t * (1 + t) * g.derivative.eval (-t)
  let E := t * (1 + t) ^ 2 *
    (g.derivative.eval (-t) * f.eval (-t) - g.eval (-t) * f.derivative.eval (-t))
  have hW : 0 < g.derivative.eval (-t) * f.eval (-t) := by
    simpa only [mul_comm] using
      hfg.eval_mul_derivative_pos_of_right_root_of_isCoprime hf hg hc hr
  have huv : 0 < u * v := by
    have heq : u * v = κ * t * (1 + t) ^ 2 *
        (g.derivative.eval (-t) * f.eval (-t)) := by dsimp only [u, v]; ring
    rw [heq]
    exact mul_pos (mul_pos (mul_pos hκ ht) (sq_pos_of_pos (by linarith))) hW
  have heq : u * v = κ * E := by dsimp only [u, v, E]; rw [hr.eq_zero]; ring
  have hs : m * f.eval (-t) ^ 2 ≤ t * (g.derivative.eval (-t) * f.eval (-t)) := by
    have hclear := hfg.eval_mul_sub_mul_wronskian_ge hf hg hd hc hfneg hf0 (-t)
    have hk : m ≤ g.eval 0 / f.eval 0 := (le_div_iff₀ hf0).mpr hg0
    have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg (f.eval (-t)))
    rw [hr.eq_zero] at hclear
    nlinarith only [hclear, hmul]
  have hslope : κ * m * u ^ 2 ≤ u * v := by
    have hmul := mul_le_mul_of_nonneg_left hs
      (mul_nonneg hκ.le (sq_nonneg (1 + t)))
    dsimp only [u, v]
    nlinarith only [hmul]
  have hscalar := euler_polynomial_residue_estimate ht hκ hm hβ hκm hκmβ
    huv heq hslope (hbound t hIt)
  refine ⟨hscalar.1, ?_⟩
  intro a ha
  have hsign := hscalar.2.2 (e.eval (-t)) a (he t hIt) ha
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
  have hfactor : 0 < κ * t * (1 + t) := mul_pos (mul_pos hκ ht) (by linarith)
  have hmul : (e.eval (-t) - v + a * f.eval (-t)) * v =
      (κ * t * (1 + t)) *
        ((e.eval (-t) - v + a * f.eval (-t)) * g.derivative.eval (-t)) := by
    dsimp only [v]
    ring
  rw [hmul] at hsign
  nlinarith only [hsign, hfactor]

/-- Strict root signs for all small pencils give the new interlacing pair,
Wronskian growth, and propagation of a point-dependent budget on any domain. -/
theorem EulerAmplitudeBound.propagate
    {I : Set ℝ} {D D' : ℝ → ℝ} {f g h : ℝ[X]} {m β : ℝ}
    (hbound : EulerAmplitudeBound I β D f g)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hh : HasPosLeadingCoeff h)
    (hfgdeg : g.natDegree = f.natDegree + 1)
    (hghdeg : h.natDegree = g.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hgneg : ∀ r, g.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : m * f.eval 0 ≤ g.eval 0) (hh0 : 0 < h.eval 0)
    (hβ : 0 < β) (hmβ : 3 / 2 ≤ m - β)
    (hI : ∀ t ∈ I, 0 < t) (hD : ∀ t ∈ I, 0 ≤ D t) (hD' : ∀ t ∈ I, 0 ≤ D' t)
    (hratio : ∀ t ∈ I, (D' t) ^ 2 ≤ (3 / 2 : ℝ) * (D t) ^ 2)
    (hsign : ∀ r, g.IsRoot r → ∀ a : ℝ, |a| ≤ 3 / 2 →
      (h + C a * f).eval r * g.derivative.eval r < 0) :
    StrictInterl g h ∧ IsCoprime g h ∧ HasSimpleRoots h ∧
      (∀ r, h.IsRoot r → r < 0) ∧ EulerAmplitudeBound I β D' g h ∧
      ∀ x : ℝ, (3 / 2 : ℝ) *
        (g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x) <
      h.derivative.eval x * g.eval x - h.eval x * g.derivative.eval x := by
  have hgn := (hfg.hasSimpleRoots_of_isCoprime hc).2.roots_nodup
  have hsign0 : ∀ r, g.IsRoot r → h.eval r * g.derivative.eval r < 0 := by
    intro r hr
    simpa only [C_0, zero_mul, add_zero] using hsign r hr 0 (by norm_num)
  have hgh := (strictInterl_isCoprime_iff_eval_mul_derivative_neg hg hfg.2.1.2 hgn hh
    (by lia) (by lia)).mpr hsign0
  have hsimple := (hgh.1.hasSimpleRoots_of_isCoprime hgh.2).2
  have hnegative := roots_neg_of_interlaces_of_eval_zero_pos
    (hgh.1.toInterlaces (by lia)) hh hh0 hgneg
  have hpdeg : (h + C (3 / 2 : ℝ) * f).natDegree = h.natDegree := by
    apply natDegree_add_eq_left_of_natDegree_lt
    exact (natDegree_C_mul_le _ _).trans_lt (by lia)
  have hppos : HasPosLeadingCoeff (h + C (3 / 2 : ℝ) * f) := by
    change 0 < (h + C (3 / 2 : ℝ) * f).leadingCoeff
    rw [leadingCoeff_add_of_degree_lt']
    · exact hh
    · exact degree_lt_degree ((natDegree_C_mul_le (3 / 2 : ℝ) f).trans_lt (by lia))
  have hgp := (strictInterl_isCoprime_iff_eval_mul_derivative_neg hg hfg.2.1.2 hgn
    hppos (by lia) (by lia)).mpr (fun r hr => hsign r hr (3 / 2) (by norm_num))
  have hW (x : ℝ) :
      (3 / 2 : ℝ) *
        (g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x) <
      h.derivative.eval x * g.eval x - h.eval x * g.derivative.eval x := by
    have hw := wronskian_pos_of_strictInterl_succ hppos hg (by lia) hgp.1
      (hgp.1.hasSimpleRoots_of_isCoprime hgp.2).2.roots_nodup hgn
      (fun r hr hgr => hgp.2.not_isRoot_right hgr hr) x
    simp only [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C] at hw
    linarith
  refine ⟨hgh.1, hgh.2, hsimple, hnegative, ?_, hW⟩
  intro t ht
  have ht0 := hI t ht
  have hclear := hfg.eval_mul_sub_mul_wronskian_ge hf hg hfgdeg hc hfneg hf0 (-t)
  have hk : m ≤ g.eval 0 / f.eval 0 := (le_div_iff₀ hf0).mpr hg0
  have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg (f.eval (-t)))
  have hclear' :
      m * ((1 + t) * f.eval (-t)) ^ 2 -
          t * (1 + t) ^ 2 *
            (g.derivative.eval (-t) * f.eval (-t) -
              g.eval (-t) * f.derivative.eval (-t)) ≤
        ((1 + t) * g.eval (-t)) * ((1 + t) * f.eval (-t)) := by
    have h := mul_le_mul_of_nonneg_left (hmul.trans hclear) (sq_nonneg (1 + t))
    nlinarith only [h]
  exact euler_polynomial_budget_step (hD t ht) (hD' t ht) hβ hmβ (hratio t ht)
    (hbound t ht) hclear' (by
      have h := mul_lt_mul_of_pos_left (hW (-t))
        (mul_pos ht0 (sq_pos_of_pos (by linarith : 0 < 1 + t)))
      nlinarith only [h])

/-- A polynomially forced Euler step preserves strict negative-root interlacing
and propagates its amplitude bound when the domain covers all current roots. -/
theorem EulerAmplitudeBound.step
    {I : Set ℝ} {D D' : ℝ → ℝ} {f g h A e : ℝ[X]} {κ m β : ℝ}
    (hbound : EulerAmplitudeBound I β D f g)
    (hfg : StrictInterl f g) (hc : IsCoprime f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hh : HasPosLeadingCoeff h)
    (hfgdeg : g.natDegree = f.natDegree + 1)
    (hghdeg : h.natDegree = g.natDegree + 1)
    (hfneg : ∀ r, f.IsRoot r → r < 0)
    (hgneg : ∀ r, g.IsRoot r → r < 0)
    (hf0 : 0 < f.eval 0) (hg0 : m * f.eval 0 ≤ g.eval 0) (hh0 : 0 < h.eval 0)
    (hκ : 0 < κ) (hm : 0 < m) (hβ : 0 < β)
    (hκm : 3 ≤ κ * m) (hκmβ : 4 ≤ κ ^ 2 * m * β) (hmβ : 3 / 2 ≤ m - β)
    (hI : ∀ t ∈ I, 0 < t) (hcover : ∀ r, g.IsRoot r → -r ∈ I)
    (hD : ∀ t ∈ I, 0 ≤ D t) (hD' : ∀ t ∈ I, 0 ≤ D' t)
    (hratio : ∀ t ∈ I, (D' t) ^ 2 ≤ (3 / 2 : ℝ) * (D t) ^ 2)
    (he : ∀ t ∈ I, |e.eval (-t)| ≤ D t)
    (hrec : h = A * g + C κ * X * (1 - X) * g.derivative + e) :
    StrictInterl g h ∧ IsCoprime g h ∧ HasSimpleRoots h ∧
      (∀ r, h.IsRoot r → r < 0) ∧ EulerAmplitudeBound I β D' g h ∧
      ∀ t ∈ I, g.IsRoot (-t) →
        2 * D t < |κ * t * (1 + t) * g.derivative.eval (-t)| := by
  have hsign : ∀ r, g.IsRoot r → ∀ a : ℝ, |a| ≤ 3 / 2 →
      (h + C a * f).eval r * g.derivative.eval r < 0 := by
    intro r hr
    have he' := hbound.root_estimate hfg hc hf hg hfgdeg hfneg hf0 hg0
      hκ hm hβ hκm hκmβ he hrec (neg_pos.mpr (hgneg r hr)) (hcover r hr)
      (by simpa only [neg_neg] using hr)
    simpa only [neg_neg] using he'.2
  obtain ⟨hi, hcop, hs, hneg, hb, -⟩ := hbound.propagate hfg hc hf hg hh hfgdeg hghdeg
    hfneg hgneg hf0 hg0 hh0 hβ hmβ hI hD hD' hratio hsign
  refine ⟨hi, hcop, hs, hneg, hb, ?_⟩
  intro t ht hr
  exact (hbound.root_estimate hfg hc hf hg hfgdeg hfneg hf0 hg0
    hκ hm hβ hκm hκmβ he hrec (hI t ht) ht hr).1

end RealRooted
