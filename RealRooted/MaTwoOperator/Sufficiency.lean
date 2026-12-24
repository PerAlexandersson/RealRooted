module

public import RealRooted.MaTwoOperator.Defs
import RealRooted.MaTwoOperator.Op
import RealRooted.MaTwoOperator.PartialFractions
import RealRooted.Interlacing.OuterDifference

/-!
# Ma's two-operator interlacing problem: sufficiency

Sufficiency in Theorem B (RealRooted issue #2972): if `0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1`
then `L_{α,β}` maps an admissible pair `F ≪ G` to an admissible pair
`L_{α,β} F ≪ L_{a,b} G`.  The key is the positivity of the kernel
`K(x, u) = 1 - x² + D(x) (x - u)`, `D(x) = (α - a) (x + 1) + (β - b) (x - 1)`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.MaTwoOperator

/-- The kernel `K(x, u) = 1 - x² + (A (x + 1) + B (x - 1)) (x - u)` is positive for
`0 ≤ A ≤ 1`, `0 ≤ B ≤ 1` and `x, u` in `(-1, 1)`. -/
theorem kernel_pos {A B x u : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hx1 : -1 < x) (hx2 : x < 1) (hu1 : -1 < u) (hu2 : u < 1) :
    0 < 1 - x ^ 2 + (A * (x + 1) + B * (x - 1)) * (x - u) := by
  set I1 := (1 - B) * (1 - x) + A * (1 + x) with hI1
  set I2 := (1 - A) * (1 + x) + B * (1 - x) with hI2
  have h1 : 0 ≤ I1 := by rw [hI1]; nlinarith
  have h2 : 0 ≤ I2 := by rw [hI2]; nlinarith
  have hsum : I1 + I2 = 2 := by rw [hI1, hI2]; ring
  have key : 1 - x ^ 2 + (A * (x + 1) + B * (x - 1)) * (x - u) =
      (1 - u) / 2 * ((1 + x) * I1) + (1 + u) / 2 * ((1 - x) * I2) := by
    rw [hI1, hI2]; ring
  rw [key]
  have e1 : 0 ≤ (1 - x) * I2 := by positivity
  have e2 : 0 ≤ (1 + x) * I1 := by nlinarith
  rcases h1.lt_or_eq with h | h
  · have : 0 < (1 - u) / 2 * ((1 + x) * I1) := by
      have : 0 < 1 + x := by linarith
      have : 0 < 1 - u := by linarith
      positivity
    have : 0 ≤ (1 + u) / 2 * ((1 - x) * I2) := by
      have : 0 ≤ 1 + u := by linarith
      positivity
    linarith
  · have hI2' : 0 < I2 := by linarith
    have : 0 < (1 + u) / 2 * ((1 - x) * I2) := by
      have : 0 < 1 - x := by linarith
      have : 0 < 1 + u := by linarith
      positivity
    have : 0 ≤ (1 - u) / 2 * ((1 + x) * I1) := by
      have : 0 ≤ 1 - u := by linarith
      positivity
    linarith

/-- At a root `x` of `op a b G`, for an admissible pair `F ≪ G` and parameters in range,
`(op α β F)(x) * G(x) > 0`. -/
theorem eval_op_mul_eval_pos {α β a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : ParamOK α β a b)
    {F G : ℝ[X]} (hFG : Admissible F G) {x : ℝ} (hx : (op a b G).IsRoot x) :
    0 < (op α β F).eval x * G.eval x := by
  obtain ⟨hpa, hpa', hpb, hpb'⟩ := hp
  have hGs : G.Splits := hFG.strictInterl.2.1.2
  obtain ⟨hI, hnd, hint, hdisj⟩ :=
    admissible_op_self ha hb hFG.posG hGs hFG.nodup hFG.interior
  have hxr : x ∈ (op a b G).roots :=
    (mem_roots (hasPosLeadingCoeff_op ha hb hFG.posG).ne_zero).mpr hx
  have hx1 := hint x hxr
  have hGx : G.eval x ≠ 0 := fun h0 ↦ hdisj x h0 hx
  have hdeg : F.natDegree < G.natDegree := by have := hFG.natDegree_eq; lia
  have hsum1 := eval_div_eval_eq_sum hGs hFG.nodup hdeg hGx
  have hsum2 := eval_derivative_div_eq_neg_sum hGs hFG.nodup hdeg hGx
  have hid := eval_op_mul_eval_of_isRoot (F := F) (α := α) (β := β) hx
  set c : ℝ → ℝ := fun u ↦ F.eval u / G.derivative.eval u with hc
  have hcpos : ∀ u, G.IsRoot u → 0 < c u := by
    intro u hu
    have h := hFG.strictInterl.eval_mul_derivative_pos_of_right_root_of_no_common hFG.posF
      hFG.posG (fun r hr hr' ↦ hFG.disjoint r hr' hr) hu
    have hd : G.derivative.eval u ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    simp only [hc]
    have : F.eval u / G.derivative.eval u =
        F.eval u * G.derivative.eval u / G.derivative.eval u ^ 2 := by
      field_simp
    rw [this]
    positivity
  have hne : G.roots.toFinset.Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [Multiset.toFinset_card_of_nodup hFG.nodup, ← hGs.natDegree_eq_card_roots]
    lia
  have hxu : ∀ u ∈ G.roots.toFinset, x - u ≠ 0 := by
    intro u hu h0
    have hur : G.IsRoot u := (mem_roots hFG.posG.ne_zero).1 (Multiset.mem_toFinset.1 hu)
    have : x = u := sub_eq_zero.1 h0
    exact hdisj u hur (this ▸ hx)
  set S1 := ∑ u ∈ G.roots.toFinset, c u / (x - u) with hS1
  set S2 := ∑ u ∈ G.roots.toFinset, c u / (x - u) ^ 2 with hS2
  set T := ∑ u ∈ G.roots.toFinset,
    c u * (1 - x ^ 2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * (x - u)) / (x - u) ^ 2
    with hT
  have hTe : (1 - x ^ 2) * S2 + ((α - a) * (x + 1) + (β - b) * (x - 1)) * S1 = T := by
    rw [hS1, hS2, hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have := hxu u hu
    field_simp
  have hTpos : 0 < T := by
    refine Finset.sum_pos (fun u hu ↦ ?_) hne
    have hur : G.IsRoot u := (mem_roots hFG.posG.ne_zero).1 (Multiset.mem_toFinset.1 hu)
    have hu1 := hFG.interior u ((mem_roots hFG.posG.ne_zero).2 hur)
    have hK := kernel_pos (A := α - a) (B := β - b) (x := x) (u := u) (by linarith)
      (by linarith) (by linarith) (by linarith) hx1.1 hx1.2 hu1.1 hu1.2
    have := hxu u hu
    have := hcpos u hur
    positivity
  have hF : F.eval x = G.eval x * S1 := by
    have : F.eval x / G.eval x = S1 := hsum1
    field_simp at this
    linarith
  have hW : F.derivative.eval x * G.eval x - F.eval x * G.derivative.eval x =
      -(G.eval x ^ 2 * S2) := by
    have : (F.derivative.eval x * G.eval x - F.eval x * G.derivative.eval x) /
        G.eval x ^ 2 = -S2 := hsum2
    field_simp at this
    linarith
  rw [hid, hW, hF]
  have : (x ^ 2 - 1) * -(G.eval x ^ 2 * S2) +
      ((α - a) * (x + 1) + (β - b) * (x - 1)) * (G.eval x * S1) * G.eval x =
      G.eval x ^ 2 * T := by
    rw [← hTe]; ring
  rw [this]
  have : 0 < G.eval x ^ 2 := by positivity
  positivity

/-- Sufficiency in Ma's Theorem B: for `0 ≤ α - a ≤ 1` and `0 ≤ β - b ≤ 1` the operator
`L_{α,β}` maps `F ≪ G` to `L_{α,β} F ≪ L_{a,b} G`, again admissible. -/
theorem admissible_op_op {α β a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : ParamOK α β a b)
    {F G : ℝ[X]} (hFG : Admissible F G) : Admissible (op α β F) (op a b G) := by
  have hα : 0 < α := lt_of_lt_of_le ha hp.1
  have hβ : 0 < β := lt_of_lt_of_le hb hp.2.2.1
  have hGs : G.Splits := hFG.strictInterl.2.1.2
  obtain ⟨hI, hnd, hint, hdisj⟩ :=
    admissible_op_self ha hb hFG.posG hGs hFG.nodup hFG.interior
  have hPpos := hasPosLeadingCoeff_op hα hβ hFG.posF
  have hQpos := hasPosLeadingCoeff_op ha hb hFG.posG
  have hdegP : (op α β F).natDegree = F.natDegree + 1 :=
    natDegree_op hFG.posF.ne_zero (by positivity)
  have hdegQ : (op a b G).natDegree = G.natDegree + 1 :=
    natDegree_op hFG.posG.ne_zero (by positivity)
  have hdeg : (op a b G).natDegree = (op α β F).natDegree + 1 := by
    have := hFG.natDegree_eq; lia
  have hQs : (op a b G).Splits := hI.2.1.2
  have hpos : ∀ r, (op a b G).IsRoot r → 0 < (op α β F).eval r * G.eval r :=
    fun r hr ↦ eval_op_mul_eval_pos ha hb hp hFG hr
  have hsign : ∀ r, (op a b G).IsRoot r →
      0 < (op α β F).eval r * (op a b G).derivative.eval r := by
    intro r hr
    have h1 := hI.eval_mul_derivative_pos_of_right_root_of_no_common hFG.posG hQpos
      hdisj hr
    have h2 := hpos r hr
    have hG2 : 0 < G.eval r ^ 2 := by
      have : G.eval r ≠ 0 := fun h0 ↦ hdisj r h0 hr
      positivity
    have h3 : 0 < ((op α β F).eval r * G.eval r) * (G.eval r * (op a b G).derivative.eval r) :=
      mul_pos h2 h1
    have h4 : ((op α β F).eval r * G.eval r) * (G.eval r * (op a b G).derivative.eval r) =
        ((op α β F).eval r * (op a b G).derivative.eval r) * G.eval r ^ 2 := by ring
    rw [h4] at h3
    exact (mul_pos_iff_of_pos_right hG2).1 h3
  refine ⟨hPpos, hQpos, hdeg, ?_, hnd, ?_, hint⟩
  · exact strictInterl_of_eval_mul_derivative_pos_right hPpos hQpos hQs hnd hdeg hsign
  · intro x hx hPx
    have := hpos x hx
    rw [hPx.eq_zero] at this
    simp at this

/-- Corollary: strict interlacing `L_{α,β} F ≪ L_{a,b} G`. -/
theorem strictInterl_op_op {α β a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : ParamOK α β a b)
    {F G : ℝ[X]} (hFG : Admissible F G) : StrictInterl (op α β F) (op a b G) :=
  (admissible_op_op ha hb hp hFG).strictInterl

end RealRooted.MaTwoOperator
