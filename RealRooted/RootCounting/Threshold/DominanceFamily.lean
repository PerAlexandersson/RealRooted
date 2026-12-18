module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import RealRooted.RootCounting.Threshold.LogConcavity
import RealRooted.RootCounting.Threshold.Signs
import RealRooted.Basic.Coefficients

/-!
# Geometrically separated roots from coefficient dominance

Strengthened local log-concavity creates pairs of dominance radii. Alternating
signs at those radii yield families of negative roots whose magnitudes are
geometrically separated. The endpoint estimates and intermediate-value
chaining live in the lower `LogConcavity` and `Signs` modules.
-/

@[expose] public section

namespace RealRooted.RootCounting

open Polynomial

noncomputable section

/-- The lower magnitude at which coefficient `j` is made dominant. -/
private def lowerDominanceRadius (p : ℝ[X]) (c : ℝ) (j : ℕ) : ℝ :=
  c * p.coeff (j - 1) / p.coeff j

/-- The upper magnitude at which coefficient `j` is made dominant. -/
private def upperDominanceRadius (p : ℝ[X]) (c : ℝ) (j : ℕ) : ℝ :=
  p.coeff j / (c * p.coeff (j + 1))

private theorem lowerDominanceRadius_pos {p : ℝ[X]} {N j : ℕ} {c : ℝ}
    (hc : 0 < c) (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hj : 1 ≤ j) (hjN : j ≤ N) :
    0 < lowerDominanceRadius p c j := by
  rw [lowerDominanceRadius]
  exact div_pos (mul_pos hc (hpos (j - 1) (by lia))) (hpos j hjN)

private theorem upperDominanceRadius_pos {p : ℝ[X]} {N j : ℕ} {c : ℝ}
    (hc : 0 < c) (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hnext : j + 1 ≤ N) :
    0 < upperDominanceRadius p c j := by
  rw [upperDominanceRadius]
  exact div_pos (hpos j (by lia)) (mul_pos hc (hpos (j + 1) hnext))

private theorem dominanceRadii_separated {p : ℝ[X]} {N j : ℕ} {c theta : ℝ}
    (hc : 0 < c) (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    (hstrong : c ^ 2 * theta * (p.coeff (j - 1) * p.coeff (j + 1)) ≤
      (p.coeff j) ^ 2) :
    theta * lowerDominanceRadius p c j ≤ upperDominanceRadius p c j := by
  have h1 := hpos (j - 1) (by lia)
  have h2 := hpos j (by lia)
  have h3 := hpos (j + 1) hnext
  rw [lowerDominanceRadius, upperDominanceRadius, mul_div_assoc',
    div_le_div_iff₀ h2 (mul_pos hc h3)]
  nlinarith

private theorem lowerDominanceRadius_sign {p : ℝ[X]} {N j : ℕ} {c theta : ℝ}
    (hc : 3 < c) (htheta : 1 < theta) (hdegree : p.natDegree = N)
    (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    (hstrong : c ^ 2 * theta * (p.coeff (j - 1) * p.coeff (j + 1)) ≤
      (p.coeff j) ^ 2) :
    0 < (-1 : ℝ) ^ j * p.eval (-(lowerDominanceRadius p c j)) := by
  have hc0 : 0 < c := by linarith
  have h1 := hpos (j - 1) (by lia)
  have h2 := hpos j (by lia)
  have h3 := hpos (j + 1) hnext
  have hradius := lowerDominanceRadius_pos hc0 hpos hj (by lia)
  have hid : p.coeff j * lowerDominanceRadius p c j =
      c * p.coeff (j - 1) := by
    rw [lowerDominanceRadius]
    field_simp
  refine sign_of_dominant_logConcave_of_adjacent_bounds hdegree hpos
    hlog_concave j hj hnext hradius (hupper := ?_) (hlower := ?_)
  · have hexp : 3 * p.coeff (j + 1) * lowerDominanceRadius p c j =
        3 * p.coeff (j + 1) * (c * p.coeff (j - 1)) / p.coeff j := by
      rw [lowerDominanceRadius]
      ring
    rw [hexp, div_lt_iff₀ h2]
    nlinarith [hstrong, mul_pos h1 h3,
      mul_pos (mul_pos (by linarith : (0 : ℝ) < c - 3)
        (by linarith : (0 : ℝ) < c)) (mul_pos h1 h3),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ theta - 1)
        (by positivity : (0 : ℝ) ≤ c ^ 2)) (le_of_lt (mul_pos h1 h3))]
  · nlinarith [hid, mul_pos (by linarith : (0 : ℝ) < c - 3) h1]

private theorem upperDominanceRadius_sign {p : ℝ[X]} {N j : ℕ} {c theta : ℝ}
    (hc : 3 < c) (htheta : 1 < theta) (hdegree : p.natDegree = N)
    (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    (hstrong : c ^ 2 * theta * (p.coeff (j - 1) * p.coeff (j + 1)) ≤
      (p.coeff j) ^ 2) :
    0 < (-1 : ℝ) ^ j * p.eval (-(upperDominanceRadius p c j)) := by
  have hc0 : 0 < c := by linarith
  have h1 := hpos (j - 1) (by lia)
  have h2 := hpos j (by lia)
  have h3 := hpos (j + 1) hnext
  have hradius := upperDominanceRadius_pos hc0 hpos hnext
  have hid : c * (p.coeff (j + 1) * upperDominanceRadius p c j) =
      p.coeff j := by
    rw [upperDominanceRadius]
    field_simp
  refine sign_of_dominant_logConcave_of_adjacent_bounds hdegree hpos
    hlog_concave j hj hnext hradius (hupper := ?_) (hlower := ?_)
  · nlinarith [hid, mul_pos (by linarith : (0 : ℝ) < c - 3) h2]
  · have hexp : p.coeff j * upperDominanceRadius p c j =
        p.coeff j * p.coeff j / (c * p.coeff (j + 1)) := by
      rw [upperDominanceRadius]
      ring
    rw [hexp, lt_div_iff₀ (mul_pos hc0 h3)]
    nlinarith [hstrong, mul_pos h1 h3,
      mul_pos (mul_pos (by linarith : (0 : ℝ) < c - 3)
        (by linarith : (0 : ℝ) < c)) (mul_pos h1 h3),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ theta - 1)
        (by positivity : (0 : ℝ) ≤ c ^ 2)) (le_of_lt (mul_pos h1 h3))]

private theorem eval_one_pos_of_coeff_pos {p : ℝ[X]} {N : ℕ}
    (hdegree : p.natDegree = N)
    (hpos : ∀ i, i ≤ N → 0 < p.coeff i) :
    0 < p.eval 1 := by
  apply eval_pos_of_hasNonnegCoeffs ?_ ?_ one_pos
  · intro i
    by_cases hi : i ≤ N
    · exact (hpos i hi).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      rw [hdegree]
      lia
  · intro hp
    subst p
    simpa using hpos 0 (Nat.zero_le N)

private theorem upperDominanceRadius_lt_lowerDominanceRadius_succ
    {p : ℝ[X]} {N j : ℕ} {c : ℝ}
    (hc : 1 < c) (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hnext : j + 1 ≤ N) :
    upperDominanceRadius p c j < lowerDominanceRadius p c (j + 1) := by
  have hc0 : 0 < c := by linarith
  have h2 := hpos j (by lia)
  have h3 := hpos (j + 1) hnext
  rw [upperDominanceRadius, lowerDominanceRadius]
  have hidx : j + 1 - 1 = j := by lia
  rw [hidx, div_lt_div_iff₀ (mul_pos hc0 h3) h3]
  nlinarith [mul_pos h2 h3,
    mul_pos (mul_pos (by linarith : (0 : ℝ) < c - 1)
      (by linarith : (0 : ℝ) < c + 1)) (mul_pos h2 h3)]

private theorem exists_outer_geometric_root_family_of_logConcave_aux
    {p : ℝ[X]} {N J d : ℕ} {c theta s0 s1 : ℝ}
    (hc : 3 < c) (htheta : 1 < theta) (hdegree : p.natDegree = N)
    (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    (hJ : 1 ≤ J) (hdJ : d + J ≤ N)
    (hstrong : ∀ j, d < j → j < d + J →
      c ^ 2 * theta * (p.coeff (j - 1) * p.coeff (j + 1)) ≤ (p.coeff j) ^ 2)
    (hs0 : 0 < s0) (hs0sign : 0 < (-1 : ℝ) ^ d * p.eval (-s0))
    (hs1sign : 0 < (-1 : ℝ) ^ (d + J) * p.eval (-s1))
    (hs0lt : 1 < J → s0 < lowerDominanceRadius p c (d + 1))
    (hs1gt : 1 < J → upperDominanceRadius p c (d + J - 1) < s1)
    (hs01 : J = 1 → s0 < s1) :
    ∃ x : ℕ → ℝ,
      (∀ i, i < J → 0 < x i ∧ p.IsRoot (-(x i))) ∧
      (∀ i, i + 1 < J → theta * x i ≤ x (i + 1)) ∧ s0 < x 0 ∧ x (J - 1) < s1 := by
  have hc0 : (0 : ℝ) < c := by linarith
  obtain ⟨x, hx⟩ := exists_isRoot_neg_family_of_signed_evals (J := J) (d := d)
    (lo := fun i => if i = 0 then s0 else upperDominanceRadius p c (d + i))
    (hi := fun i => if i + 1 = J then s1 else lowerDominanceRadius p c (d + i + 1))
    (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hs0sign
      · simpa [hi0.ne', add_comm i d] using upperDominanceRadius_sign hc htheta hdegree
          hpos hlog_concave (by lia) (by lia) (hstrong (d + i) (by lia) (by lia)))
    (fun i hi => by
      by_cases hl : i + 1 = J
      · simpa [hl, show i + d + 1 = d + J by lia] using hs1sign
      · simpa [hl, show i + d + 1 = d + i + 1 by lia] using lowerDominanceRadius_sign hc
          htheta hdegree hpos hlog_concave (by lia) (by lia) (hstrong _ (by lia) (by lia)))
    (fun i hi => by
      split_ifs with h0 hl hl
      · exact hs01 (by lia)
      · subst h0; exact hs0lt (by lia)
      · rw [show i = J - 1 by lia, ← Nat.add_sub_assoc hJ]; exact hs1gt (by lia)
      · exact upperDominanceRadius_lt_lowerDominanceRadius_succ (by linarith) hpos (by lia))
  refine ⟨x, fun i hi => ⟨?_, (hx i hi).2.2⟩, fun i hi => ?_, by simpa using (hx 0 hJ).1, ?_⟩
  · have h := (hx i hi).1
    split_ifs at h
    · linarith
    · exact (upperDominanceRadius_pos hc0 hpos (by lia)).trans h
  · have h1 := (hx i (by lia)).2.1
    have h2 := (hx (i + 1) hi).1
    simp only [show i + 1 ≠ J by lia, Nat.add_one_ne_zero, ↓reduceIte, ← add_assoc] at h1 h2
    nlinarith [dominanceRadii_separated (j := d + i + 1) hc0 hpos (by lia) (by lia)
      (hstrong _ (by lia) (by lia))]
  · simpa [show J - 1 + 1 = J by lia] using (hx (J - 1) (by lia)).2.1

/-- Strong log-concavity on an initial coefficient range yields positive
negative-root magnitudes with geometric separation. The last magnitude lies
below the lower dominance radius at index `J`. -/
theorem exists_outer_geometric_root_family_of_logConcave
    {p : ℝ[X]} {N J : ℕ} {c theta : ℝ}
    (hc : 3 < c) (htheta : 1 < theta)
    (hdegree : p.natDegree = N)
    (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    (hJnext : J + 1 ≤ N) (hJpos : 1 ≤ J)
    (hstrong : ∀ j, 1 ≤ j → j ≤ J →
      c ^ 2 * theta * (p.coeff (j - 1) * p.coeff (j + 1)) ≤
        (p.coeff j) ^ 2) :
    ∃ x : ℕ → ℝ,
      (∀ i, i < J → 0 < x i ∧ p.IsRoot (-(x i))) ∧
      (∀ i, i + 1 < J → theta * x i ≤ x (i + 1)) ∧
      x (J - 1) < c * p.coeff (J - 1) / p.coeff J := by
  have h1 := lowerDominanceRadius_pos (c := c) (j := 1) (by linarith) hpos le_rfl (by lia)
  have he := eval_one_pos_of_coeff_pos hdegree hpos
  have h0 := hpos 0 (by lia)
  set s0 : ℝ := min (lowerDominanceRadius p c 1 / 2) (min 1 (p.coeff 0 / (2 * p.eval 1)))
  have hs0 : 0 < s0 := lt_min (by linarith) (lt_min one_pos (by positivity))
  have hs0lt : s0 < lowerDominanceRadius p c 1 := (min_le_left _ _).trans_lt (by linarith)
  have hb : s0 ≤ p.coeff 0 / (2 * p.eval 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hb
  have hsign := sign_near_zero_of_pos_coeffs (p := p) (by simpa [hdegree] using hpos) hs0
    ((min_le_right _ _).trans (min_le_left _ _)) (by nlinarith)
  obtain ⟨x, hx, hsep, -, hlast⟩ := exists_outer_geometric_root_family_of_logConcave_aux
    (d := 0) (s0 := s0) (s1 := lowerDominanceRadius p c J) hc htheta hdegree hpos
    hlog_concave hJpos (by lia) (fun j hj hjJ => hstrong j (by lia) (by lia)) hs0
    (by simpa using hsign)
    (by simpa using (lowerDominanceRadius_sign hc htheta hdegree hpos hlog_concave hJpos
      (by lia) (hstrong J hJpos le_rfl)))
    (fun _ => by simpa using hs0lt)
    (fun _ => by simpa [show J - 1 + 1 = J by lia] using
      (upperDominanceRadius_lt_lowerDominanceRadius_succ (j := J - 1) (by linarith) hpos
        (by lia)))
    (fun h => by subst h; simpa using hs0lt)
  exact ⟨x, hx, hsep, by rwa [lowerDominanceRadius] at hlast⟩

/-- Strong log-concavity on a terminal coefficient range yields positive
negative-root magnitudes with geometric separation. The first magnitude lies
above the upper dominance radius at index `N - J`. -/
theorem exists_top_geometric_root_family_of_logConcave
    {p : ℝ[X]} {N J : ℕ} {c theta : ℝ}
    (hc : 3 < c) (htheta : 1 < theta)
    (hdegree : p.natDegree = N)
    (hpos : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    (hJnext : J + 1 ≤ N) (hJpos : 1 ≤ J)
    (hstrong : ∀ k, N - J ≤ k → k + 1 ≤ N →
      c ^ 2 * theta * (p.coeff (k - 1) * p.coeff (k + 1)) ≤
        (p.coeff k) ^ 2) :
    ∃ x : ℕ → ℝ,
      (∀ i, i < J → 0 < x i ∧ p.IsRoot (-(x i))) ∧
      (∀ i, i + 1 < J → theta * x i ≤ x (i + 1)) ∧
      p.coeff (N - J) / (c * p.coeff (N - J + 1)) < x 0 := by
  have hc0 : (0 : ℝ) < c := by linarith
  have he := div_pos (eval_one_pos_of_coeff_pos hdegree hpos) (hpos N le_rfl)
  have hu := upperDominanceRadius_pos (j := N - 1) hc0 hpos (by lia)
  obtain ⟨x, hx, hsep, hfirst, -⟩ := exists_outer_geometric_root_family_of_logConcave_aux
    (d := N - J) (s0 := upperDominanceRadius p c (N - J))
    (s1 := 1 + p.eval 1 / p.coeff N + upperDominanceRadius p c (N - 1)) hc htheta hdegree
    hpos hlog_concave hJpos (by lia) (fun k hk hkJ => hstrong k (by lia) (by lia))
    (upperDominanceRadius_pos hc0 hpos (by lia))
    (upperDominanceRadius_sign hc htheta hdegree hpos hlog_concave (by lia) (by lia)
      (hstrong _ le_rfl (by lia)))
    (by
      rw [show N - J + J = p.natDegree by lia]
      exact sign_at_far_left_of_eval_one_lt (by simpa [hdegree] using hpos) (by lia)
        (by linarith) (by rw [hdegree, ← div_lt_iff₀' (hpos N le_rfl)]; linarith))
    (fun _ => upperDominanceRadius_lt_lowerDominanceRadius_succ (by linarith) hpos (by lia))
    (fun _ => by rw [show N - J + J - 1 = N - 1 by lia]; linarith)
    (fun h => by subst h; linarith)
  exact ⟨x, hx, hsep, by rwa [upperDominanceRadius] at hfirst⟩

end

end RealRooted.RootCounting
