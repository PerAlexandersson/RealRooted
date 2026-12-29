module

public import RealRooted.SimpleRoots
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.Coefficients
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import Mathlib.Tactic

/-!
# Newton sums of a cubic denominator

For real parameters `a, b, c, d` let
`D(x, t) = 1 - a t - (b + c x) t ^ 2 - d x t ^ 3` and let `C_n(x)` be the Newton sums of `D`,
so that `-log D(x, t) = ∑_{n ≥ 1} C_n(x) t ^ n / n`.  We define `C_n` without logarithms by
their initial values and the recurrence of `D` (`cubicNewtonSum`).

The main result `cubicNewtonSum_roots` (RealRooted issue #2314): if `a > 0`, `b ≥ 0`,
`c, d > 0` and `b d ≤ a ^ 2 d + a ^ 3 c`, then every `C_n` has degree `⌊n / 2⌋`, nonnegative
coefficients and simple negative real roots.

* `cubicNewtonSum_normalize` reduces to the normalized parameters `β = b / a ^ 2`,
  `λ = d / (a c)`, for which the condition reads `β λ ≤ λ + 1`.
* `eval_cubicNewtonSum_phase` is the cosine trace formula
  `Cnorm_n(ξ) = ρ ^ n (2 cos (n θ) + (-q) ^ n)` from the three real characteristic identities.
* For each node cosine, the characteristic real root `-u` solves a cubic phase equation.  Both
  phase branches (`β < λ ^ 2 + λ` and `β > λ ^ 2 + λ`) and the factorization case
  `β = λ ^ 2 + λ` are treated uniformly, including the boundary `β λ = λ + 1`; no limiting
  argument is used.
* `cosine_finite_node_roots` is the reusable finite-node criterion of issue #2310, promoted
  from `ProofsOeisStretch/A060923.lean` of the downstream OEIS proofs.

In Lean the parameter `λ` is written `l`.  The all-powers corollary is in
`RealRooted.Recurrence.CubicNewtonPowers`.
-/

@[expose] public section

noncomputable section

open Polynomial Real Set

namespace RealRooted

/-- The Newton sums of the cubic denominator `1 - a t - (b + c x) t ^ 2 - d x t ^ 3`. -/
def cubicNewtonSum (a b c d : ℝ) : ℕ → ℝ[X]
  | 0 => 3
  | 1 => C a
  | 2 => C (a ^ 2 + 2 * b) + C (2 * c) * X
  | n + 3 => C a * cubicNewtonSum a b c d (n + 2) +
      (C b + C c * X) * cubicNewtonSum a b c d (n + 1) +
        C d * X * cubicNewtonSum a b c d n

/-- The zeroth Newton sum counts the three characteristic roots. -/
@[simp] theorem cubicNewtonSum_zero (a b c d : ℝ) : cubicNewtonSum a b c d 0 = 3 := by
  rw [cubicNewtonSum]

/-- The first Newton sum. -/
@[simp] theorem cubicNewtonSum_one (a b c d : ℝ) : cubicNewtonSum a b c d 1 = C a := by
  rw [cubicNewtonSum]

/-- The second Newton sum. -/
@[simp] theorem cubicNewtonSum_two (a b c d : ℝ) :
    cubicNewtonSum a b c d 2 = C (a ^ 2 + 2 * b) + C (2 * c) * X := by
  rw [cubicNewtonSum]

/-- The Newton sums satisfy the recurrence of the denominator. -/
theorem cubicNewtonSum_succ_succ_succ (a b c d : ℝ) (n : ℕ) :
    cubicNewtonSum a b c d (n + 3) = C a * cubicNewtonSum a b c d (n + 2) +
      (C b + C c * X) * cubicNewtonSum a b c d (n + 1) +
        C d * X * cubicNewtonSum a b c d n := by
  rw [cubicNewtonSum]

/-- The three-term cosine recurrence. -/
private lemma cos_succ_succ (m θ : ℝ) :
    cos ((m + 2) * θ) = 2 * cos θ * cos ((m + 1) * θ) - cos (m * θ) := by
  rw [show (m + 2) * θ = (m + 1) * θ + θ by ring, show m * θ = (m + 1) * θ - θ by ring,
    cos_add, cos_sub]
  ring

/-- **Cosine trace formula** (issue #2314, (5)).  If `ρ`, `q`, `θ` satisfy the three real
characteristic identities at `y = ξ`, then the normalized Newton sums evaluate as
`Cnorm_n(ξ) = ρ ^ n (2 cos (n θ) + (-q) ^ n)`; the characteristic roots are `-q ρ` and
`ρ e^{± i θ}`.
-/
theorem eval_cubicNewtonSum_phase {β l ξ ρ q θ : ℝ}
    (h1 : ρ * (2 * cos θ - q) = 1) (h2 : ρ ^ 2 * (2 * q * cos θ - 1) = β + ξ)
    (h3 : -q * ρ ^ 3 = l * ξ) (n : ℕ) :
    (cubicNewtonSum 1 β 1 l n).eval ξ = ρ ^ n * (2 * cos (n * θ) + (-q) ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [cubicNewtonSum]
    | 1 =>
      simp only [cubicNewtonSum, eval_C]
      norm_num
      linear_combination -h1
    | 2 =>
      simp only [cubicNewtonSum, eval_add, eval_C, eval_mul, eval_X]
      push_cast
      rw [cos_two_mul]
      linear_combination (-(ρ * (2 * cos θ - q) + 1)) * h1 - 2 * h2
    | n + 3 =>
      have e0 := ih n (by lia)
      have e1 := ih (n + 1) (by lia)
      have e2 := ih (n + 2) (by lia)
      have c2' := cos_succ_succ (n : ℝ) θ
      have c3' := cos_succ_succ ((n : ℝ) + 1) θ
      rw [show (n : ℝ) + 1 + 2 = n + 3 by ring, show (n : ℝ) + 1 + 1 = n + 2 by ring] at c3'
      rw [cubicNewtonSum_succ_succ_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X, one_mul]
      rw [e0, e1, e2]
      push_cast
      linear_combination
        (-ρ ^ (n + 2) * (2 * cos ((n + 2) * θ) + (-q) ^ (n + 2))) * h1 +
        (-ρ ^ (n + 1) * (2 * cos ((n + 1) * θ) + (-q) ^ (n + 1))) * h2 +
        (-ρ ^ n * (2 * cos (n * θ) + (-q) ^ n)) * h3 +
        (-2 * ρ ^ (n + 3)) * c3' + (-2 * q * ρ ^ (n + 3)) * c2'


/-! ### Finite-node certificates -/

/-- A degree bound and strict sign changes count all roots, including multiplicities.
Promoted from the downstream `ProofsOeisStretch/A060923.lean` (issue #2310). -/
theorem finite_node_roots {p : ℝ[X]} {d : ℕ}
    (hdeg : p.natDegree ≤ d) (x : Fin (d + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin d, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    (hp : p ≠ 0) :
    p.natDegree = d ∧ p.Splits ∧ HasSimpleRoots p ∧
      (∀ i : Fin d, ∃ r, p.IsRoot r ∧ x i.castSucc < r ∧ r < x i.succ) ∧
      ∀ r, p.IsRoot r → ∃ i : Fin d, x i.castSucc < r ∧ r < x i.succ := by
  obtain ⟨⟨hd, hs, hn, _⟩, r, _, hr, hcover⟩ :=
    Polynomial.splits_nodup_ordered_roots_of_strict_sign_changes hp hdeg x hx hsign
  refine ⟨hd, hs, HasSimpleRoots.of_roots_nodup hp hn, ?_, ?_⟩
  · intro i
    exact ⟨r i, (hr i).2.2, (hr i).1, (hr i).2.1⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := hcover a ((mem_roots hp).mpr ha)
    exact ⟨i, (hr i).1, (hr i).2.1⟩

private lemma alternating_mul_neg {a b : ℝ} {j : ℕ}
    (ha : 0 < (-1 : ℝ) ^ j * a) (hb : 0 < (-1 : ℝ) ^ (j + 1) * b) :
    a * b < 0 := by
  rcases neg_one_pow_eq_or ℝ j with h | h <;>
    simp only [pow_succ, h] at ha hb <;> nlinarith

/-- **Finite-node criterion** (issue #2310).  Uniform cosine nodes `θ_j = j π / (n + 1)`
tolerate an error smaller than twice the node cosine.  The evaluation points may increase or
decrease; every root lies between adjacent points.  Promoted from the downstream
`ProofsOeisStretch/A060923.lean`. -/
theorem cosine_finite_node_roots {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : p.natDegree ≤ n / 2) (x a e : Fin (n / 2 + 1) → ℝ)
    (hx : StrictMono x ∨ StrictAnti x) (ha : ∀ j, 0 < a j)
    (hmodel : ∀ j, p.eval (x j) =
      a j * (2 * cos ((n : ℝ) * ((j : ℝ) * Real.pi / (n + 1 : ℕ))) + e j))
    (herr : ∀ j, |e j| < 2 * cos ((j : ℝ) * Real.pi / (n + 1 : ℕ))) :
    p.natDegree = n / 2 ∧ p.Splits ∧ HasSimpleRoots p ∧
      (∀ i : Fin (n / 2), ∃ r, p.IsRoot r ∧
        min (x i.castSucc) (x i.succ) < r ∧ r < max (x i.castSucc) (x i.succ)) ∧
      ∀ r, p.IsRoot r → ∃ i : Fin (n / 2),
        min (x i.castSucc) (x i.succ) < r ∧
          r < max (x i.castSucc) (x i.succ) := by
  have hpos (j : Fin (n / 2 + 1)) : 0 < (-1 : ℝ) ^ j.val * p.eval (x j) := by
    let theta := (j : ℝ) * Real.pi / (n + 1 : ℕ)
    have hc : cos ((n : ℝ) * theta) = (-1 : ℝ) ^ j.val * cos theta := by
      rw [show (n : ℝ) * theta = (j : ℝ) * Real.pi - theta by
        dsimp [theta]
        field_simp
        push_cast
        ring, Real.cos_nat_mul_pi_sub]
    rw [hmodel j]
    change 0 < (-1 : ℝ) ^ j.val * (a j * (2 * cos ((n : ℝ) * theta) + e j))
    rw [hc]
    have he := abs_lt.mp (herr j)
    rcases neg_one_pow_eq_or ℝ j.val with h | h <;> rw [h] <;>
      nlinarith [ha j, mul_pos (ha j) (by linarith : 0 < 2 * cos theta + e j),
        mul_pos (ha j) (by linarith : 0 < 2 * cos theta - e j)]
  have hp : p ≠ 0 := by
    intro h
    simpa [h] using hpos 0
  rcases hx with hx | hx
  · have hs (i : Fin (n / 2)) := alternating_mul_neg (hpos i.castSucc) (hpos i.succ)
    obtain ⟨hd, hsplit, hsimple, hcell, hloc⟩ := finite_node_roots hdeg x hx hs hp
    refine ⟨hd, hsplit, hsimple, ?_, fun r hr => ?_⟩
    · intro i
      obtain ⟨r, hr, hi, hj⟩ := hcell i
      exact ⟨r, hr, (min_le_left _ _).trans_lt hi, hj.trans_le (le_max_right _ _)⟩
    · obtain ⟨i, hi, hj⟩ := hloc r hr
      exact ⟨i, (min_le_left _ _).trans_lt hi, hj.trans_le (le_max_right _ _)⟩
  · let y : Fin (n / 2 + 1) → ℝ := fun j => x j.rev
    have hy : StrictMono y := hx.comp Fin.rev_strictAnti
    have hs (i : Fin (n / 2)) : p.eval (y i.castSucc) * p.eval (y i.succ) < 0 := by
      have h₁ := hpos i.succ.rev
      have h₂ := hpos i.castSucc.rev
      have he : (i.castSucc.rev : ℕ) = (i.succ.rev : ℕ) + 1 := by
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        have := i.isLt
        lia
      rw [he] at h₂
      simpa [y, mul_comm] using alternating_mul_neg h₁ h₂
    obtain ⟨hd, hsplit, hsimple, hcell, hloc⟩ := finite_node_roots hdeg y hy hs hp
    refine ⟨hd, hsplit, hsimple, ?_, fun r hr => ?_⟩
    · intro i
      obtain ⟨r, hr, hi, hj⟩ := hcell i.rev
      have he₁ : i.rev.castSucc.rev = i.succ := by ext; simp; lia
      have he₂ : i.rev.succ.rev = i.castSucc := by ext; simp; lia
      exact ⟨r, hr, (min_le_right _ _).trans_lt (by simpa only [y, he₁] using hi),
        lt_of_lt_of_le (by simpa only [y, he₂] using hj) (le_max_left _ _)⟩
    · obtain ⟨i, hi, hj⟩ := hloc r hr
      refine ⟨i.rev, ?_, ?_⟩
      · have he : i.castSucc.rev = i.rev.succ := by ext; simp; lia
        exact (min_le_right _ _).trans_lt (by simpa only [y, he] using hi)
      · have he : i.succ.rev = i.rev.castSucc := by ext; simp
        exact lt_of_lt_of_le (by simpa only [y, he] using hj) (le_max_left _ _)

/-! ### The characteristic phase equation -/

/-- The phase equation for the real characteristic root `-u` at cosine `c`. -/
private def PhaseEq (β l c u : ℝ) : Prop :=
  (1 + u) ^ 2 * (l - u) = 4 * l * c ^ 2 * (u ^ 2 + u - β)

private lemma exists_phaseEq {β l c : ℝ} (hβ : 0 ≤ β) (hl : 0 < l) (hc : 0 < c) :
    ∃ u, 0 < u ∧ PhaseEq β l c u := by
  set F : ℝ → ℝ := fun u => (1 + u) ^ 2 * (l - u) - 4 * l * c ^ 2 * (u ^ 2 + u - β) with hF
  have hcont (a b : ℝ) : ContinuousOn F (Icc a b) := by
    rw [hF]; fun_prop
  have hlc : 0 < l * c ^ 2 := by positivity
  rcases lt_trichotomy (l ^ 2 + l - β) 0 with hN | hN | hN
  · have hlb : l < 1 + β := by nlinarith
    have hFl : 0 < F l := by simp only [hF]; nlinarith
    have hFb : F (1 + β) < 0 := by
      simp only [hF]
      nlinarith [mul_pos hlc (by positivity : (0 : ℝ) < (1 + β) ^ 2 + 1),
        mul_pos (by positivity : (0 : ℝ) < (1 + (1 + β)) ^ 2) (by linarith : 0 < 1 + β - l)]
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Ioo' hlb.le (hcont _ _) ⟨hFb, hFl⟩
    exact ⟨u, hl.trans hu.1, by simp only [hF] at hFu; unfold PhaseEq; linarith⟩
  · exact ⟨l, hl, by unfold PhaseEq; nlinarith⟩
  · have hF0 : 0 < F 0 := by simp only [hF]; nlinarith
    have hFl : F l < 0 := by simp only [hF]; nlinarith
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Ioo' hl.le (hcont _ _) ⟨hFl, hF0⟩
    exact ⟨u, hu.1, by simp only [hF] at hFu; unfold PhaseEq; linarith⟩

private lemma phaseEq_lt_of_pos {β l c u : ℝ} (hl : 0 < l) (hc : 0 < c) (hu : 0 < u)
    (hE : PhaseEq β l c u) (hN : 0 < l ^ 2 + l - β) : u < l ∧ 0 < u ^ 2 + u - β := by
  unfold PhaseEq at hE
  have hlc : 0 < 4 * l * c ^ 2 := by positivity
  have hul : u < l := by
    by_contra h
    push Not at h
    have h1 : (1 + u) ^ 2 * (l - u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : 0 < u ^ 2 + u - β := by nlinarith
    nlinarith [mul_pos hlc h2]
  refine ⟨hul, ?_⟩
  by_contra h
  push Not at h
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (1 + u) ^ 2) (by linarith : 0 < l - u),
    mul_nonpos_of_nonneg_of_nonpos hlc.le h]

private lemma phaseEq_gt_of_neg {β l c u : ℝ} (hl : 0 < l) (hc : 0 < c) (hu : 0 < u)
    (hE : PhaseEq β l c u) (hN : l ^ 2 + l - β < 0) : l < u ∧ u ^ 2 + u - β < 0 := by
  unfold PhaseEq at hE
  have hlc : 0 < 4 * l * c ^ 2 := by positivity
  have hul : l < u := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ (1 + u) ^ 2 * (l - u) := mul_nonneg (by positivity) (by linarith)
    have h2 : u ^ 2 + u - β < 0 := by nlinarith
    nlinarith [mul_neg_of_pos_of_neg hlc h2]
  refine ⟨hul, ?_⟩
  by_contra h
  push Not at h
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (1 + u) ^ 2) (by linarith : 0 < u - l),
    mul_nonneg hlc.le h]

private lemma phaseEq_eq_of_zero {β l c u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hE : PhaseEq β l c u) (hN : l ^ 2 + l - β = 0) : u = l := by
  unfold PhaseEq at hE
  have hβ : β = l ^ 2 + l := by linarith
  subst hβ
  have hfac : (l - u) * ((1 + u) ^ 2 + 4 * l * c ^ 2 * (u + l + 1)) = 0 := by
    linear_combination hE
  have hpos : 0 < (1 + u) ^ 2 + 4 * l * c ^ 2 * (u + l + 1) := by positivity
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · linarith


/-- The phase point `ξ = -u (1 + u) ^ 2 / (4 l c ^ 2)`. -/
private def phasePoint (l c u : ℝ) : ℝ := -(u * (1 + u) ^ 2) / (4 * l * c ^ 2)

private lemma quad_cross (β u v : ℝ) :
    (u ^ 2 + u - β) * (1 + v) ^ 2 - (v ^ 2 + v - β) * (1 + u) ^ 2 =
      (u - v) * ((1 + u) * (1 + v) + β * (2 + u + v)) := by ring

/-- Below the factorization threshold, a smaller cosine has a larger phase root. -/
private lemma phase_root_lt_of_pos {β l c c' u u' : ℝ} (hβ : 0 ≤ β) (hl : 0 < l)
    (hc' : 0 < c') (hcc : c' < c) (hu : 0 < u) (hu' : 0 < u')
    (hE : PhaseEq β l c u) (hE' : PhaseEq β l c' u') (hul : u < l)
    (hN : 0 < u ^ 2 + u - β) (hN' : 0 < u' ^ 2 + u' - β) : u < u' := by
  by_contra h
  push Not at h
  have hA : (u' ^ 2 + u' - β) * (1 + u) ^ 2 ≤ (u ^ 2 + u - β) * (1 + u') ^ 2 := by
    have := quad_cross β u u'
    have : 0 ≤ (u - u') * ((1 + u) * (1 + u') + β * (2 + u + u')) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hB : (u' ^ 2 + u' - β) * (1 + u) ^ 2 * (l - u) ≤
      (u ^ 2 + u - β) * (1 + u') ^ 2 * (l - u') :=
    mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have hB' : 4 * l * c ^ 2 * ((u' ^ 2 + u' - β) * (u ^ 2 + u - β)) ≤
      4 * l * c' ^ 2 * ((u' ^ 2 + u' - β) * (u ^ 2 + u - β)) := by
    unfold PhaseEq at hE hE'
    linear_combination hB - (u' ^ 2 + u' - β) * hE + (u ^ 2 + u - β) * hE'
  have hc2 := le_of_mul_le_mul_right hB' (mul_pos hN' hN)
  have : c ^ 2 ≤ c' ^ 2 := le_of_mul_le_mul_left hc2 (by positivity)
  nlinarith

/-- Above the factorization threshold, a smaller cosine has a smaller phase root. -/
private lemma phase_root_lt_of_neg {β l c c' u u' : ℝ} (hβ : 0 ≤ β) (hl : 0 < l)
    (hc' : 0 < c') (hcc : c' < c) (hu : 0 < u) (hu' : 0 < u')
    (hE : PhaseEq β l c u) (hE' : PhaseEq β l c' u') (hul : l < u)
    (hN : u ^ 2 + u - β < 0) (hN' : u' ^ 2 + u' - β < 0) : u' < u := by
  by_contra h
  push Not at h
  have hA : -(u' ^ 2 + u' - β) * (1 + u) ^ 2 ≤ -(u ^ 2 + u - β) * (1 + u') ^ 2 := by
    have := quad_cross β u' u
    have : 0 ≤ (u' - u) * ((1 + u') * (1 + u) + β * (2 + u' + u)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hB : -(u' ^ 2 + u' - β) * (1 + u) ^ 2 * (u - l) ≤
      -(u ^ 2 + u - β) * (1 + u') ^ 2 * (u' - l) :=
    mul_le_mul hA (by linarith) (by linarith) (mul_nonneg (by linarith) (by positivity))
  have hB' : 4 * l * c ^ 2 * ((u' ^ 2 + u' - β) * (u ^ 2 + u - β)) ≤
      4 * l * c' ^ 2 * ((u' ^ 2 + u' - β) * (u ^ 2 + u - β)) := by
    unfold PhaseEq at hE hE'
    linear_combination hB - (u' ^ 2 + u' - β) * hE + (u ^ 2 + u - β) * hE'
  have hc2 := le_of_mul_le_mul_right hB' (mul_pos_of_neg_of_neg hN' hN)
  have : c ^ 2 ≤ c' ^ 2 := le_of_mul_le_mul_left hc2 (by positivity)
  nlinarith

/-- The sign of the divided difference of `u ↦ u (u ^ 2 + u - β) / (l - u)` above the
threshold. -/
private lemma phase_divided_difference_neg {β l u u' : ℝ} (hl : 0 < l) (hul' : l < u')
    (huu : u' < u) (hβ : u ^ 2 + u < β) :
    l * (u' ^ 2 + u' * u + u ^ 2 + u' + u - β) - u' * u * (u' + u + 1) < 0 := by
  have hu' : 0 < u' := hl.trans hul'
  have hQ : 0 < u' ^ 2 + u ^ 2 + (u' + u) / 2 := by nlinarith
  have h1 : u' ^ 2 + u' * u + u ^ 2 + u' + u - β < u' ^ 2 + u ^ 2 + (u' + u) / 2 := by
    nlinarith
  have h2 : l * (u' ^ 2 + u ^ 2 + (u' + u) / 2) < u' * (u' ^ 2 + u ^ 2 + (u' + u) / 2) :=
    mul_lt_mul_of_pos_right hul' hQ
  have h3 : u' * (u' ^ 2 + u ^ 2 + (u' + u) / 2) ≤ u' * u * (u' + u + 1) := by
    nlinarith [mul_pos hu' hu']
  nlinarith [mul_lt_mul_of_pos_left h1 hl]

private lemma phasePoint_eq {β l c u : ℝ} (hl : 0 < l) (hc : 0 < c) (hlu : u - l ≠ 0)
    (hE : PhaseEq β l c u) :
    phasePoint l c u = u * (u ^ 2 + u - β) / (u - l) := by
  unfold phasePoint
  unfold PhaseEq at hE
  rw [div_eq_div_iff (by positivity) hlu]
  linear_combination u * hE

/-- The phase points decrease when the cosine decreases. -/
private lemma phasePoint_lt {β l c c' u u' : ℝ} (hβ : 0 ≤ β) (hl : 0 < l) (hc' : 0 < c')
    (hcc : c' < c) (hu : 0 < u) (hu' : 0 < u') (hE : PhaseEq β l c u)
    (hE' : PhaseEq β l c' u') :
    phasePoint l c' u' < phasePoint l c u := by
  have hc : 0 < c := hc'.trans hcc
  have hc2 : c' ^ 2 < c ^ 2 := by nlinarith
  rcases lt_trichotomy (l ^ 2 + l - β) 0 with hN | hN | hN
  · obtain ⟨hul, hNu⟩ := phaseEq_gt_of_neg hl hc hu hE hN
    obtain ⟨hul', hNu'⟩ := phaseEq_gt_of_neg hl hc' hu' hE' hN
    have hord := phase_root_lt_of_neg hβ hl hc' hcc hu hu' hE hE' hul hNu hNu'
    have hP := phase_divided_difference_neg (β := β) hl hul' hord (by linarith)
    rw [phasePoint_eq hl hc (by linarith) hE, phasePoint_eq hl hc' (by linarith) hE',
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (by linarith : 0 < u - u') (by linarith : 0 < -(l * (u' ^ 2 + u' * u +
        u ^ 2 + u' + u - β) - u' * u * (u' + u + 1)))]
  · have h1 := phaseEq_eq_of_zero hl hu hE hN
    have h2 := phaseEq_eq_of_zero hl hu' hE' hN
    rw [h1, h2]
    unfold phasePoint
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < l * (1 + l) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hc2 (mul_pos this (by positivity : (0 : ℝ) < 4 * l))]
  · obtain ⟨hul, hNu⟩ := phaseEq_lt_of_pos hl hc hu hE hN
    obtain ⟨hul', hNu'⟩ := phaseEq_lt_of_pos hl hc' hu' hE' hN
    have hord := phase_root_lt_of_pos hβ hl hc' hcc hu hu' hE hE' hul hNu hNu'
    have hm : u * (1 + u) ^ 2 < u' * (1 + u') ^ 2 := by
      have : (1 + u) ^ 2 < (1 + u') ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left this hu]
    unfold phasePoint
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul hm hc2.le (by positivity) (by positivity), mul_pos hl hu]


private lemma phase_cubic_identity (β l u : ℝ) :
    4 * (u ^ 3 + l * u - l * β) =
      (4 * l * (u ^ 2 + u - β) - (1 + u) ^ 2 * (l - u)) + (u - 1) * (3 * u + 1) * (u - l) := by
  ring

/-- The parameter condition `β l ≤ l + 1` gives `q = 2 c u / (1 + u) ≤ 1` at every phase. -/
private lemma phase_q_le_one {β l c u : ℝ} (hl : 0 < l) (hcond : β * l ≤ l + 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hu : 0 < u) (hE : PhaseEq β l c u) :
    2 * c * u ≤ 1 + u := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hid := phase_cubic_identity β l u
  suffices hsq : 4 * c ^ 2 * u ^ 2 ≤ (1 + u) ^ 2 by nlinarith
  rcases lt_trichotomy (l ^ 2 + l - β) 0 with hN | hN | hN
  · obtain ⟨hul, hNu⟩ := phaseEq_gt_of_neg hl hc hu hE hN
    unfold PhaseEq at hE
    have hR : 4 * l * (u ^ 2 + u - β) ≤ (1 + u) ^ 2 * (l - u) := by
      rw [hE]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 4 * l) hNu.le]
    have hu1 : u ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos (by linarith : (0 : ℝ) < u - 1) (by positivity : (0 : ℝ) < u ^ 2 + u + 1),
        mul_pos (by linarith : (0 : ℝ) < u - 1) (mul_pos hl (by linarith : (0 : ℝ) < u + 3))]
    have hnum : u ^ 3 + l * u - l * β ≤ 0 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (by positivity :
        (0 : ℝ) ≤ 3 * u + 1)) (by linarith : (0 : ℝ) ≤ u - l)]
    have hlN : l * (u ^ 2 + u - β) < 0 := mul_neg_of_pos_of_neg hl hNu
    have key : (1 + u) ^ 2 * (l * (u ^ 2 + u - β)) ≤ 4 * c ^ 2 * u ^ 2 * (l * (u ^ 2 + u - β)) := by
      have : 4 * c ^ 2 * u ^ 2 * (l * (u ^ 2 + u - β)) = u ^ 2 * ((1 + u) ^ 2 * (l - u)) := by
        rw [hE]; ring
      rw [this]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2) (by linarith :
        (0 : ℝ) ≤ -(u ^ 3 + l * u - l * β))]
    nlinarith
  · have h1 := phaseEq_eq_of_zero hl hu hE hN
    subst h1
    have hl1 : u ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < u - 1) (by positivity :
        (0 : ℝ) < (u + 1) ^ 2)) hl]
    nlinarith
  · obtain ⟨hul, hNu⟩ := phaseEq_lt_of_pos hl hc hu hE hN
    unfold PhaseEq at hE
    have hR : (1 + u) ^ 2 * (l - u) ≤ 4 * l * (u ^ 2 + u - β) := by
      rw [hE]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * l) hNu.le]
    have hnum : 0 ≤ u ^ 3 + l * u - l * β := by
      rcases le_or_gt u 1 with hu1 | hu1
      · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (by positivity :
          (0 : ℝ) ≤ 3 * u + 1)) (by linarith : (0 : ℝ) ≤ l - u)]
      · nlinarith [mul_pos (by linarith : (0 : ℝ) < u - 1) (by positivity :
          (0 : ℝ) < u ^ 2 + u + 1)]
    have hlN : 0 < l * (u ^ 2 + u - β) := mul_pos hl hNu
    have key : 4 * c ^ 2 * u ^ 2 * (l * (u ^ 2 + u - β)) ≤ (1 + u) ^ 2 * (l * (u ^ 2 + u - β)) := by
      have : 4 * c ^ 2 * u ^ 2 * (l * (u ^ 2 + u - β)) = u ^ 2 * ((1 + u) ^ 2 * (l - u)) := by
        rw [hE]; ring
      rw [this]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2) hnum]
    exact le_of_mul_le_mul_right key hlN

/-- At a phase root, the characteristic data satisfy the three real identities, hence the
cosine trace formula. -/
private lemma eval_cubicNewtonSum_phasePoint {β l c θ u : ℝ} (hl : 0 < l) (hc : c = cos θ)
    (hc0 : 0 < c) (hu : 0 < u) (hE : PhaseEq β l c u) (n : ℕ) :
    (cubicNewtonSum 1 β 1 l n).eval (phasePoint l c u) =
      ((1 + u) / (2 * c)) ^ n * (2 * cos (n * θ) + (-(2 * c * u / (1 + u))) ^ n) := by
  unfold PhaseEq at hE
  have hu1 : (1 + u) ≠ 0 := by positivity
  subst hc
  have hc' := hc0.ne'
  have hl' := hl.ne'
  apply eval_cubicNewtonSum_phase <;> first | (unfold phasePoint; field_simp) | field_simp
  · ring
  · linear_combination (-4) * hE
  · ring


/-! ### Degree and coefficients -/

/-- The Newton sums have degree at most `⌊n / 2⌋`. -/
theorem cubicNewtonSum_natDegree_le (a b c d : ℝ) (n : ℕ) :
    (cubicNewtonSum a b c d n).natDegree ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [cubicNewtonSum]
    | 1 => simp [cubicNewtonSum]
    | 2 =>
      rw [cubicNewtonSum]
      exact natDegree_add_le_of_degree_le (by rw [natDegree_C]; lia)
        ((natDegree_C_mul_le _ _).trans (by simp))
    | n + 3 =>
      rw [cubicNewtonSum_succ_succ_succ]
      have hlin : (C b + C c * X).natDegree ≤ 1 := by compute_degree
      have hlin' : (C d * X).natDegree ≤ 1 := by compute_degree
      refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
      · exact (natDegree_C_mul_le _ _).trans ((ih (n + 2) (by lia)).trans (by lia))
      · exact natDegree_mul_le.trans (by have := ih (n + 1) (by lia); lia)
      · exact natDegree_mul_le.trans (by have := ih n (by lia); lia)

/-- Nonnegative parameters give Newton sums with nonnegative coefficients. -/
theorem cubicNewtonSum_hasNonnegCoeffs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (n : ℕ) : HasNonnegCoeffs (cubicNewtonSum a b c d n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [cubicNewtonSum, show (3 : ℝ[X]) = C 3 from (map_ofNat C 3).symm]
      exact hasNonnegCoeffs_C (by norm_num)
    | 1 => exact hasNonnegCoeffs_C ha
    | 2 =>
      exact (hasNonnegCoeffs_C (by positivity)).add
        ((hasNonnegCoeffs_C (by positivity)).mul hasNonnegCoeffs_X)
    | n + 3 =>
      rw [cubicNewtonSum_succ_succ_succ]
      exact (((hasNonnegCoeffs_C ha).mul (ih _ (by lia))).add
        (((hasNonnegCoeffs_C hb).add ((hasNonnegCoeffs_C hc).mul hasNonnegCoeffs_X)).mul
          (ih _ (by lia)))).add
        (((hasNonnegCoeffs_C hd).mul hasNonnegCoeffs_X).mul (ih _ (by lia)))

/-! ### The normalized theorem -/

/-- **Normalized cubic Newton sums** (issue #2314, (2)).  If `β ≥ 0`, `λ = l > 0` and
`β λ ≤ λ + 1`, then the Newton sums of `1 - z - (β + y) z ^ 2 - λ y z ^ 3` have degree
`⌊n / 2⌋` and simple negative real roots.  This covers both phase branches and the
factorization case `β = λ ^ 2 + λ`, including the equality boundary. -/
theorem cubicNewtonSum_normalized_roots {β l : ℝ} (hβ : 0 ≤ β) (hl : 0 < l)
    (hcond : β * l ≤ l + 1) (n : ℕ) :
    (cubicNewtonSum 1 β 1 l n).natDegree = n / 2 ∧
      IsRealRootedIn (Iio 0) (cubicNewtonSum 1 β 1 l n) ∧
        HasSimpleRoots (cubicNewtonSum 1 β 1 l n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h3 : (cubicNewtonSum 1 β 1 l 0) = C 3 := by
      rw [cubicNewtonSum]; exact (map_ofNat C 3).symm
    rw [h3]
    exact ⟨by simp, IsRealRootedIn.C (by norm_num),
      hasSimpleRoots_of_natDegree_le_one (by simp) (by simp)⟩
  set θ : Fin (n / 2 + 1) → ℝ := fun j => (j : ℝ) * π / (n + 1 : ℕ) with hθ
  have hθmem (j : Fin (n / 2 + 1)) : θ j ∈ Ico 0 (π / 2) := by
    have hj : 2 * (j : ℕ) < n + 1 := by have := j.isLt; lia
    have hj' : 2 * (j : ℝ) < n + 1 := by exact_mod_cast hj
    refine ⟨by positivity, ?_⟩
    simp only [hθ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    nlinarith [pi_pos]
  have hcpos (j : Fin (n / 2 + 1)) : 0 < cos (θ j) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(hθmem j).1, pi_pos], (hθmem j).2⟩
  have hex (j : Fin (n / 2 + 1)) : ∃ u, 0 < u ∧ PhaseEq β l (cos (θ j)) u :=
    exists_phaseEq hβ hl (hcpos j)
  choose u hu hE using hex
  set x : Fin (n / 2 + 1) → ℝ := fun j => phasePoint l (cos (θ j)) (u j) with hx
  have hxneg (j : Fin (n / 2 + 1)) : x j < 0 := by
    simp only [hx, phasePoint]
    have := hcpos j
    have := hu j
    have : 0 < u j * (1 + u j) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hanti : StrictAnti x := by
    intro i j hij
    have hθij : θ i < θ j := by
      simp only [hθ]
      apply div_lt_div_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) pi_pos
    have hcos : cos (θ j) < cos (θ i) :=
      strictAntiOn_cos ⟨(hθmem i).1, by linarith [(hθmem i).2, pi_pos]⟩
        ⟨(hθmem j).1, by linarith [(hθmem j).2, pi_pos]⟩ hθij
    exact phasePoint_lt hβ hl (hcpos j) hcos (hu i) (hu j) (hE i) (hE j)
  obtain ⟨hdeg, hsplit, hsimple, -, hloc⟩ := cosine_finite_node_roots hn
    (cubicNewtonSum_natDegree_le 1 β 1 l n) x
    (fun j => ((1 + u j) / (2 * cos (θ j))) ^ n)
    (fun j => (-(2 * cos (θ j) * u j / (1 + u j))) ^ n) (Or.inr hanti)
    (fun j => by have := hcpos j; have := hu j; positivity)
    (fun j => by
      rw [eval_cubicNewtonSum_phasePoint hl rfl (hcpos j) (hu j) (hE j) n])
    (fun j => by
      have hc := hcpos j
      have huj := hu j
      have hq : 0 < 2 * cos (θ j) * u j / (1 + u j) := by positivity
      have hq1 : 2 * cos (θ j) * u j / (1 + u j) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact phase_q_le_one hl hcond hc (cos_le_one _) huj (hE j)
      have hq2 : 2 * cos (θ j) * u j / (1 + u j) < 2 * cos (θ j) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      rw [abs_pow, abs_neg, abs_of_pos hq]
      exact (pow_le_of_le_one hq.le hq1 hn.ne').trans_lt hq2)
  refine ⟨hdeg, ⟨hsimple.ne_zero, hsplit, fun r hr => ?_⟩, hsimple⟩
  obtain ⟨i, -, hi⟩ := hloc r (isRoot_of_mem_roots hr)
  exact hi.trans (max_lt (hxneg _) (hxneg _))


/-! ### Normalization -/

/-- Evaluation form of the normalization `C_n(x) = a ^ n Cnorm_n(c x / a ^ 2)`. -/
theorem eval_cubicNewtonSum_normalize {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (x : ℝ) (n : ℕ) :
    (cubicNewtonSum a b c d n).eval x =
      a ^ n * (cubicNewtonSum 1 (b / a ^ 2) 1 (d / (a * c)) n).eval (c * x / a ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [cubicNewtonSum]
    | 1 => simp [cubicNewtonSum]
    | 2 =>
      simp only [cubicNewtonSum, eval_add, eval_C, eval_mul, eval_X]
      field_simp
    | n + 3 =>
      rw [cubicNewtonSum_succ_succ_succ, cubicNewtonSum_succ_succ_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [ih n (by lia), ih (n + 1) (by lia), ih (n + 2) (by lia)]
      field_simp
      ring

/-- **Parameter normalization** (issue #2314): `C_n(x) = a ^ n Cnorm_n(c x / a ^ 2)`, where `Cnorm`
uses the parameters `β = b / a ^ 2` and `λ = d / (a c)`. -/
theorem cubicNewtonSum_normalize {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    cubicNewtonSum a b c d n = C (a ^ n) *
      (cubicNewtonSum 1 (b / a ^ 2) 1 (d / (a * c)) n).comp (C (c / a ^ 2) * X) := by
  refine Polynomial.funext fun x => ?_
  rw [eval_cubicNewtonSum_normalize ha hc]
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  ring_nf

/-- **Cubic Newton sums** (issue #2314, main theorem).  If `a > 0`, `b ≥ 0`, `c, d > 0` and
`b d ≤ a ^ 2 d + a ^ 3 c`, then the Newton sums `C_n` of
`D(x, t) = 1 - a t - (b + c x) t ^ 2 - d x t ^ 3` have degree `⌊n / 2⌋`, nonnegative
coefficients, and simple negative real roots.  Constants are included. -/
theorem cubicNewtonSum_roots {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hcond : b * d ≤ a ^ 2 * d + a ^ 3 * c) (n : ℕ) :
    (cubicNewtonSum a b c d n).natDegree = n / 2 ∧
      IsRealRootedIn (Iio 0) (cubicNewtonSum a b c d n) ∧
        HasSimpleRoots (cubicNewtonSum a b c d n) ∧
          HasNonnegCoeffs (cubicNewtonSum a b c d n) := by
  have hcond' : b / a ^ 2 * (d / (a * c)) ≤ d / (a * c) + 1 := by
    rw [div_mul_div_comm, div_add_one (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hcond (by positivity : (0 : ℝ) ≤ a * c)]
  obtain ⟨hdeg, hroot, hsimple⟩ := cubicNewtonSum_normalized_roots (n := n)
    (by positivity : 0 ≤ b / a ^ 2) (by positivity : 0 < d / (a * c)) hcond'
  set m : ℝ := c / a ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hlin : C m * X = C m * X + C 0 := by simp
  have hk : a ^ n ≠ 0 := by positivity
  have hnn := cubicNewtonSum_hasNonnegCoeffs ha.le hb hc.le hd.le n
  rw [cubicNewtonSum_normalize ha.ne' hc.ne', hlin] at hnn ⊢
  refine ⟨?_, ?_, ?_, hnn⟩
  · rw [natDegree_C_mul hk, natDegree_comp, natDegree_linear hm0.ne', mul_one, hdeg]
  · refine IsRealRootedIn.C_mul hk ((hroot.comp_C_mul_X_add_C 0 hm0.ne').mono fun x hx => ?_)
    simp only [mem_preimage, mem_Iio, add_zero] at hx ⊢
    nlinarith
  · exact (hsimple.comp_C_mul_X_add_C hm0.ne').C_mul hk

end RealRooted
