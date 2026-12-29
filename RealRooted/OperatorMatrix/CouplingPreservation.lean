module

public import RealRooted.OperatorMatrix.CouplingOperators
import RealRooted.OperatorMatrix.CommonInput
import RealRooted.OperatorMatrix.Directed
import RealRooted.LiuWang.Criterion
import RealRooted.MaWang.Weak.DerivativeSign
import RealRooted.PFPolynomial.Closure

/-!
# Exact coupling thresholds: the operator-preservation equivalence

For nonnegative diagonal parameters `T_i = a_i I + b_i theta + X (c_i I + e_i (N I - theta))`
and nonnegative couplings `u, v`, consider the block `[[T₂, v I], [u X, T₁]]` acting on ordered
PF pairs `(g, f)` of degree at most `N`, with outputs `(T₂ g + v f, u X g + T₁ f)`.  We prove
that, for `N ≥ 3` and an active first diagonal (`b₁ + e₁ > 0`), bounded ordered-PF preservation
is equivalent to the square-root-free scalar `CouplingRayCriterion` of `CouplingThresholds`
(`preservesOrderedPFPairUpTo_coupling_iff`, matrix form
`preservesOrderedPFUpTo_couplingMatrix_iff_criterion`).  Zero inputs, repeated roots, zero
couplings and degree loss are included.  Sufficiency holds at every cap.

The proof uses the common-input reduction (`PreservesOrderedPFPairUpTo.iff_commonInput`).  The
column tests are automatic.  For the proportional test `(T₂ h + r v h, u X h + r T₁ h)` and the
successor test `(r T₂ h + v X h, r u X h + T₁ (X h))` we show:

* by the Liu--Wang criterion, the input `h` lies to the left of the second output (after
  cancelling `X` in the successor test, where the second output is a diagonal at cap `N - 1`);
* at every root `-t` of the second output, an exact identity expresses the first output as
  the lower ray quadratic `u t k₂ + S r + v k₁ r²`, respectively minus the upper ray quadratic,
  times the input divided by `k₁ = b₁ + e₁ t`;
* for simple strictly negative inputs and positive couplings, root signs give the directed
  order; the general case follows by a coefficientwise limit (`exists_simple_approx`).

Necessity uses degree-at-most-two witnesses placing a simple root of the second output at a
prescribed `-t`; the successor test needs such inputs below the cap, hence `N ≥ 3`.  As
regressions we recover the thresholds `uv ≥ N²/4` and `uv ≥ (N-1)²/4` of issue #2150.

Source: unpublished manuscript, `independent-coupled-operators.md`, Sections 7--10, at revision
`d86187d` of `real-zero-preservers`; RealRooted issue #2150.
-/

@[expose] public section

open Polynomial Filter Topology

noncomputable section

namespace RealRooted.OperatorMatrix

/-- Evaluation of a coupling diagonal in left normal form. -/
theorem CouplingDiagonal.eval_linearMap (p : CouplingDiagonal) (N : ℕ) (q : ℝ[X]) (x : ℝ) :
    (p.linearMap N q).eval x =
      (p.a + (p.c + N * p.e) * x) * q.eval x + x * (p.b - p.e * x) * q.derivative.eval x := by
  simp only [linearMap_apply, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_pow]
  ring

/-- A coupling diagonal commutes with scalar multiplication. -/
theorem CouplingDiagonal.linearMap_C_mul (p : CouplingDiagonal) (N : ℕ) (c : ℝ) (q : ℝ[X]) :
    p.linearMap N (C c * q) = C c * p.linearMap N q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-- The coefficient of a diagonal output at the input degree dominates the identity part. -/
private theorem coeff_linearMap_natDegree_ge {p : CouplingDiagonal} (hp : p.Nonneg) {M : ℕ}
    {q : ℝ[X]} (hq : HasNonnegCoeffs q) (hqM : q.natDegree ≤ M) :
    p.a * q.coeff q.natDegree ≤ (p.linearMap M q).coeff q.natDegree := by
  rcases hn : q.natDegree with _ | j
  · simp
  · rw [CouplingDiagonal.coeff_linearMap_succ]
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast (by lia : j ≤ M)
    have h1 : 0 ≤ p.b * ((j : ℝ) + 1) * q.coeff (j + 1) :=
      mul_nonneg (mul_nonneg hp.2.1 (by positivity)) (hq _)
    have h2 : 0 ≤ (p.c + p.e * ((M : ℝ) - j)) * q.coeff j :=
      mul_nonneg (add_nonneg hp.2.2.1 (mul_nonneg hp.2.2.2 (by linarith))) (hq _)
    nlinarith

/-- An active diagonal does not lower the degree of an input whose top two coefficients are
positive. -/
private theorem coeff_linearMap_natDegree_pos {p : CouplingDiagonal} (hp : p.Nonneg)
    (hact : 0 < p.b + p.e) {M : ℕ} {q : ℝ[X]} (hq : HasNonnegCoeffs q)
    (hqM : q.natDegree ≤ M) (hpos : 1 ≤ q.natDegree) (htop : 0 < q.leadingCoeff)
    (hnext : 0 < q.coeff (q.natDegree - 1)) :
    0 < (p.linearMap M q).coeff q.natDegree := by
  obtain ⟨j, hj⟩ : ∃ j, q.natDegree = j + 1 := ⟨q.natDegree - 1, by lia⟩
  rw [leadingCoeff, hj] at htop
  rw [hj, Nat.add_sub_cancel] at hnext
  rw [hj, CouplingDiagonal.coeff_linearMap_succ]
  have hjM : (j : ℝ) + 1 ≤ M := by exact_mod_cast (by lia : j + 1 ≤ M)
  rcases hp with ⟨ha, hb, hc, he⟩
  rcases (eq_or_lt_of_le hb) with hb0 | hbpos
  · have he0 : 0 < p.e := by linarith
    have : 0 < (p.c + p.e * ((M : ℝ) - j)) * q.coeff j :=
      mul_pos (by nlinarith) hnext
    nlinarith [mul_nonneg (add_nonneg ha (mul_nonneg hb (by positivity : (0 : ℝ) ≤ j + 1)))
      htop.le]
  · have : 0 < (p.a + p.b * ((j : ℝ) + 1)) * q.coeff (j + 1) :=
      mul_pos (by positivity) htop
    nlinarith [mul_nonneg (add_nonneg hc (mul_nonneg he (by linarith : (0 : ℝ) ≤ M - j)))
      (hq j)]

/-- A nonnegative polynomial of the form `a h + b h'` with `b ≤ 0` on the nonpositive axis
lies to the right of the PF input `h`. -/
private theorem strictInterl_of_derivative_form {h F a b : ℝ[X]} (hh : IsPFPolynomial h)
    (hh0 : h ≠ 0) (hF : F = a * h + b * h.derivative) (hFnn : HasNonnegCoeffs F) (hF0 : F ≠ 0)
    (hlo : h.natDegree ≤ F.natDegree) (hhi : F.natDegree ≤ h.natDegree + 1)
    (hb : ∀ r : ℝ, r ≤ 0 → b.eval r ≤ 0) : StrictInterl h F := by
  have hlead := hh.hasNonnegCoeffs.pos_leadingCoeff hh0
  rcases Nat.eq_zero_or_pos h.natDegree with hdeg | hdeg
  · exact StrictInterl.of_natDegree_eq_zero_left hh0 hdeg hF0 (by lia)
  have hder := interlaces_derivative_of_pos_natDegree hh0 hh.splits hlead hdeg
  subst hF
  exact LiuWang.strictInterl_mul_add_mul_of_eval_nonpos hder.toStrictInterl
    (hlead.derivative (by lia)) (hFnn.pos_leadingCoeff hF0) hlo hhi fun r hr =>
      hb r (hh.roots_nonpos r ((mem_roots hh0).mpr hr))

/-- If the derivative coefficient is nonzero at every root of a simple-rooted `h`, then
`a h + b h'` shares no root with `h`. -/
private theorem no_common_root_of_derivative_form {h F a b : ℝ[X]} (hsimple : HasSimpleRoots h)
    (hF : F = a * h + b * h.derivative) (hb : ∀ r : ℝ, h.IsRoot r → b.eval r ≠ 0) :
    ∀ r : ℝ, ¬ (h.IsRoot r ∧ F.IsRoot r) := by
  rintro r ⟨hr, hFr⟩
  have hd := hsimple.eval_derivative_ne_zero hr
  rw [hF, IsRoot.def, eval_add, eval_mul, eval_mul, hr.eq_zero, mul_zero, zero_add] at hFr
  exact mul_ne_zero (hb r hr) hd hFr

/-- The derivative coefficient of an active diagonal is negative on the negative axis. -/
private theorem derivativeCoeff_neg {p : CouplingDiagonal} (hp : p.Nonneg)
    (hact : 0 < p.b + p.e) {x : ℝ} (hx : x < 0) : x * (p.b - p.e * x) < 0 := by
  have : 0 < p.b - p.e * x := by
    rcases eq_or_lt_of_le hp.2.1 with hb | hb
    · have he : 0 < p.e := by linarith
      nlinarith
    · nlinarith [mul_nonneg hp.2.2.2 (le_of_lt (neg_pos.mpr hx))]
  nlinarith

/-- Every nonzero PF polynomial is a coefficientwise limit of PF polynomials of the same
degree with simple, strictly negative roots. -/
private theorem exists_simple_approx {h : ℝ[X]} (hh : IsPFPolynomial h) (hh0 : h ≠ 0) :
    ∃ g : ℕ → ℝ[X], (∀ k, IsPFPolynomial (g k) ∧ (g k).natDegree = h.natDegree ∧
      HasSimpleRoots (g k) ∧ ∀ r : ℝ, (g k).IsRoot r → r < 0) ∧
      ∀ i, Tendsto (fun k => (g k).coeff i) atTop (𝓝 (h.coeff i)) := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hroot (r : ℝ) : ¬ h.IsRoot r := by
        rw [eq_C_of_natDegree_eq_zero hn, IsRoot.def, eval_C]
        intro h0
        exact hh0 (by rw [eq_C_of_natDegree_eq_zero hn, h0, C_0])
      exact ⟨fun _ => h, fun _ => ⟨hh, hn, fun r hr => (hroot r hr).elim,
        fun r hr => (hroot r hr).elim⟩, fun i => tendsto_const_nhds⟩
    obtain ⟨u, q, hu, hfac, hq, hlt⟩ :=
      hh.exists_X_sub_C_factor_of_pos_natDegree (by lia)
    have hq0 : q ≠ 0 := by rintro rfl; exact hh0 (by rw [hfac, mul_zero])
    obtain ⟨g, hg, hgc⟩ := ih q.natDegree (by lia) hq hq0 rfl
    have hchoose (k : ℕ) : ∃ ρ : ℝ, -u < ρ ∧ ρ < -u + 1 / ((k : ℝ) + 1) ∧
        ¬ (g k).IsRoot (-ρ) := by
      obtain ⟨ρ, hρ, hρt⟩ := (Set.Ioo_infinite (a := -u) (b := -u + 1 / ((k : ℝ) + 1))
        (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith)).exists_notMem_finset (((g k).roots.map Neg.neg).toFinset)
      refine ⟨ρ, hρ.1, hρ.2, fun hr => hρt ?_⟩
      have hgk0 : g k ≠ 0 := (hg k).2.2.1.ne_zero
      exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
        ⟨-ρ, (mem_roots hgk0).mpr hr, neg_neg ρ⟩)
    choose ρ hρlo hρhi hρroot using hchoose
    have hρlim : Tendsto ρ atTop (𝓝 (-u)) := by
      have hup : Tendsto (fun k : ℕ => -u + 1 / ((k : ℝ) + 1)) atTop (𝓝 (-u)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (-u)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun k => (hρlo k).le) (fun k => (hρhi k).le)
    refine ⟨fun k => (X + C (ρ k)) * g k, fun k => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
    · exact (isPFPolynomial_X_add_C (by linarith [hρlo k])).mul (hg k).1
    · have hgk0 : g k ≠ 0 := (hg k).2.2.1.ne_zero
      rw [natDegree_mul (X_add_C_ne_zero _) hgk0, natDegree_X_add_C, (hg k).2.1, ← hn, hfac,
        natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C, add_comm]
    · intro r hr
      have hgk0 : g k ≠ 0 := (hg k).2.2.1.ne_zero
      have hprod0 : (X + C (ρ k)) * g k ≠ 0 := mul_ne_zero (X_add_C_ne_zero _) hgk0
      rw [rootMultiplicity_mul hprod0]
      have hXC : X + C (ρ k) = X - C (-ρ k) := by simp [sub_eq_add_neg]
      rw [hXC]
      by_cases hrρ : r = -ρ k
      · subst hrρ
        rw [rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero (hρroot k)]
      · have hgr : (g k).IsRoot r := by
          rw [IsRoot.def, eval_mul] at hr
          rcases mul_eq_zero.mp hr with h1 | h1
          · simp only [eval_add, eval_X, eval_C] at h1
            exact (hrρ (by linarith)).elim
          · exact h1
        rw [rootMultiplicity_eq_zero (fun h => hrρ (root_X_sub_C.mp h).symm), (hg k).2.2.1 r hgr]
    · intro r hr
      rw [IsRoot.def, eval_mul] at hr
      rcases mul_eq_zero.mp hr with h1 | h1
      · simp only [eval_add, eval_X, eval_C] at h1
        linarith [hρlo k]
      · exact (hg k).2.2.2 r h1
    · have hlim : h.coeff i = (X * q).coeff i + (-u) * q.coeff i := by
        rw [hfac, sub_eq_add_neg, ← C_neg, add_mul, coeff_add, coeff_C_mul]
      rw [hlim]
      simp only [add_mul, coeff_add, coeff_C_mul]
      rcases i with _ | i
      · simp only [coeff_X_mul_zero, zero_add]
        exact hρlim.mul (hgc 0)
      · simp only [coeff_X_mul]
        exact (hgc i).add (hρlim.mul (hgc (i + 1)))

/-- The diagonal seen by the successor test after cancelling the common factor `X`. -/
def CouplingDiagonal.successorShift (p : CouplingDiagonal) (s : ℝ) : CouplingDiagonal :=
  ⟨p.a + p.b + s, p.b, p.c, p.e⟩

/-- The successor-test output `r u X h + T₁ (X h)` is `X` times a shifted diagonal at the
lower cap `N - 1`. -/
theorem successor_output_eq (p : CouplingDiagonal) {N : ℕ} (hN : 1 ≤ N) (r u : ℝ)
    (h : ℝ[X]) :
    C r * (C u * X * h) + p.linearMap N (X * h) =
      X * (p.successorShift (r * u)).linearMap (N - 1) h := by
  simp only [CouplingDiagonal.linearMap_apply, CouplingDiagonal.successorShift, derivative_mul,
    derivative_X, one_mul, Nat.cast_sub hN, Nat.cast_one, map_add, map_mul, map_sub, map_one,
    map_natCast]
  ring

/-- Proportional-test identity: at a root of the second output, the first output has the
sign of the lower ray quadratic times the input. -/
private theorem testP_identity (N : ℕ) (p₁ p₂ : CouplingDiagonal) (u v lam : ℝ) (h : ℝ[X])
    (t : ℝ) :
    lam * p₁.derivativeWeight t * (p₂.linearMap N h + C lam * (C v * h)).eval (-t) -
      p₂.derivativeWeight t * (C u * X * h + C lam * p₁.linearMap N h).eval (-t) =
      (u * t * p₂.derivativeWeight t + couplingS N p₁ p₂ t * lam +
        v * p₁.derivativeWeight t * lam ^ 2) * h.eval (-t) := by
  simp only [eval_add, eval_mul, eval_C, eval_X, CouplingDiagonal.eval_linearMap, couplingS,
    CouplingDiagonal.derivativeWeight, CouplingDiagonal.diagonalEval]
  ring

/-- Successor-test identity: at a root of the shifted second output, the first output has the
opposite sign of the upper ray quadratic times the input. -/
private theorem testX_identity {N : ℕ} (hN : 1 ≤ N) (p₁ p₂ : CouplingDiagonal) (u v lam : ℝ)
    (h : ℝ[X]) (t : ℝ) :
    p₁.derivativeWeight t * (C lam * p₂.linearMap N h + C v * (X * h)).eval (-t) -
      lam * p₂.derivativeWeight t *
        ((p₁.successorShift (lam * u)).linearMap (N - 1) h).eval (-t) =
      -(lam ^ 2 * u * p₂.derivativeWeight t +
        lam * (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) +
        v * t * p₁.derivativeWeight t) * h.eval (-t) := by
  simp only [eval_add, eval_mul, eval_C, eval_X, CouplingDiagonal.eval_linearMap, couplingS,
    couplingJ, CouplingDiagonal.successorShift, CouplingDiagonal.derivativeWeight,
    CouplingDiagonal.diagonalEval, Nat.cast_sub hN, Nat.cast_one]
  ring

/-- The derivative coefficient `x (b - e x)` is nonpositive on the nonpositive axis. -/
private theorem derivativeCoeff_nonpos {p : CouplingDiagonal} (hp : p.Nonneg) {x : ℝ}
    (hx : x ≤ 0) : x * (p.b - p.e * x) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg hx (by nlinarith [hp.2.1, mul_nonneg hp.2.2.2 (neg_nonneg.mpr hx)])

/-- The proportional test for strictly positive couplings and a simple, strictly negative
input. -/
private theorem interl_testP_simple {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e) {u v lam : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlam : 0 < lam)
    (hcrit : ∀ t : ℝ, 0 < t → 0 ≤ u * t * p₂.derivativeWeight t +
      couplingS N p₁ p₂ t * lam + v * p₁.derivativeWeight t * lam ^ 2)
    {h : ℝ[X]} (hh : IsPFPolynomial h) (hhN : h.natDegree ≤ N) (hsimple : HasSimpleRoots h)
    (hneg : ∀ r : ℝ, h.IsRoot r → r < 0) :
    Interl (p₂.linearMap N h + C lam * (C v * h)) (C u * X * h + C lam * p₁.linearMap N h) := by
  have hh0 := hsimple.ne_zero
  have hlead : 0 < h.coeff h.natDegree := hh.hasNonnegCoeffs.pos_leadingCoeff hh0
  set G := p₂.linearMap N h + C lam * (C v * h) with hGdef
  set F := C u * X * h + C lam * p₁.linearMap N h with hFdef
  have hX : HasNonnegCoeffs (C u * X * h) := by
    rw [mul_assoc]
    exact hasNonnegCoeffs_C_mul hu.le hh.hasNonnegCoeffs.X_mul
  have hT₂ := p₂.hasNonnegCoeffs_linearMap hp₂ hh.hasNonnegCoeffs hhN
  have hT₁ := p₁.hasNonnegCoeffs_linearMap hp₁ hh.hasNonnegCoeffs hhN
  have hGnn : HasNonnegCoeffs G :=
    hT₂.add (hasNonnegCoeffs_C_mul hlam.le (hasNonnegCoeffs_C_mul hv.le hh.hasNonnegCoeffs))
  have hFnn : HasNonnegCoeffs F := hX.add (hasNonnegCoeffs_C_mul hlam.le hT₁)
  have hXdeg : (C u * X * h).natDegree ≤ h.natDegree + 1 := by
    rw [mul_assoc]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by simp [add_comm]))
  have hFtop : 0 < F.coeff (h.natDegree + 1) := by
    rw [hFdef, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul,
      CouplingDiagonal.coeff_linearMap_succ,
      coeff_eq_zero_of_natDegree_lt (by lia : h.natDegree < h.natDegree + 1)]
    have hNn : (h.natDegree : ℝ) ≤ N := by exact_mod_cast hhN
    have : 0 ≤ (p₁.c + p₁.e * ((N : ℝ) - h.natDegree)) * h.coeff h.natDegree :=
      mul_nonneg (add_nonneg hp₁.2.2.1 (mul_nonneg hp₁.2.2.2 (by linarith))) hlead.le
    nlinarith [mul_pos hu hlead]
  have hF0 : F ≠ 0 := fun h0 => by simp [h0] at hFtop
  have hFdeg : F.natDegree = h.natDegree + 1 :=
    le_antisymm (natDegree_add_le_of_degree_le hXdeg ((natDegree_C_mul_le _ _).trans
      (p₁.natDegree_linearMap_le N h))) (le_natDegree_of_ne_zero hFtop.ne')
  have hGn : 0 < G.coeff h.natDegree := by
    rw [hGdef, coeff_add, coeff_C_mul, coeff_C_mul]
    nlinarith [hT₂ h.natDegree, mul_pos hlam (mul_pos hv hlead)]
  have hG0 : G ≠ 0 := fun h0 => by simp [h0] at hGn
  have hGdeg_lo : h.natDegree ≤ G.natDegree := le_natDegree_of_ne_zero hGn.ne'
  have hGdeg_hi : G.natDegree ≤ h.natDegree + 1 :=
    natDegree_add_le_of_degree_le (p₂.natDegree_linearMap_le N h)
      ((natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans (Nat.le_succ _)))
  have hrep : F = (C u * X + C lam * (C p₁.a + C (p₁.c + N * p₁.e) * X)) * h +
      (C lam * (C p₁.b * X - C p₁.e * X ^ 2)) * h.derivative := by
    rw [hFdef, CouplingDiagonal.linearMap_apply]
    ring
  have hbeval (r : ℝ) : (C lam * (C p₁.b * X - C p₁.e * X ^ 2)).eval r =
      lam * (r * (p₁.b - p₁.e * r)) := by
    simp only [eval_mul, eval_C, eval_sub, eval_X, eval_pow]
    ring
  have hhF : StrictInterl h F := strictInterl_of_derivative_form hh hh0 hrep hFnn hF0
    (by lia) (by lia) fun r hr => by
      rw [hbeval]
      exact mul_nonpos_of_nonneg_of_nonpos hlam.le (derivativeCoeff_nonpos hp₁ hr)
  have hno := no_common_root_of_derivative_form hsimple hrep fun r hr => by
    rw [hbeval]
    exact mul_ne_zero hlam.ne' (derivativeCoeff_neg hp₁ hact (hneg r hr)).ne
  have hFsimple : HasSimpleRoots F := (hhF.hasSimpleRoots_of_no_common_root hno).2
  have hFpf : IsPFPolynomial F :=
    IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits hFnn (Or.inr hhF.2.1.2)
  have hFlead := hFnn.pos_leadingCoeff hF0
  have hsign (r : ℝ) (hr : F.IsRoot r) : (X * G).eval r * F.derivative.eval r ≤ 0 := by
    have hr0 : r ≤ 0 := hFpf.roots_nonpos r ((mem_roots hF0).mpr hr)
    have hpos : 0 ≤ h.eval r * F.derivative.eval r :=
      hhF.eval_mul_eval_derivative_nonneg hlead hFlead hr
    rw [eval_mul, eval_X]
    rcases eq_or_lt_of_le hr0 with h0 | hlt
    · simp [h0]
    have ht : 0 < -r := neg_pos.mpr hlt
    have hid := testP_identity N p₁ p₂ u v lam h (-r)
    rw [neg_neg, ← hGdef, ← hFdef, hr.eq_zero, mul_zero, sub_zero] at hid
    have hk := p₁.derivativeWeight_pos hp₁ hact ht
    have hprod : 0 ≤ lam * p₁.derivativeWeight (-r) * (G.eval r * F.derivative.eval r) := by
      rw [← mul_assoc, hid, mul_assoc]
      exact mul_nonneg (hcrit _ ht) hpos
    have hGF : 0 ≤ G.eval r * F.derivative.eval r :=
      nonneg_of_mul_nonneg_right (by linarith) (mul_pos hlam hk)
    nlinarith
  have hXG0 : X * G ≠ 0 := mul_ne_zero X_ne_zero hG0
  have hXGdeg : (X * G).natDegree = G.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hG0, natDegree_X, add_comm]
  have hXG := strictInterl_of_eval_mul_derivative_nonpos hFlead hhF.2.1.2
    hFsimple.roots_nodup (hGnn.X_mul.pos_leadingCoeff hXG0) (by lia) (by lia) hsign
  have hGpf : IsPFPolynomial G := IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits hGnn
    (Or.inr (hXG.2.1.2.of_dvd hXG0 (dvd_mul_left G X)))
  exact (interl_iff_interl_X_mul hGpf hFpf).mpr hXG.toInterl

/-- The successor test for strictly positive couplings and a simple, strictly negative input. -/
private theorem interl_testX_simple {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e) {u v lam : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlam : 0 < lam)
    (hcrit : ∀ t : ℝ, 0 < t → 0 ≤ lam ^ 2 * u * p₂.derivativeWeight t +
      lam * (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) + v * t * p₁.derivativeWeight t)
    {h : ℝ[X]} (hh : IsPFPolynomial h) (hhN : h.natDegree < N) (hsimple : HasSimpleRoots h)
    (hneg : ∀ r : ℝ, h.IsRoot r → r < 0) :
    Interl (C lam * p₂.linearMap N h + C v * (X * h))
      (C lam * (C u * X * h) + p₁.linearMap N (X * h)) := by
  have hN : 1 ≤ N := by lia
  have hhM : h.natDegree ≤ N - 1 := by lia
  have hh0 := hsimple.ne_zero
  have hlead : 0 < h.coeff h.natDegree := hh.hasNonnegCoeffs.pos_leadingCoeff hh0
  rw [successor_output_eq p₁ hN]
  set q := p₁.successorShift (lam * u) with hqdef
  have hqa : lam * u ≤ q.a := by
    simp only [hqdef, CouplingDiagonal.successorShift]
    linarith [hp₁.1, hp₁.2.1]
  have hq : q.Nonneg := ⟨by linarith [mul_pos hlam hu], hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2⟩
  set G := C lam * p₂.linearMap N h + C v * (X * h) with hGdef
  set F := q.linearMap (N - 1) h with hFdef
  have hT₂ := p₂.hasNonnegCoeffs_linearMap hp₂ hh.hasNonnegCoeffs hhN.le
  have hGnn : HasNonnegCoeffs G := (hasNonnegCoeffs_C_mul hlam.le hT₂).add
    (hasNonnegCoeffs_C_mul hv.le hh.hasNonnegCoeffs.X_mul)
  have hFnn : HasNonnegCoeffs F := q.hasNonnegCoeffs_linearMap hq hh.hasNonnegCoeffs hhM
  have hFn : 0 < F.coeff h.natDegree := by
    have hge := coeff_linearMap_natDegree_ge hq hh.hasNonnegCoeffs hhM
    have : 0 < q.a * h.coeff h.natDegree := mul_pos (by linarith [mul_pos hlam hu]) hlead
    linarith
  have hF0 : F ≠ 0 := fun h0 => by simp [h0] at hFn
  have hFdeg_lo : h.natDegree ≤ F.natDegree := le_natDegree_of_ne_zero hFn.ne'
  have hFdeg_hi : F.natDegree ≤ h.natDegree + 1 := q.natDegree_linearMap_le _ h
  have hGtop : 0 < G.coeff (h.natDegree + 1) := by
    rw [hGdef, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul]
    nlinarith [hT₂ (h.natDegree + 1), mul_pos hv hlead]
  have hG0 : G ≠ 0 := fun h0 => by simp [h0] at hGtop
  have hGdeg : G.natDegree = h.natDegree + 1 :=
    le_antisymm (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (p₂.natDegree_linearMap_le N h))
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by simp [add_comm]))))
      (le_natDegree_of_ne_zero hGtop.ne')
  have hrep : F = (C q.a + C (q.c + ((N - 1 : ℕ) : ℝ) * q.e) * X) * h +
      (C q.b * X - C q.e * X ^ 2) * h.derivative := q.linearMap_apply _ h
  have hbeval (r : ℝ) : (C q.b * X - C q.e * X ^ 2).eval r = r * (q.b - q.e * r) := by
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hqact : 0 < q.b + q.e := hact
  have hhF : StrictInterl h F := strictInterl_of_derivative_form hh hh0 hrep hFnn hF0
    hFdeg_lo hFdeg_hi fun r hr => by
      rw [hbeval]
      exact derivativeCoeff_nonpos hq hr
  have hno := no_common_root_of_derivative_form hsimple hrep fun r hr => by
    rw [hbeval]
    exact (derivativeCoeff_neg hq hqact (hneg r hr)).ne
  have hFsimple : HasSimpleRoots F := (hhF.hasSimpleRoots_of_no_common_root hno).2
  have hFpf : IsPFPolynomial F :=
    IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits hFnn (Or.inr hhF.2.1.2)
  have hFlead := hFnn.pos_leadingCoeff hF0
  have hsign (r : ℝ) (hr : F.IsRoot r) : G.eval r * F.derivative.eval r ≤ 0 := by
    have hr0 : r ≤ 0 := hFpf.roots_nonpos r ((mem_roots hF0).mpr hr)
    have hpos : 0 ≤ h.eval r * F.derivative.eval r :=
      hhF.eval_mul_eval_derivative_nonneg hlead hFlead hr
    have hrne : r ≠ 0 := by
      rintro rfl
      have h0 : F.coeff 0 = q.a * h.coeff 0 := q.coeff_linearMap_zero _ h
      have hh00 : 0 < h.coeff 0 := by
        rcases eq_or_lt_of_le (hh.hasNonnegCoeffs 0) with h0' | h0'
        · exact (lt_irrefl (0 : ℝ) (hneg 0 (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero,
            ← h0']))).elim
        · exact h0'
      have := hr.eq_zero
      rw [← coeff_zero_eq_eval_zero, h0] at this
      exact (mul_pos (by linarith [mul_pos hlam hu]) hh00).ne' this
    have ht : 0 < -r := neg_pos.mpr (lt_of_le_of_ne hr0 hrne)
    have hid := testX_identity hN p₁ p₂ u v lam h (-r)
    rw [neg_neg, ← hGdef, ← hqdef, ← hFdef, hr.eq_zero, mul_zero, sub_zero] at hid
    have hk := p₁.derivativeWeight_pos hp₁ hact ht
    have hprod : p₁.derivativeWeight (-r) * (G.eval r * F.derivative.eval r) ≤ 0 := by
      rw [← mul_assoc, hid, mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hcrit _ ht)) hpos
    exact nonpos_of_mul_nonpos_right (by linarith) hk
  have hGF := strictInterl_of_eval_mul_derivative_nonpos hFlead hhF.2.1.2
    hFsimple.roots_nodup (hGnn.pos_leadingCoeff hG0) (by lia) (by lia) hsign
  have hGpf : IsPFPolynomial G :=
    IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits hGnn (Or.inr hGF.2.1.2)
  exact (interl_iff_interl_X_mul hGpf hFpf.X_mul).mpr hGF.toInterl.mul_X_both

/-- Coefficientwise convergence passes through multiplication by `X`. -/
private theorem tendsto_coeff_X_mul {g : ℕ → ℝ[X]} {h : ℝ[X]}
    (hg : ∀ i, Tendsto (fun k => (g k).coeff i) atTop (𝓝 (h.coeff i))) (i : ℕ) :
    Tendsto (fun k => (X * g k).coeff i) atTop (𝓝 ((X * h).coeff i)) := by
  rcases i with _ | i
  · simp
  · simpa only [coeff_X_mul] using hg i

/-- Coefficientwise convergence passes through a coupling diagonal. -/
private theorem tendsto_coeff_linearMap (p : CouplingDiagonal) (N : ℕ) {g : ℕ → ℝ[X]}
    {h : ℝ[X]} (hg : ∀ i, Tendsto (fun k => (g k).coeff i) atTop (𝓝 (h.coeff i))) (i : ℕ) :
    Tendsto (fun k => (p.linearMap N (g k)).coeff i) atTop (𝓝 ((p.linearMap N h).coeff i)) := by
  rcases i with _ | i
  · simpa only [CouplingDiagonal.coeff_linearMap_zero] using (hg 0).const_mul p.a
  · simpa only [CouplingDiagonal.coeff_linearMap_succ] using
      ((hg (i + 1)).const_mul _).add ((hg i).const_mul _)

/-- Both outputs of the proportional test are PF and have degree at most `N + 1`. -/
private theorem testP_outputs {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg) {u v lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hlam : 0 < lam) {h : ℝ[X]}
    (hh : IsPFPolynomial h) (hhN : h.natDegree ≤ N) :
    (IsPFPolynomial (p₂.linearMap N h + C lam * (C v * h)) ∧
      IsPFPolynomial (C u * X * h + C lam * p₁.linearMap N h)) ∧
    ((p₂.linearMap N h + C lam * (C v * h)).natDegree ≤ N + 1 ∧
      (C u * X * h + C lam * p₁.linearMap N h).natDegree ≤ N + 1) := by
  have hpf := coupling_outputs_isPFPolynomial hp₁ hp₂ hu hv hh (hh.const_mul hlam)
    (hh.interl_self.C_mul_right_of_nonneg hlam.le) hhN ((natDegree_C_mul_le _ _).trans hhN)
  have hdeg := natDegree_coupling_outputs_le p₁ p₂ u v (f := C lam * h) hhN
    ((natDegree_C_mul_le _ _).trans hhN)
  rw [p₁.linearMap_C_mul, mul_left_comm (C v)] at hpf hdeg
  exact ⟨hpf, hdeg⟩

/-- Both outputs of the successor test are PF and have degree at most `N + 1`. -/
private theorem testX_outputs {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg) {u v lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hlam : 0 < lam) {h : ℝ[X]}
    (hh : IsPFPolynomial h) (hhN : h.natDegree < N) :
    (IsPFPolynomial (C lam * p₂.linearMap N h + C v * (X * h)) ∧
      IsPFPolynomial (C lam * (C u * X * h) + p₁.linearMap N (X * h))) ∧
    ((C lam * p₂.linearMap N h + C v * (X * h)).natDegree ≤ N + 1 ∧
      (C lam * (C u * X * h) + p₁.linearMap N (X * h)).natDegree ≤ N + 1) := by
  have hXdeg : (X * h).natDegree ≤ N := natDegree_mul_le.trans (by simp; lia)
  have hinter : Interl (C lam * h) (X * h) :=
    ((interl_iff_interl_X_mul hh hh).mp hh.interl_self).C_mul_left_of_nonneg hlam.le
  have hpf := coupling_outputs_isPFPolynomial hp₁ hp₂ hu hv (hh.const_mul hlam) hh.X_mul hinter
    ((natDegree_C_mul_le _ _).trans hhN.le) hXdeg
  have hdeg := natDegree_coupling_outputs_le p₁ p₂ u v (g := C lam * h)
    ((natDegree_C_mul_le _ _).trans hhN.le) hXdeg
  have heq : C u * X * (C lam * h) = C lam * (C u * X * h) := by ring
  rw [p₂.linearMap_C_mul, heq] at hpf hdeg
  exact ⟨hpf, hdeg⟩

/-- The perturbation `c + 1 / (k + 1)` converges to `c`. -/
private theorem tendsto_add_eps (c : ℝ) :
    Tendsto (fun k : ℕ => c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c

/-- The proportional test, for every PF input through the cap, from the lower ray quadratic. -/
private theorem interl_testP {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e) {u v lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlam : 0 < lam)
    (hcrit : ∀ t : ℝ, 0 < t → 0 ≤ u * t * p₂.derivativeWeight t +
      couplingS N p₁ p₂ t * lam + v * p₁.derivativeWeight t * lam ^ 2)
    {h : ℝ[X]} (hh : IsPFPolynomial h) (hhN : h.natDegree ≤ N) :
    Interl (p₂.linearMap N h + C lam * (C v * h)) (C u * X * h + C lam * p₁.linearMap N h) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simpa using interl_zero_zero
  obtain ⟨g, hg, hgc⟩ := exists_simple_approx hh hh0
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεdef
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hgN (k : ℕ) : (g k).natDegree ≤ N := (hg k).2.1 ▸ hhN
  refine interl_of_pf_coeff_tendsto_of_natDegree_le (N := N + 1)
    (fun k => (testP_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).1.1)
    (fun k => (testP_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).1.2)
    (fun k => interl_testP_simple hp₁ hp₂ hact (by linarith [hε k]) (by linarith [hε k]) hlam
      (fun t ht => by
        have hk₁ := p₁.derivativeWeight_nonneg hp₁ ht.le
        have hk₂ := p₂.derivativeWeight_nonneg hp₂ ht.le
        nlinarith [hcrit t ht, mul_nonneg (mul_nonneg (hε k).le ht.le) hk₂,
          mul_nonneg (mul_nonneg (hε k).le hk₁) (sq_nonneg lam)])
      (hg k).1 (hgN k) (hg k).2.2.1 (hg k).2.2.2)
    (fun k => (testP_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).2.1)
    (fun k => (testP_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).2.2) (fun i => ?_)
    (fun i => ?_)
  · simp only [coeff_add, coeff_C_mul]
    exact (tendsto_coeff_linearMap p₂ N hgc i).add
      (tendsto_const_nhds.mul ((tendsto_add_eps v).mul (hgc i)))
  · simp only [coeff_add, coeff_C_mul, mul_assoc]
    exact ((tendsto_add_eps u).mul (tendsto_coeff_X_mul hgc i)).add
      (tendsto_const_nhds.mul (tendsto_coeff_linearMap p₁ N hgc i))

/-- The successor test, for every PF input below the cap, from the upper ray quadratic. -/
private theorem interl_testX {N : ℕ} {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg)
    (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e) {u v lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlam : 0 < lam)
    (hcrit : ∀ t : ℝ, 0 < t → 0 ≤ lam ^ 2 * u * p₂.derivativeWeight t +
      lam * (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) + v * t * p₁.derivativeWeight t)
    {h : ℝ[X]} (hh : IsPFPolynomial h) (hhN : h.natDegree < N) :
    Interl (C lam * p₂.linearMap N h + C v * (X * h))
      (C lam * (C u * X * h) + p₁.linearMap N (X * h)) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simpa using interl_zero_zero
  obtain ⟨g, hg, hgc⟩ := exists_simple_approx hh hh0
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεdef
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hgN (k : ℕ) : (g k).natDegree < N := (hg k).2.1 ▸ hhN
  refine interl_of_pf_coeff_tendsto_of_natDegree_le (N := N + 1)
    (fun k => (testX_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).1.1)
    (fun k => (testX_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).1.2)
    (fun k => interl_testX_simple hp₁ hp₂ hact (by linarith [hε k]) (by linarith [hε k]) hlam
      (fun t ht => by
        have hk₁ := p₁.derivativeWeight_nonneg hp₁ ht.le
        have hk₂ := p₂.derivativeWeight_nonneg hp₂ ht.le
        nlinarith [hcrit t ht, mul_nonneg (mul_nonneg (sq_nonneg lam) (hε k).le) hk₂,
          mul_nonneg (mul_nonneg (hε k).le ht.le) hk₁])
      (hg k).1 (hgN k) (hg k).2.2.1 (hg k).2.2.2)
    (fun k => (testX_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).2.1)
    (fun k => (testX_outputs hp₁ hp₂ (u := u + ε k) (v := v + ε k)
      (by linarith [hε k]) (by linarith [hε k]) hlam (hg k).1 (hgN k)).2.2) (fun i => ?_)
    (fun i => ?_)
  · simp only [coeff_add, coeff_C_mul]
    exact (tendsto_const_nhds.mul (tendsto_coeff_linearMap p₂ N hgc i)).add
      ((tendsto_add_eps v).mul (tendsto_coeff_X_mul hgc i))
  · have hXg : ∀ i, Tendsto (fun k => (X * g k).coeff i) atTop (𝓝 ((X * h).coeff i)) :=
      tendsto_coeff_X_mul hgc
    simp only [coeff_add, coeff_C_mul, mul_assoc]
    exact (tendsto_const_nhds.mul ((tendsto_add_eps u).mul (hXg i))).add
      (tendsto_coeff_linearMap p₁ N hXg i)

/-- **Sufficiency of the ray criterion.**  If the first diagonal has a derivative term, the
square-root-free ray criterion implies bounded ordered-PF preservation by the coupled block
`[[T₂, v], [u X, T₁]]`, at every cap and for all nonnegative couplings. -/
theorem preservesOrderedPFPairUpTo_coupling_of_criterion {N : ℕ}
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcrit : CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) (u * v)) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) := by
  rw [couplingRayCriterion_iff_quadratic_nonneg hp₁ hp₂ hu hv] at hcrit
  rw [PreservesOrderedPFPairUpTo.iff_commonInput]
  refine ⟨fun h hh hhN => ⟨?_, ?_⟩, fun h hh hhN r hr => ?_, fun h hh hhN r hr => ?_⟩ <;>
    simp only [LinearMap.mulLeft_apply]
  · refine ⟨p₂.isPFPolynomial_linearMap hp₂ hh hhN, ?_, ?_⟩
    · rw [mul_assoc]
      exact (IsPFPolynomial.of_C_nonneg hu).mul hh.X_mul
    · rw [mul_assoc]
      exact (p₂.interl_linearMap hp₂ hh hhN).2.C_mul_right_of_nonneg hu
  · exact ⟨(IsPFPolynomial.of_C_nonneg hv).mul hh, p₁.isPFPolynomial_linearMap hp₁ hh hhN,
      (p₁.interl_linearMap hp₁ hh hhN).1.C_mul_left_of_nonneg hv⟩
  · obtain ⟨⟨hG, hF⟩, -⟩ := testP_outputs hp₁ hp₂ hu hv hr hh hhN
    exact ⟨hG, hF, interl_testP hp₁ hp₂ hact hu hv hr (fun t ht => (hcrit t ht r hr).1) hh hhN⟩
  · obtain ⟨⟨hG, hF⟩, -⟩ := testX_outputs hp₁ hp₂ hu hv hr hh hhN
    refine ⟨hG, hF, interl_testX hp₁ hp₂ hact hu hv hr (fun t ht => ?_) hh hhN⟩
    have hup := (hcrit t ht (t / r) (by positivity)).2
    have heq : r ^ 2 * u * p₂.derivativeWeight t +
        r * (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) + v * t * p₁.derivativeWeight t =
        r ^ 2 / t * (u * t * p₂.derivativeWeight t +
          (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) * (t / r) +
          v * p₁.derivativeWeight t * (t / r) ^ 2) := by
      field_simp
    rw [heq]
    exact mul_nonneg (by positivity) hup

/-- For every target value `κ` and every `t > 0` there is a PF input of degree one or two, with
positive top two coefficients, whose logarithmic derivative at `-t` equals `κ`. -/
private theorem exists_pf_logDeriv {t : ℝ} (ht : 0 < t) (κ : ℝ) :
    ∃ h : ℝ[X], IsPFPolynomial h ∧ 1 ≤ h.natDegree ∧ h.natDegree ≤ 2 ∧
      0 < h.coeff (h.natDegree - 1) ∧ h.eval (-t) ≠ 0 ∧
      h.derivative.eval (-t) = κ * h.eval (-t) := by
  rcases lt_or_ge κ (-1 / t) with hκ | hκ
  · have hκt : t * κ + 1 < 0 := by
      have := mul_lt_mul_of_pos_left hκ ht
      rw [mul_div_assoc', mul_neg_one, neg_div, div_self ht.ne'] at this
      linarith
    have hκ0 : κ < 0 := by nlinarith
    have hκne := hκ0.ne
    have hρ : 0 < t + 1 / κ := by
      rw [add_div' _ _ _ hκne]
      exact div_pos_of_neg_of_neg hκt hκ0
    refine ⟨X + C (t + 1 / κ), isPFPolynomial_X_add_C hρ.le, by rw [natDegree_X_add_C],
      by rw [natDegree_X_add_C]; norm_num, ?_, ?_, ?_⟩
    · rw [natDegree_X_add_C, Nat.sub_self, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
      exact hρ
    · simp only [eval_add, eval_X, eval_C]
      rw [show -t + (t + 1 / κ) = 1 / κ by ring]
      exact one_div_ne_zero hκ0.ne
    · simp only [derivative_add, derivative_X, derivative_C, add_zero, eval_one, eval_add,
        eval_X, eval_C]
      field_simp
      ring
  · have hd : 0 < κ + 2 / t := by
      have : -1 / t + 2 / t = 1 / t := by ring
      have h1 : 0 < 1 / t := by positivity
      linarith
    set σ := t + 1 / (κ + 2 / t) with hσ
    have hσpos : 0 < σ := by positivity
    have hprod : (X + C (t / 2)) * (X + C σ) = X ^ 2 + C (t / 2 + σ) * X + C (t / 2 * σ) := by
      simp only [map_add, map_mul]
      ring
    have hdeg : ((X + C (t / 2)) * (X + C σ)).natDegree = 2 := by
      rw [natDegree_mul (X_add_C_ne_zero _) (X_add_C_ne_zero _), natDegree_X_add_C,
        natDegree_X_add_C]
    refine ⟨(X + C (t / 2)) * (X + C σ), (isPFPolynomial_X_add_C (by positivity)).mul
      (isPFPolynomial_X_add_C hσpos.le), by lia, by lia, ?_, ?_, ?_⟩
    · rw [hdeg, hprod]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
      positivity
    · simp only [eval_mul, eval_add, eval_X, eval_C]
      have h1 : -t + t / 2 ≠ 0 := by linarith
      have h2 : -t + σ ≠ 0 := by
        rw [hσ]
        have : 0 < 1 / (κ + 2 / t) := by positivity
        linarith
      exact mul_ne_zero h1 h2
    · simp only [derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
        mul_one, eval_add, eval_mul, eval_X, eval_C]
      have htk : t * κ + 2 ≠ 0 := by
        have : 0 < t * (κ + 2 / t) := mul_pos ht hd
        rw [mul_add, mul_div_cancel₀ _ ht.ne'] at this
        exact this.ne'
      rw [hσ]
      field_simp
      ring

/-- **Necessity of the lower ray quadratic.**  The proportional-input test forces
`u t k₂ + S r + v k₁ r² ≥ 0` for all `t, r > 0`.  The witness has degree at most two. -/
private theorem lower_of_testP {N : ℕ} (hN : 2 ≤ N) {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v)
    (hP : ∀ h : ℝ[X], IsPFPolynomial h → h.natDegree ≤ N → ∀ r : ℝ, 0 < r →
      Interl (p₂.linearMap N h + C r * (C v * h)) (C u * X * h + C r * p₁.linearMap N h))
    {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    0 ≤ u * t * p₂.derivativeWeight t + couplingS N p₁ p₂ t * lam +
      v * p₁.derivativeWeight t * lam ^ 2 := by
  by_contra hneg
  rw [not_le] at hneg
  have hk := p₁.derivativeWeight_pos hp₁ hact ht
  set κ := (lam * p₁.diagonalEval N t - u * t) / (lam * t * p₁.derivativeWeight t) with hκdef
  have hκ : lam * t * p₁.derivativeWeight t * κ = lam * p₁.diagonalEval N t - u * t :=
    mul_div_cancel₀ _ (by positivity)
  obtain ⟨h, hh, hdeg1, hdeg2, hnext, hval, hder⟩ := exists_pf_logDeriv ht κ
  have hh0 : h ≠ 0 := fun h0 => hval (by simp [h0])
  have hlead : 0 < h.coeff h.natDegree := hh.hasNonnegCoeffs.pos_leadingCoeff hh0
  have hhN : h.natDegree ≤ N := by lia
  set G := p₂.linearMap N h + C lam * (C v * h) with hGdef
  set F := C u * X * h + C lam * p₁.linearMap N h with hFdef
  have hX : HasNonnegCoeffs (C u * X * h) := by
    rw [mul_assoc]
    exact hasNonnegCoeffs_C_mul hu hh.hasNonnegCoeffs.X_mul
  have hT₂ := p₂.hasNonnegCoeffs_linearMap hp₂ hh.hasNonnegCoeffs hhN
  have hT₁ := p₁.hasNonnegCoeffs_linearMap hp₁ hh.hasNonnegCoeffs hhN
  have hGnn : HasNonnegCoeffs G :=
    hT₂.add (hasNonnegCoeffs_C_mul hlam.le (hasNonnegCoeffs_C_mul hv hh.hasNonnegCoeffs))
  have hFnn : HasNonnegCoeffs F := hX.add (hasNonnegCoeffs_C_mul hlam.le hT₁)
  have hFroot : F.eval (-t) = 0 := by
    rw [hFdef, eval_add, eval_mul, eval_mul, eval_mul, eval_C, eval_X, eval_C,
      CouplingDiagonal.eval_linearMap, hder]
    simp only [CouplingDiagonal.diagonalEval, CouplingDiagonal.derivativeWeight] at hκ
    linear_combination (-(h.eval (-t))) * hκ
  have hFn : 0 < F.coeff h.natDegree := by
    rw [hFdef, coeff_add, coeff_C_mul]
    have := coeff_linearMap_natDegree_pos hp₁ hact hh.hasNonnegCoeffs hhN hdeg1 hlead hnext
    nlinarith [hX h.natDegree, mul_pos hlam this]
  have hF0 : F ≠ 0 := fun h0 => by simp [h0] at hFn
  have hXdeg : (C u * X * h).natDegree ≤ h.natDegree + 1 := by
    rw [mul_assoc]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by simp [add_comm]))
  have hrep : F = (C u * X + C lam * (C p₁.a + C (p₁.c + N * p₁.e) * X)) * h +
      (C lam * (C p₁.b * X - C p₁.e * X ^ 2)) * h.derivative := by
    rw [hFdef, CouplingDiagonal.linearMap_apply]
    ring
  have hhF : StrictInterl h F := strictInterl_of_derivative_form hh hh0 hrep hFnn hF0
    (le_natDegree_of_ne_zero hFn.ne') (natDegree_add_le_of_degree_le hXdeg
      ((natDegree_C_mul_le _ _).trans (p₁.natDegree_linearMap_le N h))) fun r hr => by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_pow]
      nlinarith [mul_nonneg hlam.le (neg_nonneg.mpr (derivativeCoeff_nonpos hp₁ hr))]
  have hFd : F.derivative.eval (-t) ≠ 0 := by
    intro h0
    have hmul := (one_lt_rootMultiplicity_iff_isRoot hF0).mpr ⟨hFroot, h0⟩
    have hb := (hhF.rootMultiplicity_bounds (-t)).2
    rw [rootMultiplicity_eq_zero hval] at hb
    lia
  have hhFd : 0 ≤ h.eval (-t) * F.derivative.eval (-t) :=
    hhF.eval_mul_eval_derivative_nonneg hlead (hFnn.pos_leadingCoeff hF0) hFroot
  have hid := testP_identity N p₁ p₂ u v lam h t
  rw [← hGdef, ← hFdef, hFroot, mul_zero, sub_zero] at hid
  have hGh : lam * p₁.derivativeWeight t * (G.eval (-t) * h.eval (-t)) < 0 := by
    rw [← mul_assoc, hid, mul_assoc]
    exact mul_neg_of_neg_of_pos hneg (mul_self_pos.mpr hval)
  have hG0 : G ≠ 0 := fun h0 => by simp [h0] at hGh
  have hGF := ((hP h hh hhN lam hlam).toStrictInterl_of_ne hG0 hF0).eval_mul_eval_derivative_nonneg
    (hGnn.pos_leadingCoeff hG0) (hFnn.pos_leadingCoeff hF0) hFroot
  have hsq : 0 < F.derivative.eval (-t) ^ 2 := by positivity
  have : 0 ≤ (G.eval (-t) * h.eval (-t)) * F.derivative.eval (-t) ^ 2 := by
    have := mul_nonneg hGF hhFd
    nlinarith
  have hGh' : G.eval (-t) * h.eval (-t) < 0 := by
    have hpos := mul_pos hlam hk
    nlinarith
  nlinarith

/-- **Necessity of the upper ray quadratic.**  The successor-input test forces
`r² u k₂ + r (J - S) + v t k₁ ≥ 0` for all `t, r > 0`.  The witness has degree at most two,
which is below the cap exactly when `N ≥ 3`. -/
private theorem upper_of_testX {N : ℕ} (hN : 3 ≤ N) {p₁ p₂ : CouplingDiagonal}
    (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v)
    (hX : ∀ h : ℝ[X], IsPFPolynomial h → h.natDegree < N → ∀ r : ℝ, 0 < r →
      Interl (C r * p₂.linearMap N h + C v * (X * h))
        (C r * (C u * X * h) + p₁.linearMap N (X * h)))
    {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    0 ≤ lam ^ 2 * u * p₂.derivativeWeight t +
      lam * (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) + v * t * p₁.derivativeWeight t := by
  by_contra hneg
  rw [not_le] at hneg
  have hN1 : 1 ≤ N := by lia
  have hk := p₁.derivativeWeight_pos hp₁ hact ht
  set q := p₁.successorShift (lam * u) with hqdef
  have hq : q.Nonneg := ⟨by simp only [hqdef, CouplingDiagonal.successorShift]
                            nlinarith [hp₁.1, hp₁.2.1, mul_nonneg hlam.le hu],
    hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2⟩
  have hqact : 0 < q.b + q.e := hact
  set κ := (q.a - (q.c + ((N - 1 : ℕ) : ℝ) * q.e) * t) / (t * q.derivativeWeight t) with hκdef
  have hκ : t * q.derivativeWeight t * κ = q.a - (q.c + ((N - 1 : ℕ) : ℝ) * q.e) * t :=
    mul_div_cancel₀ _ (mul_pos ht (q.derivativeWeight_pos hq hqact ht)).ne'
  obtain ⟨h, hh, hdeg1, hdeg2, hnext, hval, hder⟩ := exists_pf_logDeriv ht κ
  have hh0 : h ≠ 0 := fun h0 => hval (by simp [h0])
  have hlead : 0 < h.coeff h.natDegree := hh.hasNonnegCoeffs.pos_leadingCoeff hh0
  have hhN : h.natDegree < N := by lia
  have hhM : h.natDegree ≤ N - 1 := by lia
  have hXeq := hX h hh hhN lam hlam
  rw [successor_output_eq p₁ hN1, ← hqdef] at hXeq
  set G := C lam * p₂.linearMap N h + C v * (X * h) with hGdef
  set F := q.linearMap (N - 1) h with hFdef
  have hT₂ := p₂.hasNonnegCoeffs_linearMap hp₂ hh.hasNonnegCoeffs hhN.le
  have hGnn : HasNonnegCoeffs G := (hasNonnegCoeffs_C_mul hlam.le hT₂).add
    (hasNonnegCoeffs_C_mul hv hh.hasNonnegCoeffs.X_mul)
  have hFnn : HasNonnegCoeffs F := q.hasNonnegCoeffs_linearMap hq hh.hasNonnegCoeffs hhM
  have hFroot : F.eval (-t) = 0 := by
    rw [hFdef, CouplingDiagonal.eval_linearMap, hder]
    simp only [CouplingDiagonal.derivativeWeight] at hκ
    linear_combination (-(h.eval (-t))) * hκ
  have hFn : 0 < F.coeff h.natDegree :=
    coeff_linearMap_natDegree_pos hq hqact hh.hasNonnegCoeffs hhM hdeg1 hlead hnext
  have hF0 : F ≠ 0 := fun h0 => by simp [h0] at hFn
  have hrep : F = (C q.a + C (q.c + ((N - 1 : ℕ) : ℝ) * q.e) * X) * h +
      (C q.b * X - C q.e * X ^ 2) * h.derivative := q.linearMap_apply _ h
  have hhF : StrictInterl h F := strictInterl_of_derivative_form hh hh0 hrep hFnn hF0
    (le_natDegree_of_ne_zero hFn.ne') (q.natDegree_linearMap_le _ h) fun r hr => by
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
      nlinarith [derivativeCoeff_nonpos hq hr]
  have hFd : F.derivative.eval (-t) ≠ 0 := by
    intro h0
    have hmul := (one_lt_rootMultiplicity_iff_isRoot hF0).mpr ⟨hFroot, h0⟩
    have hb := (hhF.rootMultiplicity_bounds (-t)).2
    rw [rootMultiplicity_eq_zero hval] at hb
    lia
  have hhFd : 0 ≤ h.eval (-t) * F.derivative.eval (-t) :=
    hhF.eval_mul_eval_derivative_nonneg hlead (hFnn.pos_leadingCoeff hF0) hFroot
  have hid := testX_identity hN1 p₁ p₂ u v lam h t
  rw [← hGdef, ← hqdef, ← hFdef, hFroot, mul_zero, sub_zero] at hid
  have hGh : 0 < p₁.derivativeWeight t * (G.eval (-t) * h.eval (-t)) := by
    rw [← mul_assoc, hid, mul_assoc]
    exact mul_pos (neg_pos.mpr hneg) (mul_self_pos.mpr hval)
  have hG0 : G ≠ 0 := fun h0 => by simp [h0] at hGh
  have hXF0 : X * F ≠ 0 := mul_ne_zero X_ne_zero hF0
  have hXFroot : (X * F).IsRoot (-t) := by simp [IsRoot.def, hFroot]
  have hGXF := (hXeq.toStrictInterl_of_ne hG0 hXF0).eval_mul_eval_derivative_nonneg
    (hGnn.pos_leadingCoeff hG0) (hFnn.X_mul.pos_leadingCoeff hXF0) hXFroot
  have hXd : (X * F).derivative.eval (-t) = -t * F.derivative.eval (-t) := by
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, hFroot, zero_add]
  rw [hXd] at hGXF
  have hGF : G.eval (-t) * F.derivative.eval (-t) ≤ 0 := by nlinarith
  have hsq : 0 < F.derivative.eval (-t) ^ 2 := by positivity
  have : (G.eval (-t) * h.eval (-t)) * F.derivative.eval (-t) ^ 2 ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hGF hhFd
    nlinarith
  have hGh' : 0 < G.eval (-t) * h.eval (-t) := pos_of_mul_pos_right hGh hk.le
  nlinarith

/-- **Necessity of the ray criterion.**  For `N ≥ 3`, bounded ordered-PF preservation by the
coupled block forces the square-root-free ray criterion. -/
theorem couplingRayCriterion_of_preservesOrderedPFPairUpTo {N : ℕ} (hN : 3 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpres : PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N)) :
    CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) (u * v) := by
  rw [couplingRayCriterion_iff_quadratic_nonneg hp₁ hp₂ hu hv]
  obtain ⟨-, hP, hX⟩ := (PreservesOrderedPFPairUpTo.iff_commonInput N _ _ _ _).mp hpres
  intro t ht r hr
  refine ⟨lower_of_testP (by lia) hp₁ hp₂ hact hu hv (fun h hh hhN s hs => by
    simpa only [LinearMap.mulLeft_apply] using (hP h hh hhN s hs).2.2) ht hr, ?_⟩
  have hup := upper_of_testX hN hp₁ hp₂ hact hu hv (fun h hh hhN s hs => by
    simpa only [LinearMap.mulLeft_apply] using (hX h hh hhN s hs).2.2) ht (div_pos ht hr)
  have heq : u * t * p₂.derivativeWeight t + (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) * r +
      v * p₁.derivativeWeight t * r ^ 2 = r ^ 2 / t * ((t / r) ^ 2 * u * p₂.derivativeWeight t +
        t / r * (couplingJ p₁ p₂ t - couplingS N p₁ p₂ t) + v * t * p₁.derivativeWeight t) := by
    field_simp
  rw [heq]
  exact mul_nonneg (by positivity) hup

/-- **Exact coupling theorem** (issue #2150).  For `N ≥ 3`, nonnegative diagonal parameters
with an active first diagonal (`b₁ + e₁ > 0`) and nonnegative couplings, the block
`[[T₂, v], [u X, T₁]]` preserves ordered PF pairs of degree at most `N` exactly when the
square-root-free ray criterion holds.  Zero inputs, repeated roots and degree loss are
included; output degrees are unrestricted. -/
theorem preservesOrderedPFPairUpTo_coupling_iff {N : ℕ} (hN : 3 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N (p₂.linearMap N) (LinearMap.mulLeft ℝ (C v))
      (LinearMap.mulLeft ℝ (C u * X)) (p₁.linearMap N) ↔
      CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) (u * v) :=
  ⟨couplingRayCriterion_of_preservesOrderedPFPairUpTo hN hp₁ hp₂ hact hu hv,
    preservesOrderedPFPairUpTo_coupling_of_criterion hp₁ hp₂ hact hu hv⟩

/-- The matrix form of the exact coupling theorem. -/
theorem preservesOrderedPFUpTo_couplingMatrix_iff_criterion {N : ℕ} (hN : 3 ≤ N)
    {p₁ p₂ : CouplingDiagonal} (hp₁ : p₁.Nonneg) (hp₂ : p₂.Nonneg) (hact : 0 < p₁.b + p₁.e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFUpTo N (couplingMatrix N p₁ p₂ u v) ↔
      CouplingRayCriterion (couplingJ p₁ p₂) (couplingS N p₁ p₂) (u * v) := by
  rw [PreservesOrderedPFUpTo.two_two_iff]
  exact preservesOrderedPFPairUpTo_coupling_iff hN hp₁ hp₂ hact hu hv

/-- Regression from issue #2150: for `T₁ = theta` and `T₂ = X (N - theta)`, the block
preserves ordered PF pairs through cap `N ≥ 3` exactly when `N² ≤ 4 u v`. -/
theorem preservesOrderedPFPairUpTo_theta_polar_iff {N : ℕ} (hN : 3 ≤ N) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N ((⟨0, 0, 0, 1⟩ : CouplingDiagonal).linearMap N)
      (LinearMap.mulLeft ℝ (C v)) (LinearMap.mulLeft ℝ (C u * X))
      ((⟨0, 1, 0, 0⟩ : CouplingDiagonal).linearMap N) ↔ (N : ℝ) ^ 2 ≤ 4 * (u * v) := by
  rw [preservesOrderedPFPairUpTo_coupling_iff hN ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩
    ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩ (by norm_num) hu hv,
    ← rayCriterion_theta_polar_iff N (u * v) (mul_nonneg hu hv)]
  have hJ : couplingJ ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ = fun t => t := by
    funext t
    simp [couplingJ, CouplingDiagonal.derivativeWeight]
  have hS : couplingS N ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ = fun t => -(N : ℝ) * t := by
    funext t
    simp [couplingS, CouplingDiagonal.derivativeWeight, CouplingDiagonal.diagonalEval]
  rw [hJ, hS]

/-- Regression from issue #2150: exchanging the diagonal operators of
`preservesOrderedPFPairUpTo_theta_polar_iff` gives the threshold `(N - 1)² ≤ 4 u v`. -/
theorem preservesOrderedPFPairUpTo_polar_theta_iff {N : ℕ} (hN : 3 ≤ N) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PreservesOrderedPFPairUpTo N ((⟨0, 1, 0, 0⟩ : CouplingDiagonal).linearMap N)
      (LinearMap.mulLeft ℝ (C v)) (LinearMap.mulLeft ℝ (C u * X))
      ((⟨0, 0, 0, 1⟩ : CouplingDiagonal).linearMap N) ↔
        ((N : ℝ) - 1) ^ 2 ≤ 4 * (u * v) := by
  rw [preservesOrderedPFPairUpTo_coupling_iff hN ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩ (by norm_num) hu hv,
    ← rayCriterion_polar_theta_iff N (u * v) (mul_nonneg hu hv) (by lia)]
  have hJ : couplingJ ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩ = fun t => t := by
    funext t
    simp [couplingJ, CouplingDiagonal.derivativeWeight]
  have hS : couplingS N ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩ = fun t => (N : ℝ) * t := by
    funext t
    simp [couplingS, CouplingDiagonal.derivativeWeight, CouplingDiagonal.diagonalEval]
  rw [hJ, hS]

end RealRooted.OperatorMatrix
