module

public import RealRooted.InterlacingSequenceBasic
import RealRooted.QuadraticRoot
import RealRooted.WagnerX.AffineFactors
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Linear

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted
namespace HosterStump

/-- Source-level real-rootedness convention from Hoster--Stump, Section 2.
The zero polynomial is admitted explicitly; every nonzero polynomial splits. -/
def IsSourceRealRooted (f : ℝ[X]) : Prop :=
  f = 0 ∨ (f ≠ 0 ∧ f.Splits)

/-- Hoster--Stump's Section 2 interlacing relation. Besides zero endpoints and
ordinary oriented interlacing, the source declares any two polynomials of
degree at most one to interlace. -/
def SourceInterl (f g : ℝ[X]) : Prop :=
  IsSourceRealRooted f ∧ IsSourceRealRooted g ∧
    (f = 0 ∨ g = 0 ∨
      (f.natDegree ≤ 1 ∧ g.natDegree ≤ 1) ∨ StrictInterl f g)

lemma SourceInterl.of_strictInterl {f g : ℝ[X]} (h : StrictInterl f g) : SourceInterl f g :=
  ⟨Or.inr h.1, Or.inr h.2.1, Or.inr (Or.inr (Or.inr h))⟩

lemma SourceInterl.of_lowDegree {f g : ℝ[X]}
    (hf : IsSourceRealRooted f) (hg : IsSourceRealRooted g)
    (hfdeg : f.natDegree ≤ 1) (hgdeg : g.natDegree ≤ 1) :
    SourceInterl f g :=
  ⟨hf, hg, Or.inr (Or.inr (Or.inl ⟨hfdeg, hgdeg⟩))⟩

/-- Source-faithful interlacing sequences from Hoster--Stump, Section 2 and
Lemma 2.3. Empty lists are admitted as a harmless Lean extension; unlike the
weak `IsInterlacingSeq0Nonneg`, singleton lists still record real-rootedness. -/
structure IsInterlacingSeq (fs : List ℝ[X]) : Prop where
  nonneg : ∀ f ∈ fs, HasNonnegCoeffs f
  realRooted : ∀ f ∈ fs, IsSourceRealRooted f
  pairwise : fs.Pairwise SourceInterl

/-- Lower partial sums `[f_0, f_0 + f_1, ...]`, exactly as in Lemma 2.3(2). -/
def lowerPartialSums : List ℝ[X] → List ℝ[X]
  | [] => []
  | f :: fs => f :: (lowerPartialSums fs).map fun g => f + g

/-- Upper partial sums, implemented by reverse/lower-sums/reverse as in the
existing project formula for Lemma 2.3(3). -/
def upperPartialSums (fs : List ℝ[X]) : List ℝ[X] :=
  (lowerPartialSums fs.reverse).reverse

/-- Moving sums of `width + 1` terms from Lemma 2.3(4). The printed tuple ends
at `r_(n-l+1)`, but its displayed index range gives `n-l` windows; this formula
uses the displayed range and therefore has length `fs.length - width`. -/
def movingWindowSums (width : ℕ) (fs : List ℝ[X]) : List ℝ[X] :=
  (List.range (fs.length - width)).map fun k =>
    (fs.drop k |>.take (width + 1)).sum

/-- The `X`-shifted split sums from Hoster--Stump, Lemma 2.3(5). -/
def xShiftedSplitSums (fs : List ℝ[X]) : List ℝ[X] :=
  (List.range (fs.length + 1)).map fun k =>
    X * (fs.take k).sum + (fs.drop k).sum

/-!
## The source low-degree convention

Hoster--Stump, arXiv:2508.15538, p. 4, declares every pair of polynomials of
degree zero or one to interlace. With that convention, Lemma 2.3(2) is false
for mixed linear/quadratic sequences. The following exact example records the
obstruction; in particular, the source-exact predicate must not be used as the
hypothesis of an unconditional lower-partial-sum preservation theorem.
-/

/-- The left polynomial `X + 1` of the low-degree counterexample. -/
def lowDegreeCounterexampleLeft : ℝ[X] := X + C 1

/-- The middle polynomial `2 (X + 3)` of the low-degree counterexample. -/
def lowDegreeCounterexampleMiddle : ℝ[X] := C 2 * (X + C 3)

/-- The right polynomial `(X + 1) (X + 3)` of the low-degree counterexample. -/
def lowDegreeCounterexampleRight : ℝ[X] := (X + C 1) * (X + C 3)

private lemma lowDegreeCounterexample_left_strictInterl_right :
    StrictInterl lowDegreeCounterexampleLeft lowDegreeCounterexampleRight := by
  have hbase : StrictInterl (1 : ℝ[X]) (X + C 3) :=
    (interlaces_one_linear (Polynomial.natDegree_X_add_C (3 : ℝ))).toStrictInterl
  have hlinear := isRealRooted_of_degree_one
    (Polynomial.natDegree_X_add_C (1 : ℝ))
  have hcommon := hbase.mul_common_factor
    (d := X + C 1) hlinear.1 hlinear.2
  simpa [lowDegreeCounterexampleLeft, lowDegreeCounterexampleRight] using hcommon

private lemma lowDegreeCounterexample_middle_strictInterl_right :
    StrictInterl lowDegreeCounterexampleMiddle lowDegreeCounterexampleRight := by
  have hbase : StrictInterl (1 : ℝ[X]) (X + C 1) :=
    (interlaces_one_linear (Polynomial.natDegree_X_add_C (1 : ℝ))).toStrictInterl
  have hlinear := isRealRooted_of_degree_one
    (Polynomial.natDegree_X_add_C (3 : ℝ))
  have hcommon := hbase.mul_common_factor
    (d := X + C 3) hlinear.1 hlinear.2
  have hscaled := StrictInterl.C_mul_left hcommon (by norm_num : (2 : ℝ) ≠ 0)
  simpa [lowDegreeCounterexampleMiddle, lowDegreeCounterexampleRight, mul_comm]
    using hscaled

/-- The degree-at-most-one convention makes the source version of
Hoster--Stump Lemma 2.3(2) false. The input is source-interlacing, but its first
and third lower partial sums are `X + 1` and `(X + 2) * (X + 5)`, respectively.
-/
theorem source_lowerPartialSums_counterexample :
    IsInterlacingSeq
        [lowDegreeCounterexampleLeft, lowDegreeCounterexampleMiddle,
          lowDegreeCounterexampleRight] ∧
      ¬IsInterlacingSeq
        (lowerPartialSums
          [lowDegreeCounterexampleLeft, lowDegreeCounterexampleMiddle,
            lowDegreeCounterexampleRight]) := by
  have hlr := lowDegreeCounterexample_left_strictInterl_right
  have hmr := lowDegreeCounterexample_middle_strictInterl_right
  have hne := mul_ne_zero (X_add_C_ne_zero (2 : ℝ)) (X_add_C_ne_zero (5 : ℝ))
  refine ⟨⟨?_, ?_, ?_⟩, fun hout => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hasNonnegCoeffs_X_add_C (by norm_num), (hasNonnegCoeffs_C (by norm_num)).mul
      (hasNonnegCoeffs_X_add_C (by norm_num)), (hasNonnegCoeffs_X_add_C (by norm_num)).mul
      (hasNonnegCoeffs_X_add_C (by norm_num))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Or.inr hlr.1, Or.inr hmr.1, Or.inr hlr.2.1⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    refine ⟨⟨SourceInterl.of_lowDegree (Or.inr hlr.1) (Or.inr hmr.1) ?_ ?_,
      .of_strictInterl hlr⟩, .of_strictInterl hmr⟩
    · unfold lowDegreeCounterexampleLeft; compute_degree
    · unfold lowDegreeCounterexampleMiddle; compute_degree
  have hfactor : lowDegreeCounterexampleLeft +
      (lowDegreeCounterexampleMiddle + lowDegreeCounterexampleRight) =
        (X + C 2) * (X + C 5) := by
    simp only [lowDegreeCounterexampleLeft, lowDegreeCounterexampleMiddle,
      lowDegreeCounterexampleRight, map_one, map_ofNat]
    ring
  have h := hout.pairwise
  simp only [lowerPartialSums, List.map, List.pairwise_cons, List.mem_cons] at h
  have h13 := h.1 _ (Or.inr (Or.inl rfl))
  rw [hfactor] at h13
  rcases h13.2.2 with h0 | h0 | hlow | hint
  · exact hlr.1.1 h0
  · exact hne h0
  · have : ((X + C 2) * (X + C 5) : ℝ[X]).natDegree = 2 := by compute_degree!
    lia
  · have := hint.roots_le_of_right (c := -2) (fun r hr => by
      rw [roots_mul hne, roots_X_add_C, roots_X_add_C] at hr
      rcases Multiset.mem_add.1 hr with hr | hr <;> simp at hr <;> linarith) (-1)
      (by rw [lowDegreeCounterexampleLeft, roots_X_add_C]; simp)
    norm_num at this

/-- The non-real-rooted polynomial used to check that the old weak sequence
predicate is insufficient when a zero masks a neighboring entry. -/
def weakQuadratic : ℝ[X] := C 1 * X ^ 2 + C 1 * X + C 1

lemma weakQuadratic_hasNonnegCoeffs : HasNonnegCoeffs weakQuadratic := by
  intro n
  simp [weakQuadratic, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one]
  split_ifs <;> norm_num

lemma weakQuadratic_ne_zero : weakQuadratic ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 2) h
  norm_num [weakQuadratic, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one] at hcoeff

lemma weakQuadratic_not_splits : ¬weakQuadratic.Splits := by
  simpa [weakQuadratic] using
    (quadraticPoly_not_splits_of_discrim_neg one_ne_zero (by norm_num [discrim]) :
      ¬((C 1 * X ^ 2 + C 1 * X + C 1) : ℝ[X]).Splits)

lemma weakQuadratic_not_sourceRealRooted : ¬IsSourceRealRooted weakQuadratic := by
  rintro (hzero | ⟨_, hsplits⟩)
  · exact weakQuadratic_ne_zero hzero
  · exact weakQuadratic_not_splits hsplits

lemma weakQuadratic_not_interl_self : ¬Interl weakQuadratic weakQuadratic := by
  intro h
  exact weakQuadratic_not_splits
    (h.toStrictInterl_of_ne weakQuadratic_ne_zero weakQuadratic_ne_zero).1.2

lemma weakQuadratic_not_interl_X_mul : ¬Interl weakQuadratic (X * weakQuadratic) := by
  intro h
  exact weakQuadratic_not_splits
    (h.toStrictInterl_of_ne weakQuadratic_ne_zero
      (mul_ne_zero X_ne_zero weakQuadratic_ne_zero)).1.2

private lemma not_isInterlacingSeq0Nonneg_of_eq_pair {out : List ℝ[X]} {p q : ℝ[X]}
    (hout : out = [p, q]) (hpq : ¬Interl p q) : ¬IsInterlacingSeq0Nonneg out := by
  intro h
  rw [hout] at h
  exact hpq (by simpa using isInterlacingSeq0_iff_pairwise.mp h.1)

private lemma weakInput (fs : List ℝ[X])
    (hpair : fs.Pairwise Interl) (hmem : ∀ f ∈ fs, f = 0 ∨ f = weakQuadratic) :
    IsInterlacingSeq0Nonneg fs := by
  constructor
  · exact isInterlacingSeq0_iff_pairwise.mpr hpair
  · intro f hf
    rcases hmem f hf with rfl | rfl
    · exact hasNonnegCoeffs_zero
    · exact weakQuadratic_hasNonnegCoeffs

/-- Checked counterexample for the false weak lower-partial-sum interface. -/
theorem weak_lowerPartialSums_counterexample :
    IsInterlacingSeq0Nonneg [weakQuadratic, 0] ∧
      ¬IsInterlacingSeq0Nonneg (lowerPartialSums [weakQuadratic, 0]) := by
  constructor
  · apply weakInput
    · simp [Interl]
    · simp
  · have hout : lowerPartialSums [weakQuadratic, 0] =
        [weakQuadratic, weakQuadratic] := by
      simp [lowerPartialSums]
    exact not_isInterlacingSeq0Nonneg_of_eq_pair hout weakQuadratic_not_interl_self

/-- Checked counterexample for the false weak upper-partial-sum interface. -/
theorem weak_upperPartialSums_counterexample :
    IsInterlacingSeq0Nonneg [0, weakQuadratic] ∧
      ¬IsInterlacingSeq0Nonneg (upperPartialSums [0, weakQuadratic]) := by
  constructor
  · apply weakInput
    · simp [Interl]
    · simp
  · have hout : upperPartialSums [0, weakQuadratic] =
        [weakQuadratic, weakQuadratic] := by
      simp [upperPartialSums, lowerPartialSums]
    exact not_isInterlacingSeq0Nonneg_of_eq_pair hout weakQuadratic_not_interl_self

/-- Checked counterexample for the false weak moving-window interface. -/
theorem weak_movingWindowSums_counterexample :
    IsInterlacingSeq0Nonneg [0, weakQuadratic, 0] ∧
      ¬IsInterlacingSeq0Nonneg (movingWindowSums 1 [0, weakQuadratic, 0]) := by
  constructor
  · apply weakInput
    · simp [Interl]
    · simp
  · have hout : movingWindowSums 1 [0, weakQuadratic, 0] =
        [weakQuadratic, weakQuadratic] := by
      norm_num [movingWindowSums, List.range_succ]
    exact not_isInterlacingSeq0Nonneg_of_eq_pair hout weakQuadratic_not_interl_self

/-- Checked counterexample for the false weak shifted-split-sum interface. -/
theorem weak_xShiftedSplitSums_counterexample :
    IsInterlacingSeq0Nonneg [weakQuadratic] ∧
      ¬IsInterlacingSeq0Nonneg (xShiftedSplitSums [weakQuadratic]) := by
  constructor
  · apply weakInput <;> simp
  · have hout : xShiftedSplitSums [weakQuadratic] =
        [weakQuadratic, X * weakQuadratic] := by
      norm_num [xShiftedSplitSums, List.range_succ]
    exact not_isInterlacingSeq0Nonneg_of_eq_pair hout weakQuadratic_not_interl_X_mul

/-- A singleton is non-vacuous for the source predicate. -/
theorem weakQuadratic_not_sourceInterlacingSeq :
    ¬IsInterlacingSeq [weakQuadratic] := by
  exact fun h => weakQuadratic_not_sourceRealRooted (h.realRooted weakQuadratic (by simp))

end HosterStump
end RealRooted
