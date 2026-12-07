module

public import RealRooted.MultivariateStability.HomogeneousMultiplier
import RealRooted.MultivariateStability.Diagonal
import RealRooted.SamePhaseStability.Nonnegative
import RealRooted.FiniteFreeRootCount

/-!
# Powered triangular recurrences and their refinements

We define the refinements by their last-step recurrences, without lattice-path enumeration.
The index `m` counts steps after the initial height; variable `i : Fin m` records height
`n₀ + 1 + i`. The balancing identity and Jensen criterion are those of Section 3, including
Remark `stab:general-arrays`, of U. Shankar, *Multivariate stability of powered triangular
recurrences and parametrised Eulerian polynomials*, arXiv:2609.15651.
-/

@[expose] public section

noncomputable section

open _root_.MvPolynomial
open scoped BigOperators

namespace RealRooted.PoweredTriangular

/-- The six affine coefficients together with the initial vertex. -/
structure AffineParameters where
  /-- The north weight's height slope. -/
  alpha : ℝ
  /-- The north weight's rank slope. -/
  beta : ℝ
  /-- The north weight's constant. -/
  gamma : ℝ
  /-- The cross weight's height slope. -/
  alpha' : ℝ
  /-- The cross weight's rank slope. -/
  beta' : ℝ
  /-- The cross weight's constant. -/
  gamma' : ℝ
  /-- The initial height. -/
  initialHeight : ℕ
  /-- The initial rank. -/
  initialRank : ℕ

/-- The affine north weight `c(n,k)`. -/
def AffineParameters.northWeight (p : AffineParameters) (n k : ℕ) : ℝ :=
  p.alpha * n + p.beta * k + p.gamma

/-- The affine cross weight `d(n,k)`. -/
def AffineParameters.crossWeight (p : AffineParameters) (n k : ℕ) : ℝ :=
  p.alpha' * n + p.beta' * k + p.gamma'

/-- The outgoing north weight after `m` steps and `j` cross steps. -/
def AffineParameters.north (p : AffineParameters) (m j : ℕ) : ℝ :=
  p.northWeight (p.initialHeight + m + 1) (p.initialRank + j)

/-- The outgoing cross weight; its endpoint rank includes the essential extra one. -/
def AffineParameters.cross (p : AffineParameters) (m j : ℕ) : ℝ :=
  p.crossWeight (p.initialHeight + m + 1) (p.initialRank + j + 1)

/-- The powered triangular array, with rank measured from its initial vertex. -/
def entry (a b : ℕ → ℕ → ℝ) (ℓ : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, 0 => a m 0 ^ ℓ * entry a b ℓ m 0
  | m + 1, j + 1 =>
      a m (j + 1) ^ ℓ * entry a b ℓ m (j + 1) + b m j ^ ℓ * entry a b ℓ m j

/-- The cross-step refinement `F`, defined by its powered last-step recurrence. -/
def crossStep (a b : ℕ → ℕ → ℝ) (ℓ : ℕ) : (m : ℕ) → MvPolynomial (Fin m) ℝ
  | 0 => 1
  | m + 1 =>
      rename Fin.castSucc (homogeneousDiagonal (fun j => a m j ^ ℓ) (crossStep a b ℓ m)) +
        X (Fin.last m) *
          rename Fin.castSucc (homogeneousDiagonal (fun j => b m j ^ ℓ) (crossStep a b ℓ m))

/-- The normalization at a given height, including the empty product. -/
def normalization (a b : ℕ → ℕ → ℝ) (m j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, b m i / a m i

/-- The restoring multiplier at a height reached after `m` steps. -/
def restoringWeight (a b : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, j => normalization a b m j

/-- The common multiplier for either normalized outgoing step. -/
def transition (a b : ℕ → ℕ → ℝ) (m j : ℕ) : ℝ :=
  a m j * restoringWeight a b m j / restoringWeight a b (m + 1) j

/-- The balanced refinement `P`, defined by its normalized last-step recurrence. -/
def balanced (lam : ℕ → ℕ → ℝ) (ℓ : ℕ) : (m : ℕ) → MvPolynomial (Fin m) ℝ
  | 0 => 1
  | m + 1 =>
      (1 + X (Fin.last m)) *
        rename Fin.castSucc (homogeneousDiagonal (fun j => lam m j ^ ℓ) (balanced lam ℓ m))

/-- The normalized cross-step refinement for arbitrary outgoing weights. -/
def normalizedCrossStep (a b : ℕ → ℕ → ℝ) (ℓ m : ℕ) : MvPolynomial (Fin m) ℝ :=
  balanced (transition a b) ℓ m

/-- A balanced refinement has total degree at most its number of steps. -/
theorem totalDegree_balanced_le (lam : ℕ → ℕ → ℝ) (ℓ m : ℕ) :
    (balanced lam ℓ m).totalDegree ≤ m := by
  induction m with
  | zero => simp [balanced]
  | succ m ih =>
      apply (totalDegree_mul _ _).trans
      have hlinear : (1 + X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℝ).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp) (by simp))
      have hold : (rename Fin.castSucc (homogeneousDiagonal (fun j => lam m j ^ ℓ)
          (balanced lam ℓ m))).totalDegree ≤ m :=
        (totalDegree_rename_le Fin.castSucc _).trans
          ((totalDegree_homogeneousDiagonal_le _ _).trans ih)
      change ((1 + X (Fin.last m)).totalDegree +
        (rename Fin.castSucc (homogeneousDiagonal (fun j => lam m j ^ ℓ)
          (balanced lam ℓ m))).totalDegree) ≤ m + 1
      lia

/-- Nonnegative accessible transition weights give nonnegative balanced refinements. -/
theorem hasNonnegCoeffs_balanced (lam : ℕ → ℕ → ℝ) (ℓ : ℕ)
    (hlam : ∀ m j, j ≤ m → 0 ≤ lam m j) (m : ℕ) :
    (balanced lam ℓ m).HasNonnegCoeffs := by
  induction m with
  | zero => exact MvPolynomial.HasNonnegCoeffs.one
  | succ m ih =>
      have hnn := ih.homogeneousDiagonal_of_nonneg fun j hj =>
        pow_nonneg (hlam m j (hj.trans (totalDegree_balanced_le lam ℓ m))) ℓ
      exact (MvPolynomial.HasNonnegCoeffs.one.add
        (MvPolynomial.HasNonnegCoeffs.X _)).mul
        (hnn.rename_of_injective (Fin.castSucc_injective m))

/-- Positive transition weights with PF Jensen polynomials give stable balanced refinements
at every height. This is the induction used in Shankar's general-array criterion. -/
theorem mvRealStable_balanced (lam : ℕ → ℕ → ℝ) (ℓ : ℕ)
    (hlam : ∀ m j, j ≤ m → 0 < lam m j)
    (hJ : ∀ m, IsPFPolynomial (jensenPolynomial m (fun j => lam m j ^ ℓ))) (m : ℕ) :
    MvRealStable (balanced lam ℓ m) := by
  induction m with
  | zero => exact MvRealStable.one
  | succ m ih =>
      have hnn := hasNonnegCoeffs_balanced lam ℓ (fun m j hj => (hlam m j hj).le) m
      have hdiag := ih.homogeneousDiagonal hnn (totalDegree_balanced_le lam ℓ m)
        (hJ m) (fun j hj => (pow_pos (hlam m j hj) ℓ).ne')
      have hlinear : MvRealStable
          (1 + X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℝ) := by
        intro z hz
        simp only [complexifyMv, map_add, map_one, MvPolynomial.map_X,
          MvPolynomial.eval_X]
        exact ne_of_apply_ne Complex.im (by simpa using (hz (Fin.last m)).ne')
      exact hlinear.mul (hdiag.rename Fin.castSucc)

/-- The two last-step balancing identities identify a restored balanced refinement with `F`. -/
theorem homogeneousDiagonal_balanced_eq_crossStep
    (a b lam w : ℕ → ℕ → ℝ) (ℓ : ℕ) (hw : w 0 0 = 1)
    (ha : ∀ m j, j ≤ m → w (m + 1) j * lam m j = a m j * w m j)
    (hb : ∀ m j, j ≤ m → w (m + 1) (j + 1) * lam m j = b m j * w m j)
    (m : ℕ) :
    homogeneousDiagonal (fun j => w m j ^ ℓ) (balanced lam ℓ m) = crossStep a b ℓ m := by
  induction m with
  | zero =>
      change homogeneousDiagonal (fun j => w 0 j ^ ℓ) (C 1) = C 1
      rw [homogeneousDiagonal_C, hw, one_pow, one_mul]
  | succ m ih =>
      rw [balanced, add_mul, one_mul, homogeneousDiagonal_add,
        homogeneousDiagonal_X_mul, homogeneousDiagonal_rename,
        homogeneousDiagonal_rename, homogeneousDiagonal_comp, homogeneousDiagonal_comp,
        crossStep, ← ih, homogeneousDiagonal_comp, homogeneousDiagonal_comp]
      congr 1
      · apply congrArg (rename Fin.castSucc)
        apply homogeneousDiagonal_congr
        intro j hj
        rw [← mul_pow, ← mul_pow, ha m j (hj.trans (totalDegree_balanced_le lam ℓ m))]
      · apply congrArg (fun Q => X (Fin.last m) * rename Fin.castSucc Q)
        apply homogeneousDiagonal_congr
        intro j hj
        rw [← mul_pow, ← mul_pow, hb m j (hj.trans (totalDegree_balanced_le lam ℓ m))]

/-- The diagonal coefficients satisfy exactly the original triangular recurrence. -/
theorem coeff_diagonal_crossStep (a b : ℕ → ℕ → ℝ) (ℓ m j : ℕ) :
    (MvPolynomial.diagonal (crossStep a b ℓ m)).coeff j = entry a b ℓ m j := by
  induction m generalizing j with
  | zero =>
      cases j <;> simp [crossStep, entry, Polynomial.coeff_one]
  | succ m ih =>
      rw [crossStep, diagonal_add, diagonal_mul, diagonal_X, diagonal_rename,
        diagonal_rename, diagonal_homogeneousDiagonal, diagonal_homogeneousDiagonal]
      cases j with
      | zero =>
          simp only [Polynomial.coeff_add, coeff_diagonalOperator,
            Polynomial.coeff_X_mul_zero, ih, add_zero, entry]
      | succ j =>
          simp only [Polynomial.coeff_add, coeff_diagonalOperator,
            Polynomial.coeff_X_mul, ih, entry]

/-- Entries beyond the last accessible rank vanish. -/
theorem entry_eq_zero_of_lt (a b : ℕ → ℕ → ℝ) (ℓ : ℕ) :
    ∀ m j, m < j → entry a b ℓ m j = 0 := by
  intro m
  induction m with
  | zero => intro j hj; simp only [entry, ite_eq_right (by lia : j ≠ 0)]
  | succ m ih =>
      intro j hj
      cases j with
      | zero => lia
      | succ j => simp only [entry, ih j (by lia), ih (j + 1) (by lia),
          mul_zero, add_zero]

/-- The shifted row polynomial of the powered triangular array. -/
def rowPolynomial (a b : ℕ → ℕ → ℝ) (ℓ m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (entry a b ℓ m j)

/-- The row polynomial has the triangular entries as its coefficients at every index. -/
theorem coeff_rowPolynomial (a b : ℕ → ℕ → ℝ) (ℓ m j : ℕ) :
    (rowPolynomial a b ℓ m).coeff j = entry a b ℓ m j := by
  classical
  simp only [rowPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hj : j < m + 1
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, entry_eq_zero_of_lt a b ℓ m j (by lia)]

/-- Identifying all height variables gives the shifted triangular row polynomial. -/
theorem diagonal_crossStep (a b : ℕ → ℕ → ℝ) (ℓ m : ℕ) :
    MvPolynomial.diagonal (crossStep a b ℓ m) = rowPolynomial a b ℓ m := by
  ext j
  rw [coeff_diagonal_crossStep, coeff_rowPolynomial]

/-- Normalizing one additional cross step multiplies by its weight ratio. -/
theorem normalization_succ (a b : ℕ → ℕ → ℝ) (m j : ℕ) :
    normalization a b m (j + 1) = normalization a b m j * (b m j / a m j) := by
  exact Finset.prod_range_succ _ _

/-- Positive outgoing weights give positive normalization on every accessible degree. -/
theorem normalization_pos (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (m j : ℕ) (hj : j ≤ m + 1) : 0 < normalization a b m j := by
  apply Finset.prod_pos
  intro i hi
  have him : i ≤ m := by have := Finset.mem_range.mp hi; lia
  exact div_pos (hb m i him) (ha m i him)

/-- The restoring multiplier is positive on the accessible degrees at its own height. -/
theorem restoringWeight_pos (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (m j : ℕ) (hj : j ≤ m) : 0 < restoringWeight a b m j := by
  cases m with
  | zero => exact zero_lt_one
  | succ m => exact normalization_pos a b ha hb m j hj

/-- The common normalized transition is positive. -/
theorem transition_pos (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (m j : ℕ) (hj : j ≤ m) : 0 < transition a b m j := by
  exact div_pos (mul_pos (ha m j hj) (restoringWeight_pos a b ha hb m j hj))
    (restoringWeight_pos a b ha hb (m + 1) j (by lia))

/-- Restoring homogeneous components of the normalized recurrence recovers the original
cross-step refinement for arbitrary positive triangular weights. -/
theorem homogeneousDiagonal_normalizedCrossStep (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (ℓ m : ℕ) :
    homogeneousDiagonal (fun j => restoringWeight a b m j ^ ℓ)
      (normalizedCrossStep a b ℓ m) = crossStep a b ℓ m := by
  apply homogeneousDiagonal_balanced_eq_crossStep a b (transition a b) (restoringWeight a b)
    ℓ rfl
  · intro m j hj
    unfold transition
    exact mul_div_cancel₀ _ (restoringWeight_pos a b ha hb (m + 1) j (by lia)).ne'
  · intro m j hj
    change normalization a b m (j + 1) *
      (a m j * restoringWeight a b m j / normalization a b m j) = _
    rw [normalization_succ]
    have hw := (normalization_pos a b ha hb m j (by lia)).ne'
    have hane := (ha m j hj).ne'
    field_simp

/-- The Jensen certificate for normalized transitions proves stability of `P` at all heights. -/
theorem mvRealStable_normalizedCrossStep_of_jensen (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (ℓ : ℕ) (hJ : ∀ m,
      IsPFPolynomial (jensenPolynomial m (fun j => transition a b m j ^ ℓ))) (m : ℕ) :
    MvRealStable (normalizedCrossStep a b ℓ m) :=
  mvRealStable_balanced _ ℓ (transition_pos a b ha hb) hJ m

/-- Shankar's general-array criterion: Jensen certificates for transition and restoration
prove stability of the original cross-step refinement. -/
theorem mvRealStable_crossStep_of_jensen (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (ℓ : ℕ) (hJ : ∀ m,
      IsPFPolynomial (jensenPolynomial m (fun j => transition a b m j ^ ℓ)))
    (hW : ∀ m,
      IsPFPolynomial (jensenPolynomial m (fun j => restoringWeight a b m j ^ ℓ))) (m : ℕ) :
    MvRealStable (crossStep a b ℓ m) := by
  rw [← homogeneousDiagonal_normalizedCrossStep a b ha hb]
  exact (mvRealStable_normalizedCrossStep_of_jensen a b ha hb ℓ hJ m).homogeneousDiagonal
    (hasNonnegCoeffs_balanced _ ℓ (fun m j hj => (transition_pos a b ha hb m j hj).le) m)
    (totalDegree_balanced_le _ ℓ m) (hW m)
    (fun j hj => (pow_pos (restoringWeight_pos a b ha hb m j hj) ℓ).ne')

/-- The constant entry stays strictly positive under positive north weights. -/
theorem entry_zero_pos (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m, 0 < a m 0) (ℓ m : ℕ) : 0 < entry a b ℓ m 0 := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos (pow_pos (ha m) ℓ) ih

/-- Positive outgoing weights give coefficientwise nonnegative cross-step refinements. -/
theorem hasNonnegCoeffs_crossStep (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (ℓ m : ℕ) : (crossStep a b ℓ m).HasNonnegCoeffs := by
  rw [← homogeneousDiagonal_normalizedCrossStep a b ha hb]
  apply MvPolynomial.HasNonnegCoeffs.homogeneousDiagonal_of_nonneg
    (hasNonnegCoeffs_balanced _ ℓ
      (fun m j hj => (transition_pos a b ha hb m j hj).le) m)
  intro j hj
  exact (pow_pos (restoringWeight_pos a b ha hb m j
    (hj.trans (totalDegree_balanced_le _ ℓ m))) ℓ).le

/-- The general-array Jensen criterion gives a real-rooted row with strictly negative roots. -/
theorem rowPolynomial_roots_of_jensen (a b : ℕ → ℕ → ℝ)
    (ha : ∀ m j, j ≤ m → 0 < a m j) (hb : ∀ m j, j ≤ m → 0 < b m j)
    (ℓ : ℕ) (hJ : ∀ m,
      IsPFPolynomial (jensenPolynomial m (fun j => transition a b m j ^ ℓ)))
    (hW : ∀ m,
      IsPFPolynomial (jensenPolynomial m (fun j => restoringWeight a b m j ^ ℓ))) (m : ℕ) :
    (rowPolynomial a b ℓ m).Splits ∧
      ∀ r ∈ (rowPolynomial a b ℓ m).roots, r < 0 := by
  have hs : (rowPolynomial a b ℓ m).Splits := by
    rw [← diagonal_crossStep]
    exact (mvRealStable_crossStep_of_jensen a b ha hb ℓ hJ hW m).diagonal_splits
  have hnn : HasNonnegCoeffs (rowPolynomial a b ℓ m) := by
    rw [← diagonal_crossStep, ← commonPhaseRestriction_one_eq_diagonal]
    exact commonPhaseRestriction_hasNonnegCoeffs (hasNonnegCoeffs_crossStep a b ha hb ℓ m)
      (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨hs, (IsPFPolynomial.of_realRooted_nonneg hnn hs).roots_neg_of_coeff_zero_ne
    (by rw [coeff_rowPolynomial]; exact (entry_zero_pos a b (fun m => ha m 0 (by lia)) ℓ m).ne')⟩

end RealRooted.PoweredTriangular
