module

public import RealRooted.HurwitzMatrix

/-!
# Totally nonnegative windows do not give the Hurwitz Schur product

The Hadamard product multiplies two matrices entry by entry. We give two
totally nonnegative $3 \times 3$ matrices whose Hadamard product has determinant
$-2$. Thus entrywise multiplication does not preserve total nonnegativity,
even in size three. The same witnesses also make the corner-zeroed determinant
used by the Hurwitz-matrix calculation negative.

For infinite Hurwitz matrices, the corresponding Schur-product assertion also
fails; see `RealRooted.not_hurwitz_schurProduct_det_fin_three_nonneg`.

## References

See D. G. Wagner, "Total positivity of Hadamard products", J. Math. Anal. Appl. 163 (1992), 459–483.
-/

@[expose] public section

namespace RealRooted.TotallyNonnegativeHadamardObstruction

/-- A `StrictMono` map `Fin n → Fin 3` forces `n ≤ 3`. -/
theorem strictMono_fin_three_le {n : ℕ} {f : Fin n → Fin 3} (hf : StrictMono f) :
    n ≤ 3 := by
  simpa using Fintype.card_le_of_injective f hf.injective

/-- A `StrictMono` self-map of `Fin 3` is the identity, pointwise. -/
theorem strictMono_fin_three_eq {rows : Fin 3 → Fin 3} (h : StrictMono rows) :
    rows 0 = 0 ∧ rows 1 = 1 ∧ rows 2 = 2 := by
  have := Fin.lt_def.mp (h (show (0 : Fin 3) < 1 by simp))
  have := Fin.lt_def.mp (h (show (1 : Fin 3) < 2 by simp))
  grind

/-- First witness matrix. -/
def hadamardCounterexampleLeft : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 1, 1, 1; 1, 1, 1]

/-- Second witness matrix. -/
def hadamardCounterexampleRight : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 1, 1; 2, 2, 3; 0, 1, 2]

/-- A `3 × 3` matrix with nonnegative entries, `2 × 2` minors and determinant is TN. -/
private theorem isTotallyNonneg_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ} (h1 : ∀ r c, 0 ≤ M r c)
    (h2 : ∀ r₀ r₁ c₀ c₁, r₀ < r₁ → c₀ < c₁ → 0 ≤ M r₀ c₀ * M r₁ c₁ - M r₀ c₁ * M r₁ c₀)
    (h3 : 0 ≤ M.det) : M.IsTotallyNonneg := fun n rows cols hrows hcols => by
  change 0 ≤ (M.submatrix rows cols).det
  have hn : n ≤ 3 := strictMono_fin_three_le hrows
  interval_cases n
  · norm_num
  · simpa [Matrix.det_fin_one] using h1 _ _
  · simpa [Matrix.det_fin_two] using
      h2 _ _ _ _ (hrows (show (0 : Fin 2) < 1 by decide)) (hcols (show (0 : Fin 2) < 1 by decide))
  · obtain ⟨r0, r1, r2⟩ := strictMono_fin_three_eq hrows
    obtain ⟨c0, c1, c2⟩ := strictMono_fin_three_eq hcols
    simpa [Matrix.det_fin_three, r0, r1, r2, c0, c1, c2] using h3

/-- The first witness matrix is totally nonnegative. -/
theorem hadamardCounterexampleLeft_isTotallyNonneg :
    hadamardCounterexampleLeft.IsTotallyNonneg :=
  isTotallyNonneg_fin_three
    (fun r c => by fin_cases r <;> fin_cases c <;> norm_num [hadamardCounterexampleLeft])
    (fun r₀ r₁ c₀ c₁ hr hc => by
      fin_cases r₀ <;> fin_cases r₁ <;> fin_cases c₀ <;> fin_cases c₁ <;>
        (revert hr hc; norm_num [hadamardCounterexampleLeft]))
    (by simp [Matrix.det_fin_three, hadamardCounterexampleLeft])

/-- The second witness matrix is totally nonnegative. -/
theorem hadamardCounterexampleRight_isTotallyNonneg :
    hadamardCounterexampleRight.IsTotallyNonneg :=
  isTotallyNonneg_fin_three
    (fun r c => by fin_cases r <;> fin_cases c <;> norm_num [hadamardCounterexampleRight])
    (fun r₀ r₁ c₀ c₁ hr hc => by
      fin_cases r₀ <;> fin_cases r₁ <;> fin_cases c₀ <;> fin_cases c₁ <;>
        (revert hr hc; norm_num [hadamardCounterexampleRight]))
    (by norm_num [Matrix.det_fin_three, hadamardCounterexampleRight])

/-- The Hadamard product of the two witness matrices has determinant `-2`. -/
theorem hadamard_det_eq :
    (Matrix.of fun i j =>
      hadamardCounterexampleLeft i j * hadamardCounterexampleRight i j).det = -2 := by
  simp [Matrix.det_fin_three, hadamardCounterexampleLeft, hadamardCounterexampleRight]
  norm_num

/-- Totally nonnegative `3` by `3` matrices need not have a totally
nonnegative Hadamard product. -/
theorem exists_totallyNonneg_hadamard_det_neg :
    ∃ a b : Matrix (Fin 3) (Fin 3) ℝ,
      a.IsTotallyNonneg ∧ b.IsTotallyNonneg ∧
        (Matrix.of fun i j => a i j * b i j).det < 0 :=
  ⟨hadamardCounterexampleLeft, hadamardCounterexampleRight,
    hadamardCounterexampleLeft_isTotallyNonneg,
    hadamardCounterexampleRight_isTotallyNonneg,
    by norm_num [hadamard_det_eq]⟩

/-- The `3 × 3` Hadamard determinant with the top-right corner contribution
deleted. -/
def hadamardCornerZeroedDet (a b : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (a 0 0 * b 0 0) *
      ((a 1 1 * b 1 1) * (a 2 2 * b 2 2) - (a 1 2 * b 1 2) * (a 2 1 * b 2 1)) -
    (a 0 1 * b 0 1) *
      ((a 1 0 * b 1 0) * (a 2 2 * b 2 2) - (a 1 2 * b 1 2) * (a 2 0 * b 2 0))

/-- The corner-zeroed Hadamard determinant of the witnesses is `-2`. -/
theorem hadamardCornerZeroedDet_eq :
    hadamardCornerZeroedDet hadamardCounterexampleLeft hadamardCounterexampleRight = -2 := by
  simp [hadamardCornerZeroedDet, hadamardCounterexampleLeft, hadamardCounterexampleRight]
  norm_num

/-- Even the corner-zeroed Hadamard determinant can be negative for totally
nonnegative windows. -/
theorem exists_totallyNonneg_hadamardCornerZeroed_neg :
    ∃ a b : Matrix (Fin 3) (Fin 3) ℝ,
      a.IsTotallyNonneg ∧ b.IsTotallyNonneg ∧ hadamardCornerZeroedDet a b < 0 :=
  ⟨hadamardCounterexampleLeft, hadamardCounterexampleRight,
    hadamardCounterexampleLeft_isTotallyNonneg,
    hadamardCounterexampleRight_isTotallyNonneg,
    by norm_num [hadamardCornerZeroedDet_eq]⟩

end RealRooted.TotallyNonnegativeHadamardObstruction
