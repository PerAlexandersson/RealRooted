module

public import RealRooted.TetradiagonalProducts
public import RealRooted.TetradiagonalContinuants
import RealRooted.TetradiagonalFactorizations
import RealRooted.OscillatoryInterlacing
import Mathlib.Tactic

/-!
# Finite positive-pivot tetradiagonal certificates

These interfaces impose conditions only on a specified finite section. They
complement the uniform sequence criterion of RealRooted issue #2102 and the
unpublished manuscript `four-term-factorization-criterion.md`, Sections 2--5.
The coefficient equations are equivalent to the elimination quotients whenever
the visible upper pivots are positive.
-/

@[expose] public section

noncomputable section

namespace RealRooted

/-- Positive-pivot coefficient data on a section of dimension `N`. All pivot,
diagonal and lower-band conditions are restricted to entries visible in the section.
The convention `m 0 = 0` records the exceptional first subdiagonal. -/
def IsPositivePivotReconstructionOn (d s t ell m u : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ i, i < N → 0 < u i) ∧ m 0 = 0 ∧ (0 < N → d 0 = u 0) ∧
    (∀ i, i + 1 < N → d (i + 1) = u (i + 1) + ell i) ∧
    (∀ i, i + 1 < N → s (i + 1) = ell i * u i + m i) ∧
      ∀ i, i + 2 < N → t (i + 2) = m (i + 1) * u i

/-- Restricting uniform reconstruction to a finite section preserves its data. -/
theorem IsPositivePivotReconstruction.on {d s t ell m u : ℕ → ℝ}
    (h : IsPositivePivotReconstruction d s t ell m u) (N : ℕ) :
    IsPositivePivotReconstructionOn d s t ell m u N := by
  obtain ⟨hd0, hm0, hd, hs, ht⟩ := positivePivotReconstruction_coefficients h
  exact ⟨fun i _ => h.1 i, hm0, fun _ => hd0,
    fun i _ => hd i, fun i _ => hs i, fun i _ => ht i⟩

/-- Finite coefficient data restrict to every smaller leading section. -/
theorem IsPositivePivotReconstructionOn.mono {d s t ell m u : ℕ → ℝ} {M N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N) (hMN : M ≤ N) :
    IsPositivePivotReconstructionOn d s t ell m u M :=
  ⟨fun i hi => h.1 i (by lia), h.2.1, fun hM => h.2.2.1 (by lia),
    fun i hi => h.2.2.2.1 i (by lia), fun i hi => h.2.2.2.2.1 i (by lia),
    fun i hi => h.2.2.2.2.2 i (by lia)⟩

/-- On visible indices the finite coefficient data give exactly the division
recurrences of positive-pivot elimination. -/
theorem IsPositivePivotReconstructionOn.recurrences {d s t ell m u : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N) :
    (∀ i, i + 2 < N → m (i + 1) = t (i + 2) / u i) ∧
      (∀ i, i + 1 < N → ell i = (s (i + 1) - m i) / u i) ∧
        ∀ i, i + 1 < N → u (i + 1) = d (i + 1) - ell i := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (eq_div_iff (h.1 i (by lia)).ne').mpr (h.2.2.2.2.2 i hi).symm
  · intro i hi
    apply (eq_div_iff (h.1 i (by lia)).ne').mpr
    linarith [h.2.2.2.2.1 i hi]
  · intro i hi
    linarith [h.2.2.2.1 i hi]

/-- The uniform reconstruction condition is exactly finite reconstruction in
every dimension, with one common set of scalar sequences. -/
theorem isPositivePivotReconstruction_iff_on (d s t ell m u : ℕ → ℝ) :
    IsPositivePivotReconstruction d s t ell m u ↔
      ∀ N, IsPositivePivotReconstructionOn d s t ell m u N := by
  constructor
  · intro h N
    exact h.on N
  · intro h
    refine ⟨fun i => (h (i + 1)).1 i (by lia), ?_, (h 0).2.1, ?_, ?_, ?_⟩
    · exact ((h 1).2.2.1 (by lia)).symm
    · intro i
      exact ((h (i + 3)).recurrences).1 i (by lia)
    · intro i
      exact ((h (i + 2)).recurrences).2.1 i (by lia)
    · intro i
      exact ((h (i + 2)).recurrences).2.2 i (by lia)

/-- Finite elimination gives the exact product on that section. -/
theorem IsPositivePivotReconstructionOn.matrix_eq {d s t ell m u : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N) :
    tetradiagonalMatrix d s t N =
      lowerTwoBandMatrix ell m N * Matrix.upperBidiagonalFin N u (fun _ => 1) :=
  tetradiagonalMatrix_eq_lowerTwoBand_mul_upper N h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2

/-- The determinant formula requires only the finite elimination data. -/
theorem IsPositivePivotReconstructionOn.det_eq_prod {d s t ell m u : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N) :
    (tetradiagonalMatrix d s t N).det = ∏ i ∈ Finset.range N, u i := by
  rw [h.matrix_eq, det_lowerTwoBand_mul_upper]

/-- Every certified finite determinant is positive. -/
theorem IsPositivePivotReconstructionOn.det_pos {d s t ell m u : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N) :
    0 < (tetradiagonalMatrix d s t N).det := by
  rw [h.det_eq_prod]
  exact Finset.prod_pos fun i hi => h.1 i (Finset.mem_range.mp hi)

/-- The last pivot of a finite certificate is the successive determinant ratio. -/
theorem IsPositivePivotReconstructionOn.pivot_eq_det_ratio
    {d s t ell m u : ℕ → ℝ} {n : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u (n + 1)) :
    u n = (tetradiagonalMatrix d s t (n + 1)).det /
      (tetradiagonalMatrix d s t n).det := by
  have hn := h.mono (by lia : n ≤ n + 1)
  have hp : (∏ i ∈ Finset.range n, u i) ≠ 0 := by
    rw [← hn.det_eq_prod]
    exact hn.det_pos.ne'
  rw [h.det_eq_prod, hn.det_eq_prod, Finset.prod_range_succ]
  exact (mul_div_cancel_left₀ (u n) hp).symm

/-- Finite elimination followed by a finite lower split gives the finite
lower-lower-upper product. Neither certificate assumes success beyond the section. -/
theorem IsPositivePivotReconstructionOn.matrix_eq_of_splitOn
    {d s t ell m u a b : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N)
    (hab : IsNonnegativeLowerSplitOn ell m a b (N - 1)) :
    tetradiagonalMatrix d s t N =
      Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N :=
  tetradiagonalMatrix_eq_threeBidiagonalProduction_of_coefficients N h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hab

/-- The finite matrix equation and lower-split equations are equivalent for
nonnegative weights, using only the finite positive-pivot data. -/
theorem IsPositivePivotReconstructionOn.matrix_eq_iff_splitOn
    {d s t ell m u a b : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    tetradiagonalMatrix d s t N =
        Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N ↔
      IsNonnegativeLowerSplitOn ell m a b (N - 1) :=
  ⟨nonnegativeLowerSplitOn_of_matrix_eq h.1 h.2.2.2.1 h.2.2.2.2.2 ha hb,
    h.matrix_eq_of_splitOn⟩

/-- The finite matrix factorization exists exactly when every contained lower
continuant is nonnegative. Every hypothesis is confined to the finite section. -/
theorem IsPositivePivotReconstructionOn.exists_factorization_iff_continuants
    {d s t ell m u : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N)
    (hm : ∀ i, i < N - 1 → 0 ≤ m i) :
    (∃ a b, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      tetradiagonalMatrix d s t N =
        Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) ↔
      ∀ r k, r + k ≤ N - 1 → 0 ≤ lowerContinuant ell m r k := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    exact ((h.matrix_eq_iff_splitOn ha hb).mp he).lowerContinuant_nonneg
  · intro hK
    obtain ⟨a, b, hab⟩ :=
      (exists_nonnegativeLowerSplitOn_iff_continuants (N - 1) hm).mpr hK
    let a' i := if i < N - 1 then a i else 0
    let b' i := if i < N - 1 then b i else 0
    have ha' (i : ℕ) : 0 ≤ a' i := by
      dsimp only [a']
      split_ifs with hi
      · exact (hab.1 i hi).1
      · exact le_refl 0
    have hb' (i : ℕ) : 0 ≤ b' i := by
      dsimp only [b']
      split_ifs with hi
      · exact (hab.1 i hi).2.1
      · exact le_refl 0
    have hab' : IsNonnegativeLowerSplitOn ell m a' b' (N - 1) := by
      refine ⟨?_, ?_⟩
      · intro i hi
        simpa only [a', b', ite_eq_left hi] using hab.1 i hi
      · intro i hi
        simpa only [a', b', ite_eq_left hi, ite_eq_left (by lia : i < N - 1)] using hab.2 i hi
    exact ⟨a', b', ha', hb', h.matrix_eq_of_splitOn hab'⟩

/-- Specializing a uniform reconstruction to one section gives its finite
factorization criterion in terms of all contained continuants. -/
theorem IsPositivePivotReconstruction.exists_factorization_iff_continuants
    {d s t ell m u : ℕ → ℝ} (h : IsPositivePivotReconstruction d s t ell m u)
    (hm : ∀ i, 0 ≤ m i) (N : ℕ) :
    (∃ a b, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      tetradiagonalMatrix d s t N =
        Matrix.threeBidiagonalProduction (fun _ => 1) a (fun _ => 1) b u (fun _ => 1) N) ↔
      ∀ r k, r + k ≤ N - 1 → 0 ≤ lowerContinuant ell m r k :=
  (h.on N).exists_factorization_iff_continuants (fun i _ => hm i)

/-- A finite reconstruction with nonnegative interval continuants makes its
section totally nonnegative. Upper entries outside the section are irrelevant. -/
theorem IsPositivePivotReconstructionOn.isTotallyNonneg
    {d s t ell m u : ℕ → ℝ} {N : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u N)
    (hm : ∀ i, i < N - 1 → 0 ≤ m i)
    (hK : ∀ r k, r + k ≤ N - 1 → 0 ≤ lowerContinuant ell m r k) :
    (tetradiagonalMatrix d s t N).IsTotallyNonneg := by
  obtain ⟨a, b, ha, hb, he⟩ := h.exists_factorization_iff_continuants hm |>.mpr hK
  let u' i := if i < N then u i else 1
  have hu' (i : ℕ) : 0 ≤ u' i := by
    dsimp only [u']
    split_ifs with hi
    · exact (h.1 i hi).le
    · exact zero_le_one
  have hU : Matrix.upperBidiagonalFin N u' (fun _ => 1) =
      Matrix.upperBidiagonalFin N u (fun _ => 1) := by
    ext i j
    simp only [Matrix.upperBidiagonalFin_apply, u', ite_eq_left i.isLt]
  have hTN := Matrix.isTotallyNonneg_threeBidiagonalProduction
    (fun _ => 1) a (fun _ => 1) b u' (fun _ => 1) N
    (fun i => ⟨zero_le_one, ha i, zero_le_one, hb i, hu' i, zero_le_one⟩)
  rw [he]
  simpa only [Matrix.threeBidiagonalProduction, hU] using hTN

/-- A finite certificate and positive visible adjacent bands give strict leading
interlacing, simple roots, disjoint consecutive root sets and positive roots. -/
theorem IsPositivePivotReconstructionOn.polynomial_strictInterlaces
    {d s t ell m u : ℕ → ℝ} {n : ℕ}
    (h : IsPositivePivotReconstructionOn d s t ell m u (n + 1))
    (hm : ∀ i, i < n → 0 ≤ m i)
    (hK : ∀ r k, r + k ≤ n → 0 ≤ lowerContinuant ell m r k)
    (hs : ∀ i, i < n → 0 < s (i + 1)) :
    Interlaces (tetradiagonalPolynomial d s t n) (tetradiagonalPolynomial d s t (n + 1)) ∧
      (∀ x : ℝ, (tetradiagonalPolynomial d s t (n + 1)).IsRoot x →
        (tetradiagonalPolynomial d s t (n + 1)).rootMultiplicity x = 1) ∧
      (∀ x : ℝ, (tetradiagonalPolynomial d s t n).IsRoot x →
        (tetradiagonalPolynomial d s t n).rootMultiplicity x = 1) ∧
      (∀ x : ℝ, ¬ ((tetradiagonalPolynomial d s t (n + 1)).IsRoot x ∧
        (tetradiagonalPolynomial d s t n).IsRoot x)) ∧
      ∀ x ∈ (tetradiagonalPolynomial d s t (n + 1)).roots, 0 < x := by
  have hlead : (tetradiagonalMatrix d s t (n + 1)).submatrix
      Fin.castSucc Fin.castSucc = tetradiagonalMatrix d s t n := by
    ext i j
    rfl
  have hsuper (i : Fin n) :
      0 < tetradiagonalMatrix d s t (n + 1) i.castSucc i.succ := by
    simp [tetradiagonalMatrix]
  have hsub (i : Fin n) :
      0 < tetradiagonalMatrix d s t (n + 1) i.succ i.castSucc := by
    simpa [tetradiagonalMatrix, show i.val ≠ i.val + 1 + 1 by lia] using hs i.val i.isLt
  have hTN := h.isTotallyNonneg (by simpa only [Nat.add_sub_cancel] using hm)
    (by simpa only [Nat.add_sub_cancel] using hK)
  have hout := hTN.leading_charpoly_strictInterlaces h.det_pos.ne' hsuper hsub
  simpa only [hlead, ← tetradiagonalPolynomial_eq_charpoly] using hout

end RealRooted
