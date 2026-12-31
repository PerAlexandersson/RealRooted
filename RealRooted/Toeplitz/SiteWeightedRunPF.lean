module

public import RealRooted.Toeplitz.SiteWeightedRunRoots
public import RealRooted.EdreiThoma.CanonicalProduct
import RealRooted.PFPolynomial.Closure
import RealRooted.EdreiThoma.CoeffRepresentation

/-!
# Site-weighted run polynomials of Pólya-frequency kernels

This file continues `RealRooted.Toeplitz.SiteWeightedRunRoots` (issue #2485). There the
site-weighted run polynomial `B_N(t) = Z_N(a₀ t, …, a_{N-1} t)` was shown to have only
negative real roots, and consecutive rows to interlace, whenever the run weights are
`u_k = e₁ᵀ Aᵏ 𝟙` for a finite `TP2` matrix `A` with decreasing columns. Here we discharge that
hypothesis for Pólya-frequency kernels.

* **Rational kernels.** Let `H(z) = ∏_{l < m} φ_l(z)`, where each letter factor `φ_l` is either
  `1 + w_l z` or `1 / (1 - w_l z)` with `w_l ≥ 0` (`rationalRunSeries`). With an initial state
  `0` followed by one state per letter, the matrix with entries `A_{ij} = w_j` when `i < j`, or
  `i = j` for a repeatable letter `j`, and `0` otherwise (`rationalRunMatrix`) has columns that
  are constant up to a weakly increasing cutoff, hence is `TP2` with decreasing columns, and
  `e₀ᵀ Aᵏ 𝟙 = [zᵏ] H(z)` (`runKernel_rationalRunMatrix`): walks from state `0` are the weakly
  increasing words allowed by `H`. The proof checks that the generating series of the walks
  from each state satisfy the transfer equations, by a telescoping sum over the letters.
* **Coefficient limits.** For fixed `N` the coefficients of `B_N` are polynomial in
  `u₀, …, u_N`; the bounded-degree closure of Pólya-frequency polynomials and of their
  interlacing (`RealRooted.PFPolynomial.Closure`) passes the whole certificate to pointwise
  limits of kernels (`siteWeightedRunCertificate_of_tendsto`).
* **Edrei--Thoma kernels.** The finite approximations `canonicalPrefixProduct` of the
  Edrei--Thoma product `e^{γ z} ∏ (1 + αᵢ z) / ∏ (1 - βᵢ z)` are rational run series (the
  exponential is `(1 + γ z / M)^M`), so every kernel `u_k = [zᵏ] e^{γ z} ∏ (1 + αᵢ z) /
  ∏ (1 - βᵢ z)` with `γ, αᵢ, βᵢ ≥ 0` and `∑ (αᵢ + βᵢ) < ∞` has negative real-rooted, interlacing
  site-weighted run polynomials (`siteWeightedRunCertificate_canonicalProduct`).
* **Pólya-frequency kernels.** By the Edrei--Thoma theorem, in the formal form
  `RealRooted.IsPolyaFreqSeq.exists_eq_coeff_canonicalProduct`, this covers every
  Pólya-frequency sequence `u` with `u₀ = 1` (`siteWeightedRunCertificate_of_isPolyaFreqSeq`).

Zero site weights are allowed throughout.
-/

@[expose] public section

open Filter Matrix Topology
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace RealRooted

/-! ### The certificate -/

/-- The conclusions of the site-weighted run theorem at length `N`: `B_N(0) = 1`, degree at
most `N`, nonnegative coefficients, only negative real roots, and `B_N ≪ B_{N+1}`. -/
def SiteWeightedRunCertificate (u a : ℕ → ℝ) (N : ℕ) : Prop :=
  (siteWeightedRunPolynomial u a N).coeff 0 = 1 ∧
    (siteWeightedRunPolynomial u a N).natDegree ≤ N ∧
    HasNonnegCoeffs (siteWeightedRunPolynomial u a N) ∧
    IsRealRootedIn (Set.Iio 0) (siteWeightedRunPolynomial u a N) ∧
    StrictInterl (siteWeightedRunPolynomial u a N) (siteWeightedRunPolynomial u a (N + 1))

/-! ### Rational run series -/

/-- The generating factor of a letter of weight `w`: `1 + w X` for a non-repeatable letter
(`e = false`) and `1 / (1 - w X)` for a repeatable one (`e = true`). -/
def runLetterFactor (w : ℝ) (e : Bool) : PowerSeries ℝ :=
  if e then EdreiThoma.geometricFactor w else 1 + PowerSeries.C w * PowerSeries.X

/-- The rational series `∏_{l < m} φ_l`, the product of the letter factors of the weights
`w l` and repeatability flags `e l`. -/
def rationalRunSeries (m : ℕ) (w : ℕ → ℝ) (e : ℕ → Bool) : PowerSeries ℝ :=
  ∏ l ∈ Finset.range m, runLetterFactor (w l) (e l)

/-- A rational run series: a finite product of factors `1 + w X` and `1 / (1 - w X)` with
`w ≥ 0`. -/
def IsRationalRunSeries (H : PowerSeries ℝ) : Prop :=
  ∃ (m : ℕ) (w : ℕ → ℝ) (e : ℕ → Bool), (∀ l, 0 ≤ w l) ∧ H = rationalRunSeries m w e

namespace IsRationalRunSeries

/-- The series `1` is a rational run series (no letters). -/
protected theorem one : IsRationalRunSeries 1 :=
  ⟨0, fun _ => 0, fun _ => false, fun _ => le_rfl, by simp [rationalRunSeries]⟩

/-- Rational run series are closed under products (concatenate the letters). -/
protected theorem mul {H₁ H₂ : PowerSeries ℝ} (h₁ : IsRationalRunSeries H₁)
    (h₂ : IsRationalRunSeries H₂) : IsRationalRunSeries (H₁ * H₂) := by
  obtain ⟨m₁, w₁, e₁, hw₁, rfl⟩ := h₁
  obtain ⟨m₂, w₂, e₂, hw₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, fun l => if l < m₁ then w₁ l else w₂ (l - m₁),
    fun l => if l < m₁ then e₁ l else e₂ (l - m₁), fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hw₁ l, hw₂ _]
  · simp only [rationalRunSeries]
    rw [Finset.prod_range_add]
    congr 1
    · exact Finset.prod_congr rfl fun l hl => by simp [Finset.mem_range.mp hl]
    · exact Finset.prod_congr rfl fun l _ => by simp

/-- Finite products of rational run series are rational run series. -/
protected theorem prod {ι : Type*} (s : Finset ι) {F : ι → PowerSeries ℝ}
    (hF : ∀ i ∈ s, IsRationalRunSeries (F i)) : IsRationalRunSeries (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRationalRunSeries.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- Natural powers of rational run series are rational run series. -/
protected theorem pow {H : PowerSeries ℝ} (h : IsRationalRunSeries H) (n : ℕ) :
    IsRationalRunSeries (H ^ n) := by
  simpa using IsRationalRunSeries.prod (Finset.range n) fun _ _ => h

end IsRationalRunSeries

/-- The factor `1 + w X`, `w ≥ 0`, is a rational run series. -/
theorem isRationalRunSeries_one_add_C_mul_X {w : ℝ} (hw : 0 ≤ w) :
    IsRationalRunSeries (1 + PowerSeries.C w * PowerSeries.X) :=
  ⟨1, fun _ => w, fun _ => false, fun _ => hw, by simp [rationalRunSeries, runLetterFactor]⟩

/-- The geometric factor `1 / (1 - w X)`, `w ≥ 0`, is a rational run series. -/
theorem isRationalRunSeries_geometricFactor {w : ℝ} (hw : 0 ≤ w) :
    IsRationalRunSeries (EdreiThoma.geometricFactor w) :=
  ⟨1, fun _ => w, fun _ => true, fun _ => hw, by simp [rationalRunSeries, runLetterFactor]⟩

/-! ### The matrix model -/

/-- The cutoff of column `j` of `rationalRunMatrix`: column `0` vanishes, and the column of the
letter `j - 1` is supported on the states `i < j`, or `i ≤ j` for a repeatable letter. -/
def rationalRunCut (e : ℕ → Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0 else j + if e (j - 1) then 1 else 0

/-- The transfer matrix of a rational run series on the states `0, 1, …, m`: state `0` is
initial and state `j ≥ 1` records the letter `j - 1`. The entry `(i, j)` is `w (j - 1)` when
`i < rationalRunCut e j` and `0` otherwise. -/
def rationalRunMatrix (m : ℕ) (w : ℕ → ℝ) (e : ℕ → Bool) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => if (i : ℕ) < rationalRunCut e j then w (j - 1) else 0

/-- The column cutoffs weakly increase. -/
lemma rationalRunCut_le_of_lt (e : ℕ → Bool) {j j' : ℕ} (h : j < j') :
    rationalRunCut e j ≤ rationalRunCut e j' := by
  unfold rationalRunCut
  split_ifs <;> lia

/-- The cutoff of the column of the letter `l`. -/
lemma rationalRunCut_succ (e : ℕ → Bool) (l : ℕ) :
    rationalRunCut e (l + 1) = l + 1 + if e l then 1 else 0 := by
  simp [rationalRunCut]

variable {m : ℕ} {w : ℕ → ℝ}

/-- The transfer matrix of a rational run series has nonnegative entries. -/
lemma rationalRunMatrix_nonneg (hw : ∀ l, 0 ≤ w l) (e : ℕ → Bool) (i j : Fin (m + 1)) :
    0 ≤ rationalRunMatrix m w e i j := by
  simp only [rationalRunMatrix, Matrix.of_apply]
  split_ifs
  exacts [hw _, le_rfl]

/-- The transfer matrix of a rational run series is `TP2`: its columns are constant up to a
weakly increasing cutoff. -/
theorem isTP2_rationalRunMatrix (hw : ∀ l, 0 ≤ w l) (e : ℕ → Bool) :
    (rationalRunMatrix m w e).IsTP2 := by
  refine ⟨rationalRunMatrix_nonneg hw e, fun i₁ i₂ j₁ j₂ hi hj => ?_⟩
  have hcut := rationalRunCut_le_of_lt e (Fin.lt_def.mp hj)
  have hi' : (i₁ : ℕ) < i₂ := hi
  by_cases h : (i₂ : ℕ) < rationalRunCut e j₁
  · simp only [rationalRunMatrix, Matrix.of_apply]
    rw [ite_eq_left (hi'.trans h), ite_eq_left (h.trans_le hcut),
      ite_eq_left ((hi'.trans h).trans_le hcut), ite_eq_left h, mul_comm, sub_self]
  · have h0 : rationalRunMatrix m w e i₂ j₁ = 0 := by simp [rationalRunMatrix, h]
    rw [h0, mul_zero, sub_zero]
    exact mul_nonneg (rationalRunMatrix_nonneg hw e _ _) (rationalRunMatrix_nonneg hw e _ _)

/-- The columns of the transfer matrix of a rational run series weakly decrease. -/
theorem rationalRunMatrix_antitone (hw : ∀ l, 0 ≤ w l) (e : ℕ → Bool)
    ⦃i i' j : Fin (m + 1)⦄ (h : i ≤ i') :
    rationalRunMatrix m w e i' j ≤ rationalRunMatrix m w e i j := by
  by_cases h' : (i' : ℕ) < rationalRunCut e j
  · have : (i : ℕ) < rationalRunCut e j := lt_of_le_of_lt h h'
    simp [rationalRunMatrix, h', this]
  · have h0 : rationalRunMatrix m w e i' j = 0 := by simp [rationalRunMatrix, h']
    rw [h0]
    exact rationalRunMatrix_nonneg hw e _ _

/-! ### Walk generating series -/

/-- The product of the letter factors from the `t`th letter on. -/
private def suffixRunSeries (m : ℕ) (w : ℕ → ℝ) (e : ℕ → Bool) (t : ℕ) : PowerSeries ℝ :=
  ∏ l ∈ Finset.Ico t m, runLetterFactor (w l) (e l)

/-- The generating series of the walks of `rationalRunMatrix` from the state `s`: the
remaining letters, together with the repetitions of the letter `s - 1` if it is repeatable. -/
private def stateRunSeries (m : ℕ) (w : ℕ → ℝ) (e : ℕ → Bool) (s : ℕ) : PowerSeries ℝ :=
  (if s = 0 then 1 else if e (s - 1) then EdreiThoma.geometricFactor (w (s - 1)) else 1) *
    suffixRunSeries m w e s

/-- `X · w / (1 - w X) = 1 / (1 - w X) - 1`. -/
private lemma X_mul_C_mul_geometricFactor (b : ℝ) :
    PowerSeries.X * (PowerSeries.C b * EdreiThoma.geometricFactor b) =
      EdreiThoma.geometricFactor b - 1 := by
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, map_sub, EdreiThoma.coeff_geometricFactor]
    simp
  · simp [PowerSeries.coeff_succ_X_mul, pow_succ, mul_comm]

/-- The letter identity `X · w · g = φ - 1`, where `g` is the repetition factor of the letter. -/
private lemma X_mul_C_mul_letter (b : ℝ) (e : Bool) :
    PowerSeries.X * (PowerSeries.C b * (if e then EdreiThoma.geometricFactor b else 1)) =
      runLetterFactor b e - 1 := by
  cases e
  · simp [runLetterFactor, mul_comm]
  · simp [runLetterFactor, X_mul_C_mul_geometricFactor]

/-- Telescoping over the letters: `∑_{s ≤ l < m} (φ_l - 1) ∏_{l < l' < m} φ_{l'} =
∏_{s ≤ l < m} φ_l - 1`. -/
private lemma sum_suffixRunSeries (w : ℕ → ℝ) (e : ℕ → Bool) {s : ℕ} (hs : s ≤ m) :
    ∑ l ∈ Finset.Ico s m, (runLetterFactor (w l) (e l) - 1) * suffixRunSeries m w e (l + 1) =
      suffixRunSeries m w e s - 1 := by
  induction m, hs using Nat.le_induction with
  | base => simp [suffixRunSeries]
  | succ m hsm ih =>
    have hP : ∀ t ≤ m, suffixRunSeries (m + 1) w e t =
        suffixRunSeries m w e t * runLetterFactor (w m) (e m) := fun t ht =>
      Finset.prod_Ico_succ_top ht _
    have h1 : suffixRunSeries (m + 1) w e (m + 1) = 1 := by simp [suffixRunSeries]
    rw [Finset.sum_Ico_succ_top hsm, h1, hP s hsm,
      Finset.sum_congr rfl fun l hl => by
        rw [hP (l + 1) (by simp only [Finset.mem_Ico] at hl; lia), ← mul_assoc]]
    rw [← Finset.sum_mul, ih]
    ring

/-- The transfer equations in summed form: the walks from `s` are the empty walk, or a first
step to a later letter (or a repetition of a repeatable letter `s - 1`). -/
private lemma stateRunSeries_eq_sum (w : ℕ → ℝ) (e : ℕ → Bool) {s : ℕ} (hs : s ≤ m) :
    stateRunSeries m w e s = 1 + ∑ l ∈ Finset.range m,
      if s < rationalRunCut e (l + 1) then
        (runLetterFactor (w l) (e l) - 1) * suffixRunSeries m w e (l + 1) else 0 := by
  have hIco : ∑ l ∈ Finset.Ico s m, (if s < rationalRunCut e (l + 1) then
      (runLetterFactor (w l) (e l) - 1) * suffixRunSeries m w e (l + 1) else 0) =
        suffixRunSeries m w e s - 1 :=
    (Finset.sum_congr rfl fun l hl => ite_eq_left <| (Finset.mem_Ico.1 hl).1.trans_lt <|
      Nat.lt_of_lt_of_le l.lt_succ_self <| rationalRunCut_succ e l ▸ Nat.le_add_right _ _).trans
      (sum_suffixRunSeries w e hs)
  rw [← Finset.sum_range_add_sum_Ico _ hs, hIco]
  rcases s with _ | t
  · simp [stateRunSeries]
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => ite_eq_right (by
      rw [rationalRunCut_succ]
      have := Finset.mem_range.1 hl
      split_ifs <;> lia), rationalRunCut_succ]
    cases h : e t <;> simp only [stateRunSeries, runLetterFactor, h, Nat.add_sub_cancel,
      Nat.succ_ne_zero, ↓reduceIte, add_zero, lt_self_iff_false, lt_add_iff_pos_right,
      zero_lt_one, Bool.false_eq_true] <;> ring

/-- The first step of a walk, multiplied by `X`, in terms of the letter factors. -/
private lemma X_mul_sum_rationalRunMatrix (w : ℕ → ℝ) (e : ℕ → Bool) (i : Fin (m + 1)) :
    PowerSeries.X * ∑ j, PowerSeries.C (rationalRunMatrix m w e i j) * stateRunSeries m w e j =
      ∑ l ∈ Finset.range m, if (i : ℕ) < rationalRunCut e (l + 1) then
        (runLetterFactor (w l) (e l) - 1) * suffixRunSeries m w e (l + 1) else 0 := by
  rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range, mul_add, Finset.mul_sum]
  have h0 : rationalRunMatrix m w e i 0 = 0 := by simp [rationalRunMatrix, rationalRunCut]
  rw [h0, map_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [rationalRunMatrix, Matrix.of_apply, Fin.val_succ, Nat.add_sub_cancel]
  split_ifs
  · rw [stateRunSeries, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, ← mul_assoc,
      ← mul_assoc, mul_assoc PowerSeries.X, X_mul_C_mul_letter]
  · simp

/-- The transfer equations `G_i = 1 + X ∑_j A_{ij} G_j` for the walk generating series. -/
private lemma stateRunSeries_rec (w : ℕ → ℝ) (e : ℕ → Bool) (i : Fin (m + 1)) :
    stateRunSeries m w e i = 1 + PowerSeries.X *
      ∑ j, PowerSeries.C (rationalRunMatrix m w e i j) * stateRunSeries m w e j := by
  rw [X_mul_sum_rationalRunMatrix, stateRunSeries_eq_sum w e (Nat.lt_succ_iff.mp i.2)]

private lemma coeff_stateRunSeries (w : ℕ → ℝ) (e : ℕ → Bool) (k : ℕ) (i : Fin (m + 1)) :
    PowerSeries.coeff k (stateRunSeries m w e i) =
      (rationalRunMatrix m w e ^ k *ᵥ fun _ => 1) i := by
  induction k generalizing i with
  | zero => simp [stateRunSeries_rec w e i]
  | succ k ih =>
    rw [stateRunSeries_rec, map_add, PowerSeries.coeff_succ_X_mul, pow_succ',
      ← Matrix.mulVec_mulVec]
    simp [map_sum, PowerSeries.coeff_C_mul, ih, Matrix.mulVec, dotProduct]

/-- **Matrix model of a rational kernel.** The run kernel `e₀ᵀ Aᵏ 𝟙` of the transfer matrix of
a rational run series is its `k`th coefficient. -/
theorem runKernel_rationalRunMatrix (w : ℕ → ℝ) (e : ℕ → Bool) (k : ℕ) :
    runKernel (rationalRunMatrix m w e) k = PowerSeries.coeff k (rationalRunSeries m w e) := by
  rw [runKernel, ← coeff_stateRunSeries]
  simp [stateRunSeries, suffixRunSeries, rationalRunSeries]

/-- **Site-weighted run polynomials of a rational Pólya-frequency kernel.** If `u_k = [zᵏ] H`
for a finite product `H` of factors `1 + w z` and `1 / (1 - w z)` with `w ≥ 0`, and `a_i ≥ 0`,
then `B_N` has constant coefficient `1`, nonnegative coefficients, degree at most `N`, only
negative real roots, and `B_N ≪ B_{N+1}`. -/
theorem siteWeightedRunCertificate_of_isRationalRunSeries {H : PowerSeries ℝ}
    (hH : IsRationalRunSeries H) {u a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hu : ∀ k, u k = PowerSeries.coeff k H) (N : ℕ) : SiteWeightedRunCertificate u a N := by
  obtain ⟨m, w, e, hw, rfl⟩ := hH
  exact siteWeightedRunPolynomial_certificate (isTP2_rationalRunMatrix hw e)
    (rationalRunMatrix_antitone hw e) ha
    (fun k => (hu k).trans (runKernel_rationalRunMatrix w e k).symm) N

/-! ### Coefficient limits -/

/-- Run weights commute with ring homomorphisms. -/
lemma runWeight_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (u : ℕ → R) (l : List Bool) (k : ℕ) :
    runWeight (fun k => f (u k)) l k = f (runWeight u l k) := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih => cases b <;> simp [runWeight, ih]

/-- The site-weighted run polynomial as a combination of run weights with coefficients
independent of `u`. -/
lemma siteWeightedRunPolynomial_eq_sum (u a : ℕ → ℝ) (N : ℕ) :
    siteWeightedRunPolynomial u a N = ∑ s : Fin N → Bool,
      Polynomial.C (runWeight u (List.ofFn s).reverse 0) *
        ∏ i, if s i then Polynomial.C (a i) * Polynomial.X else 1 := by
  simp only [siteWeightedRunPolynomial, siteWeightedRuns, siteRunSum]
  exact Finset.sum_congr rfl fun s _ => by rw [runWeight_map Polynomial.C u]

/-- Run weights depend continuously on the kernel. -/
lemma tendsto_runWeight {ι : Type*} {F : Filter ι} {v : ι → ℕ → ℝ} {u : ℕ → ℝ}
    (hv : ∀ k, Tendsto (fun M => v M k) F (𝓝 (u k))) (l : List Bool) (k : ℕ) :
    Tendsto (fun M => runWeight (v M) l k) F (𝓝 (runWeight u l k)) := by
  induction l generalizing k with
  | nil => simpa only [runWeight] using hv k
  | cons b l ih =>
    cases b
    · simpa only [runWeight] using (hv k).mul (ih 0)
    · simpa only [runWeight] using ih (k + 1)

/-- For fixed `N`, every coefficient of `B_N` depends continuously on the kernel `u`. -/
theorem tendsto_coeff_siteWeightedRunPolynomial {ι : Type*} {F : Filter ι} {v : ι → ℕ → ℝ}
    {u : ℕ → ℝ} (hv : ∀ k, Tendsto (fun M => v M k) F (𝓝 (u k))) (a : ℕ → ℝ) (N n : ℕ) :
    Tendsto (fun M => (siteWeightedRunPolynomial (v M) a N).coeff n) F
      (𝓝 ((siteWeightedRunPolynomial u a N).coeff n)) := by
  simp only [siteWeightedRunPolynomial_eq_sum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  exact tendsto_finsetSum _ fun s _ => (tendsto_runWeight hv _ 0).mul_const _

/-- **Coefficient limits.** If the kernels `v M` converge pointwise to `u` and every
`v M` satisfies the site-weighted run certificate at all lengths, then so does `u`. The
bounded-degree closure of Pólya-frequency polynomials and of their interlacing applies, and the
constant coefficient `1` keeps the roots away from `0`. -/
theorem siteWeightedRunCertificate_of_tendsto {v : ℕ → ℕ → ℝ} {u a : ℕ → ℝ}
    (hv : ∀ k, Tendsto (fun M => v M k) atTop (𝓝 (u k)))
    (hcert : ∀ M N, SiteWeightedRunCertificate (v M) a N) (N : ℕ) :
    SiteWeightedRunCertificate u a N := by
  have hlim := fun n i => tendsto_coeff_siteWeightedRunPolynomial hv a n i
  have hpf (M n : ℕ) : IsPFPolynomial (siteWeightedRunPolynomial (v M) a n) :=
    ⟨(hcert M n).2.2.1, Or.inr (hcert M n).2.2.2.1.splits,
      fun r hr => ((hcert M n).2.2.2.1.mem_of_mem_roots hr).le⟩
  have hc0 (n : ℕ) : (siteWeightedRunPolynomial u a n).coeff 0 = 1 :=
    tendsto_nhds_unique (hlim n 0) (tendsto_const_nhds.congr fun M => (hcert M n).1.symm)
  have hdeg (n : ℕ) : (siteWeightedRunPolynomial u a n).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => tendsto_nhds_unique (hlim n i)
      (tendsto_const_nhds.congr fun M =>
        (Polynomial.coeff_eq_zero_of_natDegree_lt ((hcert M n).2.1.trans_lt hi)).symm)
  have hpf0 (n : ℕ) : IsPFPolynomial (siteWeightedRunPolynomial u a n) :=
    IsPFPolynomial.of_coeff_tendsto (fun M => hpf M n) (hlim n)
  have hne (n : ℕ) : siteWeightedRunPolynomial u a n ≠ 0 := fun h => by
    simpa [h] using hc0 n
  have hroot (n : ℕ) : IsRealRootedIn (Set.Iio 0) (siteWeightedRunPolynomial u a n) := by
    refine ⟨hne n, (hpf0 n).splits, fun r hr => lt_of_le_of_ne ((hpf0 n).roots_nonpos r hr) ?_⟩
    rintro rfl
    have h0 := ((Polynomial.mem_roots (hne n)).mp hr).eq_zero
    rw [← Polynomial.coeff_zero_eq_eval_zero, hc0] at h0
    exact one_ne_zero h0
  refine ⟨hc0 N, hdeg N, fun i => ge_of_tendsto' (hlim N i) fun M => (hcert M N).2.2.1 i,
    hroot N, ?_⟩
  have hI := interl_of_pf_coeff_tendsto_of_natDegree_le (N := N + 1) (fun M => hpf M N)
    (fun M => hpf M (N + 1)) (fun M => Or.inr (Or.inr (hcert M N).2.2.2.2))
    (fun M => (hcert M N).2.1.trans N.le_succ) (fun M => (hcert M (N + 1)).2.1)
    (hlim N) (hlim (N + 1))
  exact (hI.resolve_left (hne N)).resolve_left (hne (N + 1))

/-! ### Edrei--Thoma kernels -/

/-- The finite approximations `(1 + γ X / M)^M ∏_{i < M} (1 + αᵢ X) / ∏_{i < M} (1 - βᵢ X)` of
the normalized Edrei--Thoma product are rational run series. -/
theorem isRationalRunSeries_canonicalPrefixProduct {γ : ℝ} (hγ : 0 ≤ γ) {α β : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (M : ℕ) :
    IsRationalRunSeries (EdreiThoma.canonicalPrefixProduct 1 0 γ α β M) := by
  simp only [EdreiThoma.canonicalPrefixProduct, BrandenVecchi.exponentialTruncation, map_one,
    pow_zero, one_mul]
  exact (((isRationalRunSeries_one_add_C_mul_X
    (mul_nonneg hγ (inv_nonneg.mpr (Nat.cast_nonneg M)))).pow M).mul
    (IsRationalRunSeries.prod _ fun i _ => isRationalRunSeries_one_add_C_mul_X (hα i))).mul
    (IsRationalRunSeries.prod _ fun i _ => isRationalRunSeries_geometricFactor (hβ i))

/-- **Site-weighted run polynomials of a Pólya-frequency kernel** (Edrei--Thoma form). Let
`u_k = [zᵏ] e^{γ z} ∏ᵢ (1 + αᵢ z) / ∏ᵢ (1 - βᵢ z)` with `γ, αᵢ, βᵢ ≥ 0` and
`∑ᵢ (αᵢ + βᵢ) < ∞` (the formal `canonicalProduct 1 0 γ α β`), and let `a_i ≥ 0`. Then `B_N`
has constant coefficient `1`, nonnegative coefficients, degree at most `N`, only negative real
roots, and `B_N ≪ B_{N+1}`. -/
theorem siteWeightedRunCertificate_canonicalProduct {γ : ℝ} (hγ : 0 ≤ γ) {α β : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hsum : Summable fun i => α i + β i)
    {u a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hu : ∀ k, u k = PowerSeries.coeff k (EdreiThoma.canonicalProduct 1 0 γ α β)) (N : ℕ) :
    SiteWeightedRunCertificate u a N := by
  have hlim := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℝ _ _ _).mp
    (EdreiThoma.tendsto_canonicalPrefixProduct (c := 1) (m := 0) (γ := γ) hα hβ hsum)
  refine siteWeightedRunCertificate_of_tendsto
    (v := fun M k => PowerSeries.coeff k (EdreiThoma.canonicalPrefixProduct 1 0 γ α β M))
    (fun k => by rw [hu k]; exact hlim k) (fun M n => ?_) N
  exact siteWeightedRunCertificate_of_isRationalRunSeries
    (isRationalRunSeries_canonicalPrefixProduct hγ hα hβ M) ha (fun k => rfl) n

/-- **Site-weighted run polynomials of a Pólya-frequency kernel.** Let `u` be a
Pólya-frequency sequence (its Toeplitz matrix is totally nonnegative) with `u₀ = 1`, and let
`a_i ≥ 0` be site weights (zero weights allowed). Then `B_N(t) = Z_N(a₀ t, …, a_{N-1} t)` has
constant coefficient `1`, nonnegative coefficients, degree at most `N`, only negative real
roots, and `B_N ≪ B_{N+1}`. -/
theorem siteWeightedRunCertificate_of_isPolyaFreqSeq {u a : ℕ → ℝ} (hu : IsPolyaFreqSeq u)
    (hu0 : u 0 = 1) (ha : ∀ k, 0 ≤ a k) (N : ℕ) : SiteWeightedRunCertificate u a N := by
  obtain ⟨γ, α, β, hγ, hα, hβ, hsum, heq⟩ := hu.exists_eq_coeff_canonicalProduct hu0
  exact siteWeightedRunCertificate_canonicalProduct hγ hα hβ hsum ha heq N

end RealRooted
