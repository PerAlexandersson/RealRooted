module

public import RealRooted.MultiplierSequence
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import RealRooted.MultiplierSequence.CoefficientRatioJacobi
import RealRooted.MultiplierSequence.FiniteHypergeometric
import RealRooted.MultiplierSequence.FiniteQuadratic
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.MultiplierSequence.Laguerre

/-!
# Finite PF multipliers from adjacent coefficient ratios

A weight sequence whose adjacent ratio `w (k + 1) / w k` is a product of admissible affine
factors (`RealRooted.CoefficientMultiplier.Factor`) is, up to a constant, a finite PF multiplier
sequence.  The factor list is arbitrary, so one theorem covers every hypergeometric weight in the
stated parameter region.

* `IsFinitePFMultiplierSequence.reverse`: reversing a positive finite PF multiplier sequence of
  length `d` gives a finite PF multiplier sequence.
* `CoefficientMultiplier.exists_weight`: every admissible factor list is realized by positive
  weights forming a finite PF multiplier sequence.
* `CoefficientMultiplier.splits_diagonal`: a weight with an admissible ratio, applied
  coefficientwise to a PF polynomial, gives a polynomial that splits.
* `CoefficientMultiplier.Step`: a cleared nonvanishing ratio `a * f (k + 1) = b * f k`, with
  closure rules for products, quotients, powers, geometric terms, factorials and binomials.
* `CoefficientMultiplier.splits_sum`, `splits_product`, `splits_product_sum`: closed coefficient
  formulas whose steps match an admissible factor list give splitting rows, possibly after a
  reflection `X ↦ sigma * X` of the variable.
* `forall_of_residues`, `splits_cut`, `splits_trim`: small bookkeeping lemmas for rows.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCoefficientMultiplier.lean` and
`ProofsOeis/Tactic/RowCoefficientStep.lean`).
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Reversing a positive finite PF multiplier sequence of length `d`, `k ↦ w (d - k)`, gives a
finite PF multiplier sequence. -/
theorem IsFinitePFMultiplierSequence.reverse {d : ℕ} {w : ℕ → ℝ} (hpos : ∀ k ≤ d, 0 < w k)
    (h : IsFinitePFMultiplierSequence d w) :
    IsFinitePFMultiplierSequence d (fun k => w (d - k)) := by
  rw [isFinitePFMultiplierSequence_iff_jensen_isPF] at h ⊢
  have hdeg : (jensenPolynomial d w).natDegree = d := by
    apply le_antisymm (natDegree_jensenPolynomial_le d w)
    apply le_natDegree_of_ne_zero
    simpa using (hpos d le_rfl).ne'
  have heq : jensenPolynomial d (fun k => w (d - k)) = (jensenPolynomial d w).reverse := by
    ext k
    rw [Polynomial.reverse, hdeg, coeff_reflect, coeff_jensenPolynomial, coeff_jensenPolynomial]
    by_cases hk : k ≤ d
    · simp [revAt_le hk, hk, Nat.choose_symm hk]
    · simp [revAt_eq_self_of_lt (not_le.mp hk), hk]
  rw [heq]
  exact h.reverse

namespace CoefficientMultiplier

/-- An admissible contribution to the ratio of consecutive weights. -/
inductive Factor where
  /-- Ratio `rho`. -/
  | scale (rho : ℝ)
  /-- Ratio `1 / (b + k)`. -/
  | lower (b : ℝ)
  /-- Ratio `c - k`. -/
  | upper (c : ℝ)
  /-- Ratio `(a + k) / (b + k)`. -/
  | paired (a b : ℝ)
  /-- Ratio `(c - k) / (e - k)`. -/
  | reflected (c e : ℝ)
  /-- Ratio `(r + k + 1) / (r + k)`. -/
  | rising (r : ℝ)
  /-- Ratio `(s - k - 1) / (s - k)`. -/
  | falling (s : ℝ)

namespace Factor

/-- The numerator of the ratio contributed by a factor at index `k`. -/
def num (k : ℝ) : Factor → ℝ
  | scale rho => rho
  | lower _ => 1
  | upper c => c - k
  | paired a _ => a + k
  | reflected c _ => c - k
  | rising r => r + k + 1
  | falling s => s - k - 1

/-- The denominator of the ratio contributed by a factor at index `k`. -/
def den (k : ℝ) : Factor → ℝ
  | scale _ => 1
  | lower b => b + k
  | upper _ => 1
  | paired _ b => b + k
  | reflected _ e => e - k
  | rising r => r + k
  | falling s => s - k

/-- The parameter region in which the factor preserves PF polynomials of degree at most `d`. -/
def Valid (d : ℕ) : Factor → Prop
  | scale rho => 0 < rho
  | lower b => 0 < b
  | upper c => (d : ℝ) - 1 < c
  | paired a b => 0 < b ∧ (d : ℝ) - 1 + b ≤ a
  | reflected c e => (d : ℝ) - 1 < c ∧ (d : ℝ) - 1 + c ≤ e
  | rising r => 0 < r
  | falling s => (d : ℝ) < s

/-- Positive weights `w` on `0, …, d` with adjacent ratio `num k / den k`, forming a finite PF
multiplier sequence of length `d`. -/
structure Weight (d : ℕ) (num den : ℕ → ℝ) (w : ℕ → ℝ) : Prop where
  /-- The weights are positive up to `d`. -/
  pos : ∀ k ≤ d, 0 < w k
  /-- The denominators do not vanish below `d`. -/
  den_ne : ∀ k < d, den k ≠ 0
  /-- The cleared adjacent ratio. -/
  step : ∀ k < d, den k * w (k + 1) = num k * w k
  /-- The weights form a finite PF multiplier sequence. -/
  multiplier : IsFinitePFMultiplierSequence d w

/-- Reversal turns the ratio at `k` into the inverse ratio at `d - k - 1`. -/
theorem Weight.reverse {d : ℕ} {num den w : ℕ → ℝ} (h : Weight d num den w)
    (hnum : ∀ k < d, num k ≠ 0) :
    Weight d (fun k => den (d - k - 1)) (fun k => num (d - k - 1)) (fun k => w (d - k)) where
  pos k _ := h.pos _ (Nat.sub_le d k)
  den_ne k hk := hnum _ (by lia)
  step k hk := by
    have hs := h.step (d - k - 1) (by lia)
    rw [show d - k - 1 + 1 = d - k by lia] at hs
    rw [show d - (k + 1) = d - k - 1 by lia]
    exact hs.symm
  multiplier := IsFinitePFMultiplierSequence.reverse h.pos h.multiplier

/-- A weight is unchanged by replacing its numerators and denominators below `d`. -/
theorem Weight.congr {d : ℕ} {num den num' den' w : ℕ → ℝ} (h : Weight d num den w)
    (hn : ∀ k < d, num k = num' k) (hd : ∀ k < d, den k = den' k) : Weight d num' den' w where
  pos := h.pos
  den_ne k hk := hd k hk ▸ h.den_ne k hk
  step k hk := by rw [← hn k hk, ← hd k hk]; exact h.step k hk
  multiplier := h.multiplier

/-- The geometric weight `rho ^ k` realizes the factor `scale rho`. -/
theorem weight_scale {d : ℕ} {rho : ℝ} (h : 0 < rho) :
    Weight d (fun _ => rho) (fun _ => 1) (fun k => rho ^ k) where
  pos k _ := pow_pos h k
  den_ne _ _ := one_ne_zero
  step k _ := by ring
  multiplier := by
    rw [isFinitePFMultiplierSequence_iff_jensen_isPF]
    have h1 : IsPFPolynomial (jensenPolynomial d (fun _ => (1 : ℝ))) :=
      isFinitePFMultiplierSequence_iff_jensen_isPF.mp
        (isFinitePFMultiplierSequence_const_sequence zero_le_one)
    simpa using h1.jensenPolynomial_geometric_mul h.le

/-- The reciprocal rising factorial `1 / (b)_k` realizes the factor `lower b`. -/
theorem weight_lower {d : ℕ} {b : ℝ} (h : 0 < b) :
    Weight d (fun _ => 1) (fun k => b + k) (fun k => ((ascPochhammer ℝ k).eval b)⁻¹) where
  pos k _ := inv_pos.mpr (ascPochhammer_pos k b h)
  den_ne k _ := by positivity
  step k _ := by
    have hk : b + (k : ℝ) ≠ 0 := by positivity
    have hp := (ascPochhammer_pos k b h).ne'
    rw [ascPochhammer_succ_eval]
    field_simp
  multiplier := isPFMultiplierSequence_inv_ascPochhammer h d

/-- The falling factorial `c (c - 1) ⋯ (c - k + 1)` realizes the factor `upper c`. -/
theorem weight_upper {d : ℕ} {c : ℝ} (h : (d : ℝ) - 1 < c) :
    Weight d (fun k => c - k) (fun _ => 1) (fun k => (descPochhammer ℝ k).eval c) where
  pos k hk := descPochhammer_pos (by
    have : (k : ℝ) ≤ d := by exact_mod_cast hk
    linarith)
  den_ne _ _ := one_ne_zero
  step k _ := by rw [descPochhammer_succ_eval]; ring
  multiplier := isFinitePFMultiplierSequence_iff_jensen_isPF.mpr
    (isPFPolynomial_jensenPolynomial_descPochhammer h)

/-- The Pochhammer quotient `(a)_k / (b)_k` realizes the factor `paired a b`. -/
theorem weight_paired {d : ℕ} {a b : ℝ} (hb : 0 < b) (ha : (d : ℝ) - 1 + b ≤ a) :
    Weight d (fun k => a + k) (fun k => b + k)
      (fun k => (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun k hk => ?_, by simp, by simp, ?_⟩
    · obtain rfl : k = 0 := by lia
      simp
    · rw [isFinitePFMultiplierSequence_iff_jensen_isPF]
      simpa using IsPFPolynomial.one
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < a := by linarith
  have hstep : ∀ k : ℕ, (b + k) *
      ((ascPochhammer ℝ (k + 1)).eval a / (ascPochhammer ℝ (k + 1)).eval b) =
      (a + k) * ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) := by
    intro k
    have hk : b + (k : ℝ) ≠ 0 := by positivity
    have hp := (ascPochhammer_pos k b hb).ne'
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    field_simp
  refine ⟨fun k _ => div_pos (ascPochhammer_pos k a ha0) (ascPochhammer_pos k b hb),
    fun k _ => by positivity, fun k _ => hstep k, ?_⟩
  rw [isFinitePFMultiplierSequence_iff_jensen_isPF]
  apply isPFPolynomial_of_paired_pochhammer_ratio zero_le_one hb ha
    (natDegree_jensenPolynomial_le _ _) (by simp)
  intro k hk
  have hc : (d.choose (k + 1) : ℝ) * (k + 1) = d.choose k * ((d : ℝ) - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq d k
  rw [coeff_jensenPolynomial, coeff_jensenPolynomial, ite_eq_left (by lia), ite_eq_left hk.le]
  linear_combination (b + k) *
      ((ascPochhammer ℝ (k + 1)).eval a / (ascPochhammer ℝ (k + 1)).eval b) * hc +
    (d.choose k : ℝ) * ((d : ℝ) - k) * hstep k

/-- The affine weight `k + r` realizes the factor `rising r`. -/
theorem weight_rising {d : ℕ} {r : ℝ} (h : 0 < r) :
    Weight d (fun k => r + k + 1) (fun k => r + k) (fun k => (k : ℝ) + r) where
  pos k _ := by positivity
  den_ne k _ := by positivity
  step k _ := by push_cast; ring
  multiplier := isPFMultiplierSequence_natCast_add h.le d

/-- Every admissible factor is realized by positive weights. -/
theorem exists_weight {d : ℕ} (F : Factor) (h : F.Valid d) :
    ∃ w, Weight d (fun k => F.num k) (fun k => F.den k) w := by
  have cast (k : ℕ) (hk : k < d) : ((d - k - 1 : ℕ) : ℝ) = (d : ℝ) - k - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub (by lia)]; push_cast; ring
  cases F with
  | scale rho => exact ⟨_, weight_scale h⟩
  | lower b => exact ⟨_, weight_lower h⟩
  | upper c => exact ⟨_, weight_upper h⟩
  | paired a b => exact ⟨_, weight_paired h.1 h.2⟩
  | reflected c e =>
      obtain ⟨hc, he⟩ := h
      have hw := weight_paired (d := d) (a := e - d + 1) (b := c - d + 1)
        (by linarith) (by linarith)
      refine ⟨_, (hw.reverse fun k hk => ?_).congr ?_ ?_⟩
      · have : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        intro hz
        linarith
      · intro k hk; simp only [num, cast k hk]; ring
      · intro k hk; simp only [den, cast k hk]; ring
  | rising r => exact ⟨_, weight_rising h⟩
  | falling s =>
      have h' : (d : ℝ) < s := h
      have hw := weight_rising (d := d) (r := s - d) (by linarith)
      refine ⟨_, (hw.reverse fun k _ => ?_).congr ?_ ?_⟩
      · have : (0 : ℝ) ≤ k := k.cast_nonneg
        intro hz
        linarith
      · intro k hk; simp only [num, cast k hk]; ring
      · intro k hk; simp only [den, cast k hk]; ring

end Factor

open Factor

/-- The product of the numerators of a factor list at index `k`. -/
def numerator (Fs : List Factor) (k : ℝ) : ℝ := (Fs.map (Factor.num k)).prod

/-- The product of the denominators of a factor list at index `k`. -/
def denominator (Fs : List Factor) (k : ℝ) : ℝ := (Fs.map (Factor.den k)).prod

/-- Every list of admissible factors is realized by positive weights. -/
theorem exists_weight {d : ℕ} : ∀ Fs : List Factor, (∀ F ∈ Fs, F.Valid d) →
    ∃ w, Weight d (fun k => numerator Fs k) (fun k => denominator Fs k) w
  | [], _ => ⟨fun _ => 1, by simp, by simp [denominator], by simp [numerator, denominator],
      isFinitePFMultiplierSequence_const_sequence zero_le_one⟩
  | F :: Fs, h => by
      obtain ⟨u, hu⟩ := F.exists_weight (h F (by simp))
      obtain ⟨v, hv⟩ := exists_weight Fs fun G hG => h G (by simp [hG])
      refine ⟨fun k => u k * v k, fun k hk => mul_pos (hu.pos k hk) (hv.pos k hk),
        fun k hk => ?_, fun k hk => ?_,
        IsFinitePFMultiplierSequence.mul hu.multiplier hv.multiplier⟩
      · simpa [denominator] using mul_ne_zero (hu.den_ne k hk) (hv.den_ne k hk)
      · have h1 := hu.step k hk
        have h2 := hv.step k hk
        simp only [numerator, denominator, List.map_cons, List.prod_cons] at h2 ⊢
        linear_combination (List.map (Factor.den k) Fs).prod * v (k + 1) * h1 +
          Factor.num k F * u k * h2

/-- A weight sequence `g` with an admissible adjacent ratio is a constant multiple of a finite PF
multiplier; applied coefficientwise to a PF polynomial of degree at most `d`, it gives a
polynomial that splits.  The initial weight may have either sign. -/
theorem splits_diagonal {d : ℕ} {g : ℕ → ℝ} (Fs : List Factor) (hF : ∀ F ∈ Fs, F.Valid d)
    (hstep : ∀ k < d, denominator Fs k * g (k + 1) = numerator Fs k * g k)
    {p q : ℝ[X]} (hp : IsPFPolynomial p) (hpd : p.natDegree ≤ d)
    (hq : ∀ k, q.coeff k = if k ≤ d then g k * p.coeff k else 0) : q.Splits := by
  obtain ⟨w, hw⟩ := exists_weight Fs hF
  have hg : ∀ k ≤ d, g k = g 0 / w 0 * w k := by
    intro k
    induction k with
    | zero => intro h0; field_simp [(hw.pos 0 h0).ne']
    | succ k ih =>
        intro hk
        apply mul_left_cancel₀ (hw.den_ne k hk)
        rw [hstep k hk, ih (by lia)]
        linear_combination -(g 0 / w 0) * hw.step k hk
  have heq : q = C (g 0 / w 0) * diagonalOperator w p := by
    ext k
    rw [hq, coeff_C_mul, coeff_diagonalOperator]
    split_ifs with hk
    · rw [hg k hk]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by lia)]; simp
  rw [heq]
  exact (hw.multiplier hp hpd).splits.C_mul _

/-- A cleared nonvanishing ratio `a * f (k + 1) = b * f k` between adjacent values. -/
structure Step (f : ℕ → ℝ) (k : ℕ) (a b : ℝ) : Prop where
  /-- The left factor does not vanish. -/
  left : a ≠ 0
  /-- The right factor does not vanish. -/
  right : b ≠ 0
  /-- The cleared ratio. -/
  eq : a * f (k + 1) = b * f k

namespace Step

variable {f g : ℕ → ℝ} {k : ℕ} {a b c d : ℝ}

/-- A constant term has step ratio one. -/
theorem const (x : ℝ) : Step (fun _ => x) k 1 1 := ⟨one_ne_zero, one_ne_zero, rfl⟩

/-- Steps multiply. -/
theorem mul (hf : Step f k a b) (hg : Step g k c d) :
    Step (fun i => f i * g i) k (a * c) (b * d) where
  left := mul_ne_zero hf.left hg.left
  right := mul_ne_zero hf.right hg.right
  eq := by linear_combination c * g (k + 1) * hf.eq + b * f k * hg.eq

/-- The inverse of a term has the reversed step. -/
theorem inv (hf : Step f k a b) : Step (fun i => (f i)⁻¹) k b a where
  left := hf.right
  right := hf.left
  eq := by
    have h : f (k + 1) = b / a * f k := by
      rw [div_mul_eq_mul_div, eq_div_iff hf.left, mul_comm, hf.eq]
    have ha := hf.left
    have hb := hf.right
    rcases eq_or_ne (f k) 0 with h0 | h0
    · simp [h, h0]
    · rw [h]; field_simp

/-- Steps divide. -/
theorem div (hf : Step f k a b) (hg : Step g k c d) :
    Step (fun i => f i / g i) k (a * d) (b * c) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- Powers of a term have the powered step. -/
theorem pow (hf : Step f k a b) (m : ℕ) : Step (fun i => f i ^ m) k (a ^ m) (b ^ m) where
  left := pow_ne_zero m hf.left
  right := pow_ne_zero m hf.right
  eq := by rw [← mul_pow, ← mul_pow, hf.eq]

/-- A geometric factor `x ^ i` has step `x`. -/
theorem geometric {x : ℝ} (hx : x ≠ 0) : Step (fun i => x ^ i) k 1 x :=
  ⟨one_ne_zero, hx, by ring⟩

/-- A geometric factor whose exponent grows by `s`. -/
theorem geometricUp {x : ℝ} {L : ℕ → ℕ} (hx : x ≠ 0) (s : ℕ) (h : L (k + 1) = L k + s) :
    Step (fun i => x ^ L i) k 1 (x ^ s) :=
  ⟨one_ne_zero, pow_ne_zero s hx, by rw [h, pow_add]; ring⟩

/-- A geometric factor whose exponent drops by `s`. -/
theorem geometricDown {x : ℝ} {L : ℕ → ℕ} (hx : x ≠ 0) (s : ℕ) (h : L k = L (k + 1) + s) :
    Step (fun i => x ^ L i) k (x ^ s) 1 :=
  ⟨pow_ne_zero s hx, one_ne_zero, by rw [h, pow_add]; ring⟩

/-- Any term that is nonzero at both indices, used for affine expressions. -/
theorem value (h0 : f k ≠ 0) (h1 : f (k + 1) ≠ 0) : Step f k (f k) (f (k + 1)) :=
  ⟨h0, h1, mul_comm _ _⟩

/-- A factorial whose argument grows by `s`. -/
theorem factorial_up {L : ℕ → ℕ} (s : ℕ) (h : L (k + 1) = L k + s) :
    Step (fun i => ((L i).factorial : ℝ)) k 1 (∏ i ∈ Finset.range s, ((L k : ℝ) + i + 1)) where
  left := one_ne_zero
  right := Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  eq := by
    rw [h, one_mul]
    induction s generalizing L with
    | zero => simp
    | succ s ih =>
        rw [Finset.prod_range_succ, ← add_assoc, Nat.factorial_succ]
        have := ih (L := fun i => if i = k + 1 then L k + s else L i) (by simp)
        simp only [Nat.left_eq_add, one_ne_zero, ite_false] at this
        push_cast
        rw [this]
        ring

/-- A factorial whose argument shrinks by `s`. -/
theorem factorial_down {L : ℕ → ℕ} (s : ℕ) (h : L k = L (k + 1) + s) :
    Step (fun i => ((L i).factorial : ℝ)) k
      (∏ i ∈ Finset.range s, ((L k : ℝ) - i)) 1 := by
  have hup := factorial_up (k := k) (L := fun i => if i = k then L (k + 1) else L k) s
    (by simp [h])
  have hprod : (∏ i ∈ Finset.range s, ((L (k + 1) : ℝ) + i + 1)) =
      ∏ i ∈ Finset.range s, ((L k : ℝ) - i) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [h, Nat.sub_sub, Nat.cast_sub (by lia)]
    push_cast
    ring
  have he := hup.eq
  simp only [Nat.succ_ne_self, ite_false, ite_true, one_mul] at he
  exact ⟨hprod ▸ by simpa using hup.right, one_ne_zero, by rw [one_mul, ← hprod, ← he]⟩

/-- Binomials inside their triangle have the step of their factorial quotient. -/
theorem choose {T B : ℕ → ℕ} (h0 : B k ≤ T k) (h1 : B (k + 1) ≤ T (k + 1))
    (h : Step (fun i => ((T i).factorial : ℝ) /
      (((B i).factorial : ℝ) * ((T i - B i).factorial : ℝ))) k a b) :
    Step (fun i => ((T i).choose (B i) : ℝ)) k a b where
  left := h.left
  right := h.right
  eq := by
    have e := h.eq
    rw [← Nat.cast_choose ℝ h0, ← Nat.cast_choose ℝ h1] at e
    exact e

/-- Compare a computed step with a target ratio, cancelling only nonzero factors. -/
theorem target (h : Step f k a b) (hcross : c * b = d * a) :
    c * f (k + 1) = d * f k := by
  apply mul_left_cancel₀ h.left
  linear_combination c * h.eq + f k * hcross

end Step

/-- Closed coefficients `f k` whose steps match an admissible factor list give a splitting row
`∑_{k ≤ d} f k X ^ k`.  The sign `sigma` records a possible reflection of the variable. -/
theorem splits_sum {d : ℕ} {f : ℕ → ℝ} (Fs : List Factor) (hF : ∀ F ∈ Fs, F.Valid d)
    {sigma : ℝ} (hs : sigma ≠ 0)
    (h : ∀ k < d, ∃ a b, Step f k a b ∧
      denominator Fs k * ((k : ℝ) + 1) * b = sigma * numerator Fs k * ((d : ℝ) - k) * a) :
    (∑ k ∈ Finset.range (d + 1), monomial k (f k)).Splits := by
  have hch (k : ℕ) (hk : k ≤ d) : (d.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  let q : ℝ[X] := ∑ k ∈ Finset.range (d + 1), monomial k (sigma⁻¹ ^ k * f k)
  have hq : q.Splits := by
    apply splits_diagonal (d := d) (g := fun k => sigma⁻¹ ^ k * f k / d.choose k) Fs hF ?_
      (isPFPolynomial_X_add_one.pow d) (by simp) ?_
    · intro k hk
      obtain ⟨a, b, hab, hc⟩ := h k hk
      have hch1 := hch (k + 1) hk
      have hch0 := hch k hk.le
      have hkd : (k : ℝ) + 1 ≠ 0 := by positivity
      have hbin : (d.choose (k + 1) : ℝ) * (k + 1) = d.choose k * ((d : ℝ) - k) := by
        rw [← Nat.cast_sub hk.le]
        exact_mod_cast Nat.choose_succ_right_eq d k
      have hstep := hab.eq
      have key : denominator Fs k * (k + 1) * f (k + 1) =
          sigma * numerator Fs k * (d - k) * f k := by
        apply mul_left_cancel₀ hab.left
        linear_combination denominator Fs k * (k + 1) * hstep + f k * hc
      change denominator Fs k * (sigma⁻¹ ^ (k + 1) * f (k + 1) / d.choose (k + 1)) =
        numerator Fs k * (sigma⁻¹ ^ k * f k / d.choose k)
      rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hch1 hch0]
      apply mul_right_cancel₀ hkd
      rw [pow_succ]
      have hsi : sigma⁻¹ * sigma = 1 := inv_mul_cancel₀ hs
      linear_combination sigma⁻¹ ^ k * sigma⁻¹ * d.choose k * key -
        numerator Fs k * sigma⁻¹ ^ k * f k * hbin +
        sigma⁻¹ ^ k * numerator Fs k * (d - k) * f k * d.choose k * hsi
    · intro k
      rw [coeff_sum_range_monomial, coeff_X_add_one_pow]
      by_cases hk : k ≤ d
      · rw [ite_eq_left (by lia), ite_eq_left hk, div_mul_cancel₀ _ (hch k hk)]
      · rw [ite_eq_right (by lia), ite_eq_right hk]
  have heq : (∑ k ∈ Finset.range (d + 1), monomial k (f k)) = q.comp (C sigma * X) := by
    ext k
    rw [comp_C_mul_X_coeff, coeff_sum_range_monomial, coeff_sum_range_monomial]
    split_ifs
    · rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul]
    · simp
  rw [heq]
  exact hq.comp_of_natDegree_le_one (by compute_degree)

/-- Multiplying a real-rooted row with nonnegative coefficients by a weight `g` whose steps match
an admissible factor list preserves splitting. -/
theorem splits_product {d : ℕ} {g : ℕ → ℝ} {p : ℝ[X]} (Fs : List Factor)
    (hF : ∀ F ∈ Fs, F.Valid d) {sigma : ℝ} (hs : sigma ≠ 0)
    (h : ∀ k < d, ∃ a b, Step g k a b ∧
      denominator Fs k * b = sigma * numerator Fs k * a)
    (hn : HasNonnegCoeffs p) (hp : p.Splits) (hd : p.natDegree ≤ d) :
    (∑ k ∈ Finset.range (d + 1), monomial k (g k * p.coeff k)).Splits := by
  let q : ℝ[X] := ∑ k ∈ Finset.range (d + 1), monomial k (sigma⁻¹ ^ k * g k * p.coeff k)
  have hq : q.Splits := by
    apply splits_diagonal (d := d) (g := fun k => sigma⁻¹ ^ k * g k) Fs hF ?_
      ⟨hn, Or.inr hp, roots_nonpos_of_hasNonnegCoeffs hn⟩ hd ?_
    · intro k hk
      obtain ⟨a, b, hab, hc⟩ := h k hk
      have hstep := hab.eq
      have hsi : sigma⁻¹ * sigma = 1 := inv_mul_cancel₀ hs
      apply mul_left_cancel₀ hab.left
      rw [pow_succ]
      linear_combination denominator Fs k * sigma⁻¹ ^ k * sigma⁻¹ * hstep +
        sigma⁻¹ ^ k * sigma⁻¹ * g k * hc + sigma⁻¹ ^ k * numerator Fs k * a * g k * hsi
    · intro k
      rw [coeff_sum_range_monomial]
      by_cases hk : k ≤ d
      · rw [ite_eq_left (by lia), ite_eq_left hk]
      · rw [ite_eq_right (by lia), ite_eq_right hk]
  have heq : (∑ k ∈ Finset.range (d + 1), monomial k (g k * p.coeff k)) =
      q.comp (C sigma * X) := by
    ext k
    rw [comp_C_mul_X_coeff, coeff_sum_range_monomial, coeff_sum_range_monomial]
    split_ifs
    · have hsk : sigma⁻¹ ^ k * sigma ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
      linear_combination -(g k * p.coeff k) * hsk
    · simp
  rw [heq]
  exact hq.comp_of_natDegree_le_one (by compute_degree)

/-- The product criterion `splits_product` for a row given by its coefficient function. -/
theorem splits_product_sum {d : ℕ} {g a : ℕ → ℝ} (Fs : List Factor)
    (hF : ∀ F ∈ Fs, F.Valid d) {sigma : ℝ} (hs : sigma ≠ 0)
    (h : ∀ k < d, ∃ a b, Step g k a b ∧
      denominator Fs k * b = sigma * numerator Fs k * a)
    (hn : ∀ k ≤ d, 0 ≤ a k) (hp : (∑ k ∈ Finset.range (d + 1), monomial k (a k)).Splits) :
    (∑ k ∈ Finset.range (d + 1), monomial k (g k * a k)).Splits := by
  have hc (k : ℕ) : (∑ k ∈ Finset.range (d + 1), monomial k (a k)).coeff k =
      if k < d + 1 then a k else 0 := coeff_sum_range_monomial a (d + 1) k
  have hsum : (∑ k ∈ Finset.range (d + 1), monomial k (g k * a k)) =
      ∑ k ∈ Finset.range (d + 1), monomial k
        (g k * (∑ k ∈ Finset.range (d + 1), monomial k (a k)).coeff k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hc, ite_eq_left (Finset.mem_range.mp hk)]
  rw [hsum]
  refine splits_product Fs hF hs h (fun k => ?_) hp ?_
  · rw [hc]
    split_ifs with hk
    · exact hn k (by lia)
    · exact le_rfl
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hc, ite_eq_right (by lia)]

/-- A statement about every index follows from its residue classes modulo `q`. -/
theorem forall_of_residues {P : ℕ → Prop} (q : ℕ) (hq : 0 < q)
    (h : ∀ r < q, ∀ m, P (q * m + r)) (n : ℕ) : P n := by
  have := h (n % q) (Nat.mod_lt _ hq) (n / q)
  rwa [Nat.div_add_mod] at this

/-- Dropping vanishing coefficients after the last nonzero one preserves splitting. -/
theorem splits_cut {f : ℕ → ℝ} {N : ℕ} (m : ℕ) (hm : m ≤ N)
    (hzero : ∀ k, m ≤ k → k < N → f k = 0)
    (h : (∑ k ∈ Finset.range m, monomial k (f k)).Splits) :
    (∑ k ∈ Finset.range N, monomial k (f k)).Splits := by
  have hsum := Finset.sum_subset (f := fun k => monomial k (f k)) (Finset.range_mono hm)
    fun k hk hkm => by
      rw [hzero k (by simpa using hkm) (Finset.mem_range.mp hk), map_zero]
  exact hsum ▸ h

/-- Coefficients vanishing below `s` factor a power of the variable out of the row, so the row
splits when the trimmed row does. -/
theorem splits_trim {f : ℕ → ℝ} {N : ℕ} (s M : ℕ) (hN : N = s + M) (h0 : ∀ k < s, f k = 0)
    (h : (∑ k ∈ Finset.range M, monomial k (f (s + k))).Splits) :
    (∑ k ∈ Finset.range N, monomial k (f k)).Splits := by
  have hsum : (∑ k ∈ Finset.range N, monomial k (f k)) =
      X ^ s * ∑ k ∈ Finset.range M, monomial k (f (s + k)) := by
    rw [hN, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [X_pow_mul_monomial, add_comm]
    · intro k hk
      rw [h0 k (Finset.mem_range.mp hk), map_zero]
  rw [hsum]
  exact (Splits.X.pow s).mul h

end CoefficientMultiplier

end RealRooted
