/-
MIT License

Copyright (c) 2026 Khaled Abdelli

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RealRooted.Interlacing.WeightedTriangle.PositiveBox
public import RealRooted.Interlacing.WeightedTriangle.EulerianEdge
public import RealRooted.ThresholdMatrix.HaglundZhang
import Mathlib.Tactic

/-!
# Eulerian-type families in the weighted triangle

Specializations of Abdelli's Regime I theorem
(`RealRooted.WeightedTriangle.PositiveBox.weightedTriangle_strictInterl_succ`) with constant
parameters `a m = a`, `b m = b`, `u m = r`, `c m = 1` and weights `w m k = r q ^ k`, the
`(a, b, q)`-colored binomial Eulerian box `0 < a ≤ r`, `0 < b ≤ r`, `q > 0`.

The all-ones triangle (`a = b = r = q = 1`) is the Haglund--Zhang refined binomial Eulerian
vector: row `n + 1` is `HaglundZhang.binomialRefined n`
(`binomialRefined_eq_map_weightedTriangle`), so column `0` of row `n + 2` is the binomial
Eulerian polynomial (`binomialEulerianPolynomial_eq_weightedTriangle`).  This gives simple
negative roots and strict interlacing without common roots for consecutive binomial Eulerian
polynomials (`OEIS A046802`).

The other named families (type B, type B binomial, `r`-colored and `r`-colored binomial
Eulerian polynomials, `(a, b)`- and `q`-binomial Eulerian polynomials, and on the Eulerian edge
the classical and `q`-Eulerian polynomials) are stated for the triangle with the parameters of
Abdelli's Table 1; identifying the triangle with independent definitions of these polynomials
is not done here.

Port of Khaled Abdelli's formalization (MIT license), 1khvled/symcat-open-problems @ 4c14afa
(Section 5, Corollaries 1--10).  The bridge to `HaglundZhang.binomialEulerianPolynomial` is new.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted.WeightedTriangle

/-- The `(a, b, q)`-colored binomial Eulerian parameters lie in the positive box. -/
theorem positiveBox_coloredBinomialEulerian {r q a b : ℝ} (hq : 0 < q) (ha : 0 < a)
    (har : a ≤ r) (hb : 0 < b) (hbr : b ≤ r) :
    PositiveBox (fun _ => a) (fun _ => b) (fun _ => r) (fun _ => 1) (fun _ k => r * q ^ k) where
  a_pos _ := ha
  b_pos _ := hb
  u_pos _ := ha.trans_le har
  c_nonneg _ := zero_le_one
  w_pos _ k := mul_pos (ha.trans_le har) (pow_pos hq k)
  c_mul_a_le _ := by simpa using har
  b_le _ := hbr

/-- **Abdelli, Corollary 8.**  For the `(a, b, q)`-colored binomial Eulerian triangle
(`0 < a ≤ r`, `0 < b ≤ r`, `q > 0`) consecutive column-`0` entries strictly interlace. -/
theorem coloredBinomialEulerian_strictInterl_succ {r q a b : ℝ} (hq : 0 < q) (ha : 0 < a)
    (har : a ≤ r) (hb : 0 < b) (hbr : b ≤ r) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => a) (fun _ => b) (fun _ => r) (fun _ => 1)
        (fun _ k => r * q ^ k) m 0)
      (weightedTriangle (fun _ => a) (fun _ => b) (fun _ => r) (fun _ => 1)
        (fun _ k => r * q ^ k) (m + 1) 0) :=
  (positiveBox_coloredBinomialEulerian hq ha har hb hbr).weightedTriangle_strictInterl_succ hm

/-- **Abdelli, Corollary 2.**  `(a, b)`-binomial Eulerian triangle, `a, b ∈ (0, 1]`. -/
theorem abBinomialEulerian_strictInterl_succ {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => a) (fun _ => b) (fun _ => 1) (fun _ => 1) (fun _ _ => 1) m 0)
      (weightedTriangle (fun _ => a) (fun _ => b) (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
        (m + 1) 0) := by
  simpa using coloredBinomialEulerian_strictInterl_succ (r := 1) (q := 1) one_pos ha ha1 hb hb1
    hm

/-- **Abdelli, Corollary 3.**  `q`-binomial Eulerian triangle (`w m k = q ^ k`), `q > 0`. -/
theorem qBinomialEulerian_strictInterl_succ {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ k => q ^ k)
        m 0)
      (weightedTriangle (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ k => q ^ k)
        (m + 1) 0) := by
  simpa using coloredBinomialEulerian_strictInterl_succ (r := 1) hq one_pos le_rfl one_pos
    le_rfl hm

/-- **Abdelli, Corollary 4.**  Type B Eulerian triangle `(a, b, u, c, w) = (1, 1, 2, 1, 2)`. -/
theorem typeBEulerian_strictInterl_succ {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ _ => 2) m 0)
      (weightedTriangle (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ _ => 2)
        (m + 1) 0) := by
  simpa using coloredBinomialEulerian_strictInterl_succ (r := 2) (q := 1) one_pos one_pos
    one_le_two one_pos one_le_two hm

/-- **Abdelli, Corollary 5.**  Type B binomial Eulerian triangle
`(a, b, u, c, w) = (1, 2, 2, 1, 2)`. -/
theorem typeBBinomialEulerian_strictInterl_succ {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ _ => 2) m 0)
      (weightedTriangle (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ _ => 2)
        (m + 1) 0) := by
  simpa using coloredBinomialEulerian_strictInterl_succ (r := 2) (q := 1) one_pos one_pos
    one_le_two two_pos le_rfl hm

/-- **Abdelli, Corollary 6.**  `r`-colored Eulerian triangle
`(a, b, u, c, w) = (1, r - 1, r, 1, r)`, `r > 1`. -/
theorem coloredEulerian_strictInterl_succ {r : ℝ} (hr : 1 < r) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => r - 1) (fun _ => r) (fun _ => 1) (fun _ _ => r)
        m 0)
      (weightedTriangle (fun _ => 1) (fun _ => r - 1) (fun _ => r) (fun _ => 1) (fun _ _ => r)
        (m + 1) 0) := by
  simpa using coloredBinomialEulerian_strictInterl_succ (q := 1) one_pos one_pos hr.le
    (sub_pos.mpr hr) (sub_le_self r zero_le_one) hm

/-- **Abdelli, Corollary 7.**  `r`-colored binomial Eulerian triangle
`(a, b, u, c, w) = (1, r, r, 1, r)`, `r ≥ 1`. -/
theorem rColoredBinomialEulerian_strictInterl_succ {r : ℝ} (hr : 1 ≤ r) {m : ℕ}
    (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => r) (fun _ => r) (fun _ => 1) (fun _ _ => r) m 0)
      (weightedTriangle (fun _ => 1) (fun _ => r) (fun _ => r) (fun _ => 1) (fun _ _ => r)
        (m + 1) 0) := by
  simpa using coloredBinomialEulerian_strictInterl_succ (q := 1) one_pos one_pos hr
    (one_pos.trans_le hr) le_rfl hm

/-! ### The binomial Eulerian polynomials -/

private theorem sum_map_range (f : ℕ → ℝ[X]) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem binomialRefined_step {a b u c : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (ha : ∀ m, a m = 1)
    (hb : ∀ m, b m = 1) (hu : ∀ m, u m = 1) (hc : ∀ m, c m = 1) (hw : ∀ m k, w m k = 1)
    (n t : ℕ) (ht : t ≤ n + 1) :
    ∑ j ∈ range (n + 1), thresholdEntry t (HaglundZhang.binomialMarker t) j *
        weightedTriangle a b u c w
          (n + 1) j =
      weightedTriangle a b u c w
        (n + 1 + 1) t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [weightedTriangle_succ_zero (by lia), sum_range_succ', sum_Ico_eq_sum_range]
    simp only [ha, hb, hw, thresholdEntry_self, map_one, one_mul,
      thresholdEntry_of_gt _ (Nat.succ_pos _), Nat.add_sub_cancel]
    rw [add_comm]
    exact congrArg₂ _ rfl (sum_congr rfl fun k _ => by rw [add_comm k 1])
  · have h1 : ∑ j ∈ Ico t (n + 1), thresholdEntry t (HaglundZhang.binomialMarker t) j *
          weightedTriangle a b u c w (n + 1) j =
        ∑ j ∈ Ico t (n + 1), weightedTriangle a b u c w (n + 1) j := by
      refine sum_congr rfl fun j hj => ?_
      rcases eq_or_lt_of_le (mem_Ico.mp hj).1 with hjt | hlt
      · simp [← hjt, ht0.ne']
      · rw [thresholdEntry_of_gt _ hlt, one_mul]
    have hX : ∑ j ∈ range t, thresholdEntry t (HaglundZhang.binomialMarker t) j *
          weightedTriangle a b u c w (n + 1) j =
        X * ∑ j ∈ range t, weightedTriangle a b u c w (n + 1) j := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [thresholdEntry_of_lt _ (mem_range.mp hj)]
    rw [← sum_range_add_sum_Ico _ ht, h1, hX, weightedTriangle_succ_of_le ht0.ne' ht,
      range_eq_Ico, sum_eq_sum_Ico_succ_bot ht0]
    simp only [hu, hc, hw, map_one, one_mul]

/-- Row `n + 1` of the all-ones weighted triangle is the Haglund--Zhang refined binomial
Eulerian vector. -/
theorem binomialRefined_eq_map_weightedTriangle (n : ℕ) :
    HaglundZhang.binomialRefined n = (List.range (n + 1)).map
      (weightedTriangle (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
        (n + 1)) := by
  induction n with
  | zero => simp [HaglundZhang.binomialRefined]
  | succ n ih =>
    simp only [HaglundZhang.binomialRefined, ih, matPolyAction, HaglundZhang.binomialMatrix,
      HaglundZhang.matrix, thresholdMatrix, HaglundZhang.binomialRows,
      HaglundZhang.binomialThresholds, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply, thresholdRow, List.zipWith_map, List.zipWith_self,
      sum_map_range]
    exact binomialRefined_step (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) n t (by have := List.mem_range.mp ht; lia)

/-- The binomial Eulerian polynomial is column `0` of row `n + 2` of the all-ones weighted
triangle. -/
theorem binomialEulerianPolynomial_eq_weightedTriangle (n : ℕ) :
    HaglundZhang.binomialEulerianPolynomial n =
      weightedTriangle (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
        (n + 2) 0 := by
  rw [← HaglundZhang.getElem_zero_binomialRefined_succ]
  simp [binomialRefined_eq_map_weightedTriangle]

private theorem positiveBox_ones :
    PositiveBox (fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 1) := by
  simpa using positiveBox_coloredBinomialEulerian (r := 1) (q := 1) one_pos one_pos le_rfl
    one_pos le_rfl

/-- **Abdelli, Corollary 1.**  The binomial Eulerian polynomials have simple real roots. -/
theorem isSimpleRealRooted_binomialEulerianPolynomial (n : ℕ) :
    IsSimpleRealRooted (HaglundZhang.binomialEulerianPolynomial n) := by
  rw [binomialEulerianPolynomial_eq_weightedTriangle]
  exact positiveBox_ones.isSimpleRealRooted_weightedTriangle (by lia)

/-- The roots of the binomial Eulerian polynomials are negative. -/
theorem binomialEulerianPolynomial_root_neg (n : ℕ) {x : ℝ}
    (hx : (HaglundZhang.binomialEulerianPolynomial n).IsRoot x) : x < 0 := by
  rw [binomialEulerianPolynomial_eq_weightedTriangle] at hx
  exact positiveBox_ones.weightedTriangle_zero_root_neg (by lia) hx

/-- **Abdelli, Corollary 1.**  Consecutive binomial Eulerian polynomials have no common root;
together with `HaglundZhang.binomialEulerianPolynomial_strictInterl_succ` their roots strictly
interlace. -/
theorem binomialEulerianPolynomial_succ_not_isRoot (n : ℕ) {x : ℝ}
    (hx : (HaglundZhang.binomialEulerianPolynomial n).IsRoot x) :
    ¬ (HaglundZhang.binomialEulerianPolynomial (n + 1)).IsRoot x := by
  rw [binomialEulerianPolynomial_eq_weightedTriangle] at hx ⊢
  exact positiveBox_ones.not_isRoot_weightedTriangle_succ_zero hx

/-- The entries of the Haglund--Zhang refined binomial Eulerian vector interlace from left to
right. -/
theorem binomialRefined_strictInterl_of_lt (n : ℕ) {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    StrictInterl
      ((HaglundZhang.binomialRefined n)[i]'(by
        rw [HaglundZhang.length_binomialRefined]; lia))
      ((HaglundZhang.binomialRefined n)[j]'(by
        rw [HaglundZhang.length_binomialRefined]; lia)) := by
  simp only [binomialRefined_eq_map_weightedTriangle, List.getElem_map, List.getElem_range]
  exact positiveBox_ones.weightedTriangle_strictInterl_of_lt hij (by lia)

/-! ### The Eulerian edge -/

/-- The `q`-Eulerian parameters `(a, b, u, c, w) = (1, 0, 1, 1, q ^ k)` lie on the Eulerian
edge. -/
theorem eulerianEdge_qEulerian {q : ℝ} (hq : 0 < q) :
    EulerianEdge (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ k => q ^ k) where
  a_pos _ := one_pos
  b_eq_zero _ := rfl
  u_pos _ := one_pos
  c_pos _ := one_pos
  w_pos _ k := pow_pos hq k
  c_mul_a_le _ := by norm_num

/-- **Abdelli, Corollary 10.**  For the `q`-Eulerian triangle `(1, 0, 1, 1, q ^ k)`, `q > 0`,
consecutive column-`0` entries strictly interlace. -/
theorem qEulerian_strictInterl_succ {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ k => q ^ k)
        m 0)
      (weightedTriangle (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ k => q ^ k)
        (m + 1) 0) :=
  (eulerianEdge_qEulerian hq).weightedTriangle_strictInterl_succ hm

/-- **Abdelli, Corollary 9.**  For the classical Eulerian triangle `(1, 0, 1, 1, 1)`
consecutive column-`0` entries strictly interlace. -/
theorem classicalEulerian_strictInterl_succ {m : ℕ} (hm : m ≠ 0) :
    StrictInterl
      (weightedTriangle (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ _ => 1) m 0)
      (weightedTriangle (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
        (m + 1) 0) := by
  simpa using qEulerian_strictInterl_succ (q := 1) one_pos hm

end RealRooted.WeightedTriangle
