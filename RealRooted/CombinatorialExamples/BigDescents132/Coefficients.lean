/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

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

public import RealRooted.CombinatorialExamples.BigDescents132.Identification
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact coefficient certificates and analytic generating function

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Finset _root_.Polynomial

/-! ### 4. Subtraction-Free `Nat` DP Table, Exact Coefficients, Degrees & Growth Bounds -/

/-- Pure-`Nat` polynomial addition (dense little-endian coefficient lists). -/
def natPolyAdd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: natPolyAdd xs ys

/-- Pure-`Nat` scalar multiplication on dense coefficient lists. -/
def natPolyScale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (c * x) :: natPolyScale c xs

/-- Pure-`Nat` polynomial multiplication on dense coefficient lists. -/
def natPolyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => natPolyAdd (natPolyScale a b) (0 :: natPolyMul as b)

/-- Real polynomial represented by a dense little-endian `List ℕ`. -/
noncomputable def polyOfNatList : List ℕ → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C (a : ℝ) + Polynomial.X * polyOfNatList as

theorem polyOfNatList_add (a b : List ℕ) :
    polyOfNatList (natPolyAdd a b) = polyOfNatList a + polyOfNatList b := by
  induction a generalizing b with
  | nil => cases b <;> simp [natPolyAdd, polyOfNatList]
  | cons x xs ih =>
    cases b with
    | nil => simp [natPolyAdd, polyOfNatList]
    | cons y ys =>
      simp only [natPolyAdd, polyOfNatList, ih, Nat.cast_add, map_add]; ring

theorem polyOfNatList_scale (c : ℕ) (b : List ℕ) :
    polyOfNatList (natPolyScale c b) = Polynomial.C (c : ℝ) * polyOfNatList b := by
  induction b with
  | nil => simp [natPolyScale, polyOfNatList]
  | cons y ys ih =>
    simp only [natPolyScale, polyOfNatList, ih, Nat.cast_mul, map_mul]; ring

theorem polyOfNatList_mul (a b : List ℕ) :
    polyOfNatList (natPolyMul a b) = polyOfNatList a * polyOfNatList b := by
  induction a with
  | nil => simp [natPolyMul, polyOfNatList]
  | cons x xs ih =>
    simp only [natPolyMul, polyOfNatList_add, polyOfNatList_scale, polyOfNatList, ih,
      Nat.cast_zero, map_zero, zero_add]
    ring

theorem polyOfNatList_coeff (l : List ℕ) (k : ℕ) :
    (polyOfNatList l).coeff k = ((l.getD k 0 : ℕ) : ℝ) := by
  induction l generalizing k with
  | nil => simp [polyOfNatList]
  | cons a as ih =>
    cases k with
    | zero => simp [polyOfNatList]
    | succ k' => simp [polyOfNatList, Polynomial.coeff_X_mul, ih]

theorem polyOfNatList_coeff_nonneg (l : List ℕ) (k : ℕ) : 0 ≤ (polyOfNatList l).coeff k := by
  rw [polyOfNatList_coeff]; exact Nat.cast_nonneg _

/-- Single `O(n^2)` DP step appending `(A_m, C_m, B_m)` using pure `Nat` arithmetic. -/
def dp132Step (tbl : List (List ℕ × List ℕ × List ℕ)) : List (List ℕ × List ℕ × List ℕ) :=
  let m := tbl.length
  if m = 0 then [([], [1], [1])]
  else if m = 1 then tbl ++ [([1], [], [1])]
  else
    let prev := tbl.getD (m - 1) ([], [], [])
    let aNext := natPolyAdd prev.1 (0 :: prev.2.1)
    let conv := (List.range (m - 2)).foldl (fun acc i =>
      let k := i + 1
      let bk := (tbl.getD k ([], [], [])).2.2
      let bmk := (tbl.getD (m - 1 - k) ([], [], [])).2.2
      natPolyAdd acc (natPolyMul bk bmk)) []
    let cNext := natPolyAdd prev.2.2 (0 :: conv)
    let bNext := natPolyAdd aNext cNext
    tbl ++ [(aNext, cNext, bNext)]

/-- Memoized `O(n^3)` pure-`Nat` DP table `[(A_0, C_0, B_0), …, (A_n, C_n, B_n)]`. -/
def dp132Table : ℕ → List (List ℕ × List ℕ × List ℕ)
  | 0 => [([], [1], [1])]
  | n + 1 => dp132Step (dp132Table n)

/-- Pure-`Nat` coefficient list of `B_n(t; 132)` computed in `O(n^3)`. -/
def b132Coeffs (n : ℕ) : List ℕ :=
  ((dp132Table n).getD n ([], [], [])).2.2

theorem dp132Table_length (n : ℕ) : (dp132Table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dp132Table, dp132Step, ih]
    split_ifs <;> simp [List.length_append] <;> lia

theorem dp132Table_prefix (n k : ℕ) (hk : k ≤ n) :
    (dp132Table n).getD k ([], [], []) = (dp132Table k).getD k ([], [], []) := by
  induction n with
  | zero =>
    have : k = 0 := by lia
    subst this; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkn : k ≤ n := Nat.le_of_lt_succ hlt
      have hlen : (dp132Table n).length = n + 1 := dp132Table_length n
      have hget : ∀ (l : List (List ℕ × List ℕ × List ℕ)) (x : List ℕ × List ℕ × List ℕ),
          k < l.length → (l ++ [x]).getD k ([], [], []) = l.getD k ([], [], []) := by
        intro l x hkl
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkl]
      have hne0 : ¬ (n + 1 = 0) := by lia
      simp only [dp132Table, dp132Step, hlen, hne0, ↓reduceIte]
      split_ifs <;> rw [hget _ _ (by lia), ih hkn]

theorem polyOfNatList_foldl_add {α : Type*} (l : List α) (f : α → List ℕ) (init : List ℕ) :
    polyOfNatList (l.foldl (fun acc x => natPolyAdd acc (f x)) init) =
      polyOfNatList init + (l.map (fun x => polyOfNatList (f x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyOfNatList_add]
    ring

theorem dp132Table_spec (n : ℕ) :
    polyOfNatList ((dp132Table n).getD n ([], [], [])).1 = bbar132 n ∧
    polyOfNatList ((dp132Table n).getD n ([], [], [])).2.1 = bnot132 n ∧
    polyOfNatList ((dp132Table n).getD n ([], [], [])).2.2 = b132 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [dp132Table, polyOfNatList, bbar132_zero, bnot132_zero, b132_zero]
    | 1 =>
      simp [dp132Table, dp132Step, polyOfNatList, bbar132_one, bnot132_one, b132_one]
    | m + 2 =>
      have hlen : (dp132Table (m + 1)).length = m + 2 := dp132Table_length (m + 1)
      have hget_last : ∀ (l : List (List ℕ × List ℕ × List ℕ)) (x : List ℕ × List ℕ × List ℕ),
          (l ++ [x]).getD l.length ([], [], []) = x := by
        intro l x; simp [List.getD_eq_getElem?_getD]
      have hstep : (dp132Table (m + 2)).getD (m + 2) ([], [], []) =
          (let prev := (dp132Table (m + 1)).getD (m + 1) ([], [], [])
           let aNext := natPolyAdd prev.1 (0 :: prev.2.1)
           let conv := (List.range m).foldl (fun acc i =>
             let k := i + 1
             let bk := ((dp132Table (m + 1)).getD k ([], [], [])).2.2
             let bmk := ((dp132Table (m + 1)).getD (m + 1 - k) ([], [], [])).2.2
             natPolyAdd acc (natPolyMul bk bmk)) []
           let cNext := natPolyAdd prev.2.2 (0 :: conv)
           (aNext, cNext, natPolyAdd aNext cNext)) := by
        conv_lhs => rw [dp132Table, dp132Step]
        have hm0 : ¬ (dp132Table (m + 1)).length = 0 := by lia
        have hm1 : ¬ (dp132Table (m + 1)).length = 1 := by lia
        simp only [hm0, hm1, ↓reduceIte]
        have hidx : m + 2 = (dp132Table (m + 1)).length := hlen.symm
        conv_lhs => arg 2; rw [hidx]
        rw [hget_last]
        simp only [hlen, Nat.add_sub_cancel]
        rfl
      rw [hstep]
      have hprev := ih (m + 1) (by lia)
      have ha : polyOfNatList (natPolyAdd ((dp132Table (m + 1)).getD (m + 1) ([], [], [])).1
          (0 :: ((dp132Table (m + 1)).getD (m + 1) ([], [], [])).2.1)) = bbar132 (m + 2) := by
        rw [polyOfNatList_add, polyOfNatList, Nat.cast_zero, map_zero, zero_add,
            hprev.1, hprev.2.1, bbar132_succ_succ]
      have hconv : polyOfNatList ((List.range m).foldl (fun acc i =>
          natPolyAdd acc (natPolyMul ((dp132Table (m + 1)).getD (i + 1) ([], [], [])).2.2
            ((dp132Table (m + 1)).getD (m + 1 - (i + 1)) ([], [], [])).2.2)) []) =
          ∑ k ∈ Finset.Ico 1 (m + 1), b132 k * b132 (m + 1 - k) := by
        rw [polyOfNatList_foldl_add, polyOfNatList, zero_add]
        have hmap : (List.range m).map (fun i => polyOfNatList
            (natPolyMul ((dp132Table (m + 1)).getD (i + 1) ([], [], [])).2.2
              ((dp132Table (m + 1)).getD (m + 1 - (i + 1)) ([], [], [])).2.2)) =
            (List.range m).map (fun i => b132 (i + 1) * b132 (m + 1 - (i + 1))) := by
          refine List.map_congr_left fun i hi => ?_
          rw [List.mem_range] at hi
          rw [polyOfNatList_mul, dp132Table_prefix (m + 1) (i + 1) (by lia),
              dp132Table_prefix (m + 1) (m + 1 - (i + 1)) (by lia),
              (ih (i + 1) (by lia)).2.2, (ih (m + 1 - (i + 1)) (by lia)).2.2]
        rw [hmap]
        have hlist_sum : ∀ (r : ℕ) (g : ℕ → Polynomial ℝ),
            ((List.range r).map g).sum = ∑ i ∈ Finset.range r, g i := by
          intro r g
          induction r with
          | zero => simp
          | succ r ih_r =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih_r, Finset.sum_range_succ]
        rw [hlist_sum]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; lia
        · intro a _ b _ hab; lia
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by lia), by lia⟩
        · intro i _; rfl
      have hc : polyOfNatList (natPolyAdd ((dp132Table (m + 1)).getD (m + 1) ([], [], [])).2.2
          (0 :: (List.range m).foldl (fun acc i =>
            natPolyAdd acc (natPolyMul ((dp132Table (m + 1)).getD (i + 1) ([], [], [])).2.2
              ((dp132Table (m + 1)).getD (m + 1 - (i + 1)) ([], [], [])).2.2)) [])) =
          bnot132 (m + 2) := by
        rw [polyOfNatList_add, polyOfNatList, Nat.cast_zero, map_zero, zero_add,
            hprev.2.2, hconv, bnot132_succ_succ]
      refine ⟨ha, hc, ?_⟩
      rw [polyOfNatList_add, ha, hc, b132_eq_Bbar_add_Bnot]

theorem polyOfNatList_b132Coeffs (n : ℕ) : polyOfNatList (b132Coeffs n) = b132 n :=
  (dp132Table_spec n).2.2

theorem bbar132_coeff_nonneg (n k : ℕ) : 0 ≤ (bbar132 n).coeff k := by
  rw [← (dp132Table_spec n).1]; exact polyOfNatList_coeff_nonneg _ _

theorem bnot132_coeff_nonneg (n k : ℕ) : 0 ≤ (bnot132 n).coeff k := by
  rw [← (dp132Table_spec n).2.1]; exact polyOfNatList_coeff_nonneg _ _

theorem b132_coeff_nonneg (n k : ℕ) : 0 ≤ (b132 n).coeff k := by
  rw [← polyOfNatList_b132Coeffs n]; exact polyOfNatList_coeff_nonneg _ _

theorem bbar132_eval_zero (n : ℕ) (hn : 1 ≤ n) : (bbar132 n).eval 0 = 1 := by
  induction n with
  | zero => lia
  | succ k ih =>
    cases k with
    | zero => simp [bbar132_one]
    | succ m =>
      rw [bbar132_succ_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          zero_mul, add_zero]
      exact ih (by lia)

theorem b132_eval_zero (n : ℕ) (hn : 1 ≤ n) : (b132 n).eval 0 = (n : ℝ) := by
  induction n with
  | zero => lia
  | succ k ih =>
    cases k with
    | zero => simp [b132_one]
    | succ m =>
      rw [b132_succ_succ, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, zero_mul, add_zero, bbar132_eval_zero (m + 2) (by lia),
          ih (by lia)]
      push_cast; ring

theorem bbar132_coeff_one (n : ℕ) :
    (bbar132 (n + 1)).coeff 1 = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [bbar132_one, Polynomial.coeff_one]
  | succ m ih =>
    rw [bbar132_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih]
    have hc0 : (bnot132 (m + 1)).coeff 0 = (m : ℝ) := by
      have h1 := congrArg (Polynomial.eval 0) (b132_eq_Bbar_add_Bnot (m + 1))
      simp only [Polynomial.eval_add, b132_eval_zero (m + 1) (by lia),
        bbar132_eval_zero (m + 1) (by lia), ← Polynomial.coeff_zero_eq_eval_zero] at h1
      push_cast at h1; linarith
    rw [hc0]; push_cast; ring

theorem sum_Ico_mul_sub (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    rw [h1, Finset.sum_insert (by simp)]
    have hsplit : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * ((m + 2 - k : ℕ) : ℝ) =
        ∑ k ∈ Finset.Ico 1 (m + 1), ((k : ℝ) * ((m + 1 - k : ℕ) : ℝ) + (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      have hnat : m + 2 - k = (m + 1 - k) + 1 := by lia
      rw [hnat]; push_cast; ring
    rw [hsplit, Finset.sum_add_distrib, ih]
    have htri : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have h0 : ∑ k ∈ Finset.range (m + 1), (k : ℝ) =
          (0 : ℝ) + ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) := by
        have : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
        rw [this, Finset.sum_insert (by simp)]; simp
      have hnat_sum : 2 * ∑ k ∈ Finset.range (m + 1), k = m * (m + 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two (m + 1)
      have hcast : (2 : ℝ) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
        have hc := congrArg (Nat.cast (R := ℝ)) hnat_sum
        push_cast at hc; exact hc
      linarith
    rw [htri]
    have hsub : m + 2 - (m + 1) = 1 := by lia
    rw [hsub]; push_cast; ring

theorem b132_coeff_one (n : ℕ) :
    (b132 (n + 1)).coeff 1 =
      ((n + 1 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 6)) / 24 := by
  induction n with
  | zero => simp [b132_one, Polynomial.coeff_one]
  | succ m ih =>
    rw [b132_succ_succ, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        bbar132_coeff_one (m + 1), ih, Polynomial.finsetSum_coeff]
    have hconv : ∑ k ∈ Finset.Ico 1 (m + 1), (b132 k * b132 (m + 1 - k)).coeff 0 =
        ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_zero_eq_eval_zero,
          b132_eval_zero k (by lia), b132_eval_zero (m + 1 - k) (by lia)]
    rw [hconv, sum_Ico_mul_sub]
    push_cast; ring

/-- The enumerator has the canonical degree. -/
theorem b132_natDegree (n : ℕ) : (b132 n).natDegree = deg132 n := by
  rw [b132_eq_bigDescentPoly, RealRooted.BigDescents132.natDegree_bigDescentPoly]
  unfold deg132
  congr 1
  lia

/-- The enumerator has positive leading coefficient. -/
theorem b132_leadingCoeff_pos (n : ℕ) : 0 < (b132 n).leadingCoeff := by
  rw [b132_eq_bigDescentPoly]
  exact RealRooted.BigDescents132.hasPosLeadingCoeff_bigDescentPoly n

theorem sum_conv_le_sq {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g j * g (k - j) ≤
      (∑ i ∈ Finset.range (M + 1), g i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  let T := (Finset.range (M + 1)).sigma (fun k => Finset.range (k + 1))
  have h1 : ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g j * g (k - j) =
      ∑ x ∈ T, g x.2 * g (x.1 - x.2) :=
    (Finset.sum_sigma (Finset.range (M + 1)) (fun k => Finset.range (k + 1))
      (fun x => g x.2 * g (x.1 - x.2))).symm
  rw [h1]
  have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2)) (T : Set (Σ _ : ℕ, ℕ)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range] at ha hb
    have hfst : a.2 = b.2 := congrArg Prod.fst hab
    have hsnd : a.1 - a.2 = b.1 - b.2 := congrArg Prod.snd hab
    have h1eq : a.1 = b.1 := by lia
    cases a; cases b; simp_all
  have hsub : T.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2)) ⊆
      Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    simp only [T, Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_range]; lia
  calc ∑ x ∈ T, g x.2 * g (x.1 - x.2)
      = ∑ p ∈ T.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2)), g p.1 * g p.2 :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => g p.1 * g p.2) hinj).symm
    _ ≤ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), g p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hg p.1) (hg p.2))
    _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), g i * g j :=
        Finset.sum_product' (Finset.range (M + 1)) (Finset.range (M + 1)) (fun i j => g i * g j)

theorem bbar132_eval_one (n : ℕ) : (bbar132 (n + 1)).eval 1 = (b132 n).eval 1 := by
  cases n with
  | zero => simp [bbar132_one, b132_zero]
  | succ m =>
    rw [bbar132_succ_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
        ← Polynomial.eval_add, ← b132_eq_Bbar_add_Bnot]

theorem b132_eval_one_nonneg (n : ℕ) : 0 ≤ (b132 n).eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ => by simpa using b132_coeff_nonneg n k

theorem b132_eval_one_catalan (n : ℕ) :
    (b132 (n + 1)).eval 1 =
      ∑ k ∈ Finset.range (n + 1), (b132 k).eval 1 * (b132 (n - k)).eval 1 := by
  cases n with
  | zero => simp [b132_zero, b132_one]
  | succ m =>
    rw [b132_succ_succ, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, one_mul, bbar132_eval_one (m + 1), Polynomial.eval_finsetSum]
    have hsplit : Finset.range (m + 2) =
        insert 0 (insert (m + 1) (Finset.Ico 1 (m + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [b132_zero, Polynomial.eval_one, one_mul, Nat.sub_zero, Nat.sub_self, mul_one,
      Polynomial.eval_mul]
    ring

theorem b132_eval_one_le_four_pow (n : ℕ) : (b132 n).eval 1 ≤ (4 : ℝ) ^ n := by
  let g : ℕ → ℝ := fun k => (b132 k).eval 1 * (1 / 4 : ℝ) ^ k
  have hg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (b132_eval_one_nonneg k) (by positivity)
  have hS : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), g k ≤ 2 := by
    intro N
    induction N with
    | zero => simp [g, b132_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ']
      have hg0 : g 0 = 1 := by simp [g, b132_zero]
      rw [hg0]
      have hrew : ∑ k ∈ Finset.range (M + 1), g (k + 1) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g j * g (k - j) :=
            by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g]
        rw [b132_eval_one_catalan k, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hpow : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k - j))
          := by
          rw [← pow_add, Nat.add_sub_of_le hjk, pow_succ']
        rw [hpow]; ring
      have hconv : ∑ k ∈ Finset.range (M + 1), g (k + 1) ≤
          (1 / 4 : ℝ) * (∑ i ∈ Finset.range (M + 1), g i) ^ 2 := by
        rw [hrew]; exact mul_le_mul_of_nonneg_left (sum_conv_le_sq hg M) (by norm_num)
      have hS_nn : 0 ≤ ∑ i ∈ Finset.range (M + 1), g i := Finset.sum_nonneg fun i _ => hg i
      nlinarith
  cases n with
  | zero => simp [b132_zero]
  | succ m =>
    have h2 := hS (m + 1)
    have hterm : g 0 + g (m + 1) ≤ ∑ k ∈ Finset.range (m + 2), g k := by
      have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; lia
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hg k)
      rw [Finset.sum_pair (by lia)] at hle; exact hle
    have hg0 : g 0 = 1 := by simp [g, b132_zero]
    rw [hg0] at hterm
    have hpow : (b132 (m + 1)).eval 1 * (1 / 4 : ℝ) ^ (m + 1) ≤ 1 := by
      change g (m + 1) ≤ 1; linarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
    have hmul : (b132 (m + 1)).eval 1 * ((1 / 4 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1)) ≤
        1 * (4 : ℝ) ^ (m + 1) := by nlinarith
    have hcancel : (1 / 4 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hcancel] at hmul; linarith

theorem abs_B132_eval_neg_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    |(b132 n).eval (-u)| ≤ (4 * (1 + u)) ^ n := by
  have hdeg_le : (b132 n).natDegree ≤ n := by
    cases n with
    | zero => simp [b132_zero]
    | succ m => rw [b132_natDegree (m + 1)]; unfold deg132; lia
  have hev_neg : (b132 n).eval (-u) = ∑ k ∈ Finset.range (n + 1), (b132 n).coeff k * (-u) ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) (-u)
  have h1 : |(b132 n).eval (-u)| ≤ (b132 n).eval 1 * (1 + u) ^ n := by
    rw [hev_neg]
    calc |∑ k ∈ Finset.range (n + 1), (b132 n).coeff k * (-u) ^ k|
        ≤ ∑ k ∈ Finset.range (n + 1), |(b132 n).coeff k * (-u) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (b132 n).coeff k * (1 + u) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (b132_coeff_nonneg n k), abs_of_pos hu]
          refine mul_le_mul_of_nonneg_left ?_ (b132_coeff_nonneg n k)
          calc u ^ k ≤ (1 + u) ^ k := pow_le_pow_left₀ hu.le (by linarith) k
            _ ≤ (1 + u) ^ n := pow_le_pow_right₀ (by linarith) (Nat.le_of_lt_succ
              (Finset.mem_range.mp hk))
      _ = (b132 n).eval 1 * (1 + u) ^ n := by
          rw [← Finset.sum_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]; simp
  calc |(b132 n).eval (-u)| ≤ (b132 n).eval 1 * (1 + u) ^ n := h1
    _ ≤ (4 : ℝ) ^ n * (1 + u) ^ n :=
        mul_le_mul_of_nonneg_right (b132_eval_one_le_four_pow n) (by positivity)
    _ = (4 * (1 + u)) ^ n := (mul_pow 4 (1 + u) n).symm

theorem abs_Bbar132_eval_neg_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    |(bbar132 n).eval (-u)| ≤ (4 * (1 + u)) ^ n := by
  have hdeg_le : (bbar132 n).natDegree ≤ n := by
    cases n with
    | zero => simp [bbar132_zero]
    | succ m =>
      have hle : (bbar132 (m + 1)).natDegree ≤ (b132 (m + 1)).natDegree := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
        intro k hk
        have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hk
        have heq := congrArg (fun p : ℝ[X] ↦ p.coeff k) (b132_eq_Bbar_add_Bnot (m + 1))
        simp only [Polynomial.coeff_add, hz] at heq
        linarith [bbar132_coeff_nonneg (m + 1) k, bnot132_coeff_nonneg (m + 1) k]
      rw [b132_natDegree (m + 1)] at hle
      unfold deg132 at hle
      lia
  have hev_neg : (bbar132 n).eval (-u) = ∑ k ∈ Finset.range (n + 1), (bbar132 n).coeff k * (-u) ^ k
    :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) (-u)
  have h1 : |(bbar132 n).eval (-u)| ≤ (bbar132 n).eval 1 * (1 + u) ^ n := by
    rw [hev_neg]
    calc |∑ k ∈ Finset.range (n + 1), (bbar132 n).coeff k * (-u) ^ k|
        ≤ ∑ k ∈ Finset.range (n + 1), |(bbar132 n).coeff k * (-u) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (bbar132 n).coeff k * (1 + u) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (bbar132_coeff_nonneg n k), abs_of_pos hu]
          refine mul_le_mul_of_nonneg_left ?_ (bbar132_coeff_nonneg n k)
          calc u ^ k ≤ (1 + u) ^ k := pow_le_pow_left₀ hu.le (by linarith) k
            _ ≤ (1 + u) ^ n := pow_le_pow_right₀ (by linarith) (Nat.le_of_lt_succ
              (Finset.mem_range.mp hk))
      _ = (bbar132 n).eval 1 * (1 + u) ^ n := by
          rw [← Finset.sum_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]; simp
  have hle4 : (bbar132 n).eval 1 ≤ (4 : ℝ) ^ n := by
    cases n with
    | zero => simp [bbar132_zero]
    | succ m =>
      rw [bbar132_eval_one]
      calc (b132 m).eval 1 ≤ (4 : ℝ) ^ m := b132_eval_one_le_four_pow m
        _ ≤ (4 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) m]
  calc |(bbar132 n).eval (-u)| ≤ (bbar132 n).eval 1 * (1 + u) ^ n := h1
    _ ≤ (4 : ℝ) ^ n * (1 + u) ^ n := mul_le_mul_of_nonneg_right hle4 (by positivity)
    _ = (4 * (1 + u)) ^ n := (mul_pow 4 (1 + u) n).symm

/-- Complex-cast coefficient helper `B_n(-u; 132) ∈ ℂ`. -/
noncomputable def b132C (u : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal ((b132 n).eval (-u))

/-- Complex-cast auxiliary coefficient `Bbar_n(-u; 132) ∈ ℂ`. -/
noncomputable def bbar132C (u : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal ((bbar132 n).eval (-u))

/-- Complex-cast complementary coefficient `C_n(-u; 132) ∈ ℂ`. -/
noncomputable def bnot132C (u : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal ((bnot132 n).eval (-u))

/-- Convergent generating function `B(-u, z) = ∑_{n=0}^∞ B_n(-u; 132) z^n`. -/
noncomputable def b132GF (u : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, b132C u n * z ^ n

/-- Convergent auxiliary generating function `Bbar(-u, z) = ∑_{n=0}^∞ Bbar_n(-u; 132) z^n`. -/
noncomputable def bbar132GF (u : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, bbar132C u n * z ^ n

theorem b132GF_summable_norm {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : ‖z‖ < (4 * (1 + u))⁻¹) :
    Summable (fun n : ℕ => ‖b132C u n * z ^ n‖) := by
  have h4s : 0 < 4 * (1 + u) := by linarith
  have hlt1 : 4 * (1 + u) * ‖z‖ < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz h4s
    rwa [mul_inv_cancel₀ h4s.ne'] at hmul
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hlt1)
  rw [b132C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_B132_eval_neg_le hu n) (by positivity)

theorem bbar132GF_summable_norm {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : ‖z‖ < (4 * (1 + u))⁻¹) :
    Summable (fun n : ℕ => ‖bbar132C u n * z ^ n‖) := by
  have h4s : 0 < 4 * (1 + u) := by linarith
  have hlt1 : 4 * (1 + u) * ‖z‖ < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz h4s
    rwa [mul_inv_cancel₀ h4s.ne'] at hmul
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hlt1)
  rw [bbar132C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_Bbar132_eval_neg_le hu n) (by positivity)

/-- Exact quadratic algebraic equation satisfied by `B(-u, z)` on `‖z‖ < (4(1+u))⁻¹`
    (`[ERZ26]` Theorem 2.1):
    `u z (1 - s z) B(-u, z)² + P_lin(z, s) B(-u, z) - (s² z² - s z + 1) = 0`, where `s = 1 + u`. -/
theorem b132GF_quadratic {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : ‖z‖ < (4 * (1 + u))⁻¹) :
    let s : ℂ := 1 + (u : ℂ)
    (u : ℂ) * z * (1 - s * z) * (b132GF u z) ^ 2 +
      plin z s * b132GF u z - (s ^ 2 * z ^ 2 - s * z + 1) = 0 := by
  intro s
  set B := b132GF u z
  set Bb := bbar132GF u z
  have hB_norm := b132GF_summable_norm hu hz
  have hBb_norm := bbar132GF_summable_norm hu hz
  have hB_sum : Summable (fun n : ℕ => b132C u n * z ^ n) := hB_norm.of_norm
  have hBb_sum : Summable (fun n : ℕ => bbar132C u n * z ^ n) := hBb_norm.of_norm
  have hB0 : b132C u 0 = 1 := by simp [b132C, b132_zero]
  have hBb0 : bbar132C u 0 = 0 := by simp [bbar132C, bbar132_zero]
  have hBb1 : bbar132C u 1 = 1 := by simp [bbar132C, bbar132_one]
  have hBn0 : bnot132C u 0 = 1 := by simp [bnot132C, bnot132_zero]
  have hBn1 : bnot132C u 1 = 0 := by simp [bnot132C, bnot132_one]
  have hBn_eq : ∀ n, bnot132C u n = b132C u n - bbar132C u n := by
    intro n
    have h := congrArg (Polynomial.eval (-u)) (b132_eq_Bbar_add_Bnot n)
    simp only [Polynomial.eval_add] at h
    unfold bnot132C b132C bbar132C
    rw [show (bnot132 n).eval (-u) = (b132 n).eval (-u) - (bbar132 n).eval (-u) by linarith,
        Complex.ofReal_sub]
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else b132C u n * z ^ n
  have ha_norm : Summable (fun n => ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hB_norm
    dsimp only [a]; split_ifs
    · simp only [norm_zero, Complex.norm_mul, norm_pow]; positivity
    · exact le_rfl
  have hB_tail : ∑' m : ℕ, b132C u (m + 1) * z ^ (m + 1) = B - 1 := by
    have hsplit := hB_sum.tsum_eq_zero_add
    change _ = (∑' n, b132C u n * z ^ n) - 1
    rw [hsplit, hB0]; ring
  have hBb_tail : ∑' m : ℕ, bbar132C u (m + 1) * z ^ (m + 1) = Bb := by
    have hsplit := hBb_sum.tsum_eq_zero_add
    change _ = ∑' n, bbar132C u n * z ^ n
    rw [hsplit, hBb0]; ring
  have ha_sum : ∑' n, a n = B - 1 := by
    rw [ha_norm.of_norm.tsum_eq_zero_add]
    simp only [a, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact hB_tail
  have hB1 : Summable (fun m : ℕ => b132C u (m + 1) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hB_sum
  have hBb1_s : Summable (fun m : ℕ => bbar132C u (m + 1) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hBb_sum
  have heq1 : Bb = z + z * Bb - (u : ℂ) * z * (B - Bb - 1) := by
    have hBb_shift : Bb = z + ∑' m : ℕ, bbar132C u (m + 2) * z ^ (m + 2) := by
      change ∑' n, bbar132C u n * z ^ n = _
      rw [hBb_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hBb_sum).tsum_eq_zero_add,
          hBb0, hBb1]; ring
    have hstep1 : ∀ m : ℕ, bbar132C u (m + 2) * z ^ (m + 2) =
        z * (bbar132C u (m + 1) * z ^ (m + 1)) -
        (u : ℂ) * z * (b132C u (m + 1) * z ^ (m + 1) - bbar132C u (m + 1) * z ^ (m + 1)) := by
      intro m
      have hrec := congrArg (Polynomial.eval (-u)) (bbar132_succ_succ m)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at hrec
      have hcast : bbar132C u (m + 2) =
          bbar132C u (m + 1) - (u : ℂ) * (b132C u (m + 1) - bbar132C u (m + 1)) := by
        rw [← hBn_eq (m + 1)]
        unfold bbar132C bnot132C
        rw [hrec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]; ring
      rw [hcast]; ring
    conv_lhs => rw [hBb_shift]
    simp_rw [hstep1]
    rw [Summable.tsum_sub (hBb1_s.mul_left z) ((hB1.sub hBb1_s).mul_left ((u : ℂ) * z)),
        tsum_mul_left, tsum_mul_left, Summable.tsum_sub hB1 hBb1_s, hB_tail, hBb_tail]
    ring
  have heq2 : B - Bb = 1 + z * (B - 1) - (u : ℂ) * z * (B - 1) ^ 2 := by
    let c : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), a k * a (n - k)
    have hcauchy : (B - 1) ^ 2 = ∑' n : ℕ, c n := by
      rw [sq, ← ha_sum]
      exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm ha_norm
    have hc_sum : Summable c := (summable_norm_sum_mul_range_of_summable_norm ha_norm
      ha_norm).of_norm
    have hdiff_fun : (fun n : ℕ => bnot132C u n * z ^ n) =
        (fun n : ℕ => b132C u n * z ^ n - bbar132C u n * z ^ n) := by
      ext n; rw [hBn_eq n]; ring
    have hdiff_sum : Summable (fun n : ℕ => bnot132C u n * z ^ n) := by
      rw [hdiff_fun]; exact hB_sum.sub hBb_sum
    have hBnot_eq : B - Bb = ∑' n : ℕ, bnot132C u n * z ^ n := by
      rw [hdiff_fun, Summable.tsum_sub hB_sum hBb_sum]; rfl
    have hBnot_shift : ∑' n : ℕ, bnot132C u n * z ^ n =
        1 + ∑' m : ℕ, bnot132C u (m + 2) * z ^ (m + 2) := by
      rw [hdiff_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hdiff_sum).tsum_eq_zero_add,
          hBn0, hBn1]; ring
    have hconv_term : ∀ m : ℕ, c (m + 1) =
        (∑ k ∈ Finset.Ico 1 (m + 1), b132C u k * b132C u (m + 1 - k)) * z ^ (m + 1) := by
      intro m
      dsimp only [c]
      have hsplit : Finset.range (m + 2) = insert 0 (insert (m + 1) (Finset.Ico 1 (m + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_mul]
      simp only [a, ↓reduceIte, zero_mul, Nat.sub_self, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      have h1 : k ≠ 0 := by lia
      have h2 : m + 1 - k ≠ 0 := by lia
      simp only [h1, h2, ↓reduceIte]
      have hpow : z ^ k * z ^ (m + 1 - k) = z ^ (m + 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by lia)]
      linear_combination b132C u k * b132C u (m + 1 - k) * hpow
    have hstep2 : ∀ m : ℕ, bnot132C u (m + 2) * z ^ (m + 2) =
        z * (b132C u (m + 1) * z ^ (m + 1)) - (u : ℂ) * z * c (m + 1) := by
      intro m
      have hrec := congrArg (Polynomial.eval (-u)) (bnot132_succ_succ m)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_finsetSum] at hrec
      have hcast : bnot132C u (m + 2) = b132C u (m + 1) -
          (u : ℂ) * ∑ k ∈ Finset.Ico 1 (m + 1), b132C u k * b132C u (m + 1 - k) := by
        unfold bnot132C b132C
        rw [hrec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]
        simp only [Complex.ofReal_mul]; ring
      rw [hcast, hconv_term m]; ring
    have hc1 : Summable (fun m : ℕ => c (m + 1)) := (summable_nat_add_iff 1).mpr hc_sum
    have hc0 : c 0 = 0 := by simp [c, a]
    have hc_tail : ∑' m : ℕ, c (m + 1) = (B - 1) ^ 2 := by
      rw [hcauchy, hc_sum.tsum_eq_zero_add, hc0, zero_add]
    conv_lhs => rw [hBnot_eq, hBnot_shift]
    simp_rw [hstep2]
    rw [Summable.tsum_sub (hB1.mul_left z) (hc1.mul_left ((u : ℂ) * z)),
        tsum_mul_left, tsum_mul_left, hB_tail, hc_tail]
    ring
  unfold plin
  linear_combination (1 - s * z) * heq2 + heq1

end RealRooted.BigDescents132.Lee
