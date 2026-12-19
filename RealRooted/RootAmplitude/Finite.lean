module

public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite root-amplitude algebra

Algebraic formulas which reduce monotonicity of a finite root-amplitude product
to a comparison of distance products.
-/

@[expose] public section

namespace RealRooted.RootAmplitude

open Finset

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable (g : ℕ → K)

/-- The normalized amplitude at the `k`-th member of a finite positive sequence. -/
def amplitude (n k : ℕ) : K :=
  ∏ j ∈ (range n).erase k, |1 - g k / g j|

/-- The product of distances from the `k`-th member to the others. -/
def gapProd (n k : ℕ) : K :=
  ∏ j ∈ (range n).erase k, |g k - g j|

/-- Clearing denominators turns the amplitude product into the distance product. -/
theorem amplitude_mul_prod (n k : ℕ) (hpositive : ∀ i, 0 < g i) :
    amplitude g n k * ∏ j ∈ (range n).erase k, g j = gapProd g n k := by
  rw [amplitude, gapProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  have hj : 0 < g j := hpositive j
  have hrewrite : |1 - g k / g j| * g j = |(1 - g k / g j) * g j| := by rw [abs_mul, abs_of_pos hj]
  have hdivision : (1 - g k / g j) * g j = g j - g k := by field_simp
  rw [hrewrite, hdivision]
  exact abs_sub_comm _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The product over `range n` with one factor removed. -/
theorem prod_erase (n k : ℕ) (hindex : k < n) :
    (∏ j ∈ (range n).erase k, g j) * g k = ∏ j ∈ range n, g j := by
  rw [mul_comm]
  exact Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hindex)

/-- The amplitude in closed form, up to multiplication by the root product. -/
theorem amplitude_eq (n k : ℕ) (hindex : k < n) (hpositive : ∀ i, 0 < g i) :
    amplitude g n k * ∏ j ∈ range n, g j = g k * gapProd g n k := by
  rw [← prod_erase g n k hindex, ← mul_assoc, amplitude_mul_prod g n k hpositive, mul_comm]

/-- Amplitude monotonicity is equivalent to a comparison of distance products. -/
theorem amplitude_le_amplitude_iff (n k : ℕ) (hindex : k < n) (hnext : k + 1 < n)
    (hpositive : ∀ i, 0 < g i) :
    amplitude g n k ≤ amplitude g n (k + 1)
      ↔ g k * gapProd g n k ≤ g (k + 1) * gapProd g n (k + 1) := by
  have hproduct : 0 < ∏ j ∈ range n, g j :=
    Finset.prod_pos (fun j _ => hpositive j)
  constructor
  · intro h
    rw [← amplitude_eq g n k hindex hpositive, ← amplitude_eq g n (k + 1) hnext hpositive]
    exact mul_le_mul_of_nonneg_right h (le_of_lt hproduct)
  · intro h
    rw [← amplitude_eq g n k hindex hpositive, ← amplitude_eq g n (k + 1) hnext hpositive] at h
    exact le_of_mul_le_mul_right h hproduct

/-- Removing an in-range index splits a finite range into its lower and upper
parts. -/
theorem erase_range_eq (n k : ℕ) (hindex : k < n) :
    (range n).erase k = range k ∪ Ico (k + 1) n := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  lia

/-- Under strict monotonicity, the distance product splits into lower and upper
positive factors. -/
theorem gapProd_split (hstrict : StrictMono g) (n k : ℕ) (hindex : k < n) :
    gapProd g n k
      = (∏ j ∈ range k, (g k - g j)) * ∏ j ∈ Ico (k + 1) n, (g j - g k) := by
  have hdisjoint : Disjoint (range k) (Ico (k + 1) n) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_Ico] at hb
    lia
  rw [gapProd, erase_range_eq n k hindex, Finset.prod_union hdisjoint]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j hj
    have hlt : g j < g k := hstrict (Finset.mem_range.mp hj)
    exact abs_of_pos (by linarith)
  · refine Finset.prod_congr rfl ?_
    intro j hj
    have hlt : g k < g j := hstrict (Finset.mem_Ico.mp hj).1
    rw [abs_sub_comm]
    exact abs_of_pos (by linarith)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Splits off the shared nearest-neighbor factor on the low side. -/
theorem prod_range_succ_split (k : ℕ) :
    ∏ j ∈ range (k + 1), (g (k + 1) - g j)
      = (g (k + 1) - g k) * ∏ j ∈ range k, (g (k + 1) - g j) := by
  rw [Finset.prod_range_succ]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Splits off the shared nearest-neighbor factor on the high side. -/
theorem prod_Ico_split (n k : ℕ) (hnext : k + 1 < n) :
    ∏ j ∈ Ico (k + 1) n, (g j - g k)
      = (g (k + 1) - g k) * ∏ j ∈ Ico (k + 2) n, (g j - g k) := by
  rw [show Ico (k + 1) n = insert (k + 1) (Ico (k + 2) n) from ?_,
    Finset.prod_insert (by simp)]
  ext j
  simp only [Finset.mem_Ico, Finset.mem_insert]
  lia

/-- A core comparison of normalized distances implies amplitude monotonicity. -/
theorem amplitude_le_amplitude_of_core (hpositive : ∀ i, 0 < g i) (hstrict : StrictMono g)
    (n k : ℕ) (hnext : k + 1 < n)
    (hcore : ∏ j ∈ Ico (k + 2) n, (1 + (g (k + 1) - g k) / (g j - g (k + 1)))
      ≤ (1 + (g (k + 1) - g k) / g k)
          * ∏ j ∈ range k, (1 + (g (k + 1) - g k) / (g k - g j))) :
    amplitude g n k ≤ amplitude g n (k + 1) := by
  set D : K := g (k + 1) - g k with hDdef
  have key : ∀ (s : Finset ℕ) (u v : ℕ → K), (∀ j ∈ s, 0 < u j) →
      (∀ j ∈ s, v j = u j + D) →
      ∏ j ∈ s, v j = (∏ j ∈ s, u j) * ∏ j ∈ s, (1 + D / u j) := by
    intro s u v hu hv
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := (hu j hj).ne'
    rw [hv j hj]
    field_simp
  have hbelow : ∀ j ∈ range k, 0 < g k - g j :=
    fun _ hj => sub_pos.mpr (hstrict (Finset.mem_range.mp hj))
  have habove : ∀ j ∈ Ico (k + 2) n, 0 < g j - g (k + 1) :=
    fun j hj => sub_pos.mpr (hstrict (by have := (Finset.mem_Ico.mp hj).1; lia))
  have hlow := key (range k) _ (fun j => g (k + 1) - g j) hbelow (fun j _ => by rw [hDdef]; ring)
  have hhigh := key (Ico (k + 2) n) _ (fun j => g j - g k) habove
    (fun j _ => by rw [hDdef]; ring)
  have hmul := mul_le_mul_of_nonneg_left hcore
    (by have := hpositive k; have := Finset.prod_pos hbelow; have := Finset.prod_pos habove
        have : 0 < D := sub_pos.mpr (hstrict k.lt_succ_self)
        positivity : 0 ≤ g k * (∏ j ∈ range k, (g k - g j)) * D *
          ∏ j ∈ Ico (k + 2) n, (g j - g (k + 1)))
  have hcurrent : g k * (1 + D / g k) = g (k + 1) := by
    have := (hpositive k).ne'
    field_simp
    rw [hDdef]
    ring
  rw [amplitude_le_amplitude_iff g n k (by lia) hnext hpositive,
    gapProd_split g hstrict n k (by lia), gapProd_split g hstrict n (k + 1) hnext,
    prod_Ico_split g n k hnext, show Ico (k + 1 + 1) n = Ico (k + 2) n from rfl,
    prod_range_succ_split g k, hlow, hhigh, ← hDdef]
  refine (le_of_eq (by ring)).trans (hmul.trans (le_of_eq ?_))
  rw [← hcurrent]
  ring

end

end RealRooted.RootAmplitude
