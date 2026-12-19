/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RealRooted.CombinatorialExamples.CatalanWordPeaks.Basic
public import RealRooted.Basic.ProperPosition
public import RealRooted.SimpleRoots
import RealRooted.CombinatorialExamples.CatalanWordPeaks.Certificates
import RealRooted.CombinatorialExamples.CatalanWordPeaks.FiniteData
import Mathlib.Tactic

/-!
# Kernel-checked finite Catalan strict-peak certificates

These theorems concern exactly the polynomial defined by the binomial formula.
All arithmetic certificates are reduced by the kernel, without native evaluation
or increased resource limits. The analytic tail is not used here.
-/

public noncomputable section

namespace RealRooted.CatalanWordPeaks.Finite

private def check (n : ℕ) : Bool :=
  checkRow n (centers.getD n #[]) &&
    (if n < 150 then checkPair n (centers.getD n #[]) (centers.getD (n + 1) #[]) else true)

private theorem checked000 : check 0 = true := by decide +kernel
private theorem checked001 : check 1 = true := by decide +kernel
private theorem checked002 : check 2 = true := by decide +kernel
private theorem checked003 : check 3 = true := by decide +kernel
private theorem checked004 : check 4 = true := by decide +kernel
private theorem checked005 : check 5 = true := by decide +kernel
private theorem checked006 : check 6 = true := by decide +kernel
private theorem checked007 : check 7 = true := by decide +kernel
private theorem checked008 : check 8 = true := by decide +kernel
private theorem checked009 : check 9 = true := by decide +kernel
private theorem checked010 : check 10 = true := by decide +kernel
private theorem checked011 : check 11 = true := by decide +kernel
private theorem checked012 : check 12 = true := by decide +kernel
private theorem checked013 : check 13 = true := by decide +kernel
private theorem checked014 : check 14 = true := by decide +kernel
private theorem checked015 : check 15 = true := by decide +kernel
private theorem checked016 : check 16 = true := by decide +kernel
private theorem checked017 : check 17 = true := by decide +kernel
private theorem checked018 : check 18 = true := by decide +kernel
private theorem checked019 : check 19 = true := by decide +kernel
private theorem checked020 : check 20 = true := by decide +kernel
private theorem checked021 : check 21 = true := by decide +kernel
private theorem checked022 : check 22 = true := by decide +kernel
private theorem checked023 : check 23 = true := by decide +kernel
private theorem checked024 : check 24 = true := by decide +kernel
private theorem checked025 : check 25 = true := by decide +kernel
private theorem checked026 : check 26 = true := by decide +kernel
private theorem checked027 : check 27 = true := by decide +kernel
private theorem checked028 : check 28 = true := by decide +kernel
private theorem checked029 : check 29 = true := by decide +kernel
private theorem checked030 : check 30 = true := by decide +kernel
private theorem checked031 : check 31 = true := by decide +kernel
private theorem checked032 : check 32 = true := by decide +kernel
private theorem checked033 : check 33 = true := by decide +kernel
private theorem checked034 : check 34 = true := by decide +kernel
private theorem checked035 : check 35 = true := by decide +kernel
private theorem checked036 : check 36 = true := by decide +kernel
private theorem checked037 : check 37 = true := by decide +kernel
private theorem checked038 : check 38 = true := by decide +kernel
private theorem checked039 : check 39 = true := by decide +kernel
private theorem checked040 : check 40 = true := by decide +kernel
private theorem checked041 : check 41 = true := by decide +kernel
private theorem checked042 : check 42 = true := by decide +kernel
private theorem checked043 : check 43 = true := by decide +kernel
private theorem checked044 : check 44 = true := by decide +kernel
private theorem checked045 : check 45 = true := by decide +kernel
private theorem checked046 : check 46 = true := by decide +kernel
private theorem checked047 : check 47 = true := by decide +kernel
private theorem checked048 : check 48 = true := by decide +kernel
private theorem checked049 : check 49 = true := by decide +kernel
private theorem checked050 : check 50 = true := by decide +kernel
private theorem checked051 : check 51 = true := by decide +kernel
private theorem checked052 : check 52 = true := by decide +kernel
private theorem checked053 : check 53 = true := by decide +kernel
private theorem checked054 : check 54 = true := by decide +kernel
private theorem checked055 : check 55 = true := by decide +kernel
private theorem checked056 : check 56 = true := by decide +kernel
private theorem checked057 : check 57 = true := by decide +kernel
private theorem checked058 : check 58 = true := by decide +kernel
private theorem checked059 : check 59 = true := by decide +kernel
private theorem checked060 : check 60 = true := by decide +kernel
private theorem checked061 : check 61 = true := by decide +kernel
private theorem checked062 : check 62 = true := by decide +kernel
private theorem checked063 : check 63 = true := by decide +kernel
private theorem checked064 : check 64 = true := by decide +kernel
private theorem checked065 : check 65 = true := by decide +kernel
private theorem checked066 : check 66 = true := by decide +kernel
private theorem checked067 : check 67 = true := by decide +kernel
private theorem checked068 : check 68 = true := by decide +kernel
private theorem checked069 : check 69 = true := by decide +kernel
private theorem checked070 : check 70 = true := by decide +kernel
private theorem checked071 : check 71 = true := by decide +kernel
private theorem checked072 : check 72 = true := by decide +kernel
private theorem checked073 : check 73 = true := by decide +kernel
private theorem checked074 : check 74 = true := by decide +kernel
private theorem checked075 : check 75 = true := by decide +kernel
private theorem checked076 : check 76 = true := by decide +kernel
private theorem checked077 : check 77 = true := by decide +kernel
private theorem checked078 : check 78 = true := by decide +kernel
private theorem checked079 : check 79 = true := by decide +kernel
private theorem checked080 : check 80 = true := by decide +kernel
private theorem checked081 : check 81 = true := by decide +kernel
private theorem checked082 : check 82 = true := by decide +kernel
private theorem checked083 : check 83 = true := by decide +kernel
private theorem checked084 : check 84 = true := by decide +kernel
private theorem checked085 : check 85 = true := by decide +kernel
private theorem checked086 : check 86 = true := by decide +kernel
private theorem checked087 : check 87 = true := by decide +kernel
private theorem checked088 : check 88 = true := by decide +kernel
private theorem checked089 : check 89 = true := by decide +kernel
private theorem checked090 : check 90 = true := by decide +kernel
private theorem checked091 : check 91 = true := by decide +kernel
private theorem checked092 : check 92 = true := by decide +kernel
private theorem checked093 : check 93 = true := by decide +kernel
private theorem checked094 : check 94 = true := by decide +kernel
private theorem checked095 : check 95 = true := by decide +kernel
private theorem checked096 : check 96 = true := by decide +kernel
private theorem checked097 : check 97 = true := by decide +kernel
private theorem checked098 : check 98 = true := by decide +kernel
private theorem checked099 : check 99 = true := by decide +kernel
private theorem checked100 : check 100 = true := by decide +kernel
private theorem checked101 : check 101 = true := by decide +kernel
private theorem checked102 : check 102 = true := by decide +kernel
private theorem checked103 : check 103 = true := by decide +kernel
private theorem checked104 : check 104 = true := by decide +kernel
private theorem checked105 : check 105 = true := by decide +kernel
private theorem checked106 : check 106 = true := by decide +kernel
private theorem checked107 : check 107 = true := by decide +kernel
private theorem checked108 : check 108 = true := by decide +kernel
private theorem checked109 : check 109 = true := by decide +kernel
private theorem checked110 : check 110 = true := by decide +kernel
private theorem checked111 : check 111 = true := by decide +kernel
private theorem checked112 : check 112 = true := by decide +kernel
private theorem checked113 : check 113 = true := by decide +kernel
private theorem checked114 : check 114 = true := by decide +kernel
private theorem checked115 : check 115 = true := by decide +kernel
private theorem checked116 : check 116 = true := by decide +kernel
private theorem checked117 : check 117 = true := by decide +kernel
private theorem checked118 : check 118 = true := by decide +kernel
private theorem checked119 : check 119 = true := by decide +kernel
private theorem checked120 : check 120 = true := by decide +kernel
private theorem checked121 : check 121 = true := by decide +kernel
private theorem checked122 : check 122 = true := by decide +kernel
private theorem checked123 : check 123 = true := by decide +kernel
private theorem checked124 : check 124 = true := by decide +kernel
private theorem checked125 : check 125 = true := by decide +kernel
private theorem checked126 : check 126 = true := by decide +kernel
private theorem checked127 : check 127 = true := by decide +kernel
private theorem checked128 : check 128 = true := by decide +kernel
private theorem checked129 : check 129 = true := by decide +kernel
private theorem checked130 : check 130 = true := by decide +kernel
private theorem checked131 : check 131 = true := by decide +kernel
private theorem checked132 : check 132 = true := by decide +kernel
private theorem checked133 : check 133 = true := by decide +kernel
private theorem checked134 : check 134 = true := by decide +kernel
private theorem checked135 : check 135 = true := by decide +kernel
private theorem checked136 : check 136 = true := by decide +kernel
private theorem checked137 : check 137 = true := by decide +kernel
private theorem checked138 : check 138 = true := by decide +kernel
private theorem checked139 : check 139 = true := by decide +kernel
private theorem checked140 : check 140 = true := by decide +kernel
private theorem checked141 : check 141 = true := by decide +kernel
private theorem checked142 : check 142 = true := by decide +kernel
private theorem checked143 : check 143 = true := by decide +kernel
private theorem checked144 : check 144 = true := by decide +kernel
private theorem checked145 : check 145 = true := by decide +kernel
private theorem checked146 : check 146 = true := by decide +kernel
private theorem checked147 : check 147 = true := by decide +kernel
private theorem checked148 : check 148 = true := by decide +kernel
private theorem checked149 : check 149 = true := by decide +kernel
private theorem checked150 : check 150 = true := by decide +kernel

private theorem checkedRange0 (n : Fin 50) : check (n.val + 0) = true := by
  fin_cases n
  exacts [checked000, checked001, checked002, checked003, checked004, checked005, checked006,
    checked007, checked008, checked009, checked010, checked011, checked012, checked013,
    checked014, checked015, checked016, checked017, checked018, checked019, checked020,
    checked021, checked022, checked023, checked024, checked025, checked026, checked027,
    checked028, checked029, checked030, checked031, checked032, checked033, checked034,
    checked035, checked036, checked037, checked038, checked039, checked040, checked041,
    checked042, checked043, checked044, checked045, checked046, checked047, checked048,
    checked049]

private theorem checkedRange50 (n : Fin 50) : check (n.val + 50) = true := by
  fin_cases n
  exacts [checked050, checked051, checked052, checked053, checked054, checked055, checked056,
    checked057, checked058, checked059, checked060, checked061, checked062, checked063,
    checked064, checked065, checked066, checked067, checked068, checked069, checked070,
    checked071, checked072, checked073, checked074, checked075, checked076, checked077,
    checked078, checked079, checked080, checked081, checked082, checked083, checked084,
    checked085, checked086, checked087, checked088, checked089, checked090, checked091,
    checked092, checked093, checked094, checked095, checked096, checked097, checked098,
    checked099]

private theorem checkedRange100 (n : Fin 50) : check (n.val + 100) = true := by
  fin_cases n
  exacts [checked100, checked101, checked102, checked103, checked104, checked105, checked106,
    checked107, checked108, checked109, checked110, checked111, checked112, checked113,
    checked114, checked115, checked116, checked117, checked118, checked119, checked120,
    checked121, checked122, checked123, checked124, checked125, checked126, checked127,
    checked128, checked129, checked130, checked131, checked132, checked133, checked134,
    checked135, checked136, checked137, checked138, checked139, checked140, checked141,
    checked142, checked143, checked144, checked145, checked146, checked147, checked148,
    checked149]

private theorem checkedRange150 (n : Fin 1) : check (n.val + 150) = true := by
  fin_cases n
  · exact checked150

private theorem checked (n : Fin (150 + 1)) : check n = true := by
  have hv := n.isLt
  by_cases h0 : n.val < 50
  · exact checkedRange0 ⟨n.val, h0⟩
  · by_cases h1 : n.val < 100
    · have heq : n.val - 50 + 50 = n.val := by lia
      simpa only [heq] using checkedRange50 ⟨n.val - 50, by lia⟩
    · by_cases h2 : n.val < 150
      · have heq : n.val - 100 + 100 = n.val := by lia
        simpa only [heq] using checkedRange100 ⟨n.val - 100, by lia⟩
      · have heq : n.val - 150 + 150 = n.val := by lia
        simpa only [heq] using checkedRange150 ⟨n.val - 150, by lia⟩

private theorem row_checked {n : ℕ} (hn : n ≤ 150) :
    checkRow n (centers.getD n #[]) = true :=
  (Bool.and_eq_true_iff.mp (checked ⟨n, by lia⟩)).1

/-- Every row through 150 splits with simple negative roots and has its exact degree. -/
theorem polynomial_roots {n : ℕ} (hn : n ≤ 150) :
    (polynomial n).Splits ∧ HasSimpleRoots (polynomial n) ∧
      (polynomial n).natDegree = rowDegree n ∧ ∀ x ∈ (polynomial n).roots, x < 0 :=
  polynomial_roots_of_checkRow (row_checked hn)

/-- Every consecutive pair before 150 strictly interlaces in the standard orientation,
with no common roots and with the new rightmost root strictly farther right. -/
theorem polynomial_strictInterl {n : ℕ} (hn : n < 150) :
    StrictInterl (polynomial n) (polynomial (n + 1)) ∧
      (∀ x, ¬ ((polynomial n).IsRoot x ∧ (polynomial (n + 1)).IsRoot x)) ∧
      (rowDegree n ≠ 0 → ∃ y ∈ (polynomial (n + 1)).roots,
        (∀ x ∈ (polynomial n).roots, x < y) ∧
        ∀ z ∈ (polynomial (n + 1)).roots, z ≤ y) := by
  have hp := (Bool.and_eq_true_iff.mp (checked ⟨n, by lia⟩)).2
  rw [ite_eq_left hn] at hp
  exact strictInterl_of_checkPair (row_checked hn.le) (row_checked (by lia)) hp

end RealRooted.CatalanWordPeaks.Finite
