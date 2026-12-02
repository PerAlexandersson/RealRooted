module

public import RealRooted.VeroneseRecognition.ResidueOperators
import Mathlib.Tactic

/-!
# Source-conditional Veronese recognition certificates

The contract in issue #2116 retains the scalar seed, affine substitution,
selected residue, original row origin, and every exceptional row. Both the
source recurrence and the operator identity are all-index assertions. A finite
recurrence fit supplies neither assertion and cannot construct a certificate.
No real-rootedness conclusion is inferred from algebraic recognition alone.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Veronese

variable {K : Type*} [Field K] {r : ℕ}

/-- Source data for recognition, including exact identities for the infinite tail
and the exceptional prefix. The source vector records all companion sections. -/
structure RecognitionSource (hr : 0 < r) (P : ℕ → K[X]) where
  /-- The selected residue. -/
  residue : Fin r
  /-- The first source row represented by the operator orbit. -/
  origin : ℕ
  /-- The translation in the section variable. -/
  alpha : K
  /-- The scale in the section variable. -/
  beta : K
  /-- The affine substitution is invertible. -/
  beta_ne_zero : beta ≠ 0
  /-- The full scalar initial polynomial. -/
  seed : K[X]
  /-- All companion sections, indexed from the tail origin. -/
  sections : ℕ → Fin r → K[X]
  /-- The displayed residue operators of the source recurrence. -/
  operators : ℕ → Module.End K (Fin r → K[X])
  /-- The seed agrees with every initial section. -/
  initial : sections 0 = residueEquiv hr seed
  /-- The source recurrence holds at every tail index. -/
  transition : ∀ n, sections (n + 1) = operators n (sections n)
  /-- The source row identification holds at every tail index. -/
  row_identity : ∀ n, P (origin + n) =
    (sections n residue).comp (C alpha + C beta * X)
  /-- Each earlier source row is retained separately. -/
  exceptionalRows : Fin origin → K[X]
  /-- The exceptional rows agree with the source. -/
  exceptional_identity : ∀ i : Fin origin, P (i : ℕ) = exceptionalRows i

/-- A recognition certificate adds a finite scalar differential normal form and
its all-index operator identity to the source contract. -/
structure RecognitionCertificate (hr : 0 < r) (P : ℕ → K[X]) extends RecognitionSource hr P where
  /-- A uniform upper bound for the scalar differential order. -/
  order : ℕ
  /-- The scalar polynomial coefficients at each tail index. -/
  coefficients : ℕ → ℕ → K[X]
  /-- The displayed operators equal these scalar operators on every input and at every index. -/
  operator_identity : ∀ n, operators n = residueDifferentialSum hr order (coefficients n)

/-- The reconstructed scalar parent orbit, starting with the recorded seed. -/
def RecognitionCertificate.parent {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) : ℕ → K[X]
  | 0 => c.seed
  | n + 1 => differentialSum c.order (c.coefficients n) (c.parent n)

/-- Every companion section is recovered from the reconstructed scalar parent. -/
theorem RecognitionCertificate.sections_eq {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) (n : ℕ) :
    c.sections n = residueEquiv hr (c.parent n) := by
  induction n with
  | zero => exact c.initial
  | succ n ih =>
      rw [c.transition, c.operator_identity, ih, RecognitionCertificate.parent,
        ← residueConj_differentialSum]
      funext i
      simp only [residueConj_apply]
      rw [← residueEquiv_symm_apply hr, LinearEquiv.symm_apply_apply]
      rfl

/-- Every tail row is the selected section of the reconstructed scalar parent,
with the recorded affine substitution and original row origin. -/
theorem RecognitionCertificate.row_eq {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) (n : ℕ) :
    P (c.origin + n) =
      ((c.parent n).veroneseSection r c.residue).comp (C c.alpha + C c.beta * X) := by
  rw [c.row_identity, c.sections_eq, residueEquiv_apply]

/-- The certificate describes every original row, including its exceptional prefix. -/
theorem RecognitionCertificate.all_rows_eq {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) (n : ℕ) :
    P n = if h : n < c.origin then c.exceptionalRows ⟨n, h⟩ else
      ((c.parent (n - c.origin)).veroneseSection r c.residue).comp
        (C c.alpha + C c.beta * X) := by
  split_ifs with h
  · exact c.exceptional_identity ⟨n, h⟩
  · have hn : c.origin + (n - c.origin) = n := by lia
    simpa only [hn] using c.row_eq (n - c.origin)

/-- The recorded seed is forced by the complete initial residue vector. -/
theorem RecognitionCertificate.seed_eq_recompose {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) :
    c.seed = veroneseRecompose r (c.sections 0) := by
  rw [c.initial]
  exact (veroneseRecompose_veroneseSection hr c.seed).symm

/-- The reconstructed scalar orbit is the unique orbit with the recorded seed and recurrence. -/
theorem RecognitionCertificate.parent_unique {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) (Q : ℕ → K[X]) (h0 : Q 0 = c.seed)
    (hstep : ∀ n, Q (n + 1) = differentialSum c.order (c.coefficients n) (Q n)) :
    Q = c.parent := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hstep, RecognitionCertificate.parent, ih]

/-- A certificate implies the commutator identity at every source index. -/
theorem RecognitionCertificate.iterate_commutator_eq_zero {hr : 0 < r} {P : ℕ → K[X]}
    (c : RecognitionCertificate hr P) (n : ℕ) :
    (commutator (residueShift hr))^[c.order + 1] (c.operators n) = 0 := by
  rw [c.operator_identity, ← residueConj_differentialSum,
    ← residueConj_iterate_commutator, iterate_commutator_differentialSum, map_zero]

/-- The all-index commutator test constructs a recognition certificate without
weakening the source contract or dropping the seed, origin, affine map, or exceptions. -/
def RecognitionSource.certify [CharZero K] {hr : 0 < r} {P : ℕ → K[X]}
    (s : RecognitionSource hr P) (d : ℕ)
    (h : ∀ n, (commutator (residueShift hr))^[d + 1] (s.operators n) = 0) :
    RecognitionCertificate hr P where
  toRecognitionSource := s
  order := d
  coefficients n := Classical.choose
    ((iterate_commutator_residueShift_eq_zero_iff hr (s.operators n) d).mp (h n))
  operator_identity n := Classical.choose_spec
    ((iterate_commutator_residueShift_eq_zero_iff hr (s.operators n) d).mp (h n))

/-- Recognition by the commutator criterion is equivalent to existence of an exact
scalar-operator lift, with the original source data retained literally. -/
theorem RecognitionSource.exists_certificate_iff [CharZero K] {hr : 0 < r}
    {P : ℕ → K[X]} (s : RecognitionSource hr P) (d : ℕ) :
    (∃ c : RecognitionCertificate hr P, c.toRecognitionSource = s ∧ c.order = d) ↔
      ∀ n, (commutator (residueShift hr))^[d + 1] (s.operators n) = 0 := by
  constructor
  · rintro ⟨c, hc, hd⟩ n
    have h := c.iterate_commutator_eq_zero n
    rw [hd] at h
    simpa only [← hc] using h
  · intro h
    exact ⟨s.certify d h, rfl, rfl⟩

end RealRooted.Veronese
