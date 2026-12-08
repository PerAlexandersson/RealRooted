module

public import RealRooted.Hermite.Homogeneous
public import RealRooted.SimpleRoots
public import RealRooted.Favard.Recurrence
import RealRooted.Favard
import Mathlib.Tactic

/-!
# The Hermite family in bipartite block limits

The homogeneous polynomial `hermiteHomogeneous X (C (-v / 2)) n` has the
normalization `Hₙ(z;v)` of RealRooted #2683. Positive variance gives exact degree,
simple real roots, and genuinely strict consecutive interlacing by Favard's theorem.
Source: unpublished proof,
https://github.com/PerAlexandersson/RealRooted/issues/2646#issuecomment-7304912667.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.BipartiteClustering

/-- The variance-parameter Hermite polynomials satisfy the usual Favard recurrence. -/
theorem hermiteHomogeneous_satisfiesFavardRecurrence (v : ℝ) :
    SatisfiesFavardRecurrence (hermiteHomogeneous X (C (-v / 2)))
      (fun _ => 0) (fun n => v * n) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp
  · intro n
    rw [hermiteHomogeneous_add_two]
    have he : (2 : ℝ) * (n + 1) * (-v / 2) = -(v * (n + 1)) := by ring
    have hc : (2 : ℝ[X]) * (n + 1) * C (-v / 2) = -C (v * (n + 1)) := by
      simpa only [map_mul, map_neg, map_add, map_one, map_ofNat, map_natCast] using
        congrArg (C : ℝ →+* ℝ[X]) he
    simp only [map_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [hc, neg_mul, sub_eq_add_neg]

/-- The Hermite polynomial with variance `v` is monic of degree `n`. -/
theorem hermiteHomogeneous_isMonicOfDegree (v : ℝ) (n : ℕ) :
    (hermiteHomogeneous X (C (-v / 2)) n).IsMonicOfDegree n :=
  (hermiteHomogeneous_satisfiesFavardRecurrence v).isMonicOfDegree n

/-- Positive variance gives genuinely strict interlacing, including absence of shared roots. -/
theorem hermiteHomogeneous_interlaces {v : ℝ} (hv : 0 < v) (n : ℕ) :
    Interlaces (hermiteHomogeneous X (C (-v / 2)) n)
        (hermiteHomogeneous X (C (-v / 2)) (n + 1)) ∧
      ∀ x : ℝ, ¬ ((hermiteHomogeneous X (C (-v / 2)) n).IsRoot x ∧
        (hermiteHomogeneous X (C (-v / 2)) (n + 1)).IsRoot x) := by
  have hrec := hermiteHomogeneous_satisfiesFavardRecurrence v
  have hpos (k : ℕ) : 0 < v * (k + 1 : ℕ) := mul_pos hv (by positivity)
  refine ⟨(favardInterlacing hrec hpos n).toInterlaces ?_, ?_⟩
  · rw [hrec.natDegree_eq, hrec.natDegree_eq]
  · intro x hx
    exact noCommonRoot_succ_of_favard hrec hpos n x hx.1 hx.2

/-- Every positive-variance Hermite polynomial has simple real roots. -/
theorem hermiteHomogeneous_isSimpleRealRooted {v : ℝ} (hv : 0 < v) (n : ℕ) :
    IsSimpleRealRooted (hermiteHomogeneous X (C (-v / 2)) n) := by
  have h := hermiteHomogeneous_interlaces hv n
  have hs := h.1.toStrictInterl
  exact ⟨hs.1.1, hs.1.2, (hs.hasSimpleRoots_of_no_common_root h.2).1⟩

/-- The cap-model variance is strictly positive, including the cap-one boundary. -/
theorem variance_pos {d : ℕ} (hd : d ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < (d : ℝ) ^ 2 + 2 * b / a := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hdpos) (by positivity)

/-- The Hermite limit for every allowed cap-model variance has simple real roots
and strictly interlaces the next degree with no shared root. -/
theorem hermiteHomogeneous_variance_roots {d : ℕ} (hd : d ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) :
    let v := (d : ℝ) ^ 2 + 2 * b / a
    IsSimpleRealRooted (hermiteHomogeneous X (C (-v / 2)) n) ∧
      Interlaces (hermiteHomogeneous X (C (-v / 2)) n)
        (hermiteHomogeneous X (C (-v / 2)) (n + 1)) ∧
      ∀ x : ℝ, ¬ ((hermiteHomogeneous X (C (-v / 2)) n).IsRoot x ∧
        (hermiteHomogeneous X (C (-v / 2)) (n + 1)).IsRoot x) := by
  have hv := variance_pos hd ha hb
  exact ⟨hermiteHomogeneous_isSimpleRealRooted hv n, hermiteHomogeneous_interlaces hv n⟩

end RealRooted.BipartiteClustering
