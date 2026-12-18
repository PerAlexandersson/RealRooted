module

import RealRooted.BorceaBranden.Transcendental.RealClassificationCore
public import RealRooted.BorceaBranden.Transcendental.RealOperatorBasics

public section

open Filter Topology

noncomputable section

namespace RealRooted.BorceaBranden

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem preservesRealStabilityOnDegreeBox_of_preservesRealStability
    (T : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ)
    (hT : PreservesRealStability T) (κ : σ → ℕ) :
    PreservesRealStabilityOnDegreeBox κ
      (T.comp (MvPolynomial.degreeOfLE σ ℝ κ).subtype) := by
  exact fun p hp => hT p.1 hp

omit [Fintype σ] in
private theorem not_hasStableRankTwoRepresentation_of_bad_polynomial
    (T : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ)
    (p : MvPolynomial σ ℝ) (hp : ¬MvRealStableOrZero (T p))
    (κ : σ → ℕ) (hpκ : ∀ i, p.degreeOf i ≤ κ i) :
    ¬HasStableRankTwoRepresentation κ
      (T.comp (MvPolynomial.degreeOfLE σ ℝ κ).subtype) := by
  intro hrank
  let q : MvPolynomial.degreeOfLE σ ℝ κ :=
    ⟨p, (MvPolynomial.mem_degreeOfLE_iff_degreeOf p).2 hpκ⟩
  obtain ⟨α, β, P, Q, hall, hrepr⟩ := hrank
  apply hp
  have hq := hrepr q
  change T p = (α q) • P + (β q) • Q at hq
  rw [hq, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  exact hall (α q) (β q)

/-- Necessity in real Borcea--Brändén Theorem 1.4
(arXiv:0809.0401): a global real stability preserver has the stable
rank-at-most-two form, or one of its two signed transcendental symbols lies in
the real stable-limit class. -/
theorem rankTwo_or_signedTranscendentalSymbol_stableLimit_of_preservesRealStability
    (T : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ)
    (hT : PreservesRealStability T) :
    HasGlobalStableRankTwoRepresentation T ∨
      IsRealStableLimit (realTranscendentalSymbolPolynomial T) ∨
      IsRealStableLimit
        (negRightFamily (realTranscendentalSymbolPolynomial T)) := by
  classical
  by_cases hrange : ∀ p, MvRealStableOrZero (T p)
  · exact Or.inl
      (hasStableRankTwoRangeRepresentation_of_forall_realStableOrZero T hrange)
  · obtain ⟨p, hp⟩ := not_forall.mp hrange
    let β (m : ℕ) := constExp σ (m + 1)
    let good (P : (σ →₀ ℕ) → MvPolynomial σ ℝ) (m : ℕ) :=
      MvRealStableOrZero (realGlue P (fun α => fall α (β m)) (β m))
    have limit (P : (σ →₀ ℕ) → MvPolynomial σ ℝ) (h : ∃ᶠ m in atTop, good P m) :
        IsRealStableLimit P := by
      obtain ⟨b, hb, hgood⟩ := frequently_iff_seq_forall.mp h
      exact isRealStableLimit_of_cofinal_constExp_realGlue_stableOrZero P b hb hgood
    let P := realTranscendentalSymbolPolynomial T
    have hsign : ∀ᶠ m in atTop, good P m ∨ good (negRightFamily P) m := by
      filter_upwards [eventually_ge_atTop p.totalDegree] with m hm
      have hbox (i : σ) : p.degreeOf i ≤ β m i :=
        (MvPolynomial.degreeOf_le_totalDegree p i).trans (hm.trans (Nat.le_succ m))
      have hpres := preservesRealStabilityOnDegreeBox_of_preservesRealStability
        T hT (fun i => β m i)
      have hfinite := (realStabilityOnDegreeBox_iff_rankTwo_or_stable_symbol _ _).mp hpres
      exact (hfinite.resolve_left
        (not_hasStableRankTwoRepresentation_of_bad_polynomial T p hp _ hbox)).imp
          (realGlue_stableOrZero_of_algebraicSymbol_realStable T (β m))
          (realGlue_negRight_stableOrZero_of_algebraicSymbolNegRight_realStable T (β m))
    exact Or.inr ((frequently_or_distrib.mp hsign.frequently).imp (limit P)
      (limit (negRightFamily P)))

/-- **Real Borcea--Brändén Theorem 1.4** (arXiv:0809.0401).
A real linear operator preserves multivariate real stability exactly when it
has the stable rank-at-most-two form, or one of its two signed
transcendental symbols belongs to the real stable-limit class. -/
theorem realStability_iff_rankTwo_or_stableLimit_signedSymbol
    (T : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ) :
    PreservesRealStability T ↔
      HasGlobalStableRankTwoRepresentation T ∨
        IsRealStableLimit (realTranscendentalSymbolPolynomial T) ∨
        IsRealStableLimit
          (negRightFamily (realTranscendentalSymbolPolynomial T)) := by
  constructor
  · exact rankTwo_or_signedTranscendentalSymbol_stableLimit_of_preservesRealStability T
  · rintro (hRank | hPositive | hNegative)
    · exact hRank.preservesRealStability
    · exact preservesRealStability_of_realTranscendentalSymbol_stableLimit T hPositive
    · exact
        preservesRealStability_of_negRight_transcendentalSymbol_stableLimit
          T hNegative

end RealRooted.BorceaBranden
