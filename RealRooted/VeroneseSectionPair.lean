module

import RealRooted.VeroneseMatrix
public import RealRooted.VeroneseSection

/-!
# Strict interlacing between normalized Veronese sections

The production Veronese matrix theorem packages the residue sections of one
nonnegative real-rooted polynomial as a descending weak interlacing list.
This file extracts the strict two-section corollary when both residues are
nonzero.  Unlike the legacy pair-section tactics, it needs no conditional
`*Statement` bridge.

This sequence-independent corollary was first used in
`ProofsOeis.VeronesePairs`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

theorem strictInterl_veroneseSectionPolynomial_of_residue_lt
    {r j k : ℕ} (hr : 0 < r) (hjk : j < k) (hk : k < r)
    {p : ℝ[X]} (hpnn : HasNonnegCoeffs p) (hp0 : p ≠ 0)
    (hps : p.Splits)
    (hj0 : veroneseSectionPolynomial r j p ≠ 0)
    (hk0 : veroneseSectionPolynomial r k p ≠ 0) :
    StrictInterl (veroneseSectionPolynomial r k p)
      (veroneseSectionPolynomial r j p) := by
  have hpkg :=
    isInterlacingSeq0Nonneg_and_real_veroneseSectionPolynomialListDesc_of_realRooted_nonneg
      hr hpnn hp0 hps
  have hg : ∀ x < r, (veroneseSectionPolynomialListDesc r p).get
      ⟨r - 1 - x, by rw [length_veroneseSectionPolynomialListDesc]; lia⟩ =
      veroneseSectionPolynomial r x p := fun x hx => by
    rw [get_veroneseSectionPolynomialListDesc p (⟨r - 1 - x, by lia⟩ : Fin r)]
    congr 1
    lia
  have h := (isInterlacingSeq0_iff_pairwise.mp hpkg.1.1).rel_get_of_lt
    (a := ⟨r - 1 - k, by rw [length_veroneseSectionPolynomialListDesc]; lia⟩)
    (b := ⟨r - 1 - j, by rw [length_veroneseSectionPolynomialListDesc]; lia⟩)
    (Fin.mk_lt_mk.mpr (by lia))
  rw [hg k hk, hg j (by lia)] at h
  exact h.toStrictInterl_of_ne hk0 hj0

end RealRooted
