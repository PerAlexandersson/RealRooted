module

public import RealRooted.EulerOperator
import RealRooted.Hadamard.SchurSzegoSigns
public import RealRooted.Interlacing.OuterDifference
public import RealRooted.IteratedDerivativeShift
public import RealRooted.MaWang.Strong
public import RealRooted.ObreschkoffConverse
public import RealRooted.SimpleRoots
import RealRooted.SimpleRoots.ConstantPerturbation
import RealRooted.Wronskian.Forward
import RealRooted.Wronskian.WeakForward
public import RealRooted.Hadamard.Basic
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Converse
import RealRooted.ObreschkoffConverse.Regularization

/-!
# Strict interlacing under Schur--Szegő composition with a negative-root multiplier

Let `Q` be a polynomial of degree `n` with positive leading coefficient and only (real) negative
roots.  We prove that the finite Schur--Szegő composition `P ↦ schurSzegoComp n P Q` with `Q`

* has degree `P.natDegree`, positive leading coefficient and only negative roots when `P` does,
* preserves simple real roots (`hasSimpleRoots_schurSzegoComp_of_roots_neg`), and
* maps a strictly interlacing pair `f ≺ g` of polynomials of degree at most `n`, without common
  root, to a strictly interlacing pair without common root
  (`strictInterl_schurSzegoComp_of_roots_neg`).

The orientation of the output pair is fixed by the Wronskian identity
`W(f ∘ₙ Q, g ∘ₙ Q)(0) = Q₀ Q₁ / n * W(f, g)(0)`
(`wronskian_schurSzegoComp_eval_zero`).

The simple-root preservation follows Zhang, *Strict interlacing and a factorial compression
theorem* (SSRN 7510941): the output is a limit of real-rooted polynomials `P ± C ε`, and a
multiple root would contradict the Laguerre-type inequality `p'' p < p'²` at nonroots.  The
strict interlacing combines the Hermite--Kakeya--Obreschkoff theorem in both directions with the
Wronskian orientation.  The statement of Zhang's Theorem 2.2 for roots of multiplicity at most
one is a special case; see also Kostov (2010) for the multiplicity of the roots of Schur--Szegő
compositions.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### Euler operator -/

/-- Schur--Szegő composition commutes with the Euler operator `θ = X d/dX` acting on the left
argument. -/
theorem schurSzegoComp_theta_left (n : ℕ) (f Q : ℝ[X]) :
    schurSzegoComp n (theta f) Q = theta (schurSzegoComp n f Q) := by
  ext k
  simp only [coeff_schurSzegoComp, coeff_theta]
  split_ifs <;> ring

/-- Schur--Szegő composition commutes with the Euler operator `θ = X d/dX` acting on the right
argument. -/
theorem schurSzegoComp_theta_right (n : ℕ) (f Q : ℝ[X]) :
    schurSzegoComp n f (theta Q) = theta (schurSzegoComp n f Q) := by
  rw [schurSzegoComp_comm, schurSzegoComp_theta_left, schurSzegoComp_comm]

/-! ### Coefficients, degree and roots of the image -/

private theorem coeff_pos_of_roots_neg {Q : ℝ[X]} (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q)
    (hneg : ∀ b ∈ Q.roots, b < 0) {k : ℕ} (hk : k ≤ Q.natDegree) : 0 < Q.coeff k :=
  (pos_iff_pos_of_mul_pos
    (leadingCoeff_mul_coeff_pos_of_roots_neg hQs hQpos.ne_zero hneg hk)).mp hQpos

private theorem hasNonnegCoeffs_of_roots_neg {Q : ℝ[X]} (hQs : Q.Splits)
    (hQpos : HasPosLeadingCoeff Q) (hneg : ∀ b ∈ Q.roots, b < 0) : HasNonnegCoeffs Q := by
  intro k
  rcases le_or_gt k Q.natDegree with hk | hk
  · exact (coeff_pos_of_roots_neg hQs hQpos hneg hk).le
  · rw [coeff_eq_zero_of_natDegree_lt hk]

/-- The coefficient of `P *ₙ Q` in degree `P.natDegree` is nonzero when `P ≠ 0`. -/
private theorem coeff_natDegree_schurSzegoComp_ne_zero {n : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ n)
    (hP0 : P ≠ 0) (hQ : Q.natDegree = n) (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q)
    (hneg : ∀ b ∈ Q.roots, b < 0) :
    (schurSzegoComp n P Q).coeff P.natDegree ≠ 0 := by
  rw [coeff_schurSzegoComp, ite_eq_left hP, coeff_natDegree]
  exact div_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP0)
    (coeff_pos_of_roots_neg hQs hQpos hneg (hQ ▸ hP)).ne')
    (by exact_mod_cast (Nat.choose_pos hP).ne')

/-- The Schur--Szegő composition with a multiplier `Q` of degree `n` with negative roots keeps the
degree of `P`. -/
theorem natDegree_schurSzegoComp_of_roots_neg {n : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree = n) (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q)
    (hneg : ∀ b ∈ Q.roots, b < 0) :
    (schurSzegoComp n P Q).natDegree = P.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_schurSzegoComp_le_left n P Q)
    (coeff_natDegree_schurSzegoComp_ne_zero hP hP0 hQ hQs hQpos hneg)

/-- The Schur--Szegő composition of a nonzero `P` of degree at most `n` with a multiplier of degree
`n` with negative roots is nonzero. -/
theorem schurSzegoComp_ne_zero_of_roots_neg {n : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ n)
    (hP0 : P ≠ 0) (hQ : Q.natDegree = n) (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q)
    (hneg : ∀ b ∈ Q.roots, b < 0) :
    schurSzegoComp n P Q ≠ 0 := fun h => by
  simpa [h] using coeff_natDegree_schurSzegoComp_ne_zero hP hP0 hQ hQs hQpos hneg

/-- The Schur--Szegő composition with a multiplier of degree `n` with negative roots preserves
positive leading coefficients. -/
theorem hasPosLeadingCoeff_schurSzegoComp_of_roots_neg {n : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ n) (hPpos : HasPosLeadingCoeff P) (hQ : Q.natDegree = n)
    (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q) (hneg : ∀ b ∈ Q.roots, b < 0) :
    HasPosLeadingCoeff (schurSzegoComp n P Q) := by
  change 0 < (schurSzegoComp n P Q).leadingCoeff
  rw [← coeff_natDegree, natDegree_schurSzegoComp_of_roots_neg hP hQ hQs hQpos hneg,
    coeff_schurSzegoComp, ite_eq_left hP, coeff_natDegree]
  exact div_pos (mul_pos hPpos (coeff_pos_of_roots_neg hQs hQpos hneg (hQ ▸ hP)))
    (by exact_mod_cast Nat.choose_pos hP)

/-- The Schur--Szegő composition with a multiplier with negative roots maps
polynomials with positive leading coefficient and only negative roots to polynomials with the
same properties; the roots stay strictly negative. -/
theorem roots_schurSzegoComp_neg_of_roots_neg {n : ℕ} {P Q : ℝ[X]}
    (hPs : P.Splits) (hPpos : HasPosLeadingCoeff P) (hPneg : ∀ r ∈ P.roots, r < 0)
    (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q) (hneg : ∀ b ∈ Q.roots, b < 0) :
    ∀ r ∈ (schurSzegoComp n P Q).roots, r < 0 := by
  intro r hr
  refine lt_of_le_of_ne (roots_nonpos_of_hasNonnegCoeffs
    ((hasNonnegCoeffs_of_roots_neg hPs hPpos hPneg).schurSzegoComp
      (hasNonnegCoeffs_of_roots_neg hQs hQpos hneg)) r hr) fun hr0 => ?_
  have hne : schurSzegoComp n P Q ≠ 0 := fun h => by simp [h] at hr
  have hroot := (mem_roots hne).mp hr
  rw [hr0, IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_schurSzegoComp,
    ite_eq_left (Nat.zero_le _)] at hroot
  simp only [Nat.choose_zero_right, Nat.cast_one, div_one] at hroot
  exact (mul_pos (coeff_pos_of_roots_neg hPs hPpos hPneg (Nat.zero_le _))
    (coeff_pos_of_roots_neg hQs hQpos hneg (Nat.zero_le _))).ne' hroot

/-! ### Simple roots -/

/-- **Simple roots are preserved** by Schur--Szegő composition with a multiplier of degree `n`
with positive leading coefficient and only negative roots.  The multiplier may have repeated
roots, and `P` may have roots anywhere on the real line.

The proof is by openness: a multiple root of the output would contradict `p'' p < p'²` at a
nonroot for the real-rooted outputs obtained from `P ± ε`. -/
theorem hasSimpleRoots_schurSzegoComp_of_roots_neg {n : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ n) (hPs : P.Splits) (hPsimple : HasSimpleRoots P)
    (hQ : Q.natDegree = n) (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q)
    (hneg : ∀ b ∈ Q.roots, b < 0) :
    HasSimpleRoots (schurSzegoComp n P Q) := by
  set h := schurSzegoComp n P Q
  have hhne : h ≠ 0 :=
    schurSzegoComp_ne_zero_of_roots_neg hP hPsimple.ne_zero hQ hQs hQpos hneg
  have hPsimpleRR : IsSimpleRealRooted P := ⟨hPsimple.ne_zero, hPs, hPsimple⟩
  obtain ⟨ε, hε, hPplus, hPminus⟩ := hPsimpleRR.exists_pos_splits_add_C
  have hQ0 : 0 < Q.coeff 0 := coeff_pos_of_roots_neg hQs hQpos hneg (Nat.zero_le _)
  have hc : 0 < ε * Q.coeff 0 := mul_pos hε hQ0
  have hplus : (h + C (ε * Q.coeff 0)).Splits := by
    have hs := splits_schurSzegoComp_of_roots_neg
      (by rw [natDegree_add_C]; exact hP) hPplus hQ.le hQs hneg
    rwa [schurSzegoComp_add_C_left] at hs
  have hminus : (h + C (-(ε * Q.coeff 0))).Splits := by
    have hs := splits_schurSzegoComp_of_roots_neg
      (by rw [natDegree_add_C]; exact hP) hPminus hQ.le hQs hneg
    rwa [schurSzegoComp_add_C_left, neg_mul] at hs
  exact hasSimpleRoots_of_splits_add_C_of_splits_sub_C hhne hc.ne' hplus hminus

/-! ### Strict interlacing -/

/-- **Wronskian orientation identity** for the finite Schur--Szegő composition: at `0`,
the Wronskian of the images is the Wronskian of the inputs scaled by `Q₀ Q₁ / n`. -/
theorem wronskian_schurSzegoComp_eval_zero {n : ℕ} (hn : n ≠ 0) (f g Q : ℝ[X]) :
    (wronskian (schurSzegoComp n f Q) (schurSzegoComp n g Q)).eval 0 =
      Q.coeff 0 * Q.coeff 1 / (n : ℝ) * (wronskian f g).eval 0 := by
  have hn1 : 1 ≤ n := by lia
  have hv0 (q : ℝ[X]) : (schurSzegoComp n q Q).eval 0 = q.coeff 0 * Q.coeff 0 := by
    simp [← coeff_zero_eq_eval_zero, coeff_schurSzegoComp]
  have hv1 (q : ℝ[X]) :
      (schurSzegoComp n q Q).derivative.eval 0 = q.coeff 1 * Q.coeff 1 / (n : ℝ) := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_schurSzegoComp, hn1]
  simp only [wronskian, eval_sub, eval_mul, hv0, hv1]
  simp only [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.zero_add]
  ring

/-- **Strict interlacing is preserved** by Schur--Szegő composition with a multiplier `Q` of
degree `n` with positive leading coefficient and only negative roots.

If `f ≺ g` strictly interlace (with positive leading coefficients, degrees at most `n` and no
common root), so do `f *ₙ Q` and `g *ₙ Q`, in the same order, again without a common root.  Both
outputs then have simple roots (`StrictInterl.hasSimpleRoots_of_no_common_root`).  The orientation
is determined by `wronskian_schurSzegoComp_eval_zero`. -/
theorem strictInterl_schurSzegoComp_of_roots_neg {n : ℕ} {f g Q : ℝ[X]} (hn : n ≠ 0)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hfpos : HasPosLeadingCoeff f) (hgpos : HasPosLeadingCoeff g)
    (hfg : StrictInterl f g) (hno : ∀ r, f.IsRoot r → ¬ g.IsRoot r)
    (hQ : Q.natDegree = n) (hQs : Q.Splits) (hQpos : HasPosLeadingCoeff Q)
    (hneg : ∀ b ∈ Q.roots, b < 0) :
    StrictInterl (schurSzegoComp n f Q) (schurSzegoComp n g Q) ∧
      ∀ r, (schurSzegoComp n f Q).IsRoot r → ¬ (schurSzegoComp n g Q).IsRoot r := by
  have hsimple := hfg.hasSimpleRoots_of_no_common_root fun r hr => hno r hr.1 hr.2
  have hadeg := natDegree_schurSzegoComp_of_roots_neg hf hQ hQs hQpos hneg
  have hbdeg := natDegree_schurSzegoComp_of_roots_neg hg hQ hQs hQpos hneg
  have hane := schurSzegoComp_ne_zero_of_roots_neg hf hfg.1.1 hQ hQs hQpos hneg
  have hall := allComboRealRooted_of_strictInterl hfg
  have hdeg (α β : ℝ) : (C α * f + C β * g).natDegree ≤ n :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le ..).trans hf) ((natDegree_C_mul_le ..).trans hg))
  have hW (hg0 : g.natDegree ≠ 0) := wronskian_eval_pos_of_strictInterl hfpos hgpos hfg hno hg0
  have hconst {p : ℝ[X]} (h0 : p.natDegree = 0) : p.roots = 0 := by
    rw [eq_C_of_natDegree_eq_zero h0, roots_C]
  refine ⟨(strictInterl_of_allComboRealRooted hane
    (splits_schurSzegoComp_of_roots_neg hf hfg.1.2 hQ.le hQs hneg)
    (schurSzegoComp_ne_zero_of_roots_neg hg hfg.2.1.1 hQ hQs hQpos hneg)
    (splits_schurSzegoComp_of_roots_neg hg hfg.2.1.2 hQ.le hQs hneg) (fun α β => ?_) ?_).elim
    id fun hba => ?_, fun r hr hbr => ?_⟩
  · rw [← schurSzegoComp_C_mul_add_left]
    exact splits_schurSzegoComp_of_roots_neg (hdeg α β) (hall α β) hQ.le hQs hneg
  · rw [hadeg, hbdeg]
    exact hfg.natDegree_eq_or_eq_succ.symm.imp Eq.symm Eq.symm
  · by_cases hg0 : g.natDegree = 0
    · have hf0 : f.natDegree = 0 := by have := hfg.natDegree_le; lia
      refine hba.of_reverse_of_roots_sum_le (by lia) ?_
      simp [hconst (hadeg.trans hf0), hconst (hbdeg.trans hg0)]
    have h := wronskian_eval_nonneg_of_strictInterl
      (hasPosLeadingCoeff_schurSzegoComp_of_roots_neg hf hfpos hQ hQs hQpos hneg)
      (hasPosLeadingCoeff_schurSzegoComp_of_roots_neg hg hgpos hQ hQs hQpos hneg) hba 0
    rw [← wronskian_neg_eq, eval_neg, wronskian_schurSzegoComp_eval_zero hn] at h
    refine absurd h (not_le.2 (neg_neg_of_pos (mul_pos (div_pos (mul_pos ?_ ?_) ?_) (hW hg0 0))))
    exacts [coeff_pos_of_roots_neg hQs hQpos hneg (Nat.zero_le _),
      coeff_pos_of_roots_neg hQs hQpos hneg (by lia), by exact_mod_cast Nat.pos_of_ne_zero hn]
  by_cases hf0 : f.natDegree = 0
  · simpa [hconst (hadeg.trans hf0)] using (mem_roots hane).2 hr
  have hWne (t : ℝ) : (ObreschkoffConverse.wronskianPoly f g).eval t ≠ 0 := fun hz => by
    have := hW (by have := hfg.natDegree_le; lia) t
    simp only [ObreschkoffConverse.wronskianPoly, wronskian, eval_sub, eval_mul] at hz this
    linarith
  have h := hasSimpleRoots_schurSzegoComp_of_roots_neg (hdeg _ _) (hall _ _)
    (((ObreschkoffConverse.combo_eq_zero_or_realRooted_simple_of_wronskian_eval_ne_zero
      hall hWne) _ _).resolve_left
      (ObreschkoffConverse.no_nontrivial_linear_relation_of_no_common_root hfg.1.1 hfg.1.2
        hno (by lia) ((hasSimpleRoots_schurSzegoComp_of_roots_neg hg hfg.2.1.2 hsimple.2 hQ
          hQs hQpos hneg).eval_derivative_ne_zero hbr) (neg_ne_zero.2
          ((hasSimpleRoots_schurSzegoComp_of_roots_neg hf hfg.1.2 hsimple.1 hQ hQs hQpos
            hneg).eval_derivative_ne_zero hr)))).2 hQ hQs hQpos hneg
  rw [schurSzegoComp_C_mul_add_left] at h
  exact h.eval_derivative_ne_zero (r := r) (by simp [hr.eq_zero, hbr.eq_zero])
    (by simp [mul_comm])

end RealRooted
