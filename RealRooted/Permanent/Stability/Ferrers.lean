module

public import RealRooted.Permanent.Ferrers
import RealRooted.Permanent.Stability.Operator

/-!
# Stability of the Ferrers recurrence

This file combines the checked analytic operator with the right-hand side of
Lemma 3.2 in Brändén--Haglund--Visontai--Wagner, arXiv:1010.2565v2.
-/

public section

namespace RealRooted
namespace Permanent

noncomputable section

/-- Stability of the deleted Ferrers permanent implies stability of the
right-hand side of its recurrence. -/
theorem ferrersRecurrenceRhs_mvRealStable {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hzeroOne : Matrix.IsZeroOne A)
    (hP : MvRealStable (ferrersPermanent (Matrix.deleteLast A))) :
    MvRealStable (ferrersRecurrenceRhs A) := by
  have hoperator :=
    hP.positive_C_mul_add_fresh_mul_directionalPDeriv
      (ferrersActiveWeight A) (ferrersActiveWeight_nonneg hzeroOne)
      (ferrersZeroWeight A) (ferrersZeroWeight_pos hzeroOne)
  unfold ferrersRecurrenceRhs
  refine (MvRealStable.X (Sum.inl (Fin.last n))).mul ?_
  simpa [MvPolynomial.rename_rename, Function.comp_def] using hoperator.rename
    (fun u : Option (Sum (Fin n) (Fin n)) => u.elim (Sum.inr (Fin.last n)) embedSmallVariable)

end

end Permanent
end RealRooted
