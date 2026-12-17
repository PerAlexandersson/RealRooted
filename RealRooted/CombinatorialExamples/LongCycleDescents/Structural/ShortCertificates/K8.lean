/-
Copyright (c) 2026 Bowen Zuo and Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bowen Zuo, Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificate
public meta import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortCertificate
public meta import RealRooted.CombinatorialExamples.LongCycleDescents.Structural.ShortKernel
public meta import RealRooted.IntervalDifferential.EulerRecurrence

/-!
# Short-cutoff certificate for `k = 8`

The kernel-checked anchor at rank 27 (`checked8`) and its prefix margins (`checked8_prefix`).
-/

public noncomputable section

namespace RealRooted.LongCycleDescents.Structural

open IntervalDifferential

certify_short_cutoff checked8 8 27

end RealRooted.LongCycleDescents.Structural
