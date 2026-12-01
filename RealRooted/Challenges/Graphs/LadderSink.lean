module

import RealRooted.CombinatorialExamples.LadderSink

/-!
# Acyclic sink polynomials of ladders

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "ladder-sink-polynomials"
formalized = "2026-12-01"
authors = ["Alexandersson"]
years = [2026]

[[definitions]]
name = "RealRooted.LadderSink.polynomial"
module = "RealRooted.CombinatorialExamples.LadderSink"
label = "Ladder sink polynomials, defined by recurrence"

[[definitions]]
name = "RealRooted.LadderSink.reduced"
module = "RealRooted.CombinatorialExamples.LadderSink"
label = "Reduced polynomials Qₘ = Sₘ₊₁/(2t)"

[[theorems]]
name = "RealRooted.LadderSink.polynomial_roots"
module = "RealRooted.CombinatorialExamples.LadderSink"
label = "Alexandersson: a simple zero at zero and all other zeros simple and negative"
symcat = "ladderSinkPolynomials"
objects = ["Acyclic sink polynomials of ladders"]
headline = true

[[theorems]]
name = "RealRooted.LadderSink.polynomial_divX_strict_interlacing"
module = "RealRooted.CombinatorialExamples.LadderSink"
label = "Consecutive ladder sink polynomials strictly interlace after removing the zero root"

[[theorems]]
name = "RealRooted.LadderSink.polynomial_add_three"
module = "RealRooted.CombinatorialExamples.LadderSink"
label = "The three-term ladder sink recurrence"

[[theorems]]
name = "RealRooted.LadderSink.polynomial_eval_one"
module = "RealRooted.CombinatorialExamples.LadderSink"
label = "The specialization Sₙ(1) = 2 · 7ⁿ⁻¹ (OEIS A109808)"
-->

<!-- realrooted-catalog-content -->
# Acyclic sink polynomials of ladders

We define the ladder sink polynomials by
$S_1(t)=2t$, $S_2(t)=12t+2t^2$, and
$$S_{n+2}(t)=(t+6)S_{n+1}(t)+9(t-1)S_n(t)\qquad(n\geq1).$$

## Results

For every $n\geq1$, the polynomial $S_n$ has a simple zero at zero,
and all its other zeros are simple and negative. After removing the zero
root, consecutive polynomials strictly interlace. The specialization at
$t=1$ is $2\cdot7^{n-1}$, the sequence [A109808](https://oeis.org/A109808).

## Proof

We use the three-term recurrence and coefficient positivity of
$Q_m=S_{m+1}/(2t)$ together with $Q_{m+1}-3Q_m$.
Interlacing and the absence of common roots give simplicity and strictness.
The identification with orientation counts is not part of this formalization.

## References

- Alexandersson (2026), [ladder sink polynomials](sf:ladderSinkPolynomials).
<!-- /realrooted-catalog-content -->
-/

public section
