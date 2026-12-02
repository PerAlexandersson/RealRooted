module

import RealRooted.CombinatorialExamples.UnitIntervalPeaks

/-!
<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "families"
slug = "unit-interval-peaks"
formalized = "2026-12-01"
references = ["AlexanderssonLeite2026Peaks"]
authors = ["Alexandersson", "Leite"]
years = [2026]

[[definitions]]
name = "RealRooted.UnitIntervalPeaks.abelianNesting"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Abelian peak-nesting polynomials"

[[definitions]]
name = "RealRooted.UnitIntervalPeaks.abelianPeak"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Abelian peak polynomials"

[[definitions]]
name = "RealRooted.UnitIntervalPeaks.nestedPeak"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "2-nested peak polynomials"

[[definitions]]
name = "RealRooted.UnitIntervalPeaks.reducedPeak"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Reduced peak polynomials"

[[theorems]]
name = "RealRooted.UnitIntervalPeaks.isSturmSeq_nestedPeak"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Consecutive 2-nested peak polynomials interlace"
headline = true
symcat = "unitIntervalPeaksRealRooted"
objects = ["Peak polynomials of 2-nested unit interval graphs"]
property = "interlacing"

[[theorems]]
name = "RealRooted.UnitIntervalPeaks.isGeneralizedSturmSeq_abelianNesting"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Abelian peak-nesting polynomials form a generalized Sturm sequence"
symcat = "unitIntervalPeaksRealRooted"
objects = ["Peak-nesting polynomials of Abelian unit interval graphs"]
property = "interlacing"

[[theorems]]
name = "RealRooted.UnitIntervalPeaks.isGeneralizedSturmSeq_abelianPeak"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Abelian peak polynomials form a generalized Sturm sequence"
symcat = "unitIntervalPeaksRealRooted"
objects = ["Peak polynomials of Abelian unit interval graphs"]
property = "interlacing"

[[theorems]]
name = "RealRooted.UnitIntervalPeaks.isRealRooted_reducedPeak"
module = "RealRooted.CombinatorialExamples.UnitIntervalPeaks"
label = "Reduced peak polynomials are nonzero and real-rooted"
symcat = "unitIntervalPeaksRealRooted"
objects = ["Peak polynomials of reduced unit interval graphs"]
-->

<!-- realrooted-catalog-content -->
# Peak polynomials of unit interval graphs

We prove the real-rootedness and consecutive interlacing properties of four
polynomial families studied by Per Alexandersson and Leonardo Saud Maia Leite
[@AlexanderssonLeite2026Peaks]. Each polynomial at index zero is one; positive indices count
vertices.

## Results

The Abelian peak-nesting and peak polynomials are respectively
$$
A_n(t)=\sum_{i\geq0}\binom n{2i+1}t^{i+1},\qquad
B_n(t)=\sum_{i\geq0}\binom n{2i}t^{i+1}\quad(n\geq1).
$$
Both families form generalized Sturm sequences: $A_n\ll A_{n+1}$ and $B_n\ll B_{n+1}$,
with common roots allowed. For the 2-nested peak family,
we define $N_1=t$, $N_2=t+t^2$ and
$$
N_{n+2}=2(1+t)N_{n+1}-(1+t+t^2)N_n\quad(n\geq1).
$$
We prove its radical closed form
$$
N_n(t)=\frac t2\bigl((1+t+\sqrt t)^{n-1}+(1+t-\sqrt t)^{n-1}\bigr)
$$
for $t\geq0$, and prove that $N_n\ll N_{n+1}$ for $n\ge0$, with $N_0=1$.
The reduced peak polynomials $R_n(t)=t^nM_{n-1}(1/t)$ are nonzero and real-rooted,
where $M_k(t)=\sum_i\binom k{2i}\mathrm{Cat}_i t^i$ and
$\mathrm{Cat}_i=\frac1{i+1}\binom{2i}i$; we set $R_0=1$.

## Proof

We extract the even and odd sections of $(1+t)^n$ and use Wagner's addition
and variable-multiplication theorems for the Abelian families. For the
2-nested recurrence the lag coefficient $-(1+t+t^2)$ is negative on the real
line, so the three-term interlacing theorem applies. Reversal gives real-rootedness of the
reduced family from that of the Motzkin polynomials.
We formalize these explicit polynomial families without a graph model.
The interlacing relations allow shared roots, including the factor $t$ in every polynomial
with positive index.

## References

[@AlexanderssonLeite2026Peaks, Thms. 4.3, 4.9, 5.6, 6.10 and Cors. 4.5, 4.10, 5.7, 6.11].
See [the SymCat statement](sf:unitIntervalPeaksRealRooted).
<!-- /realrooted-catalog-content -->
-/
