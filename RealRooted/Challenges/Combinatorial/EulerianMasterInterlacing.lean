module

import RealRooted.Interlacing.WeightedTriangle.PositiveBox
import RealRooted.Interlacing.WeightedTriangle.EulerianEdge
import RealRooted.Interlacing.WeightedTriangle.Families

/-!
# A master strict interlacing theorem for Eulerian-type polynomials

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "Alexandersson (2026), consecutive interlacing of binomial Eulerian polynomials"
section = "theorems"
slug = "eulerian-master-interlacing"
formalized = "2026-12-17"
references = [
  "Abdelli2026EulerianInterlacing",
  "HaglundZhang2019",
]
authors = ["Abdelli"]
years = [2026]
symcat = ["conjBinomialEulerianInterlacing"]

[[definitions]]
name = "RealRooted.weightedTriangle"
module = "RealRooted.Interlacing.WeightedTriangle.Basic"
label = "Abdelli's weighted triangle $p_{m,j}$"

[[theorems]]
objects = ["Binomial Eulerian polynomials"]
property = "interlacing"
name = "RealRooted.WeightedTriangle.binomialEulerianPolynomial_succ_not_isRoot"
module = "RealRooted.Interlacing.WeightedTriangle.Families"
label = "Abdelli: consecutive binomial Eulerian polynomials interlace strictly"
headline = true

[[theorems]]
name = "RealRooted.WeightedTriangle.isSimpleRealRooted_binomialEulerianPolynomial"
module = "RealRooted.Interlacing.WeightedTriangle.Families"
label = "The binomial Eulerian polynomials have simple real zeros"

[[theorems]]
name = "RealRooted.WeightedTriangle.binomialEulerianPolynomial_eq_weightedTriangle"
module = "RealRooted.Interlacing.WeightedTriangle.Families"
label = "The binomial Eulerian polynomial is $p_{n+2,0}$ of the all-ones triangle"

[[theorems]]
name = "RealRooted.WeightedTriangle.PositiveBox.weightedTriangle_strictInterl_succ"
module = "RealRooted.Interlacing.WeightedTriangle.PositiveBox"
label = "Regime I: $p_{m,0}$ and $p_{m+1,0}$ interlace when $c_ma_m\\le u_m$, $b_m\\le u_m$"

[[theorems]]
name = "RealRooted.WeightedTriangle.PositiveBox.not_isRoot_weightedTriangle_succ_zero"
module = "RealRooted.Interlacing.WeightedTriangle.PositiveBox"
label = "Regime I: $p_{m,0}$ and $p_{m+1,0}$ have no common zero"

[[theorems]]
name = "RealRooted.WeightedTriangle.PositiveBox.isSimpleRealRooted_weightedTriangle"
module = "RealRooted.Interlacing.WeightedTriangle.PositiveBox"
label = "Regime I: every $p_{m,j}$ has simple real zeros"

[[theorems]]
name = "RealRooted.WeightedTriangle.PositiveBox.weightedTriangle_strictInterl_of_lt"
module = "RealRooted.Interlacing.WeightedTriangle.PositiveBox"
label = "Regime I: the entries of a row interlace from left to right"

[[theorems]]
name = "RealRooted.WeightedTriangle.EulerianEdge.weightedTriangle_strictInterl_succ"
module = "RealRooted.Interlacing.WeightedTriangle.EulerianEdge"
label = "Regime II ($b_m=0$): $p_{m,0}$ and $p_{m+1,0}$ interlace strictly"

[[theorems]]
name = "RealRooted.WeightedTriangle.EulerianEdge.weightedTriangle_strictInterl_of_lt"
module = "RealRooted.Interlacing.WeightedTriangle.EulerianEdge"
label = "Regime II: the entries of a row interlace from left to right"

[[theorems]]
name = "RealRooted.WeightedTriangle.coloredBinomialEulerian_strictInterl_succ"
module = "RealRooted.Interlacing.WeightedTriangle.Families"
label = "The $(a,b,q)$-colored binomial Eulerian triangle interlaces"
-->

<!-- realrooted-catalog-content -->
# A master strict interlacing theorem for Eulerian-type polynomials

Abdelli studies the triangle of polynomials $p_{m,j}(t)$, $0\le j<m$, with $p_{1,0}=1$ and
$$
p_{m+1,0}=(a_m+b_mt)\,p_{m,0}+\sum_{k=1}^{m-1}w_{m,k}\,p_{m,k},\qquad
p_{m+1,j}=t\Bigl(u_m\,p_{m,0}+c_m\sum_{k=1}^{j-1}w_{m,k}\,p_{m,k}\Bigr)
  +\sum_{k=j}^{m-1}w_{m,k}\,p_{m,k}
$$
for $1\le j\le m$ [@Abdelli2026EulerianInterlacing, Def. 2.1]. With all parameters equal to $1$,
row $n+1$ is the refined binomial Eulerian vector of Haglund and Zhang [@HaglundZhang2019], and
$p_{n+2,0}$ is the binomial Eulerian polynomial $\tilde A_n(t)$.

## Results

**Theorem (Abdelli, Regime I).** Let $a_m,b_m,u_m,w_{m,k}>0$, $c_m\ge0$, $c_ma_m\le u_m$ and
$b_m\le u_m$. Then every $p_{m,j}$ has $m-1$ simple real zeros, all nonpositive; the zeros of
$p_{m,0}$ are negative; the entries of each row interlace from left to right; and $p_{m,0}$ and
$p_{m+1,0}$ interlace strictly, without common zeros
[@Abdelli2026EulerianInterlacing, Thm. 2.2].

**Theorem (Abdelli, Regime II).** The same conclusions hold on the Eulerian edge $b_m=0$, with
$a_m,u_m,c_m,w_{m,k}>0$ and $c_ma_m\le u_m$; now $p_{m,j}$ has degree $m-2$ for $j\le m-2$ and
$p_{m,m-1}$ has degree $m-1$ [@Abdelli2026EulerianInterlacing, Thm. 2.3, Regime II].

**Corollary.** Consecutive binomial Eulerian polynomials $\tilde A_n$ and $\tilde A_{n+1}$
have simple negative zeros and interlace strictly.

The other families of Abdelli's Table 1 (type B, $r$-colored, $q$- and $(a,b)$-binomial
Eulerian, classical and $q$-Eulerian) are stated for the triangle with Abdelli's parameters;
their identification with the combinatorial polynomials is not formalized.

## Proof

Induct on the row. The roots of row $m$ satisfy the chain
$r_0^{(i)}<r_1^{(i)}<\dots<r_{m-1}^{(i)}<r_0^{(i+1)}$. Evaluating the recurrence for
$p_{m+1,0}$ at the roots of $p_{m,0}$ gives alternating signs, hence one new root in each gap.
The identities $p_{m+1,0}-p_{m+1,1}=(a_m+(b_m-u_m)t)\,p_{m,0}$ and
$p_{m+1,j}-p_{m+1,j+1}=(1-c_mt)\,w_{m,j}\,p_{m,j}$ transfer the sign pattern along the new row,
and the uniqueness of ordered roots closes the chain. On the Eulerian edge the last column has
one extra zero and the link $r_{\mathrm{last}}^{(i)}\le r_0^{(i)}$ becomes weak.

Ported from Abdelli's formalization (MIT licence), with a common sign calculus for ordered
roots in place of explicit factorizations and with the bridge to the Haglund–Zhang binomial
Eulerian polynomials added.

## References

[@Abdelli2026EulerianInterlacing, Thm. 2.2, 2.3]; [@HaglundZhang2019].
<!-- /realrooted-catalog-content -->
-/
