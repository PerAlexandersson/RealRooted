module

import RealRooted.CombinatorialExamples.MultisetEulerianNarayana
import RealRooted.CombinatorialExamples.MultisetEulerianNarayana.GammaOperator
import RealRooted.CombinatorialExamples.MultisetEulerianNarayana.TotallyNonneg
import RealRooted.EulerOperator.Darboux.NegativeRoots

/-!
# Multiset Eulerian–Narayana polynomials

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "families"
slug = "multiset-eulerian-narayana"
formalized = "2026-10-07"
references = [
  "ZhangZhao2026x",
  "LinMaMaZhou2021",
]
authors = ["Lin", "Ma", "Zhou", "Zhang", "Zhao"]
years = [2021, 2026]

[[definitions]]
name = "RealRooted.MultisetEulerianNarayana.step"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana"
label = "The first-order factor $E_{d,a}$"

[[definitions]]
name = "RealRooted.MultisetEulerianNarayana.multisetEulerianNarayana"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana"
label = "The multiset Eulerian–Narayana polynomial $P_α$"

[[theorems]]
objects = ["Multiset Eulerian–Narayana polynomials"]
name = "RealRooted.MultisetEulerianNarayana.simpleNegRooted_multisetEulerianNarayana"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana"
label = "Zhang–Zhao: $P_α$ has only simple negative zeros"
headline = true

[[theorems]]
name = "RealRooted.MultisetEulerianNarayana.strictInterl_partialPoly"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana"
label = "Consecutive partial products interlace without common zeros"

[[theorems]]
name = "RealRooted.MultisetEulerianNarayana.coeff_multisetEulerianNarayana_symm"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana"
label = "$P_α$ is palindromic"

[[theorems]]
name = "RealRooted.SimpleNegRooted.darbouxOperator"
module = "RealRooted.EulerOperator.Darboux.NegativeRoots"
label = "The first-order operator preserves simple negative zeros and gives interlacing"

[[theorems]]
name = "RealRooted.MultisetEulerianNarayana.simpleNegRooted_gammaOperator"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana.GammaOperator"
label = "Zhang–Zhao: the gamma operator preserves simple negative zeros"

[[theorems]]
name = "RealRooted.MultisetEulerianNarayana.coefficientTransitionMatrix_eq_closedTransitionMatrix"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana.TotallyNonneg"
label = "Zhang–Zhao: the transition matrix has a closed binomial form"

[[theorems]]
name = "RealRooted.MultisetEulerianNarayana.closedTransitionMatrix_isTotallyNonneg"
module = "RealRooted.CombinatorialExamples.MultisetEulerianNarayana.TotallyNonneg"
label = "Zhang–Zhao: the closed transition matrices are totally nonnegative"
-->

<!-- realrooted-catalog-content -->
# Multiset Eulerian–Narayana polynomials

The multiset Eulerian–Narayana polynomial of a composition of $N$, which counts weakly
increasing trees on a multiset by leaves, has degree $N-1$, only simple negative zeros and
palindromic coefficients. This proves a conjecture of Lin, Ma, Ma and Zhou.

## Results

For $d\in\mathbb N$ and $a>0$ we define the first-order differential operator
$$
E_{d,a} f = \frac1a\Bigl(t(1-t) f' + \bigl(a + (d+a)t\bigr) f\Bigr).
$$
For a composition $\alpha=(p_1,\dots,p_m)$ of $N\ge1$ with partial sums $N_j=p_1+\dots+p_j$, put
$a_d(\alpha)=N_j-d$ for the least $j$ with $N_j>d$. The multiset Eulerian–Narayana polynomial is
$$
P_\alpha = E_{N-2,\,a_{N-2}(\alpha)} \circ \dotsb \circ E_{0,\,a_0(\alpha)}(1).
$$
By [@ZhangZhao2026x, Prop. 2.9], $P_\alpha$ is the leaf enumerator of weakly increasing trees on
a multiset with multiplicities $\alpha$.

**Theorem (Zhang–Zhao).** [@ZhangZhao2026x, Thm. 1.1] For a composition $\alpha$ of $N\ge1$,
$P_\alpha$ has degree $N-1$, positive leading and constant coefficients, nonnegative coefficients
and only simple negative zeros. It is palindromic: its coefficients of $t^k$ and
$t^{N-1-k}$ agree for $0\le k\le N-1$. Let $Q_0=1$ and $Q_{d+1}=E_{d,a_d(\alpha)}Q_d$. Then
$Q_d\ll Q_{d+1}$ and $Q_d,Q_{d+1}$ have no common zero, for $0\le d\le N-2$.

**Theorem (Zhang–Zhao).** [@ZhangZhao2026x, Thm. 1.3] Let $p,r\ge1$. Let $K_{p,r}$ be the
$(p+r)\times p$ matrix whose entry in row $k$ and column $\ell$ (from $0$) is $0$ unless
$\ell\le k\le\ell+r$, and then
$$
\binom{p-\ell+r}{k-\ell}\binom{\ell+1+r}{r-k+\ell}
\frac{(\ell+1)(p+r-k)+(p-\ell)(k-\ell)}{(\ell+1+r)(p-\ell+r)}.
$$
Then $K_{p,r}$ is totally nonnegative. It is the product of the coefficient matrices of the
steps $E_{p+s-1,a_s}$, $0\le s<r$, with $a_0=1$ and $a_s=r-s+1$ for $s\ge1$, each a
nonnegative lower bidiagonal matrix, restricted to the first $p$ columns.

For the $\gamma$-expansion, let $a>0$ and put
$\Phi_{d,a}\Gamma=\Gamma+\bigl(t(1-4t)\Gamma'+2dt\Gamma\bigr)/a$. If $\Gamma$ has degree $m$,
positive leading and constant coefficients, nonnegative coefficients and only simple negative
zeros, then both $\Phi_{2m,a}\Gamma$ and $\Phi_{2m+1,a}\Gamma$ have the same coefficient and
root properties. Their degrees are $m$ and $m+1$, respectively [@ZhangZhao2026x, Lemma 3.2].

## Proof

Each step has the form $t(1-t)f'+(a+bt)f$, up to a positive scalar, with $a>0$ and
$b>\deg f$. It raises the
degree by one; at a zero $r$ of $f$ its value is $r(1-r)f'(r)$, which alternates in sign, so the
new zeros interlace the old ones. The parameters $a_d(\alpha)$ are positive for $d<N$.

## References

[@LinMaMaZhou2021], for the tree model and the conjecture; [@ZhangZhao2026x, Thm. 1.1].
<!-- /realrooted-catalog-content -->
-/
