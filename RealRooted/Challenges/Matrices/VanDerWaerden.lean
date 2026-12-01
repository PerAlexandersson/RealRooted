module

import RealRooted.Gurvits
import RealRooted.Gurvits.Capacity
import RealRooted.Gurvits.Univariate

/-!
# Van der Waerden permanent bound

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "van-der-waerden"
formalized = "2026-10-07"
references = [
  "Gurvits2008",
  "Egorychev1981",
  "Falikman1981",
]
authors = ["Egorychev", "Falikman", "Gurvits"]
years = [1981, 2008]

[[definitions]]
name = "RealRooted.Gurvits.capacity"
module = "RealRooted.Gurvits.Capacity"
label = "Capacity of a multivariate polynomial"

[[theorems]]
name = "RealRooted.Gurvits.factorial_div_pow_le_permanent"
module = "RealRooted.Gurvits"
label = "Van der Waerden: the permanent of a doubly stochastic matrix is at least n!/nⁿ"
headline = true

[[theorems]]
name = "RealRooted.Gurvits.gurvitsFactor_mul_capacity_le_capacity_step"
module = "RealRooted.Gurvits"
label = "Gurvits: capacity drops by at most $((d - 1)/d)^{d-1}$ per variable"

[[theorems]]
name = "RealRooted.Gurvits.mul_le_coeff_one_of_splits"
module = "RealRooted.Gurvits.Univariate"
label = "Gurvits: $c ((d - 1)/d)^{d-1} ≤ q'(0)$ when $ct ≤ q(t)$ for real-rooted $q ≥ 0$"
-->

<!-- realrooted-catalog-content -->
# Van der Waerden permanent bound

The permanent of an $n\times n$ doubly stochastic matrix is at least $n!/n^n$, with equality
for the matrix with all entries $1/n$. Van der Waerden conjectured this in 1926; we follow
Gurvits's proof by real stable polynomials.

## Results

A real matrix is *doubly stochastic* if its entries are nonnegative and every row and column
sums to $1$. A polynomial is *real stable* if it has real coefficients and is nonzero whenever
all its variables lie in the open upper half-plane. The *capacity* of a polynomial
$p(x_1,\dotsc,x_n)$ with nonnegative coefficients is
$\inf_{x_1,\dotsc,x_n>0}p(x_1,\dotsc,x_n)/(x_1\dotsm x_n)$.

**Theorem (Egorychev, Falikman).** [@Egorychev1981; @Falikman1981] If $A$ is an $n\times n$
doubly stochastic matrix, then
$$
\operatorname{per}A\ge\frac{n!}{n^n}.
$$

## Use

The proof is a model application of [real stability](rr:real-stability): a coefficient of a
real stable polynomial is bounded below by its capacity, one variable at a time.

## Proof

We follow Gurvits [@Gurvits2008]. Let $p$ be a real stable polynomial in $k$ variables of total
degree at most $k$. Differentiating in one variable and
setting it to zero gives a real stable polynomial whose capacity is at least $((k-1)/k)^{k-1}$
times that of $p$. This rests on a univariate inequality: if $q$ is real-rooted with
nonnegative coefficients and degree at most $d$, and $c\,t\le q(t)$ for all $t>0$, then
$c\,((d-1)/d)^{d-1}\le q'(0)$. The polynomial $\prod_i\sum_ja_{ij}x_j$ is real stable with
capacity at least $1$ and coefficient $\operatorname{per}A$ at $x_1\cdots x_n$; the $n$ steps
extract this coefficient and the factors multiply to $n!/n^n$.

## References

[@Egorychev1981; @Falikman1981]; the proof above is that of [@Gurvits2008].
<!-- /realrooted-catalog-content -->
-/
