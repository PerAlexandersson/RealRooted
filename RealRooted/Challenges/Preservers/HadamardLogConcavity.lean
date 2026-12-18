module

public import RealRooted.CoefficientShape.LiuMao
public import RealRooted.CoefficientShape.LiuMao.Ehrhart
public import RealRooted.CoefficientShape.LiuMao.Elevation
public import RealRooted.PolynomialValueEulerNumerator

/-!
# Log-concavity under Hadamard products

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "Brändén–Ferroni–Jochemko (2024), Question 6.1"
section = "theorems"
slug = "hadamard-log-concavity"
formalized = "2026-10-08"
references = ["BrandenFerroniJochemko2024x", "LiuMao2026Hadamard"]
authors = ["Brändén", "Ferroni", "Jochemko", "Yanxin Liu", "Mao"]
years = [2024, 2026]

[[definitions]]
name = "RealRooted.LiuMao.LCNIZ"
module = "RealRooted.CoefficientShape.LiuMao.Elevation"
label = "Nonnegative log-concave coefficients with no internal zeros"

[[theorems]]
name = "RealRooted.polynomialValueSeries_eq_eulerNumerator_mul_invOneSubPow"
module = "RealRooted.PolynomialValueEulerNumerator"
label = "Generating series of the values of a polynomial"

[[theorems]]
name = "RealRooted.LiuMao.coeffLCNIZ_polynomialValueEulerNumerator_mul"
module = "RealRooted.CoefficientShape.LiuMao"
label = "Hadamard products preserve log-concavity of Euler numerators without internal zeros"
headline = true

[[theorems]]
name = "RealRooted.LiuMao.lcniz_polynomialValueEulerNumerator_prod"
module = "RealRooted.CoefficientShape.LiuMao.Ehrhart"
label = "The same conclusion holds for finite products"
-->

<!-- realrooted-catalog-content -->
# Log-concavity under Hadamard products

For a nonzero real polynomial $p$ of degree $d$, we define its Euler numerator $W(p)$ by
$\sum_{n\ge 0}p(n)t^n=W(p)(t)/(1-t)^{d+1}$. The Hadamard product of the series for
$p$ and $q$ has coefficients $p(n)q(n)$ and hence numerator $W(pq)$.

## Results

We prove the theorem of Y. Liu and J. Mao [@LiuMao2026Hadamard]. If $W(p)$ and $W(q)$
have nonnegative log-concave coefficients with no internal zeros, then so does $W(pq)$.
This answers [@BrandenFerroniJochemko2024x, Question 6.1] and extends to finite products.

## References

[@BrandenFerroniJochemko2024x, Question 6.1] and [@LiuMao2026Hadamard].
<!-- /realrooted-catalog-content -->
-/
