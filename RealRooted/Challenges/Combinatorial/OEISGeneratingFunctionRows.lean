module

public import RealRooted.Applications.OEIS.A114580
public import RealRooted.Applications.OEIS.A114690
public import RealRooted.Applications.OEIS.A272471.ContractRoots
public import RealRooted.Applications.OEIS.A273717
public import RealRooted.Applications.OEIS.A275442.ContractOEIS
public import RealRooted.Applications.OEIS.A339000
public import RealRooted.Applications.OEIS.A361357

/-!
# OEIS rows with negative zeros from generating functions

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "oeis-generating-function-rows"
formalized = "2026-12-03"

[[definitions]]
name = "RealRooted.A114580.row"
module = "RealRooted.Applications.OEIS.A114580"
label = "A114580 rows, by their three-lag derivative recurrence"

[[definitions]]
name = "RealRooted.A114690.polynomial"
module = "RealRooted.Applications.OEIS.A114690"
label = "A114690 rows: the Fibonacci Laurent family at weight one"

[[definitions]]
name = "RealRooted.Applications.OEIS.A273717"
module = "RealRooted.Applications.OEIS.A273717Coefficients"
label = "A273717 rows: bargraphs by semiperimeter"

[[definitions]]
name = "RealRooted.A339000.polynomial"
module = "RealRooted.Applications.OEIS.A339000.Base"
label = "A339000 rows, with their square-root numerator recurrence"

[[definitions]]
name = "RealRooted.A361357.row"
module = "RealRooted.Applications.OEIS.A361357"
label = "A361357 rows: noncrossing caterpillars by diameter"

[[definitions]]
name = "RealRooted.Applications.OEIS.a272471Polynomial"
module = "RealRooted.Applications.OEIS.A272471.Recurrence"
label = "A272471 rows, by their four-term recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.a275442Polynomial"
module = "RealRooted.Applications.OEIS.A275442.ContractOEIS"
label = "A275442 rows, by their four-term recurrence"

[[theorems]]
name = "RealRooted.A114580.row_splits"
module = "RealRooted.Applications.OEIS.A114580"
label = "Every A114580 row is real-rooted"
objects = ["Motzkin ascent polynomials (OEIS A114580)"]

[[theorems]]
name = "RealRooted.A114580.row_roots_neg"
module = "RealRooted.Applications.OEIS.A114580"
label = "Every root of an A114580 row is negative"
objects = ["Motzkin ascent polynomials (OEIS A114580)"]

[[theorems]]
name = "RealRooted.A114580.row_roots_card"
module = "RealRooted.Applications.OEIS.A114580"
label = "Row $n$ of A114580 has $\\lfloor n/2\\rfloor$ roots"
objects = ["Motzkin ascent polynomials (OEIS A114580)"]

[[theorems]]
name = "RealRooted.A114690.polynomial_ne_zero_and_splits"
module = "RealRooted.Applications.OEIS.A114690"
label = "Every A114690 row is nonzero and real-rooted"
objects = ["Row polynomials of OEIS A114690"]

[[theorems]]
name = "RealRooted.A114690.roots_polynomial_neg"
module = "RealRooted.Applications.OEIS.A114690"
label = "Every root of an A114690 row is negative"
objects = ["Row polynomials of OEIS A114690"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A273717_splits"
module = "RealRooted.Applications.OEIS.A273717"
label = "Every A273717 row is real-rooted"
objects = ["Bargraph polynomials (OEIS A273717)"]
headline = true

[[theorems]]
name = "RealRooted.Applications.OEIS.A273717_root_neg"
module = "RealRooted.Applications.OEIS.A273717"
label = "Every root of an A273717 row is negative"
objects = ["Bargraph polynomials (OEIS A273717)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A273717_card_roots"
module = "RealRooted.Applications.OEIS.A273717"
label = "Row $m$ of A273717 has $\\lfloor m/2\\rfloor$ roots"
objects = ["Bargraph polynomials (OEIS A273717)"]

[[theorems]]
name = "RealRooted.A339000.polynomial_splits"
module = "RealRooted.Applications.OEIS.A339000"
label = "Every A339000 row is real-rooted"
objects = ["Row polynomials of OEIS A339000"]

[[theorems]]
name = "RealRooted.A361357.row_splits"
module = "RealRooted.Applications.OEIS.A361357"
label = "Every A361357 row is real-rooted"
objects = ["Noncrossing caterpillar polynomials (OEIS A361357)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.a272471Polynomial_roots"
module = "RealRooted.Applications.OEIS.A272471.ContractRoots"
label = "Row $n$ of A272471 has $\\lfloor n/2\\rfloor+1$ distinct negative roots"
objects = ["Row polynomials of OEIS A272471"]

[[theorems]]
name = "RealRooted.Applications.OEIS.a275442Polynomial_roots"
module = "RealRooted.Applications.OEIS.A275442.ContractOEIS"
label = "Row $n$ of A275442 has $\\lfloor n/4\\rfloor$ distinct negative roots"
objects = ["Row polynomials of OEIS A275442"]
-->

<!-- realrooted-catalog-content -->
# OEIS rows with negative zeros from generating functions

The rows of these OEIS triangles are defined by recurrences with polynomial coefficients. We
prove that every row is real-rooted with negative zeros, usually with the exact number of
zeros. The proofs go through an algebraic or rational generating function of the rows.

## Results

- [OEIS A114580](https://oeis.org/A114580). The rows, defined by their three-lag derivative
  recurrence, are the Motzkin ascent polynomials (see [Narayana polynomials](rr:narayana)).
  Row $n$ is real-rooted and has exactly $\lfloor n/2\rfloor$ roots, all negative.
- [OEIS A114690](https://oeis.org/A114690). The rows come from the series $H$ with
  $H=(1+H)\bigl(t+t^2(1+xH)\bigr)$. Every row is nonzero and real-rooted with negative roots.
- [OEIS A273717](https://oeis.org/A273717). Row $m$ counts bargraphs of semiperimeter $m+2$.
  Every row is real-rooted, with $\lfloor m/2\rfloor$ roots, all negative.
- [OEIS A339000](https://oeis.org/A339000). We define $P_0=1$, $P_1=1+2x$ and
  $P_{n+2}=(2+3x)P_{n+1}-(1-x)^2P_n+Q_{n+2}$, where the square-root numerators $Q_n$ satisfy
  their own three-term recurrence. Every row is real-rooted.
- [OEIS A361357](https://oeis.org/A361357). The rows count noncrossing caterpillars by
  diameter. Every row is real-rooted.
- [OEIS A272471](https://oeis.org/A272471). From rank three on, the rows are the coefficients
  of $t(1-t)/\bigl((1-t)(1-t-t^3)-xt^2(1+t)\bigr)$. Row $n$ has $\lfloor n/2\rfloor+1$
  distinct negative roots.
- [OEIS A275442](https://oeis.org/A275442). The rows satisfy
  $P_{n+4}=P_{n+3}+P_{n+2}+(2x-1)P_n$ with seeds $1,1,1,2$. Row $n$ has $\lfloor n/4\rfloor$
  distinct negative roots.

## Proof

For A114580 and A273717 a Laurent logarithm identifies the rows with the coefficients of a
quadratic series, and a differential certificate recovers the recurrence; A114690 uses the
same Laurent identity. The A339000 rows are handled by a Chebyshev-average criterion for a
probability measure with an endpoint atom. For A272471 and A275442 the rational generating
function gives alternating signs of each row at algebraic nodes, and counting sign changes
gives all roots.

## References

The OEIS entries linked above.
<!-- /realrooted-catalog-content -->
-/
