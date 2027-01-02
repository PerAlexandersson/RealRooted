module

public import RealRooted.Applications.OEIS.A078740
public import RealRooted.Applications.OEIS.A151775
public import RealRooted.Applications.OEIS.A395326
public import RealRooted.Applications.OEIS.ClosedFormRows
public import RealRooted.Applications.OEIS.QuarticGamma

/-!
# OEIS rows from higher-order and differential recurrences

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "oeis-higher-order-recurrence-rows"
formalized = "2026-10-12"

[[definitions]]
name = "RealRooted.Applications.OEIS.QuarticGamma.polynomial"
module = "RealRooted.Applications.OEIS.QuarticGamma"
label = "The two-parameter family $P_n(a,b)$ containing A124376, A157169 and A157171"

[[definitions]]
name = "RealRooted.ClosedFormRows.A110200"
module = "RealRooted.Applications.OEIS.ClosedFormRows"
label = "A110200 rows, by their order-three recurrence"

[[definitions]]
name = "RealRooted.ClosedFormRows.A100898"
module = "RealRooted.Applications.OEIS.ClosedFormRows"
label = "A100898 rows, by their order-four recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A151775.polynomial"
module = "RealRooted.Applications.OEIS.A151775"
label = "A151775 rows, by a factored differential recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A395326.polynomial"
module = "RealRooted.Applications.OEIS.A395326"
label = "A395326 rows: reverse-Hermite transforms of Touchard polynomials"

[[definitions]]
name = "RealRooted.Applications.OEIS.A078740.nextRow"
module = "RealRooted.Applications.OEIS.A078740"
label = "The A078740 recurrence step"

[[theorems]]
name = "RealRooted.Applications.OEIS.QuarticGamma.forall_splits_polynomial_iff"
module = "RealRooted.Applications.OEIS.QuarticGamma"
label = "For $a, b ≥ 0$, every $P_n(a,b)$ is real-rooted if and only if $2b ≤ a^2$"
objects = ["Quartic-cofactor rows (OEIS A124376, A157169, A157171)"]
headline = true

[[theorems]]
name = "RealRooted.Applications.OEIS.QuarticGamma.polynomial_strictInterl_succ"
module = "RealRooted.Applications.OEIS.QuarticGamma"
label = "For $a, b ≥ 0$ with $2b ≤ a^2$, consecutive rows $P_n(a,b)$ interlace"
objects = ["Quartic-cofactor rows (OEIS A124376, A157169, A157171)"]
property = "interlacing"

[[theorems]]
name = "RealRooted.ClosedFormRows.A110200_splits"
module = "RealRooted.Applications.OEIS.ClosedFormRows"
label = "Every A110200 row is real-rooted"
objects = ["Row polynomials of OEIS A110200"]

[[theorems]]
name = "RealRooted.ClosedFormRows.A100898_splits"
module = "RealRooted.Applications.OEIS.ClosedFormRows"
label = "Every A100898 row is real-rooted"
objects = ["Row polynomials of OEIS A100898"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A151775.strictInterl_polynomial_succ"
module = "RealRooted.Applications.OEIS.A151775"
label = "Consecutive A151775 rows interlace"
objects = ["Row polynomials of OEIS A151775"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A395326.polynomial_interlaces"
module = "RealRooted.Applications.OEIS.A395326"
label = "Consecutive A395326 rows interlace"
objects = ["Row polynomials of OEIS A395326"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A078740.splits_of_recurrence"
module = "RealRooted.Applications.OEIS.A078740"
label = "Every row of the A078740 recurrence is real-rooted"
objects = ["Generalized Stirling polynomials of type (3,2) (OEIS A078740)"]
-->

<!-- realrooted-catalog-content -->
# OEIS rows from higher-order and differential recurrences

These OEIS triangles are defined by recurrences of order higher than two, or by differential
recurrences. We prove that their rows are real-rooted, and for several of them that
consecutive rows interlace.

## Results

We write $P\ll Q$ when $P$ and $Q$ are nonzero and real-rooted and their zeros
[interlace](rr:interlacing).

- [OEIS A124376](https://oeis.org/A124376), [A157169](https://oeis.org/A157169) and
  [A157171](https://oeis.org/A157171). For real $a,b$ let $P_0=1$, $P_1=1+x$,
  $P_2=(1+x)^2+ax$, $P_3=(1+x)^3+2ax(1+x)$, $P_4=(1+x)^4+3ax(1+x)^2+bx^2$ and
  $$P_{n+5}=3(1+x)P_{n+4}-3(1+x)^2P_{n+3}+(1+x)^3P_{n+2} .$$
  For $a,b\ge0$ all $P_n$ are real-rooted if and only if $2b\le a^2$, and then
  $P_n\ll P_{n+1}$ for all $n$. The parameters $(a,b)=(2,1)$, $(3,2)$ and $(9,6)$ give
  A124376, A157169 and A157171; this identification is checked on the first rows but is not
  formalized.
- [OEIS A110200](https://oeis.org/A110200). With $P_0=1$, $P_1=5+9x$, $P_2=21+70x+49x^2$ and
  $P_{n+3}=7(1+x)P_{n+2}-14(1+x)^2P_{n+1}+8(1+x)^3P_n$, every row is real-rooted.
- [OEIS A100898](https://oeis.org/A100898). With seeds $1$, $1+x$, $1+3x$, $1+5x+2x^2$ and
  $P_{n+4}=2P_{n+3}+(2x-1)P_{n+2}-2xP_{n+1}-x^2P_n$, every row is real-rooted.
- [OEIS A151775](https://oeis.org/A151775). With $Lf=f+2(1+x)f'$ and
  $Uf=(1+2x)f+2x(1+x)f'$, the rows are $P_0=1$ and $P_{n+1}=U(L(P_n))$. Every real
  combination of $P_n$ and $P_{n+1}$ is real-rooted, so $P_n\ll P_{n+1}$ by the
  [Hermite–Kakeya–Obreschkoff theorem](rr:hermite-kakeya-obreschkoff).
- [OEIS A395326](https://oeis.org/A395326). The rows are scaled reverse-Hermite transforms of
  the Touchard polynomials, and $P_n\ll P_{n+1}$.
- [OEIS A078740](https://oeis.org/A078740). The generalized Stirling numbers of type $(3,2)$,
  with each row divided by $x^2$. Every sequence with $P_0=1$ and
  $$P_{n+1}=\bigl((n+2)(n+3)+(2n+6)x+x^2\bigr)P_n+\bigl((2n+6)x+2x^2\bigr)P_n'+x^2P_n''$$
  is real-rooted.

## Proof

The quartic family satisfies $P_{n+4}=(1+x)^nR_n$ with a quartic cofactor $R_n$, and $P_n$ is
the gamma transform of a polynomial that is quadratic from index two on. Nonnegative
discriminants and a Wronskian argument give interlacing of the gamma polynomials when
$2b\le a^2$; if $2b>a^2$, then some $P_n$ has nonreal zeros. The factorization of the
A151775 step shows that every real combination of consecutive rows is real-rooted. The
A395326 transform preserves proper position of consecutive Touchard polynomials. Each A078740
step is a product of two Stirling steps.

## References

The OEIS entries linked above.
<!-- /realrooted-catalog-content -->
-/
