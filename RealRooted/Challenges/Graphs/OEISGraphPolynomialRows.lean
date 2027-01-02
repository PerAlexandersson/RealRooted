module

public import RealRooted.Applications.OEIS.A259454
public import RealRooted.Applications.OEIS.A297191
public import RealRooted.Applications.OEIS.CubicParentRows
public import RealRooted.Applications.OEIS.PathPowerRows

/-!
# OEIS rows from independence and rook polynomials

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "oeis-graph-polynomial-rows"
formalized = "2026-10-15"

[[definitions]]
name = "RealRooted.A259454.row"
module = "RealRooted.Applications.OEIS.A259454"
label = "A259454 rows: rook polynomials of a three-diagonal board"

[[definitions]]
name = "RealRooted.PathPowerRows.a109955"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A109955 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.PathPowerRows.a127893"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A127893 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.PathPowerRows.a206294"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A206294 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.PathPowerRows.a109960"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A109960 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.PathPowerRows.a116088"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A116088 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.PathPowerRows.a116089"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A116089 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.PathPowerRows.a277627"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "A277627 rows, by their pure-lag recurrence"

[[definitions]]
name = "RealRooted.CubicParentRows.a184883"
module = "RealRooted.Applications.OEIS.CubicParentRows"
label = "A184883 rows: even coefficients of $1/(1+t-xt^2+xt^3)$"

[[definitions]]
name = "RealRooted.CubicParentRows.a114123"
module = "RealRooted.Applications.OEIS.CubicParentRows"
label = "A114123 rows, by their order-three recurrence"

[[definitions]]
name = "RealRooted.CubicParentRows.a216182"
module = "RealRooted.Applications.OEIS.CubicParentRows"
label = "A216182 rows, by their order-three recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A297191.polynomial"
module = "RealRooted.Applications.OEIS.A297191"
label = "A297191 rows, by their quadratic recurrence"

[[theorems]]
name = "RealRooted.A259454.row_strictInterl_succ"
module = "RealRooted.Applications.OEIS.A259454"
label = "Consecutive A259454 rook polynomials interlace"
objects = ["Rook polynomials of three-diagonal boards (OEIS A259454)"]
property = "interlacing"
headline = true

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a109955"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A109955 rows interlace"
objects = ["Row polynomials of OEIS A109955"]
property = "interlacing"

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a127893"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A127893 rows interlace"
objects = ["Row polynomials of OEIS A127893"]
property = "interlacing"

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a206294"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A206294 rows interlace"
objects = ["Row polynomials of OEIS A206294"]
property = "interlacing"

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a109960"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A109960 rows interlace"
objects = ["Row polynomials of OEIS A109960"]
property = "interlacing"

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a116088"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A116088 rows interlace"
objects = ["Row polynomials of OEIS A116088"]
property = "interlacing"

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a116089"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A116089 rows interlace"
objects = ["Row polynomials of OEIS A116089"]
property = "interlacing"

[[theorems]]
name = "RealRooted.PathPowerRows.strictInterl_a277627"
module = "RealRooted.Applications.OEIS.PathPowerRows"
label = "Consecutive A277627 rows interlace"
objects = ["Row polynomials of OEIS A277627"]
property = "interlacing"

[[theorems]]
name = "RealRooted.CubicParentRows.a184883_splits"
module = "RealRooted.Applications.OEIS.CubicParentRows"
label = "Every A184883 row is real-rooted"
objects = ["Row polynomials of OEIS A184883"]

[[theorems]]
name = "RealRooted.CubicParentRows.a114123_splits"
module = "RealRooted.Applications.OEIS.CubicParentRows"
label = "Every A114123 row is real-rooted"
objects = ["Row polynomials of OEIS A114123"]

[[theorems]]
name = "RealRooted.CubicParentRows.a216182_splits"
module = "RealRooted.Applications.OEIS.CubicParentRows"
label = "Every A216182 row is real-rooted"
objects = ["Row polynomials of OEIS A216182"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A297191.strictInterl_polynomial_halfStep"
module = "RealRooted.Applications.OEIS.A297191"
label = "Each A297191 row $P_n$ is interlaced by $(1+x)P_n$"
objects = ["Row polynomials of OEIS A297191"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A297191.strictInterl_halfStep_polynomial_succ"
module = "RealRooted.Applications.OEIS.A297191"
label = "$(1+x)P_n$ is interlaced by the next A297191 row $P_{n+1}$"
objects = ["Row polynomials of OEIS A297191"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A297191.roots_card_polynomial"
module = "RealRooted.Applications.OEIS.A297191"
label = "Row $n$ of A297191 has $2n$ real roots"
objects = ["Row polynomials of OEIS A297191"]
-->

<!-- realrooted-catalog-content -->
# OEIS rows from independence and rook polynomials

These OEIS triangles are sections, reversals or specializations of graph polynomials:
independence polynomials of path powers and of claw-free graphs, and rook polynomials of a
banded board. We prove that every row is real-rooted, and for most of them that consecutive
rows interlace.

## Results

We write $P\ll Q$ when $P$ and $Q$ are nonzero and real-rooted and their zeros
[interlace](rr:interlacing).

- [OEIS A259454](https://oeis.org/A259454). The rows are the rook polynomials of the board
  with cells $(i,i)$, $(i,i+1)$ and $(i,i+2)$. We define them by Riordan's recurrence
  $R_{n+3}=(1+2x)R_{n+2}+xR_{n+1}-x^3R_n+x^{n+3}$ with $R_0=1$, $R_1=1+3x$ and
  $R_2=1+6x+7x^2$, and prove $R_n\ll R_{n+1}$. Real-rootedness alone follows from the
  [Heilmann–Lieb theorem](rr:heilmann-lieb); the interlacing as the board grows is the new
  part.
- [OEIS A109955](https://oeis.org/A109955), [A127893](https://oeis.org/A127893),
  [A206294](https://oeis.org/A206294), [A109960](https://oeis.org/A109960),
  [A116088](https://oeis.org/A116088), [A116089](https://oeis.org/A116089) and
  [A277627](https://oeis.org/A277627). We define the rows by the pure-lag recurrences of
  the entries and prove $P_n\ll P_{n+1}$ for each of the seven sequences.
- [OEIS A184883](https://oeis.org/A184883), [A114123](https://oeis.org/A114123) and
  [A216182](https://oeis.org/A216182). Let $C_m$ be the coefficient of $t^m$ in
  $1/(1+t-xt^2+xt^3)$. The rows of A184883 are $C_{2n}$; A114123 reverses each even
  coefficient polynomial and A216182 reverses the sign-corrected odd ones. All rows are
  real-rooted.
- [OEIS A297191](https://oeis.org/A297191). With $P_0=1$, $P_1=1+3x+x^2$ and
  $P_{n+2}=(1+4x+x^2)P_{n+1}-x^2P_n$, row $n$ has $2n$ real roots and
  $P_0\ll(1+x)P_0\ll P_1\ll(1+x)P_1\ll\cdots$.

## Proof

The binomial polynomials $Q_{k,N}=\sum_i\binom{N-(k-1)i}{i}x^i$, independence polynomials of
powers of paths, form interlacing cliques of width $k$. The seven pure-lag sequences are
degree-padded reciprocal shifts of sections of these families. The coefficients of
$1/(1+t-xt^2+xt^3)$ are independence polynomials of claw-free graphs, so they are real-rooted
by the [Chudnovsky–Seymour theorem](rr:chudnovsky-seymour); this is a case of a theorem of
Tran and Zumba, [arXiv:1808.07133](https://arxiv.org/abs/1808.07133). The gamma polynomials of
the A297191 rows are an even subsequence of the path-independence family.

## References

The OEIS entries linked above; Tran and Zumba,
[arXiv:1808.07133](https://arxiv.org/abs/1808.07133), Thm. 1.
<!-- /realrooted-catalog-content -->
-/
