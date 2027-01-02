module

public import RealRooted.Applications.OEIS.A080721
public import RealRooted.Applications.OEIS.A089732
public import RealRooted.Applications.OEIS.A091156
public import RealRooted.Applications.OEIS.A110319
public import RealRooted.Applications.OEIS.A143007
public import RealRooted.Applications.OEIS.A145903
public import RealRooted.Applications.OEIS.A176331
public import RealRooted.Applications.OEIS.A318397
public import RealRooted.Applications.OEIS.A359363
public import RealRooted.Applications.OEIS.FussNarayana

/-!
# Narayana- and Catalan-type OEIS triangles

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "oeis-narayana-catalan-rows"
formalized = "2026-12-16"

[[definitions]]
name = "RealRooted.Applications.OEIS.A145903.typeDNarayanaPolynomial"
module = "RealRooted.Applications.OEIS.A145903"
label = "Type D Narayana polynomials (A145903), by a modified type B recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A318397.polynomial"
module = "RealRooted.Applications.OEIS.A318397"
label = "A318397 rows, with coefficients $\\binom nk^2\\binom{2(n-k)}{n-k}$"

[[definitions]]
name = "RealRooted.OEIS.A110319.row"
module = "RealRooted.Applications.OEIS.A110319"
label = "A110319 rows: reflected slope-one Narayana diagonals"

[[definitions]]
name = "RealRooted.Applications.OEIS.A091156.polynomial"
module = "RealRooted.Applications.OEIS.A091156"
label = "A091156 rows: Dyck paths by long ascents"

[[definitions]]
name = "RealRooted.Applications.OEIS.A143007.polynomial"
module = "RealRooted.Applications.OEIS.A143007"
label = "A143007 rows: pairs of equal-length Delannoy paths"

[[definitions]]
name = "RealRooted.Applications.OEIS.A089732"
module = "RealRooted.Applications.OEIS.A089732"
label = "A089732 rows: the peakless Motzkin triangle"

[[definitions]]
name = "RealRooted.Applications.OEIS.FussNarayana.polynomialA108767"
module = "RealRooted.Applications.OEIS.FussNarayana"
label = "A108767 rows: Fuss–Narayana polynomials with parameter 2"

[[definitions]]
name = "RealRooted.Applications.OEIS.FussNarayana.polynomialA120986"
module = "RealRooted.Applications.OEIS.FussNarayana"
label = "A120986 rows: reversed Fuss–Narayana polynomials"

[[definitions]]
name = "RealRooted.Applications.OEIS.A359363.polynomial"
module = "RealRooted.Applications.OEIS.A359363"
label = "A359363 rows, by their differential recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A080721.polynomial"
module = "RealRooted.Applications.OEIS.A080721"
label = "A080721 rows: type D quasi-Legendre polynomials"

[[definitions]]
name = "RealRooted.Applications.OEIS.A176331.polynomial"
module = "RealRooted.Applications.OEIS.A176331"
label = "A176331 rows, by their alternating binomial formula"

[[theorems]]
name = "RealRooted.Applications.OEIS.A145903.typeDNarayanaPolynomial_splits"
module = "RealRooted.Applications.OEIS.A145903"
label = "Every type D Narayana polynomial (A145903) is real-rooted"
objects = ["Type D Narayana polynomials (OEIS A145903)"]
headline = true

[[theorems]]
name = "RealRooted.Applications.OEIS.A318397.polynomial_strictInterl_succ"
module = "RealRooted.Applications.OEIS.A318397"
label = "Consecutive A318397 rows interlace"
objects = ["Double Narayana polynomials (OEIS A318397)"]
property = "interlacing"

[[theorems]]
name = "RealRooted.OEIS.A110319.row_splits"
module = "RealRooted.Applications.OEIS.A110319"
label = "Every A110319 row is real-rooted"
objects = ["Reflected Narayana diagonal polynomials (OEIS A110319)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A091156.polynomial_splits"
module = "RealRooted.Applications.OEIS.A091156"
label = "Every A091156 row is real-rooted"
objects = ["Long-ascent polynomials of Dyck paths (OEIS A091156)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A143007.polynomial_roots"
module = "RealRooted.Applications.OEIS.A143007"
label = "Row $n$ of A143007 is monic of degree $n$ with $n$ negative roots"
objects = ["Delannoy pair polynomials (OEIS A143007)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A089732_isPFPolynomial"
module = "RealRooted.Applications.OEIS.A089732"
label = "Every A089732 row is a Pólya frequency polynomial"
objects = ["Peakless Motzkin polynomials (OEIS A089732)"]
property = "pf"

[[theorems]]
name = "RealRooted.Applications.OEIS.FussNarayana.polynomialA108767_splits"
module = "RealRooted.Applications.OEIS.FussNarayana"
label = "Every A108767 row is real-rooted"
objects = ["Fuss–Narayana polynomials (OEIS A108767)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.FussNarayana.polynomialA120986_splits"
module = "RealRooted.Applications.OEIS.FussNarayana"
label = "Every A120986 row is real-rooted"
objects = ["Reversed Fuss–Narayana polynomials (OEIS A120986)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A359363.polynomial_strictInterl_succ"
module = "RealRooted.Applications.OEIS.A359363"
label = "Consecutive A359363 rows interlace"
objects = ["Row polynomials of OEIS A359363"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A080721.polynomial_strictInterl_succ"
module = "RealRooted.Applications.OEIS.A080721"
label = "Consecutive A080721 rows interlace from row 2 on"
objects = ["Type D quasi-Legendre polynomials (OEIS A080721)"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A176331.polynomial_roots"
module = "RealRooted.Applications.OEIS.A176331"
label = "Row $n$ of A176331 has degree $n$ and $n$ distinct negative roots"
objects = ["Row polynomials of OEIS A176331"]
-->

<!-- realrooted-catalog-content -->
# Narayana- and Catalan-type OEIS triangles

These OEIS triangles have row polynomials built from Narayana numbers, Catalan numbers or
products of binomial coefficients. For each of them we prove that every row is real-rooted,
and for several of them that consecutive rows interlace.

## Results

We write $P\ll Q$ when $P$ and $Q$ are nonzero and real-rooted and their zeros
[interlace](rr:interlacing); shared zeros are allowed.

- [OEIS A145903](https://oeis.org/A145903). Row $n\ge2$ is the $h$-polynomial of the type D
  associahedron of rank $n$. With the type B Narayana polynomials
  $B_n(x)=\sum_k\binom nk^2x^k$ we define $D_0=1$, $D_1=1+x$ and
  $$D_{n+2}=\tfrac{3n+4}{2n+4}(1+x)B_{n+1}-\tfrac{n}{2n+4}(1-x)^2B_n .$$
  Every $D_n$ is real-rooted.
- [OEIS A318397](https://oeis.org/A318397). The coefficient of $x^k$ in row $n$ is
  $\binom nk^2\binom{2(n-k)}{n-k}$, and $P_n\ll P_{n+1}$ for all $n$.
- [OEIS A110319](https://oeis.org/A110319). Row $n$ is $x^nN_n(1/x)$, where $N_n$ is the
  slope-one Narayana diagonal. Every row is real-rooted.
- [OEIS A091156](https://oeis.org/A091156). Row $n$ counts Dyck paths of semilength $n$ by
  long ascents, and 321-avoiding permutations of $[n]$ by descents; these are the
  Kazhdan–Lusztig polynomials of the thagomizer matroids. We define
  $P_n=\sum_j\binom{n-j}{j}C_{n-j}(x-1)^j$, with Catalan numbers $C_m$, and prove that every
  row is real-rooted. The row is a [toric contribution polynomial](rr:toric-g-contributions);
  Zhang gives another proof in [arXiv:2608.02303](https://arxiv.org/abs/2608.02303),
  Thm. 1.2.
- [OEIS A143007](https://oeis.org/A143007). The antidiagonal rows count ordered pairs of
  Delannoy paths of equal length. Row $n$ is monic of degree $n$ and has $n$ negative roots,
  counted with multiplicity.
- [OEIS A089732](https://oeis.org/A089732). The peakless Motzkin triangle, with row $m+1$
  equal to $\sum_k\binom{m+1-k}{k}\binom{m+1-k}{k+1}x^k/(m+1-k)$. Every row has nonnegative
  coefficients and only real, nonpositive zeros.
- [OEIS A108767](https://oeis.org/A108767) and [OEIS A120986](https://oeis.org/A120986).
  Row $n$ of A108767 is the Fuss–Narayana polynomial
  $\sum_k\binom{n+1}{k+1}\binom{2n+2}{k}x^k/(n+1)$, and A120986 is its reversal. Both are
  real-rooted.
- [OEIS A359363](https://oeis.org/A359363). Apart from its initial row, this family is $x$
  times the preceding row of [OEIS A056939](https://oeis.org/A056939), the descent polynomials
  of Baxter permutations (see [Hoggatt polynomials](rr:hoggatt)). We have $P_n\ll P_{n+1}$
  for all $n$.
- [OEIS A080721](https://oeis.org/A080721). The type D cluster-complex rows are the
  quasi-Legendre polynomials $P_d=\frac{3d-2}{4d-2}L_d+\frac{d}{4d-2}L_{d-2}$, where
  $L_d(x)$ is the shifted Legendre polynomial evaluated at $-x$.
  We have $P_d\ll P_{d+1}$ for $d\ge2$.
- [OEIS A176331](https://oeis.org/A176331). With
  $T(n,k)=\sum_j(-1)^{n-j}\binom{j}{n-k}\binom jk$, row $n$ has degree $n$ and $n$ distinct
  negative roots.

## Proof

Most rows are identified with a known real-rooted family: a modified step of the type B
Narayana recurrence (A145903), a composition of two Narayana transforms (A318397), a reflected
Narayana diagonal (A110319), a mixture of binomial-square Narayana polynomials (A143007), toric
contributions (A091156), binomial product polynomials (A108767, A120986) or Baxter descent
polynomials (A359363). For A080721 two consecutive rows in the Legendre basis satisfy a
Liu–Wang step with a negative coefficient. For A176331 the rows are the constant-weight case
of a family of weighted binomial sections whose zeros are all simple and negative.

## References

The OEIS entries linked above; Zhang,
[arXiv:2608.02303](https://arxiv.org/abs/2608.02303), Thm. 1.2. See also
[Narayana polynomials](rr:narayana).
<!-- /realrooted-catalog-content -->
-/
