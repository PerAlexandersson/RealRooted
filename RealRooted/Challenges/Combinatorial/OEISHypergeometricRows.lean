module

public import RealRooted.Applications.OEIS.A087727
public import RealRooted.Applications.OEIS.A111636
public import RealRooted.Applications.OEIS.A119308
public import RealRooted.Applications.OEIS.A123382
public import RealRooted.Applications.OEIS.A132885
public import RealRooted.Applications.OEIS.A152666
public import RealRooted.Applications.OEIS.A197208
public import RealRooted.Applications.OEIS.A286785
public import RealRooted.Applications.OEIS.A318107

/-!
# OEIS triangles with hypergeometric coefficients

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "oeis-hypergeometric-rows"
formalized = "2026-12-17"
references = ["Hutchinson1923", "Kurtz1992"]

[[definitions]]
name = "RealRooted.A111636.bicoloredRow"
module = "RealRooted.Applications.OEIS.A111636"
label = "Bicolored graph rows $\\sum_k\\binom nk q^{k(n-k)}x^k$ (A111636 at $q=2$)"

[[definitions]]
name = "RealRooted.A087727.polynomial"
module = "RealRooted.Applications.OEIS.A087727"
label = "A087727 rows, by their differential recurrence"

[[definitions]]
name = "RealRooted.A318107.polynomial"
module = "RealRooted.Applications.OEIS.A318107"
label = "A318107 rows: reversed double-step Pochhammer polynomials"

[[definitions]]
name = "RealRooted.A286785.rowPoly"
module = "RealRooted.Applications.OEIS.A286785"
label = "A286785 rows, by their binomial coefficient formula"

[[definitions]]
name = "RealRooted.OEIS.A123382"
module = "RealRooted.Applications.OEIS.A123382"
label = "A123382 rows, by their differential recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A132885.polynomial"
module = "RealRooted.Applications.OEIS.A132885"
label = "A132885 rows, with central trinomial coefficients"

[[definitions]]
name = "RealRooted.Applications.OEIS.A119308.polynomial"
module = "RealRooted.Applications.OEIS.A119308"
label = "A119308 rows, by their binomial coefficient formula"

[[definitions]]
name = "RealRooted.Applications.OEIS.A197208.hexagonPolynomial"
module = "RealRooted.Applications.OEIS.A197208"
label = "A197208 rows: products of three binomial coefficients"

[[definitions]]
name = "RealRooted.Applications.OEIS.A152666.oddPolynomial"
module = "RealRooted.Applications.OEIS.A152666"
label = "A152666 rows of odd rank"

[[definitions]]
name = "RealRooted.Applications.OEIS.A152666.evenPolynomial"
module = "RealRooted.Applications.OEIS.A152666"
label = "A152666 rows of even rank"

[[theorems]]
name = "RealRooted.A111636.bicoloredRow_splits"
module = "RealRooted.Applications.OEIS.A111636"
label = "For every real $q ≥ 2$ the bicolored graph rows are real-rooted"
objects = ["Bicolored labeled graph polynomials (OEIS A111636)"]
headline = true

[[theorems]]
name = "RealRooted.A087727.polynomial_interlaces"
module = "RealRooted.Applications.OEIS.A087727"
label = "Consecutive A087727 rows interlace"
objects = ["Row polynomials of OEIS A087727"]
property = "interlacing"

[[theorems]]
name = "RealRooted.A087727.polynomial_hasSimpleRoots"
module = "RealRooted.Applications.OEIS.A087727"
label = "Every A087727 row has simple roots"
objects = ["Row polynomials of OEIS A087727"]

[[theorems]]
name = "RealRooted.A318107.polynomial_interlaces"
module = "RealRooted.Applications.OEIS.A318107"
label = "Consecutive A318107 rows interlace"
objects = ["Row polynomials of OEIS A318107"]
property = "interlacing"

[[theorems]]
name = "RealRooted.A286785.rowPoly_strictInterl_succ"
module = "RealRooted.Applications.OEIS.A286785"
label = "Consecutive A286785 rows interlace"
objects = ["Row polynomials of OEIS A286785"]
property = "interlacing"

[[theorems]]
name = "RealRooted.A286785.isRoot_lt_neg_one_eighth"
module = "RealRooted.Applications.OEIS.A286785"
label = "Every root of an A286785 row is less than $-1/8$"
objects = ["Row polynomials of OEIS A286785"]

[[theorems]]
name = "RealRooted.OEIS.A123382_roots"
module = "RealRooted.Applications.OEIS.A123382"
label = "Row $n$ of A123382 has $n$ distinct negative roots"
objects = ["Row polynomials of OEIS A123382"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A132885.splits_simple_roots_neg"
module = "RealRooted.Applications.OEIS.A132885"
label = "For $n ≥ 2$, row $n$ of A132885 has simple negative roots"
objects = ["Row polynomials of OEIS A132885"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A119308.polynomial_strictInterl_succ"
module = "RealRooted.Applications.OEIS.A119308"
label = "Consecutive A119308 rows interlace"
objects = ["Row polynomials of OEIS A119308"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A197208.hexagonPolynomial_isPFPolynomial"
module = "RealRooted.Applications.OEIS.A197208"
label = "Every A197208 row is a Pólya frequency polynomial"
objects = ["Hexagon binomial product polynomials (OEIS A197208)"]
property = "pf"

[[theorems]]
name = "RealRooted.Applications.OEIS.A152666.oddPolynomial_splits"
module = "RealRooted.Applications.OEIS.A152666"
label = "The A152666 rows of odd rank are real-rooted"
objects = ["Odd-run permutation polynomials (OEIS A152666)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A152666.evenPolynomial_splits"
module = "RealRooted.Applications.OEIS.A152666"
label = "The A152666 rows of even rank are real-rooted"
objects = ["Odd-run permutation polynomials (OEIS A152666)"]
-->

<!-- realrooted-catalog-content -->
# OEIS triangles with hypergeometric coefficients

The coefficients of these OEIS triangles are products and quotients of binomial coefficients
or Pochhammer symbols. We prove that every row is real-rooted, and for several triangles that
the zeros are simple and negative or that consecutive rows interlace.

## Results

We write $P\ll Q$ when $P$ and $Q$ are nonzero and real-rooted and their zeros
[interlace](rr:interlacing), and $(a)_k=a(a+1)\cdots(a+k-1)$.

- [OEIS A111636](https://oeis.org/A111636). Row $n$ counts labeled graphs on $n$ nodes,
  colored blue or green so that only nodes of different colors are adjacent, by the number
  $k$ of blue nodes: $T(n,k)=2^{k(n-k)}\binom nk$. P. Bala observed that the rows appear to be
  real-rooted. We prove that $\sum_k\binom nk q^{k(n-k)}x^k$ is real-rooted for every real
  $q\ge2$, since its coefficients satisfy the strict Hutchinson–Kurtz inequalities
  $a_k^2>4a_{k-1}a_{k+1}$ [@Hutchinson1923; @Kurtz1992].
- [OEIS A087727](https://oeis.org/A087727). Row $n$ has coefficients
  $\binom nk(n+4)_{2k}/((2)_k(3)_k)$. Every row has simple roots and $P_n\ll P_{n+1}$.
- [OEIS A318107](https://oeis.org/A318107). Row $n$ is the reversal of
  $\sum_k\binom nk(n+1)_{2k}x^k/(k!)^2$, and $P_n\ll P_{n+1}$.
- [OEIS A286785](https://oeis.org/A286785). Row $d$ has coefficients
  $\binom dk\binom{2d+4}{d+1-k}/(d+2)$. We have $P_d\ll P_{d+1}$, and every zero is less than
  $-1/8$.
- [OEIS A123382](https://oeis.org/A123382). Row $n$ has $n$ distinct negative roots.
- [OEIS A132885](https://oeis.org/A132885). With the central trinomial coefficients $T_m$, row
  $n$ is $\sum_k\binom{n-k}{k}T_{n-2k}x^k$. For $n\ge2$ it splits, its roots are simple and
  they are negative.
- [OEIS A119308](https://oeis.org/A119308). Row $n$ has coefficients
  $\binom{n+1}{k}\bigl(2\binom{n+1}{k+2}+\binom{n+1}{k+1}\bigr)/(n+1)$, and $P_n\ll P_{n+1}$.
- [OEIS A197208](https://oeis.org/A197208). Row $n$ is
  $\sum_k\binom{n+1}{k}\binom{n+2}{k+2}\binom{n+3}{k+1}x^k$. It has nonnegative coefficients
  and only real, nonpositive zeros.
- [OEIS A152666](https://oeis.org/A152666). The rows count permutations by runs of odd
  entries. Row $2a+1$ is $a!\,(a+1)!\,x\sum_k\binom{a+1}{k+1}\binom ak x^k$ and row $2a+2$ is
  $(a+1)!^2\,x\sum_k\binom{a+2}{k+1}\binom ak x^k$. All rows are real-rooted.

## Proof

For A087727 and A318107 the rows are double-step Pochhammer polynomials, whose recurrence
gives simple negative zeros and interlacing. For A286785 a coefficient differential equation
and the Laguerre discriminant place the zeros below $-1/8$, and a Ma–Wang derivative step
gives interlacing. A weighted falling-factorial transform takes the A123382 rows to positive
multiples of $(2x+3)_n$. The even and odd rows of A132885 are half-integer Jacobi
specializations. The A197208 rows are, up to a power of $x$, Hadamard products of three
binomial powers (see [Hadamard products](rr:hadamard-products)), and the A152666 rows are
binomial product polynomials.

## References

[@Hutchinson1923]; [@Kurtz1992]; the OEIS entries linked above.
<!-- /realrooted-catalog-content -->
-/
