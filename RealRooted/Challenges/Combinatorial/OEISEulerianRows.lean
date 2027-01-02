module

public import RealRooted.Applications.OEIS.A066094
public import RealRooted.Applications.OEIS.A099759
public import RealRooted.Applications.OEIS.A156654
public import RealRooted.Applications.OEIS.A157012
public import RealRooted.Applications.OEIS.A262226
public import RealRooted.Applications.OEIS.A271697
public import RealRooted.Applications.OEIS.A304330
public import RealRooted.Applications.OEIS.A304334
public import RealRooted.Applications.OEIS.A318408
public import RealRooted.Applications.OEIS.A394813
public import RealRooted.Applications.OEIS.A399576
public import RealRooted.Applications.OEIS.ReflectedEulerRows

/-!
# Eulerian-type OEIS triangles

<!-- realrooted-catalog
version = 1
kind = "original"
section = "families"
slug = "oeis-eulerian-type-rows"
formalized = "2026-12-17"

[[definitions]]
name = "RealRooted.Applications.OEIS.A066094.IsBalaSeries"
module = "RealRooted.Applications.OEIS.A066094"
label = "Bala's identity for the generating function of A066094"

[[definitions]]
name = "RealRooted.Applications.OEIS.A066094.typeDPermutohedronFPolynomial"
module = "RealRooted.Applications.OEIS.A066094"
label = "A145902 rows: f-polynomials of the duals of type D permutohedra"

[[definitions]]
name = "RealRooted.Applications.OEIS.A318408.restrictedEulerian"
module = "RealRooted.Applications.OEIS.A318408"
label = "A318408 rows divided by $x$, by their Eulerian recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A262226.polynomial"
module = "RealRooted.Applications.OEIS.A262226"
label = "A262226 rows, by their differential recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A156654.row"
module = "RealRooted.Applications.OEIS.A156654"
label = "A156654 rows: reversed normalized shifted-binomial numerators"

[[definitions]]
name = "RealRooted.Applications.OEIS.A157012.row"
module = "RealRooted.Applications.OEIS.A157012"
label = "Normalized A157012 rows: anchored Euler insertion rows"

[[definitions]]
name = "RealRooted.Applications.OEIS.A399576.quotientPolynomial"
module = "RealRooted.Applications.OEIS.A399576"
label = "A399576 row $n+3$ divided by $x$"

[[definitions]]
name = "RealRooted.Applications.OEIS.A394813.polynomial"
module = "RealRooted.Applications.OEIS.A394813"
label = "A394813 rows, by their differential recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A304330.polynomial"
module = "RealRooted.Applications.OEIS.A304330"
label = "A304330 rows, with the common factor $x$ visible"

[[definitions]]
name = "RealRooted.Applications.OEIS.A271697"
module = "RealRooted.Applications.OEIS.A271697"
label = "A271697 rows, by their derivative-lag recurrence"

[[definitions]]
name = "RealRooted.Applications.OEIS.A099759.row"
module = "RealRooted.Applications.OEIS.A099759.EulerRows"
label = "A099759 rows: endpoint-forced Euler rows"

[[definitions]]
name = "RealRooted.ReflectedEulerRows.rows"
module = "RealRooted.Applications.OEIS.ReflectedEulerRows"
label = "Reflected Euler-bidiagonal rows $R_n(a,b)$"

[[theorems]]
name = "RealRooted.Applications.OEIS.A066094.splits_of_isBalaSeries"
module = "RealRooted.Applications.OEIS.A066094"
label = "Every row of the type D Eulerian triangle A066094 is real-rooted"
objects = ["Type D Eulerian polynomials (OEIS A066094)"]
headline = true

[[theorems]]
name = "RealRooted.Applications.OEIS.A066094.typeDPermutohedronFPolynomial_splits"
module = "RealRooted.Applications.OEIS.A066094"
label = "The f-polynomials of the type D permutohedra (A145902) are real-rooted"
objects = ["f-polynomials of type D permutohedra (OEIS A145902)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A318408.restrictedEulerian_splits"
module = "RealRooted.Applications.OEIS.A318408"
label = "For $n ≥ 2$, row $n$ of A318408 divided by $x$ is real-rooted"
objects = ["Local h*-polynomials of factoradic simplices (OEIS A318408)"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A262226.isPFPolynomial_polynomial"
module = "RealRooted.Applications.OEIS.A262226"
label = "Every A262226 row is a Pólya frequency polynomial"
objects = ["Row polynomials of OEIS A262226"]
property = "pf"

[[theorems]]
name = "RealRooted.Applications.OEIS.A156654.isPFPolynomial_row"
module = "RealRooted.Applications.OEIS.A156654"
label = "Every A156654 row is a Pólya frequency polynomial"
objects = ["Row polynomials of OEIS A156654"]
property = "pf"

[[theorems]]
name = "RealRooted.Applications.OEIS.A157012.row_roots"
module = "RealRooted.Applications.OEIS.A157012"
label = "Normalized row $n$ of A157012 has $n$ distinct negative roots"
objects = ["Row polynomials of OEIS A157012"]

[[theorems]]
name = "RealRooted.Applications.OEIS.A399576.strictInterl_quotientPolynomial"
module = "RealRooted.Applications.OEIS.A399576"
label = "Consecutive reduced A399576 rows interlace"
objects = ["Ascending-run polynomials without singleton runs (OEIS A399576)"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A394813.polynomial_interlaces"
module = "RealRooted.Applications.OEIS.A394813"
label = "Consecutive A394813 rows interlace"
objects = ["Row polynomials of OEIS A394813"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A304330.polynomial_interlaces"
module = "RealRooted.Applications.OEIS.A304330"
label = "Consecutive A304330 rows interlace"
objects = ["Row polynomials of OEIS A304330"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A304334.interlaces_of_recurrence"
module = "RealRooted.Applications.OEIS.A304334"
label = "Consecutive rows of the A304334 recurrence interlace"
objects = ["Row polynomials of OEIS A304334"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A271697_strictInterl_add_two"
module = "RealRooted.Applications.OEIS.A271697"
label = "Consecutive A271697 rows interlace from row 2 on"
objects = ["Row polynomials of OEIS A271697"]
property = "interlacing"

[[theorems]]
name = "RealRooted.Applications.OEIS.A099759.row_roots"
module = "RealRooted.Applications.OEIS.A099759"
label = "Row $n$ of A099759 has $n$ distinct negative roots"
objects = ["Endpoint-forced Euler rows (OEIS A099759)"]

[[theorems]]
name = "RealRooted.ReflectedEulerRows.interlaces_rows"
module = "RealRooted.Applications.OEIS.ReflectedEulerRows"
label = "For $a, b ≥ 0$ with $ab > 0$, consecutive reflected Euler-bidiagonal rows interlace"
objects = ["Reflected Euler-bidiagonal rows (OEIS A008957, A191935)"]
property = "interlacing"
-->

<!-- realrooted-catalog-content -->
# Eulerian-type OEIS triangles

The rows of these OEIS triangles satisfy Eulerian-type recurrences, built from steps
$f\mapsto(a+bx)f+cx(1-x)f'$ and their relatives. We prove that every row is real-rooted, and
for most of them that consecutive rows interlace.

## Results

We write $P\ll Q$ when $P$ and $Q$ are nonzero and real-rooted and their zeros
[interlace](rr:interlacing).

- [OEIS A066094](https://oeis.org/A066094). P. Bala gives the exponential generating function
  $G(x,z)$ of the type D Eulerian triangle by
  $$\bigl(1-x\,e^{2z(1-x)}\bigr)G=(1-x)e^{z(1-x)}-zx(1-x)e^{2z(1-x)} .$$
  For every power series $G$ with this identity, $n!\,[z^n]G$ is real-rooted for all $n$.
  This is Brenti's conjecture, proved by C. D. Savage and M. Visontai, *The s-Eulerian
  polynomials have only real roots*, Trans. Amer. Math. Soc. 367 (2015). The OEIS rows $0$
  and $1$ are conventions outside the generating function.
- [OEIS A145902](https://oeis.org/A145902). The $f$-vectors of the simplicial complexes dual to
  the type D permutohedra, $\sum_kh_kx^k(1+x)^{n-k}$ with $h_k$ from A066094, are
  real-rooted.
- [OEIS A318408](https://oeis.org/A318408). For $n\ge2$ row $n$ counts the permutations of
  $[n]$ whose lexicographic index is $1$ or $5$ modulo $6$, by descents; it is the local
  $h^*$-polynomial of the factoradic simplex. We define row $m+2$ divided by $x$ by
  $R_0=1$ and $R_{m+1}=mxR_m+x(1-x)R_m'+A_{m+1}$, with Eulerian polynomials $A_m$, and prove
  that it is real-rooted. L. Solus proved this in
  [arXiv:1807.08223](https://arxiv.org/abs/1807.08223). The counting interpretation is not
  formalized.
- [OEIS A262226](https://oeis.org/A262226). Twice row $n$ is $E_n+(1-x)^n$, where $E_n$ is the
  $n$th type B Eulerian polynomial. Every row has nonnegative coefficients and only real,
  nonpositive zeros.
- [OEIS A156654](https://oeis.org/A156654). Let $O_{c,D}f=(c+(D+1-c)x)f+x(1-x)f'$, $R_0=1$ and
  $R_{n+1}=O_{b,2n+1}(O_{n+1,2n}R_n)/(b(n+1))$. Row $n$ is the reversal of $R_n$ at $b=1/2$;
  it has nonnegative coefficients and only real, nonpositive zeros.
- [OEIS A157012](https://oeis.org/A157012). The normalized rows $P_0=1$, $P_1=1+x$ and
  $P_{n+1}=(2+(n+1)x)P_n+x(1-x)P_n'-1$ omit the extra singleton row of the entry. Row $n$ has
  $n$ distinct negative roots.
- [OEIS A399576](https://oeis.org/A399576). Row $n$ counts the permutations of $[n]$ without
  ascending runs of length one by the number of ascending runs. From rank $3$ on, row $n+3$ is
  $x\,Q_n$, and $Q_n\ll Q_{n+1}$.
- [OEIS A394813](https://oeis.org/A394813) and [OEIS A304330](https://oeis.org/A304330).
  Consecutive rows interlace, $P_n\ll P_{n+1}$.
- [OEIS A304334](https://oeis.org/A304334). Every sequence with $P_0=1$, $P_1=x$ and
  $P_{n+2}=x^2P_{n+1}''+(x+4x^2)P_{n+1}'+2xP_{n+1}$ has $P_n\ll P_{n+1}$.
- [OEIS A271697](https://oeis.org/A271697). Row $1$ is zero, and $P_n\ll P_{n+1}$ for
  $n\ge2$.
- [OEIS A099759](https://oeis.org/A099759). The rows $R_0=1$ and
  $R_{n+1}=1+x^{n+1}+2nxR_n+2x(1-x)R_n'$ have $n$ distinct negative roots.
- [OEIS A008957](https://oeis.org/A008957) and [OEIS A191935](https://oeis.org/A191935). The
  rows $R_0=1$ and
  $R_{n+1}=x^3R_n''+(1-2n-a-b)x^2R_n'+R_n+(n+a)(n+b)xR_n$ satisfy $R_n\ll R_{n+1}$ for
  $a,b\ge0$ with $ab>0$. The cases $(a,b)=(1,1)$ and $(1,2)$ are the recurrences of A008957
  and A191935.

## Proof

For A066094 Bala's identity determines the series, and its coefficients are the type D
Eulerian polynomials. For A318408 the identity
$(1-x)^2R_m=(1+x)A_{m+1}-2(m+2)xA_m$ and the interlacing of consecutive Eulerian polynomials
give the result. The A262226 rows are Pascal-perturbed type B Eulerian rows, which are Pólya
frequency for these parameters. For A099759 an induction on moving intervals controls the
interior rows, and the two endpoint coefficients are then restored. The rows of A008957 and
A191935 are reversals of Euler-bidiagonal rows.

## References

The OEIS entries linked above; L. Solus,
[arXiv:1807.08223](https://arxiv.org/abs/1807.08223); C. D. Savage and M. Visontai, Trans.
Amer. Math. Soc. 367 (2015). See also [Eulerian polynomials](rr:eulerian).
<!-- /realrooted-catalog-content -->
-/
