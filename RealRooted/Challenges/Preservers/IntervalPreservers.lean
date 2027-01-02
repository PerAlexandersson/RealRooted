module

public import RealRooted.IntervalPreservers.ProperSegmentReal
public import RealRooted.IntervalPreservers.RayReal

/-!
# Linear maps preserving zeros in an interval or a half-line

<!-- realrooted-catalog
version = 1
kind = "original"
section = "theorems"
slug = "interval-preservers"
formalized = "2026-12-28"
tags = ["realrooted-original"]
authors = ["Alexandersson", "Brändén", "Shapiro"]

[[definitions]]
name = "RealRooted.IntervalPreservers.Admissible"
module = "RealRooted.IntervalPreservers.RankOne"
label = "A complex polynomial is zero or has all its zeros in the real set $J$"

[[definitions]]
name = "RealRooted.IntervalPreservers.PreservesExactDegree"
module = "RealRooted.IntervalPreservers.Main"
label = "Monic degree-$n$ inputs with zeros in $[0, 1]$ map to $J$-admissible outputs"

[[definitions]]
name = "RealRooted.IntervalPreservers.PassesTests"
module = "RealRooted.IntervalPreservers.Tests"
label = "The tests $X^i (X-1)^j (X-t)^m$, $i + j + m = n$, $t ∈ [0, 1]$, map into $J$"

[[definitions]]
name = "RealRooted.IntervalPreservers.extend"
module = "RealRooted.IntervalPreservers.Tests"
label = "A map on polynomials of degree at most $n$, extended by coefficient truncation"

[[definitions]]
name = "RealRooted.IntervalPreservers.RayTests"
module = "RealRooted.IntervalPreservers.RayTheorem"
label = "The half-line tests $X^k (X+t)^m$, $k + m ≤ N$, $t ≥ 0$"

[[definitions]]
name = "RealRooted.MapsRealRootedIn"
module = "RealRooted.RootLocation.Basic"
label = "A real linear map sends $I$-rooted inputs of degree ≤ $n$ to zero or $J$-rooted ones"

[[theorems]]
name = "RealRooted.IntervalPreservers.complex_theorem_1_1_proper"
module = "RealRooted.IntervalPreservers.ProperTargetTheorem"
label = "Zeros in $[0, 1]$ go to $J ≠ ℝ$ in degree $n$ iff the tests do"
headline = true

[[theorems]]
name = "RealRooted.IntervalPreservers.complex_ray_iff_tests_proper"
module = "RealRooted.IntervalPreservers.RayTheorem"
label = "Zeros in $(-∞, 0]$ go to $J ≠ ℝ$ in degree ≤ $N$ iff the half-line tests do"

[[theorems]]
name = "RealRooted.IntervalPreservers.mapsRealRootedIn_segment_iff_tests_proper"
module = "RealRooted.IntervalPreservers.ProperSegmentReal"
label = "Real linear maps from $[a, b]$-rooted to $J$-rooted polynomials of degree at most $N$"

[[theorems]]
name = "RealRooted.IntervalPreservers.real_segment_all_iff_tests_proper"
module = "RealRooted.IntervalPreservers.ProperSegmentReal"
label = "Real linear maps from $[a, b]$-rooted to $J$-rooted polynomials in all degrees"

[[theorems]]
name = "RealRooted.IntervalPreservers.mapsRealRootedIn_ray_iff_tests_proper"
module = "RealRooted.IntervalPreservers.RayReal"
label = "Real linear maps from $(-∞, 0]$-rooted to $J$-rooted polynomials of degree at most $N$"
-->

<!-- realrooted-catalog-content -->
# Linear maps preserving zeros in an interval or a half-line

A linear map on polynomials sends every polynomial with all zeros in $[0,1]$ to a polynomial
with all zeros in a real set $J\ne\mathbb R$ exactly when it does so on an explicit
one-parameter family of test polynomials. The same holds for a half-line in place of $[0,1]$.
This answers a question of Alexandersson, Brändén and Shapiro.

## Results

For a set $J\subseteq\mathbb R$, a complex polynomial is *$J$-admissible* if it is zero or all
its complex zeros lie in $J$. We assume throughout that $J\ne\mathbb R$; otherwise $J$ is
arbitrary, possibly empty, unbounded, not closed or disconnected. No reality, rank or degree
condition is imposed on the linear maps.

**Theorem (interval).** Let $T$ be a $\mathbb C$-linear map from the polynomials of degree at
most $n$ to $\mathbb C[x]$. Then $T$ maps every monic polynomial of degree $n$ with all zeros in
$[0,1]$ to a $J$-admissible polynomial if and only if $T$ maps each test polynomial
$$
x^i(x-1)^j(x-t)^m,\qquad i+j+m=n,\quad t\in[0,1],
$$
to a $J$-admissible polynomial. For a $\mathbb C$-linear map $T$ on $\mathbb C[x]$, $T$ maps
every $[0,1]$-admissible polynomial to a $J$-admissible one if and only if this holds for the
test polynomials of all degrees.

**Theorem (half-line).** Let $T$ be a $\mathbb C$-linear map on $\mathbb C[x]$ and $N\ge0$.
Then $T$ maps every $(-\infty,0]$-admissible polynomial of degree at most $N$ to a
$J$-admissible polynomial if and only if it does so for the polynomials $x^k(x+t)^m$ with
$k+m\le N$ and $t\ge0$.

For real maps the theorems take the following form, with an arbitrary interval as source. A
real polynomial is *$I$-rooted* if it is nonzero and all its zeros are real and lie in $I$.

**Corollary.** Let $a<b$, $N\ge0$ and let $T$ be an $\mathbb R$-linear map on $\mathbb R[x]$.
Then $T$ sends every $[a,b]$-rooted polynomial of degree at most $N$ to zero or to a $J$-rooted
polynomial if and only if this holds for
$(x-a)^i(x-b)^j(x-t)^m$ with $i+j+m\le N$ and $t\in[a,b]$. The same holds in all degrees at
once, and for the source $(-\infty,0]$ with the tests $x^k(x+t)^m$, $k+m\le N$, $t\ge0$.

## Proof

Choose a point $a\notin J$ and let $D$ bound the output degrees. The output transformation
$f\mapsto y^Df(a+1/y)$ moves $a$ to infinity and gives an operator whose test outputs are zero
or of exact degree $D$, and for such operators the tests suffice for any real target. That step
treats maps of rank at most one through the endpoint columns $x^{n-j}(x-1)^j$ and normalizes
the others to real operators. The half-line case reduces to the interval by a
compactification of the inputs.

## References

P. Alexandersson, P. Brändén and B. Shapiro, Rev. Mat. Iberoam.,
[doi:10.4171/RMI/1563](https://doi.org/10.4171/RMI/1563), Problem 1.1. See also
[operator preservers](rr:operator-preservers).
<!-- /realrooted-catalog-content -->
-/
