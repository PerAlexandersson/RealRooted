module

import RealRooted.MonotoneHurwitz.GenusThree

/-!
# One-point deformed monotone Hurwitz numbers in genus two and three

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "Coulter–Do–Moskovsky (2023), Conjectures 3.13 and 3.14, $(g,n)=(2,1),(3,1)$"
section = "theorems"
slug = "monotone-hurwitz-one-point-genus-2-3"
formalized = "2026-12-17"
references = [
  "CoulterDoMoskovsky2023x",
  "Abdelli2026MonotoneHurwitzGenusTwo",
  "Abdelli2026MonotoneHurwitzGeneralGenus",
]
authors = ["Abdelli"]
years = [2026]
symcat = ["conjMonotoneHurwitz"]

[[definitions]]
name = "RealRooted.MonotoneHurwitz.onePointHurwitz"
module = "RealRooted.MonotoneHurwitz.OnePoint"
label = "$H^t_{g,1}(d)$ from the recursion of Coulter–Do–Moskovsky"

[[definitions]]
name = "RealRooted.MonotoneHurwitz.onePointTransformed"
module = "RealRooted.MonotoneHurwitz.OnePoint"
label = "Abdelli's transformed polynomials $J_{g,n}(x)$"

[[theorems]]
objects = ["Genus-two one-point deformed monotone Hurwitz numbers"]
property = "real-rooted"
name = "RealRooted.MonotoneHurwitz.onePointHurwitz_two_isRealRootedIn"
module = "RealRooted.MonotoneHurwitz.GenusTwo"
label = "Abdelli: $H^t_{2,1}(d)$ has only nonpositive zeros"

[[theorems]]
objects = ["Genus-two one-point deformed monotone Hurwitz numbers"]
property = "interlacing"
name = "RealRooted.MonotoneHurwitz.onePointHurwitzReduced_two_strictInterl_succ"
module = "RealRooted.MonotoneHurwitz.GenusTwo"
label = "Abdelli: the nonzero zeros of $H^t_{2,1}(d)$ and $H^t_{2,1}(d+1)$ strictly interlace"
headline = true

[[theorems]]
objects = ["Genus-three one-point deformed monotone Hurwitz numbers"]
property = "real-rooted"
name = "RealRooted.MonotoneHurwitz.onePointHurwitz_three_isRealRootedIn"
module = "RealRooted.MonotoneHurwitz.GenusThree"
label = "Abdelli: $H^t_{3,1}(d)$ has only nonpositive zeros"

[[theorems]]
objects = ["Genus-three one-point deformed monotone Hurwitz numbers"]
property = "interlacing"
name = "RealRooted.MonotoneHurwitz.onePointHurwitzReduced_three_strictInterl_succ"
module = "RealRooted.MonotoneHurwitz.GenusThree"
label = "Abdelli: the nonzero zeros of $H^t_{3,1}(d)$ and $H^t_{3,1}(d+1)$ strictly interlace"
headline = true

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointHurwitzReduced_two_hasSimpleRoots"
module = "RealRooted.MonotoneHurwitz.GenusTwo"
label = "The zeros of $H^t_{2,1}(d)/t$ are simple"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointHurwitzReduced_three_hasSimpleRoots"
module = "RealRooted.MonotoneHurwitz.GenusThree"
label = "The zeros of $H^t_{3,1}(d)/t$ are simple"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointHurwitzReduced_two_strictInterl_one_succ"
module = "RealRooted.MonotoneHurwitz.GenusTwo"
label = "Cross genus: the nonzero zeros of $H^t_{2,1}(d)$ and $H^t_{1,1}(d+1)$ interlace"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointHurwitzReduced_three_strictInterl_two_succ"
module = "RealRooted.MonotoneHurwitz.GenusThree"
label = "Cross genus: the nonzero zeros of $H^t_{3,1}(d)$ and $H^t_{2,1}(d+1)$ interlace"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointHurwitz_add_two"
module = "RealRooted.MonotoneHurwitz.OnePoint"
label = "Möbius correspondence between $H^t_{g,1}(n+2)$ and $J_{g,n}$"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointTransformed_strictInterl_succ_of_cross"
module = "RealRooted.MonotoneHurwitz.OnePoint"
label = "$J_{g+1,m}\\ll J_{g,m+1}$ for all $m$ implies $J_{g+1,m}\\ll J_{g+1,m+1}$"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.crossGenusWronskian_succ"
module = "RealRooted.MonotoneHurwitz.OnePoint"
label = "Weighted discrete cross-genus Wronskian identity"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointTransformed_two_eq"
module = "RealRooted.MonotoneHurwitz.ClosedForms"
label = "$180J_{2,n}=(5n^2+27n+40)P_{n+3}'''-4P_{n+4}^{(4)}$"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointTransformed_three_eq"
module = "RealRooted.MonotoneHurwitz.ClosedForms"
label = "Closed form of $J_{3,n}$ in derivatives of Legendre polynomials"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointTransformed_one_root_bound"
module = "RealRooted.MonotoneHurwitz.GenusTwo"
label = "Zeros $r$ of $P_{m+3}''$ satisfy $24r^2<(5m^2+23m+12)(1-r^2)$"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.onePointTransformed_three_master_identity"
module = "RealRooted.MonotoneHurwitz.GenusThree"
label = "Genus-three master identity with a positive biquadratic multiplier"
-->

<!-- realrooted-catalog-content -->
# One-point deformed monotone Hurwitz numbers in genus two and three

Coulter, Do and Moskovsky introduced deformed monotone Hurwitz numbers $H^t_{g,n}(\mu)$, which
count monotone transposition factorizations with weight $t^{|\{b_1,\dots,b_r\}|}$. They
conjectured that these polynomials have only real zeros and that the zeros interlace strictly
when one part increases [@CoulterDoMoskovsky2023x, Conj. 3.13, 3.14]. In the one-point case
their Theorem 3.12 gives the recursion, for $d\ge3$,
$$
d^2H_g(d)=(d-1)(2d-3)(t+1)H_g(d-1)-(d-2)(d-3)(t-1)^2H_g(d-2)+[g\ge1]\,d^2(d-1)^2H_{g-1}(d),
$$
with $H_0(1)=1$, $H_g(1)=0$ for $g\ge1$ and $H_g(2)=t/2$, where $H_g(d)=H^t_{g,1}(d)$.

## Results

**Theorem (Abdelli).** For $g\in\{2,3\}$ and every $d\ge2$, $H^t_{g,1}(d)=t\,K_{g,d}(t)$ where
$K_{g,d}$ has degree $d-2$ and only simple negative zeros. The zeros of $K_{g,d}$ and
$K_{g,d+1}$ strictly interlace, and so do those of $K_{g,d}$ and $K_{g-1,d+1}$
[@Abdelli2026MonotoneHurwitzGenusTwo, Thm. 1.1]; [@Abdelli2026MonotoneHurwitzGeneralGenus,
Thm. 1.5].

The polynomials are defined here by the recursion above; its derivation from the combinatorial
definition through topological recursion is not formalized.

## Proof

The substitution $x=\frac{t+1}{t-1}$ gives
$H^t_{g,1}(n+2)=\frac{t}{n+2}(t-1)^nJ_{g,n}(x)$, where $J_{g,n}$ has degree $n$ and satisfies a
three-term recursion in $n$ with a source term from genus $g-1$
[@Abdelli2026MonotoneHurwitzGeneralGenus, Lem. 2.1]. For every genus, cross-genus interlacing
$J_{g,m}\ll J_{g-1,m+1}$ for all $m$ implies $J_{g,m}\ll J_{g,m+1}$ for all $m$
[@Abdelli2026MonotoneHurwitzGeneralGenus, Thm. 3.1]; we prove this with the Ma–Wang sign
criterion. For $g\le3$, $J_{g,n}$ is an explicit combination of derivatives of the Legendre
polynomial $P_{n+g}$ [@Abdelli2026MonotoneHurwitzGeneralGenus, Thm. 2.2].

For $g=2$, the closed form and the Legendre differential equation give, at each zero $r$ of
$P_{m+3}''$,
$540(1-r^2)J_{2,m}(r)J_{1,m+1}'(r)=\bigl((5m^2+23m+12)(1-r^2)-24r^2\bigr)P_{m+3}'''(r)^2$, and a
chain-sequence argument shows that the bracket is positive
[@Abdelli2026MonotoneHurwitzGenusTwo, Lem. 3.1]. For $g=3$, first
$P^{(4)}_{n+4}\ll J_{2,n+1}$, and then an exact identity
$22680(n+5)(5n+8)(1-x^2)^2J_{3,n}+x\,q_n(x)J_{2,n+1}=Q_n(x)P^{(4)}_{n+4}$ with a biquadratic
$Q_n>0$ transfers the signs [@Abdelli2026MonotoneHurwitzGeneralGenus, Prop. 5.2, Thm. 5.3].
The Möbius map transports the zeros from $(-1,1)$ to $(-\infty,0)$.

Ported from Abdelli's formalization (MIT licence), with RealRooted's interlacing predicates and
Ma–Wang criteria in place of sorted root witnesses. The weighted discrete Wronskian identity
[@Abdelli2026MonotoneHurwitzGeneralGenus, Thm. 3.4] is also formalized; the obstruction results
and the generating function of that paper are not.

## References

[@Abdelli2026MonotoneHurwitzGenusTwo, Thm. 1.1, Lem. 3.1];
[@Abdelli2026MonotoneHurwitzGeneralGenus, Thm. 1.5, 3.1, 3.4, 5.3];
[@CoulterDoMoskovsky2023x, Conj. 3.13, 3.14].
<!-- /realrooted-catalog-content -->
-/
