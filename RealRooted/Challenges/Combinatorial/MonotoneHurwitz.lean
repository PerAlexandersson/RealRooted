module

import RealRooted.CombinatorialExamples.MonotoneHurwitz

/-!
# Genus-zero two-point deformed monotone Hurwitz numbers

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "Coulter–Do–Moskovsky (2023), Conjectures 3.13 and 3.14, case $(g,n)=(0,2)$"
section = "theorems"
slug = "monotone-hurwitz-0-2"
formalized = "2026-12-13"
references = [
  "CoulterDoMoskovsky2023x",
  "Abdelli2026MonotoneHurwitz",
]
authors = ["Abdelli"]
years = [2026]
symcat = ["conjMonotoneHurwitz"]

[[definitions]]
name = "RealRooted.MonotoneHurwitz.monotoneHurwitzPolynomial"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "The closed form of $H^t_{0,2}(\\mu_1,\\mu_2)$"

[[definitions]]
name = "RealRooted.MonotoneHurwitz.legendreQuotient"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "The Legendre quotient $U_{a,b}=(P_{a+1}P_{b+1}-P_aP_b)/(x^2-1)$"

[[theorems]]
objects = ["Genus-zero two-point deformed monotone Hurwitz numbers"]
property = "real-rooted"
name = "RealRooted.MonotoneHurwitz.monotoneHurwitzReduced_isRealRootedIn"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "Abdelli: $H^t_{0,2}(\\mu_1,\\mu_2)/t$ has only negative zeros"
headline = true

[[theorems]]
objects = ["Genus-zero two-point deformed monotone Hurwitz numbers"]
property = "interlacing"
name = "RealRooted.MonotoneHurwitz.monotoneHurwitzReduced_strictInterl_succ_left"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "Abdelli: the nonzero zeros for $\\mu_1$ and $\\mu_1+1$ strictly interlace"
headline = true

[[theorems]]
name = "RealRooted.MonotoneHurwitz.monotoneHurwitzReduced_strictInterl_succ_right"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "The nonzero zeros for $\\mu_2$ and $\\mu_2+1$ strictly interlace"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.monotoneHurwitzReduced_hasSimpleRoots"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "The zeros of $H^t_{0,2}(\\mu_1,\\mu_2)/t$ are simple"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.monotoneHurwitz_eq_X_mul_reduced"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "$H^t_{0,2}(\\mu_1,\\mu_2)$ is $t$ times the reduced polynomial"

[[theorems]]
name = "RealRooted.MonotoneHurwitz.legendreQuotient_strictInterl_succ"
module = "RealRooted.CombinatorialExamples.MonotoneHurwitz"
label = "$U_{a,b}$ and $U_{a+1,b}$ strictly interlace"

[[theorems]]
name = "RealRooted.legendreReal_turan_pos"
module = "RealRooted.Legendre.Unshifted"
label = "Turán's inequality $P_{n+1}^2-P_{n+2}P_n>0$ on $(-1,1)$"
-->

<!-- realrooted-catalog-content -->
# Genus-zero two-point deformed monotone Hurwitz numbers

Coulter, Do and Moskovsky introduced deformed monotone Hurwitz numbers $H^t_{g,n}(\mu)$, which
count monotone transposition factorizations $(a_1\,b_1)\cdots(a_r\,b_r)$ with weight
$t^{|\{b_1,\dots,b_r\}|}$. They
conjectured that $H^t_{g,n}(\mu)$ has only real zeros and that the zeros interlace strictly when
one part $\mu_i$ increases [@CoulterDoMoskovsky2023x, Conj. 3.13, 3.14]. For $(g,n)=(0,2)$,
Abdelli derived the closed form
$$
2(\mu_1+\mu_2)\,H^t_{0,2}(\mu_1,\mu_2)=B_{\mu_1}B_{\mu_2}-(1-t)^2B_{\mu_1-1}B_{\mu_2-1},
\qquad B_m(t)=\sum_{j}\binom{m}{j}^2t^j,
$$
from the spectral curve of the topological recursion [@Abdelli2026MonotoneHurwitz, Prop. 2.1].

## Results

**Theorem (Abdelli).** For all $\mu_1,\mu_2\ge1$, $H^t_{0,2}(\mu_1,\mu_2)=t\,K_{\mu_1,\mu_2}(t)$
where $K_{\mu_1,\mu_2}$ has degree $\mu_1+\mu_2-2$ and only simple negative zeros. The zeros of
$K_{\mu_1,\mu_2}$ and $K_{\mu_1+1,\mu_2}$ strictly interlace, and so do those of
$K_{\mu_1,\mu_2}$ and $K_{\mu_1,\mu_2+1}$ [@Abdelli2026MonotoneHurwitz, Thm. 1.1].

The polynomials are defined here by the closed form above; its derivation from the
combinatorial definition is not formalized.

## Proof

With $P_n$ the Legendre polynomials, $B_n(t)=(1-t)^nP_n\bigl(\frac{1+t}{1-t}\bigr)$, so
$K_{a+1,b+1}$ is a positive multiple of $(1-t)^{a+b}U_{a,b}\bigl(\frac{1+t}{1-t}\bigr)$ with
$U_{a,b}=(P_{a+1}P_{b+1}-P_aP_b)/(x^2-1)$. At every zero of $U_{a,b}$ in $(-1,1)$ the values of
$U_{a+1,b}$ and $U_{a,b}'$ have opposite signs, by positivity of the Christoffel–Darboux
Wronskian and Turán's inequality. A criterion of Ma and Wang then gives strict interlacing of
$U_{a,b}$ and $U_{a+1,b}$, and induction places all zeros in $(-1,1)$. The Möbius map
$t\mapsto\frac{1+t}{1-t}$ sends $(-\infty,0)$ increasingly onto $(-1,1)$ and transports the
zeros and their interlacing.

Ported from Abdelli's formalization (MIT licence), with the Legendre polynomials taken from
Mathlib's shifted Legendre polynomials and standard interlacing criteria in place of explicit
root witnesses.

## References

[@Abdelli2026MonotoneHurwitz, Thm. 1.1]; [@CoulterDoMoskovsky2023x, Conj. 3.13, 3.14].
<!-- /realrooted-catalog-content -->
-/
