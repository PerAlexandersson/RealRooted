module

import RealRooted.Applications.PeakPolynomials.PeakInduction

/-!
# Peak polynomials on Ferrers boards

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "peak-polynomials"
formalized = "2026-07-01"
tags = ["coauthored-paper"]
references = ["AlexanderssonJalQuemener2025x"]
authors = ["Alexandersson", "Jal", "Quemener"]
years = [2025]

[[definitions]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "Two families of refined peak polynomials indexed by $0 ≤ k < m$"

[[definitions]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.A"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "$A_k = D_k + U_k$"

[[definitions]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.W"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "$W_k = x D_k + U_k$"

[[definitions]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.P"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "The total peak polynomial"

[[definitions]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.Conditions"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "Six interlacing conditions for the refined polynomials"

[[definitions]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.IsReachable"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "Families obtained by recursion from $(D_0,U_0)=(0,1)$"

[[theorems]]
objects = ["Peak polynomials of Ferrers boards"]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.IsReachable.isRealRooted_P"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "The total peak polynomial of every family obtained by recursion is real-rooted"
headline = true

[[theorems]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.Conditions.next"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "The six interlacing conditions are preserved by recursion along a monotone map"

[[theorems]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.Conditions.nextBoundary"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "The six interlacing conditions are preserved by extension to width $m+1$"

[[theorems]]
name = "RealRooted.Applications.PeakPolynomials.PeakFamily.conditions_base"
module = "RealRooted.Applications.PeakPolynomials.PeakInduction"
label = "The initial family $(D_0,U_0)=(0,1)$ satisfies the six interlacing conditions"
-->

<!-- realrooted-catalog-content -->
# Peak polynomials on Ferrers boards

The refined peak polynomials of a Ferrers board satisfy a recursion that preserves six
interlacing conditions, so the peak polynomial of every Ferrers board is real-rooted.

## Results

We use the [interlacing convention allowing zero polynomials](rr:about).
Consider two families of polynomials $D_k$ and $U_k$, $0\le k<m$, with nonnegative coefficients.
Put
$$
A_k = D_k + U_k, \qquad W_k = x D_k + U_k, \qquad
S_k = \sum_{j < k} A_j, \qquad T_k = \sum_{j \ge k} W_j,
$$
and let $P=\sum_k A_k$ be the total peak polynomial. We consider the following six interlacing
conditions:

- (a) $D_j \ll U_l$ for all $j, l$;
- (b) $U_j \ll U_l$ for $j \le l$;
- (c) $A_j \ll W_l$ for all $j, l$;
- (d) $D_j \ll D_{j'}$ for $j' < j$;
- (e) $A_j \ll A_{j'}$ for $j' < j$;
- (f) $W_j \ll W_l$ for $j \le l$.

We use two recursion steps. For a map
$\iota\colon\{0,\dots,m'-1\}\to\{0,\dots,m-1\}$, we form a family of width $m'$ by
$D^+_k=S_{\iota(k)}$ and $U^+_k=T_{\iota(k)}$. We also form a family of width $m+1$ by
$D^+_k=S_k$ and $U^+_k=T_k$ for $k<m$, with $D^+_m=P$, $U^+_m=0$.
We start with width $1$, $D_0=0$ and $U_0=1$, and apply these steps finitely many times, using
monotone maps $\iota$ in the first step. By Alexandersson, Jal and Quemener, the refined peak
polynomials of a Ferrers board arise in this way.

**Theorem.** Let a family satisfy the six interlacing conditions. If some $A_k$ is nonzero, then $P$
is nonzero and real-rooted.

**Proposition (recursion).** The initial family satisfies the six interlacing conditions.
The second recursion step preserves them, and the first preserves them when $\iota$ is
monotone. Hence every family obtained by this recursion satisfies the six conditions.

## Proof

If $h\ll f$ have nonnegative coefficients, $f$ is real-rooted and $h(0)\le f(0)$, then
$f\ll f+(x-1)h$. For the first recursion step, the differences
$W^+_l-A^+_k$, $A^+_{k'}-A^+_k$ and $W^+_l-W^+_k$ are $(x-1)H$ with $H$ having nonnegative
coefficients, so this lemma reduces conditions (c), (e) and (f) to interlacings of such $H$.
Finally $P\ll W_k$ for every
$k$, and $W_k\ne0$ when $A_k\ne0$.

## References

[@AlexanderssonJalQuemener2025x]. See also [peaks of permutations](sf:permutationPeak) on
symmetricfunctions.com.
<!-- /realrooted-catalog-content -->
-/
