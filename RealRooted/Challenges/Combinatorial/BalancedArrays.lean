module

import RealRooted.BalancedArrays.Defs
import RealRooted.BalancedArrays.Main
import RealRooted.BalancedArrays.UniformCaps

/-!
# Balanced arrays

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "SymCat open problem: real-rootedness of balanced arrays for uniform matroids"
section = "families"
slug = "balanced-arrays"
formalized = "2026-12-23"
tags = ["realrooted-original"]
symcat = ["conjBalancedArrays"]

[[definitions]]
name = "RealRooted.BalancedArrays.Board.poly"
module = "RealRooted.BalancedArrays.Defs"
label = "Weighted balanced-array polynomial $F_a$ of a board"

[[definitions]]
name = "RealRooted.BalancedArrays.balancedArrayCount"
module = "RealRooted.BalancedArrays.UniformCaps"
label = "Number $a_{n,k}^{(r,d)}$ of balanced zero-one arrays"

[[definitions]]
name = "RealRooted.BalancedArrays.balancedArrayPoly"
module = "RealRooted.BalancedArrays.UniformCaps"
label = "Balanced-array polynomial $P_n^{(r,d)}$"

[[theorems]]
objects = ["Weighted balanced arrays"]
property = "interlacing"
name = "RealRooted.BalancedArrays.Board.claims"
module = "RealRooted.BalancedArrays.Main"
label = "Weighted balanced arrays: real roots, column-shift and row-weight interlacing"
headline = true

[[theorems]]
objects = ["Balanced arrays"]
property = "real-rooted"
name = "RealRooted.BalancedArrays.balancedArrayPoly_splits_and_roots_neg"
module = "RealRooted.BalancedArrays.UniformCaps"
label = "Every $P_n^{(r,d)}$ is real-rooted with negative roots"

[[theorems]]
objects = ["Balanced arrays"]
property = "interlacing"
name = "RealRooted.BalancedArrays.strictInterl_balancedArrayPoly_succ"
module = "RealRooted.BalancedArrays.UniformCaps"
label = "Consecutive balanced-array polynomials interlace: $P_n \\preceq P_{n+1}$"

[[theorems]]
name = "RealRooted.BalancedArrays.natDegree_balancedArrayPoly"
module = "RealRooted.BalancedArrays.UniformCaps"
label = "The degree of $P_n^{(r,d)}$ is $\\lfloor nr/d\\rfloor$ for $r\\le d$"
-->

<!-- realrooted-catalog-content -->
# Balanced arrays

Zero-one arrays with equal column sums and bounded row sums give real-rooted polynomials. This
settles the SymCat open problem on balanced arrays for uniform matroids. It follows from a
weighted theorem for arbitrary boards, proved by induction on the number of cells.

## Results

Fix $d\ge1$ and $r,n\ge0$. Let $a_{n,k}^{(r,d)}$ count the $n\times d$ zero-one arrays whose
column sums all equal $k$ and whose row sums are at most $r$, and let
$$
P_n^{(r,d)}(q)=\sum_{k\ge0}a_{n,k}^{(r,d)}q^k
=\sum_{k\ge0}[x_1^k\dotsm x_d^k]\,\bigl(e_0+e_1+\dotsb+e_r\bigr)^n\,q^k .
$$
For example, $P_4^{(2,4)}=1+204q+90q^2$.

**Theorem (weighted balanced arrays).** Let a board have a finite set of allowed cells
$(h,i)$, positive cell weights and, for every row $h$, positive log-concave weights $v_h(s)$
indexed by the number $s$ of chosen cells of the row. For offsets $a$, let $F_a(q)$ be the sum of
the weights of the sets $A$ of allowed cells with $|A\cap\text{column } i|+a_i=k$ for all $i$,
times $q^k$. Then every nonzero $F_a$ is real-rooted, $F_a\preceq F_{a+e_i}$ whenever both are
nonzero, and $F_a[v]\preceq F_a[w]$ when the weights of one row are replaced by positive
log-concave $w$ with $w/v$ nondecreasing.

**Corollary (uniform caps).** For all $n,r\ge0$ and $d\ge1$, $P_n^{(r,d)}$ is real-rooted and
all its roots are negative, and $P_n^{(r,d)}\preceq P_{n+1}^{(r,d)}$. Its constant term is $1$,
and for $r\le d$ its degree is $\lfloor nr/d\rfloor$.

## Proof

The three claims of the weighted theorem are proved together by induction on the number of
cells. Deleting a row expands $F_a$ by the cells chosen in that row; real-rootedness and the
row-weight comparison follow by a sign count of roots at a fixed point and limits of positive
log-concave weights. Deleting a cell of the shifted column, together with the identity
$qF_a'-a_iF_a=\sum_e c_eF_{a,e}$ over the cells $e$ of column $i$, gives the column shift.

For uniform caps take the full board on $n+1$ rows with unit cell weights, row weights
$\varepsilon^{\max(0,s-r)}$ and, in the last row, $\varepsilon^{s+\max(0,s-r)}$. As
$\varepsilon\to0^+$ the two polynomials converge coefficientwise to $P_n$ (last row empty) and
$P_{n+1}$. Real-rootedness and interlacing are closed under such limits in bounded degree,
because the degrees differ by $0$ or $1$. For the degree, write the labels $0,\dots,nr-1$ in
blocks of $r$ into the rows and cyclically into the columns, and then delete surplus ones.

## References

The open problem is listed on
[SymCat](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays)
and recorded in RealRooted issue
[#2005](https://github.com/PerAlexandersson/RealRooted/issues/2005). The weighted theorem and
its proof are in issue [#2966](https://github.com/PerAlexandersson/RealRooted/issues/2966).
<!-- /realrooted-catalog-content -->
-/
