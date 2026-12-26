module

import RealRooted.DescentHit.Defs
import RealRooted.DescentHit.Main

/-!
# Graphical descent q-hit polynomials

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "Li–Zheng (2026), Conjecture 5.1(ii)"
section = "families"
slug = "descent-hit-interlacing"
formalized = "2026-12-26"
authors = ["Li", "Zheng"]
years = [2026]

[[definitions]]
name = "RealRooted.DescentHit.numerator"
module = "RealRooted.DescentHit.Defs"
label = "Numerator $P_D=(t;q)_{N+1}\\sum_m t^m\\prod_{a\\in D}[m+a]_q$ of a shift list"

[[definitions]]
name = "RealRooted.DescentHit.shifts"
module = "RealRooted.DescentHit.Defs"
label = "Shifts $a_i=i-|S\\cap[1,i]|$"

[[definitions]]
name = "RealRooted.DescentHit.descentNumerator"
module = "RealRooted.DescentHit.Defs"
label = "Graphical descent $q$-hit numerator $A_S(t,q)$"

[[theorems]]
objects = ["Graphical descent q-hit polynomials"]
property = "interlacing"
name = "RealRooted.DescentHit.strictInterl_descentNumerator_insert"
module = "RealRooted.DescentHit.Main"
label = "$A_S$ interlaces $A_{S\\cup\\{r\\}}$ with no common root, for every $q>0$"
headline = true

[[theorems]]
name = "RealRooted.DescentHit.isNegativeSimple_descentNumerator"
module = "RealRooted.DescentHit.Main"
label = "$A_S$ has simple negative roots for every $q>0$"

[[theorems]]
name = "RealRooted.DescentHit.natDegree_descentNumerator"
module = "RealRooted.DescentHit.Main"
label = "$\\deg A_S=|S|$"

[[theorems]]
name = "RealRooted.DescentHit.coe_descentNumerator"
module = "RealRooted.DescentHit.Main"
label = "$A_S/(t;q)_{n+1}=\\sum_m t^m\\prod_i[m+a_i]_q$ exactly"
-->

<!-- realrooted-catalog-content -->
# Graphical descent q-hit polynomials

For $S\subseteq\{2,\ldots,n\}$ put $a_i=i-|S\cap[1,i]|$ and define $A_S(t,q)$ by
$$
\frac{A_S(t,q)}{(t;q)_{n+1}}=\sum_{m\ge0}t^m\prod_{i=1}^n[m+a_i]_q .
$$
Li and Zheng showed that $A_S$ is real-rooted and conjectured that adding an element $r$ to $S$
produces an interlacing pair.

## Results

**Theorem (Conjecture 5.1(ii) of Li–Zheng).** Let $q>0$, $S\subseteq\{2,\ldots,n\}$ and
$r\in\{2,\ldots,n\}\setminus S$. Then $A_S$ and $A_{S\cup\{r\}}$ have simple negative roots,
$\deg A_S=|S|$, and $A_S$ interlaces $A_{S\cup\{r\}}$ with no common root.

## Proof

For a list $D$ of $N$ shifts let $P_D=(t;q)_{N+1}\sum_m t^m\prod_{a\in D}[m+a]_q$. Inserting a
shift $h$ acts by
$$
P_{D\cup h}=\frac{q^h(1-t)P_D(qt)-(1-q^{N}t)P_D(t)}{q-1}
$$
(with a derivative form at $q=1$). If the distinct shifts are $1,\ldots,M$ then, inserting
shifts one at a time, $P_D$ keeps simple negative roots, and for $q>1$ consecutive root
magnitudes are separated by the factor $q$; the sign of $P_{D\cup h}$ at the roots of $P_D$ and
of $P_D(qt)$ gives interlacing at every step. Lowering one shift by one moves every negative
root to the left in the counting sense. Passing from $A_S$ to $A_{S\cup\{r\}}$ lowers the shifts
from position $r$ on, and lowering all remaining shifts reaches $tA_S$; the two root-count
inequalities give the interlacing. The case $q<1$ follows from the symmetry $q\leftrightarrow
q^{-1}$, which rescales $t$ by a common factor.

## References

Li and Zheng, [arXiv:2612.10295](https://arxiv.org/abs/2612.10295), Theorem 4.5 and
Conjecture 5.1(ii). The proof follows the argument recorded in RealRooted issue #2969.
<!-- /realrooted-catalog-content -->
-/
