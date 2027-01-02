module

public import RealRooted.TuranHurwitz.Laguerre.Corollaries
public import RealRooted.TuranHurwitz.TableFamilies

/-!
# Weak Hurwitz stability of extended Turán expressions

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "turan-hurwitz-stability"
formalized = "2026-11-20"
authors = ["Wenle Shi"]
years = [2026]
symcat = ["shiTuranHurwitz", "extendedTuranExpression"]

[[definitions]]
name = "RealRooted.TuranHurwitz.turan"
module = "RealRooted.TuranHurwitz.Recurrence"
label = "The extended Turán expression $T_{m,n}(P)$"

[[definitions]]
name = "RealRooted.TuranHurwitz.family"
module = "RealRooted.TuranHurwitz.Recurrence"
label = "The sequence of the first-order differential recurrence in Theorem 1.1(i)"

[[definitions]]
name = "RealRooted.TuranHurwitz.Parameters.Admissible"
module = "RealRooted.TuranHurwitz.Recurrence"
label = "The parameter conditions of Theorem 1.1(i)"

[[definitions]]
name = "RealRooted.TuranHurwitz.laguerreFamily"
module = "RealRooted.TuranHurwitz.Laguerre.Recurrence"
label = "The normalized recurrence of Theorem 1.1(ii)"

[[definitions]]
name = "RealRooted.TuranHurwitz.LaguerreParameters.Admissible"
module = "RealRooted.TuranHurwitz.Laguerre.Recurrence"
label = "The parameter conditions of Theorem 1.1(ii)"

[[theorems]]
name = "RealRooted.TuranHurwitz.family_turan_stable"
module = "RealRooted.TuranHurwitz.FamilyStability"
label = "Shi: admissible Turán expressions are nonzero with no zero in $\\operatorname{Re} z > -λ$"
headline = true

[[theorems]]
name = "RealRooted.TuranHurwitz.laguerreFamily_turan_stable"
module = "RealRooted.TuranHurwitz.Laguerre.Stability"
label = "Shi: the same conclusion for the normalized Laguerre-type recurrence"

[[theorems]]
name = "RealRooted.TuranHurwitz.bell_turan_stable"
module = "RealRooted.TuranHurwitz.TableFamilies"
label = "Bell recurrence: Turán expressions have no zero with $\\operatorname{Re} z > 0$"

[[theorems]]
name = "RealRooted.TuranHurwitz.eulerian_turan_stable"
module = "RealRooted.TuranHurwitz.TableFamilies"
label = "Eulerian recurrence: Turán expressions have no zero with $\\operatorname{Re} z > 0$"

[[theorems]]
name = "RealRooted.TuranHurwitz.reflectedLaguerre_turan_stable"
module = "RealRooted.TuranHurwitz.Laguerre.Corollaries"
label = "The extended Turán expressions of the reflected Laguerre recurrence are stable"

[[theorems]]
name = "RealRooted.TuranHurwitz.reflectedOrdinaryLaguerre_turan_stable"
module = "RealRooted.TuranHurwitz.Laguerre.Corollaries"
label = "Chasse–Grabarek–Visontai Conjecture 4.4, in recurrence form"
-->

<!-- realrooted-catalog-content -->
# Weak Hurwitz stability of extended Turán expressions

Shi proved that the extended Turán expressions of a polynomial sequence given by a first-order
differential recurrence have no zeros in an open right half-plane. This covers the Bell,
Eulerian and reflected Laguerre recurrences; Chasse, Grabarek and Visontai conjectured the Bell
and Laguerre cases.

## Results

For a sequence $P=(P_j)_{j\ge0}$ of real polynomials and $m,n\ge0$, the
[extended Turán expression](sf:extendedTuranExpression) is
$$
T_{m,n}(P)=\sum_{j=0}^{2n}\frac{(-1)^{n+j}}{j!\,(2n-j)!}\,P_{m+j}\,P_{m+2n-j}.
$$
For $n=1$ this is $P_{m+1}^2-P_mP_{m+2}$, and for $n=0$ it is $P_m^2$.

Let $a_1,a_2,b_1,b_2,\lambda,\tau\ge0$ and put $u=x+\lambda$. Define $P_0=1$ and
$$
P_{j+1}=\bigl(a_2+(b_1+b_2)u+\tau j\,u(a_1+b_1u)\bigr)P_j+u(1-\tau u)(a_1+b_1u)\,P_j'.
$$
The parameters are *admissible* if moreover $a_2b_1\le a_1(b_1+b_2)$, $b_1+b_2+\tau a_2>0$ and
$a_1+b_1>0$.

**Theorem (Shi).** For admissible parameters and all $m,n\ge0$, the polynomial $T_{m,n}(P)$ is
nonzero and has no complex zero $z$ with $\operatorname{Re}z>-\lambda$. This is Theorem 1.1(i)
of W. Shi, [arXiv:2610.35783](https://arxiv.org/abs/2610.35783v2).

Now let $a_1,b_2,\sigma>0$ and $a_2,\lambda\ge0$ with $a_2/a_1-1/\sigma$ a nonnegative integer,
put $u=x+\lambda$, and define $P_0=1$ and
$$
(1+\sigma j)\,P_{j+1}=(a_2+a_1j+b_2u)\,P_j+a_1u\,P_j'.
$$

**Theorem (Shi).** For all $m,n\ge0$, the polynomial $T_{m,n}(P)$ is nonzero and has no
complex zero $z$ with $\operatorname{Re}z>-\lambda$. This is Theorem 1.1(ii) of the same paper.

**Corollary.** Let $P$ be given by one of the recurrences $P_{j+1}=x(P_j+P_j')$ (Bell),
$P_{j+1}=(1+jx)P_j+x(1-x)P_j'$ (Eulerian) or $(1+j)P_{j+1}=(N+1+j+x)P_j+xP_j'$ with $N\ge0$
(reflected Laguerre, the recurrence of $L^{(N)}_j(-x)$), each with $P_0=1$. Then every
$T_{m,n}(P)$ is nonzero and has no zero with $\operatorname{Re}z>0$. The reflected Laguerre case
with a shift $u=x+\lambda$, $\lambda\ge0$, excludes $\operatorname{Re}z>-\lambda$. The case
$N=0$ is Conjecture 4.4 of Chasse, Grabarek and Visontai.

We define each family by its recurrence and do not identify it with an independently defined
sequence of polynomials.

## Proof

The first part splits into a nondegenerate case and an exponential boundary case. The boundary
case follows from admissible perturbations that converge coefficientwise, with a uniform
positive lower bound that excludes the zero limit. For the second part, the Turán expressions
of finite approximating rows have no zero with $\operatorname{Re}z>-\lambda$. They have a
common degree bound and converge pointwise, so the limit has no such zero, and its positive
leading coefficient shows that it is nonzero.

## References

W. Shi, *Weak Hurwitz stability of extended Turán expressions for Stirling–Whitney–Riordan and
Laguerre polynomials*, [arXiv:2610.35783](https://arxiv.org/abs/2610.35783v2), Thm. 1.1. See
also [Turán–Hurwitz stability](sf:shiTuranHurwitz) on symmetricfunctions.com and
[Hermite–Biehler and Hurwitz stability](rr:hermite-biehler-hurwitz).
<!-- /realrooted-catalog-content -->
-/
