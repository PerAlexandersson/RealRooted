module

public import RealRooted.MaTwoOperator.Defs
public import RealRooted.MaTwoOperator.Necessity
public import RealRooted.MaTwoOperator.Sufficiency
public import RealRooted.MaTwoOperator.TheoremB

/-!
# Two-operator interlacing on an interval

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "ma-two-operator"
formalized = "2026-12-24"
authors = ["Ma"]
years = [2026]

[[definitions]]
name = "RealRooted.MaTwoOperator.op"
module = "RealRooted.MaTwoOperator.Defs"
label = "Ma's operator $L_{a,b}h=(z^2-1)h'+[a(z+1)+b(z-1)]h$"

[[definitions]]
name = "RealRooted.MaTwoOperator.Admissible"
module = "RealRooted.MaTwoOperator.Defs"
label = "Admissible pairs $F\\prec G$ with roots in $(-1,1)$"

[[definitions]]
name = "RealRooted.MaTwoOperator.ParamOK"
module = "RealRooted.MaTwoOperator.Defs"
label = "Parameter range $0\\le\\alpha-a\\le1$, $0\\le\\beta-b\\le1$"

[[theorems]]
objects = ["Interval operators"]
property = "interlacing"
name = "RealRooted.MaTwoOperator.strictInterl_op_op_iff"
module = "RealRooted.MaTwoOperator.TheoremB"
label = "$L_{\\alpha,\\beta}F\\prec L_{a,b}G$ for all admissible pairs iff $0\\le\\alpha-a\\le1$ and $0\\le\\beta-b\\le1$"
headline = true

[[theorems]]
name = "RealRooted.MaTwoOperator.admissible_op_op"
module = "RealRooted.MaTwoOperator.Sufficiency"
label = "In the parameter range the output pair is again admissible"

[[theorems]]
name = "RealRooted.MaTwoOperator.exists_admissible_not_strictInterl"
module = "RealRooted.MaTwoOperator.Necessity"
label = "Outside the range a quadratic-cubic pair fails"
-->

<!-- realrooted-catalog-content -->
# Two-operator interlacing on an interval

For $a,b>0$ let $L_{a,b}h=(z^2-1)h'+[a(z+1)+b(z-1)]h$. Each $L_{a,b}$ preserves
real-rootedness with roots in $(-1,1)$; comparing two such operators applied to an interlacing
pair gives a sharp parameter range.

## Results

Call a pair $F\prec G$ *admissible* if $F$ and $G$ have positive leading coefficients,
$\deg G=\deg F+1$, the roots of $G$ are simple, lie in $(-1,1)$ and strictly interlace those
of $F$.

**Theorem (Ma).** Let $\alpha,\beta,a,b>0$. Then $L_{\alpha,\beta}F\prec L_{a,b}G$ strictly for
every admissible pair $F\prec G$ if and only if $0\le\alpha-a\le1$ and $0\le\beta-b\le1$.

In this range the output pair $L_{\alpha,\beta}F\prec L_{a,b}G$ is again admissible, so the
statement iterates. Outside it a pair with $\deg F=2$, $\deg G=3$ already fails.

## Proof

Write $F/G=\sum_u c_u/(z-u)$ over the roots $u$ of $G$, with $c_u>0$. At a root $x$ of
$L_{a,b}G$, with $D(x)=(\alpha-a)(x+1)+(\beta-b)(x-1)$,
$$
\frac{L_{\alpha,\beta}F(x)}{G(x)}=\sum_u c_u\frac{1-x^2+D(x)(x-u)}{(x-u)^2}.
$$
The kernel is affine in $u$ and nonnegative at $u=\pm1$ for all interior $x$ exactly in the
parameter range, which gives sufficiency through the signs at the roots of $L_{a,b}G$. For
necessity, a negative kernel value $K(x,u)$ is realized by a cubic $G$ with roots
$u,\ x-1/R,\ x+1/(R-C)$ for large $R$, chosen so that $L_{a,b}G(x)=0$, and $F$ with residues
$1,\varepsilon,\varepsilon$.

## References

S.-M. Ma, [arXiv:2611.37621](https://arxiv.org/abs/2611.37621), Theorem B. The proof follows
the argument recorded in RealRooted issue #2972.
<!-- /realrooted-catalog-content -->
-/
