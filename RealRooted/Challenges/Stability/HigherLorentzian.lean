module

public import RealRooted.MultivariateStability.BinaryLorentzian.MainTheorems

/-!
# Higher Lorentzian binary forms

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "higher-lorentzian-binary-forms"
formalized = "2026-12-10"
authors = ["Pedro Macias Marques", "Chris McDaniel", "Alexandra Seceleanu"]
years = [2025, 2026]
symcat = "lorentzianPolynomial"

[[definitions]]
name = "RealRooted.BinaryLorentzian.toeplitzMatrix"
module = "RealRooted.MultivariateStability.BinaryLorentzian.Basic"
label = "The Toeplitz matrix $T_i(F) = (c_{i+q-p})$ of a binary form"

[[definitions]]
name = "RealRooted.BinaryLorentzian.IsStronglyTotallyNonneg"
module = "RealRooted.MultivariateStability.BinaryLorentzian.Basic"
label = "Strong total nonnegativity: $T_j(F)$ is totally nonnegative for all $j ≤ i$"

[[definitions]]
name = "RealRooted.BinaryLorentzian.IsStrictlyHigherLorentzian"
module = "RealRooted.MultivariateStability.BinaryLorentzian.Basic"
label = "Strictly higher Lorentzian forms of order $i$"

[[definitions]]
name = "RealRooted.BinaryLorentzian.IsHigherLorentzian"
module = "RealRooted.MultivariateStability.BinaryLorentzian.Basic"
label = "Higher Lorentzian forms: limits of strictly higher Lorentzian forms"

[[definitions]]
name = "RealRooted.BinaryLorentzian.SatisfiesMixedHRR"
module = "RealRooted.MultivariateStability.BinaryLorentzian.Basic"
label = "Mixed Hodge–Riemann relations of the apolar algebra on a cone of linear forms"

[[definitions]]
name = "RealRooted.BinaryLorentzian.stdOpenCone"
module = "RealRooted.MultivariateStability.BinaryLorentzian.Basic"
label = "The open cone of linear forms $a X_0 + b X_1$ with $a, b > 0$"

[[theorems]]
name = "RealRooted.BinaryLorentzian.isHigherLorentzian_iff_isTotallyNonnegRect"
module = "RealRooted.MultivariateStability.BinaryLorentzian.MainTheorems"
label = "A binary form is higher Lorentzian of order $i$ iff $T_i(F)$ is totally nonnegative"
headline = true

[[theorems]]
name = "RealRooted.BinaryLorentzian.higherLorentzian_iff_stronglyTotallyNonneg_and_mixedHRR"
module = "RealRooted.MultivariateStability.BinaryLorentzian.MainTheorems"
label = "Theorem 1.1: higher Lorentzian iff strongly TN iff mixed Hodge–Riemann"

[[theorems]]
name = "RealRooted.BinaryLorentzian.isTotallyNonnegRect_iff_higherLorentzian_and_mixedHRR"
module = "RealRooted.MultivariateStability.BinaryLorentzian.MainTheorems"
label = "Corrected Theorem 1.2: total nonnegativity of $T_i(F)$ gives all three properties"
-->

<!-- realrooted-catalog-content -->
# Higher Lorentzian binary forms

A binary form is higher Lorentzian when it is a limit of forms whose higher Hessians have
determinants of the right sign. Macias Marques, McDaniel and Seceleanu characterized these
forms by total nonnegativity of a Toeplitz matrix of normalized coefficients, and by mixed
Hodge–Riemann relations of the apolar algebra.

## Results

Let $F=\sum_{k=0}^d\binom dk c_kX_0^kX_1^{d-k}$ be a real binary form of degree $d$, and let
$0\le i\le d/2$. The *Toeplitz matrix* of order $i$ is the $(i+1)\times(d-i+1)$ matrix
$$
T_i(F)=\bigl(c_{i+q-p}\bigr)_{0\le p\le i,\ 0\le q\le d-i}.
$$
A matrix is [totally nonnegative](rr:totally-nonnegative-matrices) if all its minors are
nonnegative, and $F$ is *strongly totally nonnegative* of order $i$ if $T_j(F)$ is totally
nonnegative for every $j\le i$.

Write $g(\partial)$ for the differential operator obtained from a polynomial $g$ by
substituting $\partial_k=\partial/\partial X_k$. For $j\le i$ and $0\le a\le d-2j$ let
$H_{j,a}(F)$ be the $(j+1)\times(j+1)$ matrix with entries
$\partial_0^{a+p+q}\partial_1^{d-a-p-q}F$, and let $\tilde H_{j,a}(F)$ be $H_{j,a}(F)$ with its
rows in reverse order. The form $F$ is *strictly higher Lorentzian* of order $i$ if
$\det\tilde H_{j,a}(F)>0$ for all $j\le i$ and $a\le d-2j$. It is *higher Lorentzian* of order
$i$ if it is a coefficientwise limit of strictly higher Lorentzian forms of degree $d$ and
order $i$; the zero form is allowed.

The *apolar algebra* is $A_F=\mathbb R[X_0,X_1]/\operatorname{Ann}(F)$, where
$\operatorname{Ann}(F)=\{g: g(\partial)F=0\}$, with graded pieces $A_F^j$ and the functional
$\int g=\bigl(g(\partial)F\bigr)(0)$. Let $K$ be the set of linear forms $aX_0+bX_1$ with
$a,b>0$. The form $F$ satisfies the *mixed Hodge–Riemann relations* of order $i$ on $K$ if for
every $j\le i$, all $\ell_0,\ell_1,\dotsc,\ell_{d-2j}\in K$ and every nonzero $\alpha\in A_F^j$
with $\ell_0\ell_1\dotsm\ell_{d-2j}\,\alpha=0$, we have
$(-1)^j\int\ell_1\dotsm\ell_{d-2j}\,\alpha^2>0$.

**Theorem (Macias Marques–McDaniel–Seceleanu).** Let $F$ be a real binary form of degree $d$
and $0\le i\le d/2$. The following are equivalent:

1. $F$ is higher Lorentzian of order $i$;
2. $F$ is strongly totally nonnegative of order $i$;
3. $F$ satisfies the mixed Hodge–Riemann relations of order $i$ on $K$.

Moreover, these hold if and only if the single matrix $T_i(F)$ is totally nonnegative.

This is Theorem 1.1 together with Theorem 1.2 of the corrigendum
[arXiv:2602.09976](https://arxiv.org/abs/2602.09976v1). The last statement contains the
corrigendum's repair: if $T_i(F)$ is totally nonnegative, then so is $T_{i-1}(F)$.

## Proof

Strictly higher Lorentzian forms are those for which $T_i(F)$ is totally positive, and total
positivity passes to all $T_j(F)$ with $j\le i$; limits give strong total nonnegativity. The
Hodge–Riemann relations follow from the rank of $T_j(F)$, computed from the dimensions of the
graded pieces of $A_F$. For the converse, we perturb $F$ so that the largest dimension of a
graded piece of $A_F$ grows while the relations persist, and conclude by induction on this
dimension and a passage to the limit. Total nonnegativity of $T_i(F)$ alone implies the relations by
induction on $d$ through the partial derivatives of $F$.

## References

P. Macias Marques, C. McDaniel and A. Seceleanu, *Higher Lorentzian polynomials, higher
Hessians, and the Hodge–Riemann relations for graded oriented Artinian Gorenstein algebras in
codimension two*, Int. Math. Res. Not. IMRN 2025 (13),
[arXiv:2208.05653](https://arxiv.org/abs/2208.05653), and its corrigendum,
[arXiv:2602.09976](https://arxiv.org/abs/2602.09976v1), Thms. 1.1 and 1.2. The formal proof is
adapted from the [Formal Papers](https://github.com/google-deepmind/formal-papers) project of
Google DeepMind. See also [Lorentzian polynomials](sf:lorentzianPolynomial) on
symmetricfunctions.com.
<!-- /realrooted-catalog-content -->
-/
