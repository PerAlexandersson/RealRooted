module

public import RealRooted.DerivativeProduct.AssociativeSourceDomains
public import RealRooted.DerivativeProduct.AssociativeSourceIntervals
public import RealRooted.DerivativeProduct.AssociativeSourceTransform
public import RealRooted.DerivativeProduct.AssociativityNecessity
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.BetaPairs
public import RealRooted.DerivativeProduct.BetaRootCount
public import RealRooted.DerivativeProduct.BetaRootDistance
public import RealRooted.DerivativeProduct.KernelInterlacing
public import RealRooted.DerivativeProduct.KernelStability
public import RealRooted.DerivativeProduct.Transform

/-!
# Associative derivative products and sharp source domains

<!-- realrooted-catalog
version = 1
kind = "method"
section = "theorems"
slug = "associative-derivative-products"
formalized = "2026-12-03"
references = ["Branden2006"]
authors = ["Brändén"]
years = [2006]

[[theorems]]
name = "RealRooted.derivProduct_assoc_nonneg_iff"
module = "RealRooted.DerivativeProduct.AssociativityNecessity"
label = "Complete associativity classification, including ordinary multiplication"
headline = true

[[theorems]]
name = "RealRooted.betaTransform_mul"
module = "RealRooted.DerivativeProduct.Transform"
label = "The generalized geometric transform converts multiplication into the β-product"

[[theorems]]
name = "RealRooted.betaTransform_descPochhammer"
module = "RealRooted.DerivativeProduct.Transform"
label = "Falling factorials map to rising-factorial multiples of monomials"

[[theorems]]
name = "RealRooted.MvUpperHalfPlaneStable.assocProductAt"
module = "RealRooted.DerivativeProduct.KernelStability"
label = "Admissible fixed kernels preserve selected-variable stability with nonzero output"

[[theorems]]
name = "RealRooted.Interl.assocProduct"
module = "RealRooted.DerivativeProduct.KernelInterlacing"
label = "Admissible positive-leading kernels preserve directed weak interlacing"

[[theorems]]
name = "RealRooted.StrictInterl.betaProduct_of_two_pairs"
module = "RealRooted.DerivativeProduct.BetaPairs"
label = "Two equal-degree pairs are preserved for 0 < β ≤ 1"

[[theorems]]
name = "RealRooted.roots_sum_betaProductList"
module = "RealRooted.DerivativeProduct.BetaFinite"
label = "The exact weighted root-sum formula for finite products"

[[theorems]]
name = "RealRooted.rootDistance_betaProductList_le"
module = "RealRooted.DerivativeProduct.BetaRootDistance"
label = "The finite weighted bound for ordered-root distance, for every β > 0"

[[theorems]]
name = "RealRooted.abs_rootCDF_betaProductList_sub_le"
module = "RealRooted.DerivativeProduct.BetaRootCount"
label = "The D/N empirical root-CDF bound for 0 < β ≤ 1"

[[theorems]]
name = "RealRooted.forall_isRealRootedIn_betaTransform_iff"
module = "RealRooted.DerivativeProduct.AssociativeSourceTransform"
label = "The exact maximal source set of the generalized geometric transform"

[[theorems]]
name = "RealRooted.forall_isRealRootedIn_normalizedBetaTransform_iff"
module = "RealRooted.DerivativeProduct.AssociativeSourceDomains"
label = "The exact maximal source set of the normalized sequence map"

[[theorems]]
name = "RealRooted.forall_isRealRootedIn_Icc_normalizedBetaTransform_iff"
module = "RealRooted.DerivativeProduct.AssociativeSourceIntervals"
label = "The complete classification of nonempty compact invariant intervals"
-->

<!-- realrooted-catalog-content -->
# Associative derivative products and sharp source domains

We classify associative derivative products and determine the exact source domains of
their generalized geometric transforms. The fixed-kernel criterion appears on the
[derivative-products page](rr:derivative-products); the specialization $\beta=1$ is the
[diamond product](rr:diamond-products).

## Results

Let $c_0=1$, $c_k\geq0$, and
$$
 f*g=\sum_{k\geq0}c_k w(x)^k f^{(k)}g^{(k)}.
$$
We prove that this product is associative exactly in the following cases: $w=0$;
all $c_k$ with $k>0$ vanish; or $a=c_1>0$, $w=Ax^2+Bx+C$ with $A\geq0$, and
$$
 c_k=\frac{a^k}{k!\prod_{j=0}^{k-1}(1+aAj)}.
$$
For the last case and a nonzero fixed kernel $g$, preservation of real-rootedness on
all inputs is equivalent to preservation on all constant and affine inputs, and to
$g$ being real-rooted with $w(r)\leq0$ at every root $r$. Under this condition the
operator preserves complex upper-half-plane stability in one selected variable with
arbitrarily many spectators, and its output is nonzero on stable inputs. If $g$ has
positive leading coefficient, it also preserves directed weak interlacing.

For $\beta>0$ define
$$
 f*_{\beta}g=\sum_{k\geq0}\frac{[x(x+1)]^k}{k!(\beta)_k}f^{(k)}g^{(k)},
 \qquad (\beta)_k=\prod_{j=0}^{k-1}(\beta+j).
$$
The transform $T_\beta$ determined by
$T_\beta(t(t-1)\dotsm(t-n+1))=(\beta)_n x^n$ satisfies
$T_\beta(uv)=T_\beta(u)*_\beta T_\beta(v)$.
For $0<\beta\leq1$, positive-leading polynomials rooted in $[-1,0]$ satisfy
$$
 f\preceq h,\quad p\preceq q,\quad
 \deg f=\deg h,\quad\deg p=\deg q
 \quad\Longrightarrow\quad f*_\beta p\preceq h*_\beta q.
$$
Here $\preceq$ denotes directed weak interlacing, including repeated and endpoint roots.
This simultaneous-pair statement fails for $\beta>1$.

Write $\sigma(f)$ for the sum of the roots. For interval-rooted factors $f_i$ of degrees
$d_i$, with $N=\sum_i d_i$, we prove
$$
 (\beta+N-1)\sigma(*_\beta f_i)
 =\sum_i(\beta+d_i-1)\sigma(f_i)-\sum_{i<j}d_id_j.
$$
If $h_i$ are interval-rooted and $\deg h_i=d_i$, and $N>0$, the sum $d_1$ of absolute
differences between corresponding ordered roots satisfies, for every $\beta>0$,
$$
 d_1(*_\beta f_i,*_\beta h_i)
 \leq\sum_i\frac{\beta+d_i-1}{\beta+N-1}d_1(f_i,h_i).
$$
For $0<\beta\leq1$, positive-leading factors also satisfy the empirical root-CDF bound
$\sup_t|F_{*_\beta f_i}(t)-F_{*_\beta h_i}(t)|\leq D/N$, where $D=\max_i d_i$.

Put
$$
 L_\beta=\frac{-\beta-\sqrt{\beta^2+\beta}}2,\qquad
 U_\beta=\frac{-\beta+\sqrt{\beta^2+\beta}}2.
$$
For every set $J\subseteq\mathbb R$, $T_\beta$ sends every nonzero polynomial rooted in
$J$ to a real-rooted polynomial if and only if $J\subseteq[L_\beta,U_\beta]$.
For $S_\beta f=T_\beta[f(t/\beta)]$ the exact source domain is
$$
 D_\beta=\left[-\frac{1+\sqrt{1+1/\beta}}2,
                   \frac{-1+\sqrt{1+1/\beta}}2\right].
$$
A nonempty finite closed interval $[A,B]$ is invariant under $S_\beta$ if and only if
$[-1,0]\subseteq[A,B]\subseteq D_\beta$.

## Proof

The associator gives a recurrence for the coefficients, including the multiplication
degeneracies. The multiplier-weighted product theorem gives fixed-kernel sufficiency.
For source domains, the image of $(t-r)^2$ gives the necessary bound. We pair source
roots above $0$ and below $-1$ after normalization; each same-side pair gives an admissible
fixed kernel. At most one root remains on each side, and their mixed pair has a
real-rooted image between those source roots.

## References

P. Brändén, [@Branden2006, Theorem 3.11], proves the multiplier-weighted product
preservation theorem. The classification, simultaneous-pair, distance, and source-domain results are
from the
unpublished manuscript recorded in [RealRooted
#2369](https://github.com/PerAlexandersson/RealRooted/issues/2369).
<!-- /realrooted-catalog-content -->
-/
