module

public import RealRooted.DerivativeProduct.Diamond
public import RealRooted.DerivativeProduct.DiamondExamples
public import RealRooted.DerivativeProduct.DiamondInterlacing
public import RealRooted.DerivativeProduct.DiamondMultiplicity
public import RealRooted.DerivativeProduct.DiamondPairs
public import RealRooted.DerivativeProduct.DiamondPower
public import RealRooted.DerivativeProduct.DiamondRecurrence
public import RealRooted.DerivativeProduct.DiamondRootCount
public import RealRooted.DerivativeProduct.DiamondStability
public import RealRooted.DerivativeProduct.DiamondStrict
public import RealRooted.DerivativeProduct.Kernel

/-!
# Diamond products and higher derivative recurrences

<!-- realrooted-catalog
version = 1
kind = "method"
section = "theorems"
slug = "diamond-products"
formalized = "2026-12-02"
references = ["Branden2006"]
authors = ["Brändén"]
years = [2006]

[[definitions]]
name = "RealRooted.betaProduct"
module = "RealRooted.DerivativeProduct.Associative"
label = "The diamond product is the specialization β = 1"

[[theorems]]
name = "RealRooted.betaProduct_one_eq_brandenE"
module = "RealRooted.DerivativeProduct.Diamond"
label = "The E-transform multiplication identity"

[[theorems]]
name = "RealRooted.MvUpperHalfPlaneStable.diamondProductAt"
module = "RealRooted.DerivativeProduct.DiamondStability"
label = "Interval kernels preserve selected-variable stability with nonzero output"
headline = true

[[theorems]]
name = "RealRooted.Interl.betaProduct_one"
module = "RealRooted.DerivativeProduct.DiamondInterlacing"
label = "Fixed-kernel diamond multiplication preserves directed weak interlacing"

[[theorems]]
name = "RealRooted.forall_isSimpleRealRooted_betaProduct_one_iff"
module = "RealRooted.DerivativeProduct.DiamondStrict"
label = "The exact kernel criterion for preserving simple real roots"

[[theorems]]
name = "RealRooted.rootMultiplicity_betaProduct_one_neg_one"
module = "RealRooted.DerivativeProduct.DiamondMultiplicity"
label = "Endpoint multiplicities are the maximum of the two input multiplicities"

[[theorems]]
name = "RealRooted.isRealRootedIn_diamond_recurrence"
module = "RealRooted.DerivativeProduct.DiamondRecurrence"
label = "Higher derivative recurrences have interval-rooted rows and exact degrees"

[[theorems]]
name = "RealRooted.isRealRootedIn_Ioo_diamondPowMap_and_hasSimpleRoots"
module = "RealRooted.DerivativeProduct.DiamondPower"
label = "Interior source roots give simple interior image roots, allowing repeated source roots"

[[theorems]]
name = "RealRooted.forall_isRealRootedIn_scaling_diamondPowMap_Icc_iff"
module = "RealRooted.DerivativeProduct.DiamondExamples"
label = "The sharp quadratic scaling threshold is c ≥ 4"
[[theorems]]
name = "RealRooted.StrictInterl.betaProduct_one_of_two_pairs"
module = "RealRooted.DerivativeProduct.DiamondPairs"
label = "Two equal-degree interval interlacing pairs can vary simultaneously"

[[theorems]]
name = "RealRooted.abs_rootCDF_diamondProductList_sub_le"
module = "RealRooted.DerivativeProduct.DiamondRootCount"
label = "The empirical root-CDF distance is at most D/N"

[[theorems]]
name = "RealRooted.exists_rootCDF_diamondProductList_endpoints"
module = "RealRooted.DerivativeProduct.DiamondRootCount"
label = "The D/N bound is attained for every prescribed list of factor degrees"
-->

<!-- realrooted-catalog-content -->
# Diamond products and higher derivative recurrences

We write
$$
f\diamond g=\sum_{k\geq0}\frac{[x(x+1)]^k}{(k!)^2}f^{(k)}g^{(k)}.
$$
The product satisfies $f\diamond g=E(E^{-1}f\,E^{-1}g)$ [@Branden2006, Section 4].

## Results

If a nonzero kernel $g$ has all roots in $[-1,0]$, fixed-kernel multiplication preserves
real-rootedness [@Branden2006, Thm. 3.13], selected-variable upper-half-plane stability,
and directed weak interlacing. It preserves simple real-rootedness exactly when $g$ is
simple with all roots in $(-1,0)$; nonzero constants are included. Sufficiency follows from
[@Branden2006, Cor. 3.5], and affine inputs and endpoint derivatives give necessity.
Coprime strict pairs retain coprime images when at least one source
polynomial is nonconstant. Two constant sources map to proportional copies of the kernel.

When both inputs are interval-rooted, each endpoint multiplicity in their product is the
maximum input multiplicity. For $Q_0=1$ and $Q_{n+1}=Q_n\diamond g$, we obtain interval-rooted
rows of degree $n\deg g$ and leading coefficient
$$(n\deg g)!\,\operatorname{lc}(g)^n/(\deg g)!^n.$$
A simple interior kernel gives simple interior rows.

The sequence map $S_g(x^n)=Q_n$ has its own two-endpoint interval criterion. Its quadratic
scaling family $g=cx(x+1)$ preserves $[-1,0]$ exactly when $c\geq4$.
The Chebyshev kernels $(T_d(2x+1)-1)/2$ realize every positive differential order.
For order greater than one the row degree gap prevents ordinary consecutive interlacing.
The general weighted preservation theorem is [@Branden2006, Thm. 3.11].


For positive-leading polynomials rooted in $[-1,0]$, we prove
$$
 f\preceq h,\quad p\preceq q,\quad
 \deg f=\deg h,\quad\deg p=\deg q
 \quad\Longrightarrow\quad f\diamond p\preceq h\diamond q.
$$
The relation is directed weak interlacing, including repeated and endpoint roots.
The two pairs may have different degrees, including zero. For finite products of
factors with corresponding degrees $d_i$ and positive total degree $N=\sum_i d_i$,
put $D=\max_i d_i$. Their empirical root distribution functions satisfy
$$
 \sup_t|F_{\diamond_i f_i}(t)-F_{\diamond_i h_i}(t)|\leq D/N.
$$
The bound is attained for every prescribed degree list by the factors $(x+1)^{d_i}$
and $x^{d_i}$. These results are recorded in
[RealRooted #2368](https://github.com/PerAlexandersson/RealRooted/issues/2368).
The [associative family](rr:associative-derivative-products) extends the simultaneous-pair
result to $0<\beta\leq1$ and gives sharp source domains.

## References

[@Branden2006, Thm. 3.11, Thm. 3.13, Cor. 3.5 and Section 4].
<!-- /realrooted-catalog-content -->
-/
