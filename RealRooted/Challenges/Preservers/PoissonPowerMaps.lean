module

public import RealRooted.DerivativeProduct.PoissonPowerEGF
public import RealRooted.DerivativeProduct.PoissonPowerExamples
public import RealRooted.DerivativeProduct.PoissonPowerFactorial
public import RealRooted.DerivativeProduct.PoissonPowerMeans
public import RealRooted.DerivativeProduct.PoissonPowerPF
public import RealRooted.DerivativeProduct.PoissonPowerRootSums
public import RealRooted.DerivativeProduct.PoissonPowerTransforms

/-!
# Poisson power maps

<!-- realrooted-catalog
version = 1
kind = "method"
section = "theorems"
slug = "poisson-power-maps"
formalized = "2026-12-03"
references = ["Branden2006"]

[[definitions]]
name = "RealRooted.Poisson.starCPowMap"
module = "RealRooted.DerivativeProduct.PoissonPower"
label = "The sequence map sending monomials to Poisson powers"

[[definitions]]
name = "RealRooted.factorialLinearEquiv"
module = "RealRooted.DerivativeProduct.PoissonPowerFactorial"
label = "The factorial diagonal isomorphism"

[[theorems]]
name = "RealRooted.Poisson.forall_isPFPolynomial_starCPowMap_iff"
module = "RealRooted.DerivativeProduct.PoissonPowerPF"
label = "The whole-PF classification, including zero and constant kernels"
headline = true

[[theorems]]
name = "RealRooted.Poisson.starCPowMap_affine_eq_touchard"
module = "RealRooted.DerivativeProduct.PoissonPowerTransforms"
label = "Affine sequence maps are Touchard transforms after affine substitution"

[[theorems]]
name = "RealRooted.factorialLinearEquiv_starCPowMap"
module = "RealRooted.DerivativeProduct.PoissonPowerFactorial"
label = "Factorial scaling conjugates Poisson and diamond sequence maps"

[[theorems]]
name = "RealRooted.Poisson.roots_sum_starCPow"
module = "RealRooted.DerivativeProduct.PoissonPowerRootSums"
label = "The exact quadratic correction to Poisson root sums"

[[theorems]]
name = "RealRooted.Poisson.tendsto_mean_roots_starCPow"
module = "RealRooted.DerivativeProduct.PoissonPowerMeans"
label = "The mean Poisson root tends to negative infinity"

[[theorems]]
name = "RealRooted.tendsto_mean_roots_diamondPow"
module = "RealRooted.DerivativeProduct.PoissonPowerMeans"
label = "The mean diamond root tends to minus one half"

[[theorems]]
name = "RealRooted.Poisson.starCPow_affine_strict"
module = "RealRooted.DerivativeProduct.PoissonPowerExamples"
label = "Positive affine powers have simple negative roots and strict interlacing"

[[theorems]]
name = "RealRooted.Poisson.starCPow_affine_eq_factorialCoeff_exp"
module = "RealRooted.DerivativeProduct.PoissonPowerEGF"
label = "The formal exponential generating function of the affine Bell family"

[[theorems]]
name = "RealRooted.Poisson.forall_isRealRootedIn_scaling_starCPowMap_iff"
module = "RealRooted.DerivativeProduct.PoissonPowerExamples"
label = "The quadratic kernel has maximal source window [-c/4, 0]"
-->

<!-- realrooted-catalog-content -->
# Poisson power maps

We write $f\mathbin{\#}g=\sum_{k\geq0}x^k f^{(k)}g^{(k)}/k!$ and define
$S_g(t^n)=g^{\#n}$, with $g^{\#0}=1$.
## Results

The map $S_g$ preserves every PF polynomial, allowing zero outputs, if and only if
$g=a+bx$ with $a,b\geq0$. Constant kernels act by evaluation: PF preservation
requires a nonnegative evaluation point, while zero-aware root preservation allows
every real evaluation point.

For $g=a+bx$, we have $S_gF=T(F(a+bt))$, where $T$ is the Touchard transform.
The powers have exponential generating function $\exp(az+x(\exp(bz)-1))$.
When $a,b>0$, every row has simple negative roots and strictly interlaces its successor.
The higher-degree kernel $g=cx(x+1)$, $c>0$, has maximal source window $[-c/4,0]$.

The factorial isomorphism $\mathcal F(x^k)=k!x^k$ satisfies $E=\mathcal F T$ and
$\mathcal F(S_gF)=S^{\diamond}_{\mathcal Fg}F$.
Thus the transformed kernel is $\mathcal Fg$.
Its inverse is the reciprocal-factorial multiplier and preserves real-rootedness.

For a degree-$d$ nonpositive-rooted kernel, the Poisson root sum is
$\sigma(g^{\#n})=n\sigma(g)-d^2n(n-1)/2$.
Its mean root tends to negative infinity when $d>0$, so no common compact interval
contains all powers. For interval-rooted diamond kernels, the root sum is
$\sigma(g^{\diamond n})=\sigma(g)-d(n-1)/2$ for $n>0$, and the mean tends to $-1/2$.
These are statements about means; they make no assertion about limiting root measures.

## References

The fixed-factor preservation theorem of [@Branden2006, Thm. 3.11] is a dependency.
The results here concern the sequence map, as formulated in RealRooted issue #2364.
<!-- /realrooted-catalog-content -->
-/
