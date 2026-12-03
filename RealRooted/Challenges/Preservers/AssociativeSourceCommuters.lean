module

public import RealRooted.DerivativeProduct.Commuting
public import RealRooted.DerivativeProduct.CommutingInterlacing
public import RealRooted.DerivativeProduct.CommutingIterates
public import RealRooted.DerivativeProduct.CommutingStability

/-!
# Differential operators commuting with the quadratic derivative

<!-- realrooted-catalog
version = 1
kind = "method"
section = "theorems"
slug = "commuting-quadratic-preservers"
formalized = "2026-12-03"
references = ["Branden2006"]
authors = ["Brändén"]
years = [2006]

[[theorems]]
name = "RealRooted.QuadraticDifferential.normalForm_stability_tfae"
module = "RealRooted.DerivativeProduct.CommutingStability"
label = "Four equivalent preservation conditions for every nonscalar normal form"
headline = true

[[theorems]]
name = "RealRooted.QuadraticDifferential.existsUnique_aeval_of_commute"
module = "RealRooted.DerivativeProduct.Commuting"
label = "Every finite-order commuter is a unique polynomial in D"

[[theorems]]
name = "RealRooted.QuadraticDifferential.existsUnique_normalForm_of_commute"
module = "RealRooted.DerivativeProduct.Commuting"
label = "Every commuter has a unique scalar part and polynomial kernel"

[[theorems]]
name = "RealRooted.QuadraticDifferential.commuting_tfae"
module = "RealRooted.DerivativeProduct.Commuting"
label = "A quadratic-input test characterizes nonscalar commuting preservers"

[[theorems]]
name = "RealRooted.Interl.normalForm"
module = "RealRooted.DerivativeProduct.CommutingInterlacing"
label = "Admissible commuting normal forms preserve directed weak interlacing"

[[theorems]]
name = "RealRooted.QuadraticDifferential.mapsRealRootedIn_normalForm_Icc"
module = "RealRooted.DerivativeProduct.Commuting"
label = "Passing commuting normal forms preserve the kernel interval"

[[theorems]]
name = "RealRooted.QuadraticDifferential.kernelProduct_assoc"
module = "RealRooted.DerivativeProduct.Commuting"
label = "The composition law on kernels is associative"

[[theorems]]
name = "RealRooted.QuadraticDifferential.forall_mapsRealRootedIn_secondOrder_iff"
module = "RealRooted.DerivativeProduct.CommutingIterates"
label = "D(D+a) preserves globally exactly when |a| ≤ 1"

[[theorems]]
name = "RealRooted.QuadraticDifferential.forall_mapsRealRootedIn_secondOrder_sq_iff"
module = "RealRooted.DerivativeProduct.CommutingIterates"
label = "The sharp square range a²(a²+3)² ≤ 32"

[[theorems]]
name = "RealRooted.QuadraticDifferential.forall_mapsRealRootedIn_secondOrder_odd_pow_iff"
module = "RealRooted.DerivativeProduct.CommutingIterates"
label = "Every positive odd power has the sharp range |a| ≤ 1"
-->

<!-- realrooted-catalog-content -->
# Differential operators commuting with the quadratic derivative

For $D=x(x+1)\,d/dx$, we classify the finite-order polynomial-coefficient differential
operators commuting with $D$. The kernel criterion uses the
[generalized diamond product](rr:associative-derivative-products) at parameter $2$.

## Results

Every such operator has the form $F(D)$ for a unique polynomial $F$, and has a unique
normal form
$$
 Ah=ch+x(x+1)(v*_2 h'),\qquad c\in\mathbb R,\quad v\in\mathbb R[x].
$$
For a nonscalar operator, equivalently $v\ne0$, the following are equivalent:

1. $A$ maps every nonzero real-rooted polynomial to zero or a real-rooted polynomial.
2. The same holds for all real-rooted inputs of degree at most two.
3. $c=0$ and $v$ is nonzero with all roots in $[-1,0]$.
4. Acting in one selected variable, $A$ preserves complex upper-half-plane stability
   with arbitrary finitely many spectator variables, allowing zero outputs.

Passing normal forms also preserve roots in $[-1,0]$ and directed weak interlacing
when the kernel has positive leading coefficient. Scalar operators, including zero,
preserve real-rootedness and selected-variable stability separately.

Write $A_vh=x(x+1)(v*_2 h')$. Composition satisfies
$$
 A_uA_v=A_{u*_2(x(x+1)v)'},
$$
so the displayed operation on kernels is associative and commutative.
For $L_a=D(D+a)$ we prove
$$
 L_a\text{ preserves globally}\iff |a|\leq1,\qquad
 L_a^2\text{ preserves globally}\iff a^2(a^2+3)^2\leq32.
$$
For every positive odd integer $k$,
$L_a^k$ preserves globally if and only if $|a|\leq1$. All preservation statements
allow zero outputs.

## Proof

The top commutator coefficient determines the leading differential coefficient as a
constant times a power of $x(x+1)$. Induction gives the polynomial representation in
$D$. Constants, affine inputs, and squares determine the scalar part and the fixed-kernel
condition. Differentiation, fixed-kernel generalized diamond multiplication, and
multiplication by $x(x+1)$ then give selected-variable stability. The explicit cubic
kernel of $L_a^2$ yields the square range; endpoint signs give necessity for odd powers.

## References

P. Brändén, [@Branden2006, Theorem 3.11], proves the multiplier-weighted product
preservation theorem. The centralizer, normal form, stability equivalence, and iterate ranges are
from
[RealRooted #2377](https://github.com/PerAlexandersson/RealRooted/issues/2377).
S.-M. Ma, H. Qi, J. Yeh and Y.-N. Yeh,
[*Commuting Eulerian operators*, Theorem 7](https://arxiv.org/abs/2210.12742v1),
study the commuting pair specializing to $D$ and $D(D+1)/2$.
<!-- /realrooted-catalog-content -->
-/
