module

import RealRooted.Mathlib.Analysis.Complex.Hurwitz
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZeros
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZerosDominant
import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import RealRooted.ThreeTermRecurrence.WangZhang
import RealRooted.EffectiveBKW.ZeroCount
import RealRooted.EffectiveBKW.Examples.Chebyshev
import RealRooted.EffectiveBKW.Tiling4.Roots
import RealRooted.EffectiveBKW.PathCube.Roots
import RealRooted.Toeplitz.HessenbergSpectrum
import RealRooted.Toeplitz.HessenbergNormalization
import RealRooted.Toeplitz.BandedSchmidtSpitzer

/-!
# Limits of zeros of recursive families

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "limits-of-zeros"
formalized = "2026-10-27"
references = [
  {key = "Sokal2004ChromaticRoots", at = "Thm. 1.5"},
  {key = "WangZhang2017RootGeometryIII", at = "Thm. 2.1"},
  {key = "Torres2026x", at = "Prop. 5.7, Thm. 7.1"},
]
authors = ["Beraha", "Kahane", "Weiss", "Sokal", "Wang", "Zhang", "Torres", "Schmidt", "Spitzer"]
years = [1960, 2004, 2017, 2026]

[[definitions]]
name = "Complex.IsLimitOfZeros"
module = "RealRooted.Mathlib.Analysis.Complex.Hurwitz"
label = "Limit of zeros of a sequence of functions"

[[theorems]]
name = "Complex.isLimitOfZeros_finset_dominant"
module = "RealRooted.Mathlib.Analysis.Complex.LimitsOfZerosDominant"
label = "Beraha–Kahane–Weiss–Sokal: two or more dominant bases give a limit of zeros"
headline = true

[[theorems]]
name = "Complex.isLimitOfZeros_finset_unique_dominant"
module = "RealRooted.Mathlib.Analysis.Complex.Hurwitz"
label = "A unique dominant base with vanishing coefficient gives a limit of zeros"

[[theorems]]
name = "Complex.isLimitOfZeros_imp_dominant_or_coeff_zero"
module = "RealRooted.Mathlib.Analysis.Complex.LimitsOfZeros"
label = "Limits of zeros occur only at two dominant bases or a vanishing dominant coefficient"

[[theorems]]
name = "RealRooted.isLimitOfZeros_two_step_of_roots"
module = "RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros"
label = "Limits of zeros of an order-two recurrence"

[[theorems]]
name = "RealRooted.not_isLimitOfZeros_two_step_of_roots"
module = "RealRooted.Mathlib.Analysis.Complex.LimitsOfZeros"
label = "Unequal characteristic roots exclude limits of zeros"

[[theorems]]
name = "RealRooted.eventually_not_splits_of_nonreal_limit"
module = "RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros"
label = "A nonreal limit of zeros forces late polynomials to be not real-rooted"

[[theorems]]
name = "RealRooted.WangZhang.forall_splits_iff"
module = "RealRooted.ThreeTermRecurrence.WangZhang"
label = "Wang–Zhang: W(n+2) = (ax + b)W(n+1) + (cx + d)W(n) is real-rooted iff ad ≤ bc"

[[theorems]]
name = "RealRooted.EffectiveBKW.PairExpansion.splits_nodup_forall_ge"
module = "RealRooted.EffectiveBKW.ZeroCount"
label = "Beraha–Kahane–Weiss with bounds: a dominant pair gives simple real zeros for n ≥ N"

[[theorems]]
name = "RealRooted.EffectiveBKW.Examples.Chebyshev.splits_nodup"
module = "RealRooted.EffectiveBKW.Examples.Chebyshev"
label = "Beraha–Kahane–Weiss with bounds, order two: the rows of 1/(1 − 2tz + z²)"

[[theorems]]
name = "RealRooted.EffectiveBKW.Tiling4.polynomial_roots"
module = "RealRooted.EffectiveBKW.Tiling4.Roots"
label = "Beraha–Kahane–Weiss with bounds: 4 × n tilings by unit squares and 2 × 2 squares"

[[theorems]]
name = "RealRooted.EffectiveBKW.PathCube.row_splits_nodup"
module = "RealRooted.EffectiveBKW.PathCube.Roots"
label = "Beraha–Kahane–Weiss with bounds, order four: a family defined by a 4 × 4 matrix"

[[theorems]]
name = "RealRooted.Toeplitz.isLimitOfZeros_hessenbergSymbol_iff_of_factorization"
module = "RealRooted.Toeplitz.HessenbergSpectrum"
label = "Schmidt–Spitzer for normalized Hessenberg symbols, including root collisions"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.isLimitOfZeros_iff_frequently_hessenbergSymbol"
module = "RealRooted.Toeplitz.HessenbergSpectrum"
label = "Global equality of liminf and limsup zero limits for normalized Hessenberg symbols"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.eventually_not_splits_of_hessenbergModulusTie"
module = "RealRooted.Toeplitz.HessenbergSpectrum"
label = "Nonreal smallest-modulus ties force late real Hessenberg sections to be not real-rooted"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.isLimitOfZeros_hessenbergSymbol_iff_of_ne_zero"
module = "RealRooted.Toeplitz.HessenbergNormalization"
label = "Schmidt–Spitzer for arbitrary Hessenberg symbols, including collisions"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.frequently_isRoot_hessenbergSymbol_iff_of_ne_zero"
module = "RealRooted.Toeplitz.HessenbergNormalization"
label = "The limsup zero-limit set for arbitrary Hessenberg symbols is the smallest-modulus tie set"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.isLimitOfZeros_iff_frequently_hessenbergSymbol_of_ne_zero"
module = "RealRooted.Toeplitz.HessenbergNormalization"
label = "Liminf and limsup zero limits agree for arbitrary Hessenberg symbols"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.eventually_not_splits_hessenbergSymbol_of_ne_zero"
module = "RealRooted.Toeplitz.HessenbergNormalization"
label = "A nonreal smallest-modulus tie forces late real Hessenberg sections to be nonsplit"
objects = ["Hessenberg Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.isLimitOfZeros_bandedSymbol_iff"
module = "RealRooted.Toeplitz.BandedSchmidtSpitzer"
label = "Schmidt–Spitzer for arbitrary bands, including root collisions"
objects = ["Banded Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.frequently_isRoot_bandedSymbol_iff"
module = "RealRooted.Toeplitz.BandedSchmidtSpitzer"
label = "The limsup zero-limit set of arbitrary bands is the central-modulus tie set"
objects = ["Banded Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.isLimitOfZeros_iff_frequently_bandedSymbol"
module = "RealRooted.Toeplitz.BandedSchmidtSpitzer"
label = "Liminf and limsup zero limits agree for arbitrary bands"
objects = ["Banded Toeplitz matrices"]

[[theorems]]
name = "RealRooted.Toeplitz.eventually_not_splits_bandedSymbol"
module = "RealRooted.Toeplitz.BandedSchmidtSpitzer"
label = "A nonreal central tie forces late real banded sections to be nonsplit"
objects = ["Banded Toeplitz matrices"]

-->

<!-- realrooted-catalog-content -->
# Limits of zeros of recursive families

The zeros of $f_n=\sum_k\alpha_k\beta_k^n$ accumulate where two or more dominant bases have equal
modulus or where the dominant coefficient vanishes. For polynomials given by a linear
recurrence, a nonreal accumulation point shows that the late members are not real-rooted.

## Results

A point $z_0$ is a *limit of zeros* of $(F_n)$ if every ball around $z_0$ contains a zero of $F_n$
for all large $n$. Let $f_n=\sum_{k\in s}\alpha_k\beta_k^n$ with $s$ finite and $\alpha_k,\beta_k$
analytic at $z_0$. A base $\beta_i$ is *dominant* at $z_0$ if $|\beta_i(z_0)|=\max_{k\in
s}|\beta_k(z_0)|$, and *strictly dominant* if it is the unique base attaining this maximum.

**Theorem (Beraha–Kahane–Weiss, Sokal).** [@Sokal2004ChromaticRoots, Thm. 1.5] The point
$z_0$ is a limit of zeros of $(f_n)$ in each of these cases:

- at least two bases have maximal modulus at $z_0$, provided the data are analytic on a
  domain $D$ containing $z_0$, no coefficient or base is identically zero on $D$, and there
  are no distinct bases related on $D$ by a constant factor of modulus one that
  dominate on a nonempty open subset. Coefficients may vanish at $z_0$;
- one base $\beta_i\ne0$ is strictly dominant at $z_0$, and $\alpha_i(z_0)=0$ while $\alpha_i$
  does not vanish identically near $z_0$.

For exactly two dominant bases, the conclusion also holds if the other bases are strictly smaller,
the coefficients of the dominant terms and the dominant bases are nonzero at $z_0$, and the ratio of
the two dominant bases is nonconstant near $z_0$. The finite-sum theorem also covers three or more
dominant bases ([RealRooted #2158](https://github.com/PerAlexandersson/RealRooted/issues/2158)).

Conversely, at a limit of zeros two bases have equal maximal modulus, or the strictly dominant
coefficient vanishes, or all bases vanish.

**Corollary (order-two recurrences).** Let $W_{n+2}=A\,W_{n+1}+B\,W_n$ with characteristic roots
$u\ne v$ near $z_0$. If $|u(z_0)|=|v(z_0)|$, $u/v$ is not constant and both coefficients of
$W_n=c_uu^n+c_vv^n$ are nonzero at $z_0$, then $z_0$ is a limit of zeros. If $|u(z_0)|\ne
|v(z_0)|$ and the dominant coefficient is nonzero, it is not. If real polynomials $W_n$ have a
nonreal limit of zeros, then $W_n$ is not real-rooted for all large $n$.

**Corollary (Schmidt–Spitzer, Hessenberg case).**
[Schmidt and Spitzer (1960), Theorem 1](https://doi.org/10.7146/math.scand.a-10588).
Let $Q\in\mathbb C[z]$ have $Q(0)\ne0$ and degree at least two, put $b(z)=Q(z)/z$, and let $P_n(t)$
be the characteristic polynomial of its $n\times n$ Toeplitz section. Order the roots of
$Q(z)-tz$ by modulus, counting multiplicities. Then $t$ is a limit of zeros exactly when
$|z_1(t)|=|z_2(t)|$.
The liminf and subsequential limsup notions agree at every parameter, including all root
collisions. We obtain the simple-root case from the BKW theorem above, exclude a unique simple
smallest root by its isolated residue, and include collisions by approximation with simple-root
ties. For real $Q$, a nonreal tie forces every sufficiently late $P_n$ to fail to split over
$\mathbb R$. For $c=Q(0)\ne0$, replacing $Q(z)$ by $c^{-1}Q(cz)$ reduces to the
normalized case by diagonal similarity; all inverse roots are rescaled by $c^{-1}$,
so the modulus ties are preserved. No exceptional parameters or root-branch hypotheses remain.

For general bands $b(z)=Q(z)/z^r$ with $r,s\ge1$, $Q(0)\ne0$, and $\deg Q=r+s$,
let $P_n(t)$ be the characteristic polynomial of the $n\times n$ Toeplitz section.
We prove the spectral characterization at every parameter, including root collisions:
ordering the roots of $Q(z)-tz^r$ by modulus, $t$ is a limit of zeros exactly when
$|z_r(t)|=|z_{r+1}(t)|$. The liminf and subsequential limsup notions agree.
For real $Q$, a nonreal central tie forces every sufficiently late
$P_n$ to fail to split over $\mathbb R$.
At simple-root parameters we apply BKW to the Widom expansion for primitive symbols. For
arbitrary support, we write $Q(z)=Q_0(z^d)$ and $r=d r_0$, where
$d=\gcd(r,\gcd\operatorname{supp}Q)$.
Each reduced inverse root has $d$ distinct lifts of equal modulus, so the central tie descends
to the reduced symbol. The Toeplitz section separates into residue blocks, which lift the reduced
zero limits to the original symbol. At a collision we pass to the coordinate $t=t_0+u^{N!}$, in
which the roots are analytic. The Widom coefficient of a subset $I$ equals
$\prod_{i\in I}\alpha_i^s/\prod_{i\in I,\,j\notin I}(\alpha_i-\alpha_j)$, so at a strict
central gap it stays analytic and nonzero, and the maximum modulus principle excludes late zeros.
At a central tie, ties at simple-root parameters accumulate at $t_0$: otherwise the ratio of two
subset products would have an interior maximum of modulus one
([RealRooted #2529](https://github.com/PerAlexandersson/RealRooted/issues/2529)).

**Theorem (Wang–Zhang).** [@WangZhang2017RootGeometryIII, Thm. 2.1] Let $a,b,c,d>0$, $W_0=1$,
$W_1=x$ and $W_{n+2}=(ax+b)\,W_{n+1}+(cx+d)\,W_n$. Then every $W_n$ is real-rooted if and only
if $ad\le bc$.

**Version with explicit bounds.** [@Torres2026x, Prop. 5.7, Thm. 7.1] We use sign changes to prove
real-rootedness for every $n$. Write $P_n=2\operatorname{Re}(A\lambda^n) +r_n$ on an interval $J$
with a conjugate pair $\lambda,\bar\lambda$. If $|r_n|<2|A\lambda^n|$ on $J$ for $n\ge N$, then
$P_n$ has the sign of $\cos\varphi$ wherever the phase $\varphi=\arg(A\lambda^n)$ is a multiple of
$\pi$, so consecutive multiples give sign changes. Counting sign changes up to the degree gives
simple real zeros in $J$. The remaining rows $n<N$ are checked exactly. This is the method of
Torres's proof of the zig-zag Eulerian conjecture, with an explicit bound $N$ for the remainder
estimate. Applications: the Chebyshev rows of $1/(1-2tz+z^2)$, the tilings of a $4\times n$ strip by
$1\times1$ and $2\times2$ squares (with generating function
$(1-tz)/(1-(1+t)z-(2t+t^2)z^2+(t^2+t^3)z^3)$), and a four-state transfer family $1,\ 1+t,\
1+4t+t^2,\ 1+11t+11t^2+t^3,\dots$ with an exact bound on the remainder.

## Use

This is the standard tool for showing that a recursive family is not real-rooted: one exhibits
a nonreal point where the two characteristic roots have equal modulus. For $ad>bc$ this gives
the "only if" direction of the Wang–Zhang theorem.

## References

[@Sokal2004ChromaticRoots, Thm. 1.5], which generalizes the Beraha–Kahane–Weiss theorem;
[@WangZhang2017RootGeometryIII, Thm. 2.1]; [@Torres2026x, Prop. 5.7, Thm. 7.1] for the
effective version.
<!-- /realrooted-catalog-content -->
-/
