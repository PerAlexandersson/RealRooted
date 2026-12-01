module

import RealRooted.MultiplierSequence.BinomialPower.FractionalEulerInequality
import RealRooted.MultiplierSequence.BinomialPower.Interlacing
import RealRooted.MultiplierSequence.BinomialPower.ModifiedLaguerre

/-!
# Real powers of binomial coefficients

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "binomial-powers"
formalized = "2026-12-01"
references = ["KabluchkoMarynych2026x"]
authors = ["Kabluchko", "Marynych"]
years = [2026]

[[definitions]]
name = "RealRooted.BinomialPower.binomialPowerPolynomial"
module = "RealRooted.MultiplierSequence.BinomialPower.Basic"
label = "$P_{n,γ}(x) = ∑_k \\binom{n}{k}^γ x^k$ for real $γ$"

[[definitions]]
name = "RealRooted.BinomialPower.modifiedLaguerre"
module = "RealRooted.MultiplierSequence.BinomialPower.Basic"
label = "$Q_{n,s}(x) = ∑_k (-1)^k \\binom{n}{k} x^k/(k!)^s$ for real $s$"

[[definitions]]
name = "RealRooted.BinomialPower.fractionalEuler"
module = "RealRooted.MultiplierSequence.BinomialPower.FractionalEuler"
label = "$D^s(∑_k c_k x^k) = ∑_k k^s c_k x^k$"

[[theorems]]
name = "RealRooted.BinomialPower.binomialPowerPolynomial_roots"
module = "RealRooted.MultiplierSequence.BinomialPower.BinomialPower"
label = "For real $γ ≥ 2$, $P_{n,γ}$ has $n$ simple negative roots"
headline = true
objects = ["Powers of binomial coefficients"]
symcat = "binomialPowerRealRooted"

[[theorems]]
name = "RealRooted.BinomialPower.strictInterl_binomialPowerPolynomial_succ"
module = "RealRooted.MultiplierSequence.BinomialPower.Interlacing"
label = "For real $γ ≥ 2$, the roots of $P_{n,γ}$ and $P_{n+1,γ}$ strictly interlace"
objects = ["Powers of binomial coefficients"]
property = "interlacing"

[[theorems]]
name = "RealRooted.BinomialPower.isMultiplierSequence_reciprocalFactorialPower"
module = "RealRooted.MultiplierSequence.BinomialPower.ModifiedLaguerre"
label = "For real $s ≥ 1$, $(1/(k!)^s)_{k≥0}$ is a multiplier sequence"

[[theorems]]
name = "RealRooted.BinomialPower.modifiedLaguerre_roots"
module = "RealRooted.MultiplierSequence.BinomialPower.ModifiedLaguerre"
label = "For real $s ≥ 1$, $Q_{n,s}$ has $n$ simple positive roots"

[[theorems]]
name = "RealRooted.BinomialPower.integral_eval_mul_fractionalEuler_nonpos"
module = "RealRooted.MultiplierSequence.BinomialPower.FractionalEulerInequality"
label = "If $v(0) = v(r) = 0$, $r > 0$ and $1 ≤ s ≤ 2$, then $∫_0^r v\\,D^s v\\,dx/x ≤ 0$"
-->

<!-- realrooted-catalog-content -->

# Real powers of binomial coefficients

Kabluchko and Marynych [@KabluchkoMarynych2026x] determined the real exponents $\gamma$ for which
$\sum_k\binom{n}{k}^{\gamma}x^k$ is real-rooted for all $n$: exactly $\gamma\in\{1\}\cup[2,\infty)$.
We formalize the sufficiency directions.

## Results

For a nonnegative integer $n$ and real $s$ and $\gamma$, let
$$P_{n,\gamma}(x)=\sum_{k=0}^{n}\binom{n}{k}^{\gamma}x^k,\qquad
Q_{n,s}(x)=\sum_{k=0}^{n}(-1)^k\binom{n}{k}\frac{x^k}{(k!)^s}.$$
For integer $\gamma$, real-rootedness of $P_{n,\gamma}$ already follows from the Hadamard product
theorem. The necessity directions, which use asymptotics, and the results on the Le Roy function
are not formalized.

**Theorem.** [@KabluchkoMarynych2026x, Props. 3.2, 4.2, 4.3 and 5.1] Let $s\ge1$ and
$\gamma\ge2$ be real.

- $Q_{n,s}$ has $n$ simple positive roots.
- $(1/(k!)^s)_{k\ge0}$ is a [multiplier sequence](rr:multiplier-sequences).
- $P_{n,\gamma}$ has $n$ simple negative roots.
- The roots of $P_{n,\gamma}$ and $P_{n+1,\gamma}$ strictly interlace and have no root in common.

For a real polynomial $v=\sum_kc_kx^k$ let $D^sv=\sum_kk^sc_kx^k$; for $s=1$ this is
$x\,\frac{d}{dx}$.

**Lemma.** [@KabluchkoMarynych2026x, Lemma 2.1] If $r>0$, $v(0)=v(r)=0$ and $1\le s\le2$, then
$$\int_0^r v(x)\,D^sv(x)\,\frac{dx}{x}\le0.$$

## Proof

For $1<s<2$ the operator $D^s$ has the integral representation
$$C_sD^sv(x)=\int_0^\infty\bigl(v(e^{-h}x)-v(x)+h\,Dv(x)\bigr)\frac{dh}{h^{1+s}},\qquad
C_s=\int_0^\infty\bigl(e^{-h}-1+h\bigr)\frac{dh}{h^{1+s}}>0.$$
The map $v\mapsto v(e^{-h}\,\cdot)$ does not increase the norm of $L^2([0,r],dx/x)$ on functions
vanishing at $0$, and $\int_0^rv\,Dv\,dx/x=0$ when $v(0)=v(r)=0$. The Cauchy–Schwarz inequality
gives the lemma; integration by parts treats $s=1$ and $s=2$.

The coefficients of $Q=Q_{n,s}$ give $D^s(DQ)=x(DQ-nQ)$. If $Q(r)=Q'(r)=0$ with $r>0$, the lemma
applied to $v=DQ$ contradicts $\int_0^r\bigl(v^2+\tfrac n2Q^2\bigr)dx>0$. So positive roots of
$Q_{n,s}$ are simple for $1\le s\le2$. The set of such $s$ for which $Q_{n,s}$ has $n$ simple
positive roots is closed by continuity of roots, open since simple roots persist, and contains
the Laguerre case $s=1$; hence it is all of $[1,2]$. Schur–Szegő composition adds exponents and
preserves simple positive roots, which reaches every $s\ge1$. The Pólya–Schur theorem then gives
the multiplier sequence.

For $\gamma=s+1$, let $R_n$ be the reversal of $Q_{n,s}(-x)$ and $T_s$ the diagonal operator
$x^k\mapsto x^k/(k!)^s$. Then $R_{n+1}'=(n+1)R_n$ and $T_sR_n=(n!)^{-s}P_{n,\gamma}$. Rolle's
theorem gives strict interlacing of $R_n$ and $R_{n+1}$, and $T_s$ preserves simple real roots
and strict interlacing.

## References

[@KabluchkoMarynych2026x, Lemma 2.1 and Props. 3.1–5.1]
<!-- /realrooted-catalog-content -->
-/
