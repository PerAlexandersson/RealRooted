module

public import RealRooted.MultivariateStability.MorrisEigenEquation
public import RealRooted.MultivariateStability.MorrisReduced

/-!
# Real-rootedness for a variation of the Morris constant term

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "morris-constant-term"
formalized = "2026-12-29"
references = ["LiuZhang2026bx"]
authors = ["Feihu Liu", "Zihao Zhang"]
years = [2026]

[[definitions]]
name = "RealRooted.LiuZhang.morrisConstantTermPolynomial"
module = "RealRooted.MultivariateStability.MorrisConstantTerm"
label = "The constant term $F_{m,q}(b) = \\operatorname{CT}_z ∏_{r,i} (1 + b_r z_i) / Δ_m(z)^2$"

[[definitions]]
name = "RealRooted.LiuZhang.morrisBivariateConstantTermPolynomial"
module = "RealRooted.MultivariateStability.MorrisSpecialization"
label = "The constant term $H_m(y, w) = \\operatorname{CT}_z ∏_i (z_i+y)^m (z_i+w)^m / Δ_m^2$"

[[definitions]]
name = "RealRooted.LiuZhang.morrisHStar"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "The polynomial $h^*_{m+2}(y) = H_m(y, 1)$"

[[definitions]]
name = "RealRooted.LiuZhang.morrisGamma"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "The gamma coefficients $γ_{m,j}$"

[[definitions]]
name = "RealRooted.LiuZhang.morrisReducedPolynomial"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "The reduced polynomial $A_m(y) = ∑_j γ_{m,j} y^j (1+y)^{2e-2j}$"

[[theorems]]
name = "RealRooted.LiuZhang.MvRealStable.morrisConstantTermPolynomial"
module = "RealRooted.MultivariateStability.MorrisEigenEquation"
label = "Liu–Zhang: $F_{m,q}$ is real stable for $q ≥ 2m - 2$"

[[theorems]]
name = "RealRooted.LiuZhang.MvRealStable.morrisBivariateConstantTermPolynomial"
module = "RealRooted.MultivariateStability.MorrisEigenEquation"
label = "Liu–Zhang: $H_m(y, w)$ is real stable"

[[theorems]]
name = "RealRooted.LiuZhang.morrisHStar_eq_X_pow_mul"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "Gamma structure: $h^*_{m+2}(y) = y^N A_m(y)$"

[[theorems]]
name = "RealRooted.LiuZhang.morrisGamma_pos"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "The gamma coefficients $γ_{m,j}$, $0 ≤ j ≤ e$, are positive"

[[theorems]]
name = "RealRooted.LiuZhang.splits_morrisHStar"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "Liu–Zhang: $h^*_{m+2}$ is nonzero and real-rooted"

[[theorems]]
name = "RealRooted.LiuZhang.splits_morrisReducedPolynomial"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "Liu–Zhang: the reduced polynomial $A_m$ is real-rooted"
headline = true

[[theorems]]
name = "RealRooted.LiuZhang.neg_of_isRoot_morrisReducedPolynomial"
module = "RealRooted.MultivariateStability.MorrisReduced"
label = "Every zero of $A_m$ is negative"
-->

<!-- realrooted-catalog-content -->
# Real-rootedness for a variation of the Morris constant term

Xin and Zhang studied constant terms related to the Ehrhart polynomial of the Birkhoff
polytope and conjectured that the resulting $h^*$-polynomials are real-rooted and
$\gamma$-positive. Liu and Zhang proved this with a stability-preserving flow on symmetric
polynomials. We prove their real-rootedness and $\gamma$-positivity results for the
constant-term form of $h^*$.

## Results

Let $\Delta_m(z)=\prod_{i<j}(z_i-z_j)$, and let $\operatorname{CT}_z$ be the constant term in
the iterated Laurent series field in $z_1,\dotsc,z_m$, with $z_m$ outermost. Define
$$
F_{m,q}(b_1,\dotsc,b_q)=\operatorname{CT}_z\frac{\prod_{r=1}^q\prod_{i=1}^m(1+b_rz_i)}
{\Delta_m(z)^2},\qquad
H_m(y,w)=\operatorname{CT}_z\frac{\prod_{i=1}^m(z_i+y)^m(z_i+w)^m}{\Delta_m(z)^2},
$$
polynomials with rational coefficients. A real polynomial is
[real stable](rr:real-stability) if it has no zero with all variables in the open upper
half-plane.

**Theorem (Liu–Zhang).** [@LiuZhang2026bx, Thm. 5.6 and Prop. 5.7] If $q\ge2m-2$, then
$F_{m,q}$ is real stable. The polynomial $H_m(y,w)$ is real stable.

Put $h^*_{m+2}(y)=H_m(y,1)$, $N=\lfloor(m+1)^2/4\rfloor$ and $e=\lfloor m^2/4\rfloor$. Let
$\gamma_{m,j}$ be the coefficient of $s^{N+j}t^{2e-2j}$ in the polynomial $G_m(s,t)$ with
$H_m(y,w)=G_m(yw,y+w)$, and
$$
A_m(y)=\sum_{j=0}^{e}\gamma_{m,j}\,y^j(1+y)^{2e-2j}.
$$

**Proposition (gamma structure).** For every $m\ge0$ we have $h^*_{m+2}(y)=y^NA_m(y)$, and
the coefficients $\gamma_{m,j}$ are positive integers for $0\le j\le e$.

**Theorem (Liu–Zhang).** [@LiuZhang2026bx, Thm. 5.8] For every $m\ge0$, the polynomial
$h^*_{m+2}$ is nonzero and real-rooted, and $A_m$ is real-rooted with only negative zeros.

Consequently $A_m$ is $\gamma$-positive, palindromic and ultra log-concave.

Liu and Zhang define $h^*_{m+2}$ through the generating function of the constant terms of Xin
and Zhang and identify it with $H_m(y,1)$. We take the constant-term form as the definition;
the identification, which uses Xin's residue theorem, is not formalized here.

## Proof

For $q\ge2m-2$, the polynomial $F_{m,q}$ lies in the span of the monomial symmetric
polynomials below $\lambda=(m-1,m-1,\dotsc,1,1)$ in dominance order and satisfies the
eigenvalue equation of the Morris operator $D_q$. It is therefore the normalized eigenfunction
of the [Morris flow](rr:morris-flow), which is real stable. The polynomial $H_m$ is $(yw)^m$
times a specialization of $F_{m,2m}$, so it is real stable, and since it is homogeneous,
$H_m(y,1)$ is real-rooted. The gamma structure comes from expanding $G_m$ as a sum of
nonnegative integer weights over choices of terms.

## References

[@LiuZhang2026bx, Lemma 5.1, Thm. 5.6, Prop. 5.7 and Thm. 5.8]
<!-- /realrooted-catalog-content -->
-/
