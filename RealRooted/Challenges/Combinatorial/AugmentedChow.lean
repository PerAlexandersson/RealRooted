module

public import RealRooted.BrandenVecchi.ChowAugmented
public import RealRooted.Xiao.DualChow

/-!
# Augmented Chow and Chow–Eulerian polynomials

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "augmented-chow"
formalized = "2026-12-17"
references = ["BrandenVecchi2025x"]
authors = ["Brändén", "Vecchi", "Xiao"]
years = [2025, 2026]

[[definitions]]
name = "RealRooted.BrandenVecchi.chowEulerian"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Chow–Eulerian polynomials"

[[definitions]]
name = "RealRooted.BrandenVecchi.augmentedChowPolynomial"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Augmented Chow polynomials"

[[definitions]]
name = "RealRooted.Xiao.dualChowPolynomial"
module = "RealRooted.Xiao.DualChow"
label = "Dual Chow polynomials"

[[definitions]]
name = "RealRooted.Xiao.dualAugmentedChowPolynomial"
module = "RealRooted.Xiao.DualChow"
label = "Dual right augmented Chow polynomials"

[[theorems]]
name = "RealRooted.BrandenVecchi.augmentedChowPolynomial_interl_succ_of_isTotallyNonneg"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Consecutive augmented Chow polynomials of a totally nonnegative matrix interlace"
objects = ["Augmented Chow polynomials of totally nonnegative matrices"]
property = "interlacing"
headline = true

[[theorems]]
name = "RealRooted.BrandenVecchi.chowEulerian_interl_succ_of_isTotallyNonneg"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Consecutive Chow–Eulerian polynomials interlace for $n ≥ 1$"
objects = ["Chow–Eulerian polynomials of totally nonnegative matrices"]
property = "interlacing"

[[theorems]]
name = "RealRooted.BrandenVecchi.augmentedChowPolynomial_eq_zero_or_splits_of_isTotallyNonneg"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Every augmented Chow polynomial is zero or real-rooted"

[[theorems]]
name = "RealRooted.BrandenVecchi.chowEulerian_eq_zero_or_splits_of_isTotallyNonneg"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Every Chow–Eulerian polynomial is zero or real-rooted"

[[theorems]]
name = "RealRooted.BrandenVecchi.chowEulerian_nonnegCoeffs_of_isTotallyNonneg"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Chow–Eulerian polynomials have nonnegative coefficients"

[[theorems]]
name = "RealRooted.Xiao.isPFPolynomial_dualChowPolynomial"
module = "RealRooted.Xiao.DualChow"
label = "Xiao: dual Chow polynomials of totally nonnegative matrices are Pólya frequency"

[[theorems]]
name = "RealRooted.Xiao.isPFPolynomial_dualAugmentedChowPolynomial"
module = "RealRooted.Xiao.DualChow"
label = "Xiao: dual right augmented Chow polynomials are Pólya frequency"

[[theorems]]
name = "RealRooted.Xiao.dualChowPolynomial_interl_dualAugmentedChowPolynomial"
module = "RealRooted.Xiao.DualChow"
label = "Xiao: the dual Chow polynomial interlaces the dual right augmented one"

[[theorems]]
name = "RealRooted.Xiao.dualChowPolynomial_interl_succ"
module = "RealRooted.Xiao.DualChow"
label = "Xiao: consecutive dual Chow polynomials interlace for $n ≥ 1$"
objects = ["Dual Chow polynomials of totally nonnegative matrices"]
property = "interlacing"
-->

<!-- realrooted-catalog-content -->
# Augmented Chow and Chow–Eulerian polynomials

Let $R=(r_{nk})_{n,k\ge 0}$ be a totally nonnegative lower unitriangular matrix.
We form the augmented Chow polynomials $G_n(t)=\sum_{k=0}^n r_{nk}A_k(t)$ from its
Chow–Eulerian polynomials $A_k(t)$.

## Results

We prove that each $G_n$ and $A_n$ has nonnegative coefficients and is zero or real-rooted,
as in [@BrandenVecchi2025x, Thm. 4.19]. We have $G_n\ll G_{n+1}$ for $n\ge 0$ and
$A_n\ll A_{n+1}$ for $n\ge 1$. We allow zero polynomials in all interlacing relations.

Q. Xiao defines dual Chow polynomials $H^*_n[R]$ and dual right augmented Chow polynomials
$F^*_n[R]$ through the incidence algebra of the chain. We use the formulas of his Theorem 3.3
as definitions: with $Q=DR^{-1}D$, where $D=\operatorname{diag}(1,-1,1,\dots)$, we set
$H^*_0[R]=1$, $x\,H^*_n[R]=A_n[Q]$ for $n\ge1$, and $F^*_n[R]=G_n[Q]$.

**Theorem (Xiao).** If $R$ is lower unitriangular and totally nonnegative, then $H^*_n[R]$ and
$F^*_n[R]$ have nonnegative coefficients and are zero or real-rooted, $H^*_n[R]\ll F^*_n[R]$, and
$H^*_n[R]\ll H^*_{n+1}[R]$ for $n\ge1$. This is Theorem 3.7 of Q. Xiao, *Dual Chow
polynomials of totally nonnegative matrices and posets*,
[arXiv:2612.26829](https://arxiv.org/abs/2612.26829). The proof shows that $Q$ is totally
nonnegative and applies the results of Brändén and Vecchi to $Q$.

## References

[@BrandenVecchi2025x, Thm. 4.19]; Q. Xiao,
[arXiv:2612.26829](https://arxiv.org/abs/2612.26829), Thm. 3.7. See also
[Chow polynomials](rr:chow-polynomials).
<!-- /realrooted-catalog-content -->
-/
