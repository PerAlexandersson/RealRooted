module

public import RealRooted.BrandenVecchi.ChowAugmented

/-!
# Augmented Chow and Chow–Eulerian polynomials

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "augmented-chow"
formalized = "2026-12-17"
references = ["BrandenVecchi2025x"]
authors = ["Brändén", "Vecchi"]
years = [2025]

[[definitions]]
name = "RealRooted.BrandenVecchi.chowEulerian"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Chow–Eulerian polynomials"

[[definitions]]
name = "RealRooted.BrandenVecchi.augmentedChowPolynomial"
module = "RealRooted.BrandenVecchi.ChowAugmented"
label = "Augmented Chow polynomials"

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
-->

<!-- realrooted-catalog-content -->
# Augmented Chow and Chow–Eulerian polynomials

Let $R=(r_{nk})_{n,k\ge 0}$ be a totally nonnegative lower unitriangular matrix.
We form the augmented Chow polynomials $G_n(t)=\sum_{k=0}^n r_{nk}A_k(t)$ from its
Chow–Eulerian polynomials $A_k(t)$.

## Results

We prove that each $G_n$ and $A_n$ is zero or real-rooted, as in
[@BrandenVecchi2025x, Thm. 4.19]. We have $G_n\ll G_{n+1}$ for $n\ge 0$ and
$A_n\ll A_{n+1}$ for $n\ge 1$. We allow zero polynomials in both interlacing relations.

## References

[@BrandenVecchi2025x, Thm. 4.19]. See also [Chow polynomials](rr:chow-polynomials).
<!-- /realrooted-catalog-content -->
-/
