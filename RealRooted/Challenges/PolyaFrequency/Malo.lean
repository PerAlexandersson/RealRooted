module

public import RealRooted.Hadamard.Consequences

/-!
# Maló's theorem

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "theorems"
slug = "malo-theorem"
formalized = "2026-09-26"
references = ["GarloffWagner1996"]
authors = ["Maló"]
years = [1895]
symcat = "hadamardProductTheorems"

[[theorems]]
name = "RealRooted.maloToeplitzHadamard_isTotallyNonneg"
module = "RealRooted.Hadamard.Consequences"
label = "Maló: entrywise products of totally nonnegative finite Toeplitz matrices are TN"
headline = true

[[theorems]]
name = "RealRooted.garloffWagnerHadamardNonnegRealRooted_of_nonnegStrictInterl"
module = "RealRooted.Hadamard.Consequences"
label = "Maló: Hadamard products of real-rooted nonnegative polynomials are real-rooted"

[[theorems]]
name = "Matrix.IsTotallyNonneg.hadamard_det_of_card_le_two"
module = "RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg"
label = "Entrywise products of TN matrices have nonnegative minors of order ≤ 2"
-->

<!-- realrooted-catalog-content -->
# Maló's theorem

If two real-rooted polynomials have nonnegative coefficients, then so does their coefficientwise
product, and it is zero or again real-rooted. Equivalently, the entrywise product of two totally
nonnegative Toeplitz matrices with finitely supported diagonals is totally nonnegative.

## Results

For $f=\sum_kf_kx^k$ and $g=\sum_kg_kx^k$ the *Hadamard product* is
$f\ast g=\sum_kf_kg_kx^k$. For a sequence $(a_k)_{k\ge0}$ let
$\operatorname{Toep}(a)=(a_{i-j})_{i,j\ge0}$ be the lower triangular Toeplitz matrix, with
$a_{i-j}=0$ for $j>i$. A matrix is [totally nonnegative](rr:totally-nonnegative-matrices) if
all its minors are nonnegative.

**Theorem (Maló).** Let $f,g\ne0$ be real-rooted polynomials with nonnegative coefficients. Then
$f\ast g$ has nonnegative coefficients and is either zero or real-rooted with all zeros
$\le0$.

**Theorem (Maló, Toeplitz form).** Let $f,g$ be real polynomials with coefficient sequences
$(f_k)$ and $(g_k)$. If $\operatorname{Toep}(f_k)$ and $\operatorname{Toep}(g_k)$ are totally
nonnegative, then so is their entrywise product $\operatorname{Toep}(f_kg_k)$.

The finite support matters: the entrywise product of two arbitrary totally nonnegative
matrices need not be totally nonnegative, although its minors of order at most two are still
nonnegative.

## Proof

By the [Aissen–Schoenberg–Whitney theorem](rr:aissen-schoenberg-whitney),
$\operatorname{Toep}(f_k)$ is totally nonnegative exactly when $f$ has nonnegative coefficients
and is zero or real-rooted, so the two theorems are equivalent. Dividing the coefficients of $f$
by $k!$ preserves this property, and Schur's theorem on $\sum_kk!\,a_kb_kx^k$ then gives the
Hadamard product, as in Garloff and Wagner [@GarloffWagner1996, Thm. 4(a)].

## References

E. Maló, “Note sur les équations algébriques dont toutes les racines sont réelles,”
*Journal de Mathématiques Spéciales* (4) 4 (1895), 7–10; [@GarloffWagner1996]. See also
[Hadamard products and Schur–Szegő composition](rr:hadamard-products) and
[Hadamard products](sf:hadamardProductTheorems) on symmetricfunctions.com.
<!-- /realrooted-catalog-content -->
-/
