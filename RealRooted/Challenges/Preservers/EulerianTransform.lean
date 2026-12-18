module

public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.SymmetricDecomposition.EulerianTransform

/-!
# The Eulerian transformation

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = "Brändén–Jochemko (2022), Conjecture 1"
section = "theorems"
slug = "eulerian-transformation"
formalized = "2026-10-09"
references = ["BrandenJochemko2022", "Athanasiadis2025EulerianTransformation"]
authors = ["Brändén", "Jochemko", "Athanasiadis"]
years = [2022, 2025]

[[definitions]]
name = "RealRooted.EulerianTransform.image"
module = "RealRooted.SymmetricDecomposition.EulerianTransform"
label = "Images of the monomials"

[[definitions]]
name = "RealRooted.EulerianTransform.transform"
module = "RealRooted.SymmetricDecomposition.EulerianTransform"
label = "Eulerian transformation"

[[definitions]]
name = "Polynomial.magicExpansion"
module = "RealRooted.Mathlib.Algebra.Polynomial.BasisTransform"
label = "Expansion in the basis $t^k(1+t)^{d-k}$"

[[definitions]]
name = "RealRooted.EulerianTransform.binomial"
module = "RealRooted.SymmetricDecomposition.EulerianTransform"
label = "Binomial Eulerian polynomials"

[[theorems]]
name = "RealRooted.EulerianTransform.transform_magicExpansion_isPF"
module = "RealRooted.SymmetricDecomposition.EulerianTransform"
label = "Nonnegative combinations of $t^k(1+t)^{d-k}$ have real-rooted Eulerian images"
headline = true
symcat = "eulerianTransformation"

[[theorems]]
name = "RealRooted.EulerianTransform.transform_magicExpansion_interl"
module = "RealRooted.SymmetricDecomposition.EulerianTransform"
label = "The images of $(1+t)^d$ and $t^d$ give the two interlacing bounds"
-->

<!-- realrooted-catalog-content -->
# The Eulerian transformation

We define the linear map $T$ by $T(1)=1$ and $T(t^n)=tA_n(t)$ for $n\ge 1$,
where $A_n$ counts permutations of length $n$ by descents.

## Results

Let $f(t)=\sum_{k=0}^d c_k t^k(1+t)^{d-k}$ with $c_k\ge 0$. We prove that $T(f)$
is zero or has only real nonpositive zeros, as conjectured in [@BrandenJochemko2022, Conj. 1].
We also prove the interlacing bounds $T((1+t)^d)\ll T(f)\ll T(t^d)$.

## References

[@BrandenJochemko2022, Conj. 1] and [@Athanasiadis2025EulerianTransformation, Thm. 1(a)].
<!-- /realrooted-catalog-content -->
-/
