module

import RealRooted.CombinatorialExamples.FussCatalanNNE

/-!
# NNE factors in Fuss–Catalan paths

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "families"
slug = "fuss-catalan-nne"
formalized = "2026-12-01"
references = ["Halper2026FussCatalan", "MetzgerFleetwood2026FussCatalan", "WangZhang2024"]
authors = ["Halper", "Metzger-Fleetwood", "Wang", "Zhang"]
years = [2024, 2026]

[[definitions]]
name = "RealRooted.FussCatalanNNE.binomialCore"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "The binomial sum $C_{n,k}$, with $C_{n,n}=1$"

[[definitions]]
name = "RealRooted.FussCatalanNNE.polynomial"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "Fuss–Catalan NNE polynomial defined by its closed formula"

[[theorems]]
name = "RealRooted.FussCatalanNNE.polynomial_isRealRooted"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "Fuss–Catalan NNE polynomials are nonzero and real-rooted"
headline = true
objects = ["Fuss–Catalan NNE polynomials"]
symcat = "fussCatalanNNERealRooted"

[[theorems]]
name = "RealRooted.FussCatalanNNE.polynomial_eq_dyck_multiple"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "Changing the Fuss parameter changes only a constant factor"

[[theorems]]
name = "RealRooted.FussCatalanNNE.roots_polynomial"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "The polynomials $W^{(m)}_{n,k}$ and $C_{n,k}$ have the same roots with multiplicity"

[[theorems]]
name = "RealRooted.FussCatalanNNE.polynomial_strictInterl_succ"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "For fixed $k ≥ 1$, consecutive sizes interlace"
objects = ["Fuss–Catalan NNE polynomials"]
property = "interlacing"

[[theorems]]
name = "RealRooted.FussCatalanNNE.sizePrefix_isGeneralizedSturmSeq"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "For fixed $k ≥ 1$, finite prefixes form generalized Sturm sequences"

[[theorems]]
name = "RealRooted.FussCatalanNNE.polynomial_sturmUnimodal"
module = "RealRooted.CombinatorialExamples.FussCatalanNNE"
label = "For fixed $n$, the sequence indexed by $k$ is Sturm-unimodal"
-->

<!-- realrooted-catalog-content -->

# NNE factors in Fuss–Catalan paths

The closed formulas for NNE factors in Fuss–Catalan paths give real-rooted polynomials.
We prove that consecutive sizes interlace and that the sequence indexed by $k$ is
Sturm-unimodal.

## Results

For integers $m\geq1$ and $1\leq k\leq n$, we define
$W^{(m)}_{n,k}(t)=k^{-1}\binom{mn}{k-1}C_{n,k}(t)$, where
$C_{n,k}(t)=\sum_{j\geq1}\binom{k}{j}\binom{n-k-1}{j-1}t^j$
for $n>k$, and $C_{n,n}(t)=1$.
Ryan Halper obtained this identity [@Halper2026FussCatalan]; Dawson
Metzger-Fleetwood independently found the same formula and real-rootedness proof
[@MetzgerFleetwood2026FussCatalan]. We formalize the closed-form polynomials;
the path-counting identity is not part of this formalization.

We prove that these polynomials are nonzero and real-rooted throughout the stated
range. Their root multisets are independent of $m$.
For fixed $k$, we have $W^{(m)}_{n,k}\ll W^{(m)}_{n+1,k}$ for $n\ge k$, including the
initial constant. Thus the sequence is a *generalized Sturm sequence*: consecutive polynomials
interlace, with equal degrees and shared roots allowed [@WangZhang2024, Thms. 8 and 11].
For fixed $n$, the sequence indexed by $k$ is *Sturm-unimodal*: with
$p=\lfloor(n+1)/2\rfloor$, we have $W^{(m)}_{n,k}\ll W^{(m)}_{n,k+1}$ for $1\le k<p$
and $W^{(m)}_{n,k+1}\ll W^{(m)}_{n,k}$ for $p\le k<n$.
When $n$ is odd, the two central polynomials are proportional.

## Proof

We use preservation under Hadamard products and interlacing of the polynomials that count
binary words by runs. See the [SymCat statement](sf:fussCatalanNNERealRooted)
and the related [Narayana families](rr:narayana).

## References

The closed formula and its independent discovery are credited above; the two
interlacing statements extend the Dyck-path results of Wang and Zhang.

<!-- /realrooted-catalog-content -->
-/
