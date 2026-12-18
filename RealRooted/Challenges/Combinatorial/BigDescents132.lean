module

public import RealRooted.CombinatorialExamples.BigDescents132.Basic
public import RealRooted.CombinatorialExamples.BigDescents132.Identification
public import RealRooted.CombinatorialExamples.BigDescents132.Permutations
public import RealRooted.CombinatorialExamples.BigDescents132.Properties

/-!
# Big descents of 132-avoiding permutations

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = 'Elizalde–Rivera–Zhuang (2026), Conjecture 4.4, case $\Pi = \{132\}$'
section = "theorems"
slug = "big-descents-132"
formalized = "2026-12-06"
references = ["ElizaldeRiveraZhuang2026"]
authors = ["Elizalde", "Rivera", "Zhuang", "Yoon-Jong Lee"]
years = [2026]

[[definitions]]
name = "RealRooted.BigDescents132.Lee.bigDescentPoly"
module = "RealRooted.CombinatorialExamples.BigDescents132.Permutations"
label = "Big-descent enumerator for a set of forbidden patterns"

[[definitions]]
name = "RealRooted.BigDescents132.bigDescentPoly"
module = "RealRooted.CombinatorialExamples.BigDescents132.Basic"
label = "Recurrence for 132-avoiders"

[[theorems]]
name = "RealRooted.BigDescents132.bigDescentPoly_eq_enumerator"
module = "RealRooted.CombinatorialExamples.BigDescents132.Identification"
label = "The recurrence counts 132-avoiders by big descents"

[[theorems]]
name = "RealRooted.BigDescents132.hasSimpleNegativeRoots_bigDescentPoly"
module = "RealRooted.CombinatorialExamples.BigDescents132.Properties"
label = "The big-descent polynomials of 132-avoiders have only simple negative zeros"
objects = ["Big-descent polynomials of 132-avoiding permutations"]
symcat = "conjBigDescents"
headline = true

[[theorems]]
name = "RealRooted.BigDescents132.strictInterlaces_bigDescentPoly_succ"
module = "RealRooted.CombinatorialExamples.BigDescents132.Properties"
label = "Consecutive polynomials strictly interlace for $n ≥ 2$"
-->

<!-- realrooted-catalog-content -->
# Big descents of 132-avoiding permutations

We count permutations of length $n$ avoiding $132$ by their number of big descents.
A big descent is a position $i$ with $\pi(i)>\pi(i+1)+1$.

## Results

We identify the recurrence for $B_n(t)$ with this enumerator and prove that all its
zeros are simple and negative for every $n\ge 0$. This settles the case $\Pi=\{132\}$
of [@ElizaldeRiveraZhuang2026, Conj. 4.4]. For $n\ge 2$, the zeros of $B_n$ and
$B_{n+1}$ strictly alternate.

## References

[@ElizaldeRiveraZhuang2026, Conj. 4.4]. We use
[Yoon-Jong Lee's proof](https://github.com/kpcpark/big-descents-real-rooted).
<!-- /realrooted-catalog-content -->
-/
