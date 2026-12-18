module

public import RealRooted.CombinatorialExamples.BigDescents231321.Basic
public import RealRooted.CombinatorialExamples.BigDescents231321.Properties

/-!
# Big descents of permutations avoiding 231 and 321

<!-- realrooted-catalog
version = 1
kind = "conjecture"
conjecture = 'Elizalde–Rivera–Zhuang (2026), Conjecture 4.4, case $\Pi = \{231,321\}$'
section = "theorems"
slug = "big-descents-231-321"
formalized = "2026-12-06"
references = ["ElizaldeRiveraZhuang2026"]
authors = ["Elizalde", "Rivera", "Zhuang", "Yoon-Jong Lee"]
years = [2026]

[[definitions]]
name = "RealRooted.BigDescents231321.bigDescentPoly"
module = "RealRooted.CombinatorialExamples.BigDescents231321.Basic"
label = "Recurrence for permutations avoiding both 231 and 321"

[[theorems]]
name = "RealRooted.BigDescents231321.bigDescentPoly_eq_enumerator"
module = "RealRooted.CombinatorialExamples.BigDescents231321.Properties"
label = "The recurrence counts permutations by big descents"

[[theorems]]
name = "RealRooted.BigDescents231321.natDegree_bigDescentPoly"
module = "RealRooted.CombinatorialExamples.BigDescents231321.Properties"
label = 'The degree is $\lfloor n/3\rfloor$'

[[theorems]]
name = "RealRooted.BigDescents231321.hasSimpleNegativeRoots_bigDescentPoly"
module = "RealRooted.CombinatorialExamples.BigDescents231321.Properties"
label = "The big-descent polynomials for avoidance of 231 and 321 have simple negative zeros"
objects = ["Big-descent polynomials of permutations avoiding 231 and 321"]
symcat = "conjBigDescents"
headline = true

[[theorems]]
name = "RealRooted.BigDescents231321.root_bigDescentPoly_lt"
module = "RealRooted.CombinatorialExamples.BigDescents231321.Properties"
label = "Every zero is less than $-5/27$"

[[theorems]]
name = "RealRooted.BigDescents231321.strictInterlaces_bigDescentPoly_succ"
module = "RealRooted.CombinatorialExamples.BigDescents231321.Properties"
label = "Consecutive polynomials strictly interlace for $n ≥ 3$"
-->

<!-- realrooted-catalog-content -->
# Big descents of permutations avoiding 231 and 321

We count permutations of length $n$ avoiding both $231$ and $321$ by the number of
positions $i$ with $\pi(i)>\pi(i+1)+1$. Their enumerators satisfy
$B_{n+3}(t)=2B_{n+2}(t)-(1-t)B_n(t)$ with $B_0=B_1=1$ and $B_2=2$.

## Results

We prove that $B_n$ has $\lfloor n/3\rfloor$ distinct zeros, all less than $-5/27$.
This settles the case $\Pi=\{231,321\}$ of [@ElizaldeRiveraZhuang2026, Conj. 4.4].
For $n\ge 3$, the zeros of $B_n$ and $B_{n+1}$ strictly alternate.

## References

[@ElizaldeRiveraZhuang2026, Conj. 4.4]. We use
[Yoon-Jong Lee's proof](https://github.com/kpcpark/big-descents-real-rooted).
<!-- /realrooted-catalog-content -->
-/
