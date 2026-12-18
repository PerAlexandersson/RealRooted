module

public import RealRooted.ParkingFunctions.Descents.Basic
public import RealRooted.ParkingFunctions.Descents.ExactDescentTransfer
public import RealRooted.ParkingFunctions.Descents.Literal
public import RealRooted.ParkingFunctions.Descents.LiteralRecurrence
public import RealRooted.ParkingFunctions.Descents.OrdinaryTransfer

/-!
# Descents of parking functions

<!-- realrooted-catalog
version = 1
kind = "landmark"
section = "families"
slug = "parking-function-descents"
formalized = "2026-09-13"
references = ["DiaconisHicks2017"]
authors = ["Diaconis", "Hicks"]
years = [2017]

[[definitions]]
name = "RealRooted.ParkingFunctions.parkingDescentPolynomial"
module = "RealRooted.ParkingFunctions.Descents.Basic"
label = "Parking functions counted by descents"

[[definitions]]
name = "RealRooted.ParkingFunctions.literalWordDescentPolynomial"
module = "RealRooted.ParkingFunctions.Descents.Literal"
label = "Words counted by descents"

[[theorems]]
name = "RealRooted.ParkingFunctions.succ_mul_card_parkingFunctions_wordDescentSet_eq_card_words"
module = "RealRooted.ParkingFunctions.Descents.ExactDescentTransfer"
label = "Diaconis–Hicks equidistribution for each descent set"

[[theorems]]
name = "RealRooted.ParkingFunctions.succ_nsmul_parkingDescentPolynomial_eq_literalWord"
module = "RealRooted.ParkingFunctions.Descents.OrdinaryTransfer"
label = "The word enumerator is $n+1$ times the parking-function enumerator"

[[theorems]]
name = "RealRooted.ParkingFunctions.literalWordDescentPolynomial_splits"
module = "RealRooted.ParkingFunctions.Descents.LiteralRecurrence"
label = "Word descent polynomials are real-rooted for every nonempty finite alphabet"
objects = ["Word descent polynomials"]

[[theorems]]
name = "RealRooted.ParkingFunctions.parkingDescentPolynomial_splits"
module = "RealRooted.ParkingFunctions.Descents.OrdinaryTransfer"
label = "Parking-function descent polynomials are real-rooted"
objects = ["Parking-function descent polynomials"]
symcat = "parkingFunctionDescentsRealRooted"
headline = true
-->

<!-- realrooted-catalog-content -->
# Descents of parking functions

We compare parking functions of length $n$ with words of length $n$ on
$\{0,\dotsc,n\}$. In either case, a descent is a position $i$ with $w_i>w_{i+1}$.

## Results

For each descent set, we prove that there are $n+1$ times as many words as parking
functions. This is the counting form of the equidistribution theorem of P. Diaconis
and A. Hicks [@DiaconisHicks2017]. Since the word descent polynomial has only real
zeros, so does the parking-function descent polynomial.

## References

[@DiaconisHicks2017].
<!-- /realrooted-catalog-content -->
-/
