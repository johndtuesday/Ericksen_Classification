import AppendixJ.PivotBound

open Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot
open MvPolynomial

example : List.ofFn selected = [0,7,18,40,44,52,79] := by decide
example : List.ofFn five = [28,41,76,109,110] := by decide
example : List.ofFn cubicIndices = [32,35,53,80,113,192] := by decide

example (s u a : ℂ) (c : Chart s u a) :
    C (lead s u a) * row178 s u a - C ((r s u a+3)/2) * row55 s u a =
      C (48*lead s u a)*(X 3 : MvPolynomial (Fin 7) ℂ)^2 := pencil_difference c

example (s u : ℝ) (a : ℂ) (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2))
    (data : Coefficients s u a) : Section.CubicData (Section.shortSystem s u a)
      (Angle.input spec) a := fixed spec reg data

example : AllChecks → Jet.finiteTests := Pivot.finite

#print axioms Pivot.row_zero
#print axioms Pivot.reduction
#print axioms Pivot.Approx.transfer
#print axioms Pivot.powers
#print axioms Pivot.normalized
#print axioms Pivot.fixed
#print axioms Pivot.missing_point
#print axioms Pivot.finite
