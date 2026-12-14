import AppendixJ.QuadBound

open MvPolynomial Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot Ericksen.AppendixJ.Section
open Ericksen.AppendixJ.Quadratic

variable {s u : ℝ} {a : ℂ}

example (c : Chart s u a) :
    agrees (tangent s u a) (corrected s u a 0 156) 2 (C (firstFactor s u a)*X 5^2) :=
  row156 c

example (c : Chart s u a) (i : Fin 5) : Entry s u a i := entries c i

example (c : Chart s u a) :
    X 5^2 ∈ secondIdeal s u a ∧ X 1^4 ∈ secondIdeal s u a ∧ W^4 ∈ secondIdeal s u a :=
  ⟨(relations c).1,fourth c⟩

example (c : Chart s u a) (y : Fin 7 → ℂ) :
    y ∈ zeroLocus (secondIdeal s u a) ↔ y 5 = 0 ∧ y 1 = 0 ∧ y 2 + y 4 = 0 :=
  support_iff c y

example (c : Chart s u a) (x y l t : ℂ) :
    ![x,0,-l,y,l,0,t] ∈ zeroLocus (secondIdeal s u a) := by
  rw [support_iff c]
  simp

example (c : Chart s u a) : Outstanding s u a → Normal.Higher s u a := complete c
example : AllChecksQ → Normal.AllTests := Quadratic.previous
example : AllChecksQ → Jet.finiteTests := Quadratic.finite

#print axioms Quadratic.radial_second
#print axioms Quadratic.six
#print axioms Quadratic.into_jet
#print axioms Quadratic.fourth
#print axioms Quadratic.support_iff
#print axioms Quadratic.unchanged
#print axioms Quadratic.complete
#print axioms Quadratic.separation
#print axioms Quadratic.finite
