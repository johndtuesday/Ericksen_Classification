import AppendixJ.AxialDirection
import AppendixJ.AxialPaths

open Ericksen.AppendixJ MvPolynomial
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

section
variable {s u : ℝ} {a : ℂ}

example (h : 0 < u) (ua : (u:ℂ)*a^2 = -1) :
    Axial.mixedFactor.read a 0 ≠ 0 ∧ Axial.axesFactor.read a 0 ≠ 0 :=
  ⟨Axial.mixed_nonzero h ua, Axial.axes_nonzero h ua⟩

example (h : 0 < u) (ua : (u:ℂ)*a^2 = -1) (r : Axial.Comparison s u a) :
    Plus.BinaryTest s u a := Axial.binary_test h ua r

example (u : ℝ) (h : 0 < u) (ne : u ≠ 1) (data : Axial.Task)
    (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) :
    Plus.BinaryTest s u a := Axial.positive_collision data h ne eq ua

example (spec : Angle.Simple s u) (h : 0 < u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1)
    (data : ∀ i, Axial.Readings s u a (Axial.source i)) :
    Plus.BinaryTest s u a := Axial.from_readings spec h eq ua data

end

#print axioms Ericksen.AppendixJ.Axial.axes_third
#print axioms Ericksen.AppendixJ.Axial.mixed_equation
#print axioms Ericksen.AppendixJ.Axial.axes_equation
#print axioms Ericksen.AppendixJ.Axial.axes_nonzero
#print axioms Ericksen.AppendixJ.Axial.binary_test
#print axioms Ericksen.AppendixJ.Axial.component_bound
#print axioms Ericksen.AppendixJ.Axial.positive_collision
#print axioms Ericksen.AppendixJ.Axial.along
#print axioms Ericksen.AppendixJ.Axial.from_readings
#print axioms Ericksen.AppendixJ.Axial.four_readings
