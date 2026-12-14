import AppendixJ.MinusExtra
import AppendixJ.MinusSpeed0
import AppendixJ.MinusSpeed1

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

/-- The restriction needed for the two spatial derivatives. The
directions 0 and 1 both preserve z₁₃ = z₁₆ = 0 to first order. -/
def section41 (a m : ℂ) (z : V) : ℂ :=
  (-8*a^2)*z 3*z 3 +
  (-4*(a^2 + 3*m))*z 3*z 7 +
  (-4*a)*z 6*z 7 +
  (-4*a)*z 3*z 10 +
  (8*a)*z 3*z 14 +
  (6*a)*z 6*z 11 +
  (4*a)*z 6*z 12 +
  (-4*a)*z 7*z 10 +
  (10)*z 6*z 10 +
  (6)*z 6*z 14 +
  (2)*z 6*z 15 +
  (4)*z 10*z 10 +
  (8)*z 10*z 14 +
  (-12*a*m)*z 3*z 4 +
  (-16*a*m)*z 4*z 7 +
  (16*a*m/(m + 1))*z 2*z 12 +
  (-6*a*m)*z 4*z 11 +
  (8*a*m)*z 4*z 12 +
  (-8*m)*z 7*z 7 +
  (-16*m/(m + 1))*z 2*z 14 +
  (-12*m)*z 3*z 11 +
  (-2*m)*z 4*z 10 +
  (2*m)*z 4*z 14 +
  (-12*m)*z 7*z 11 +
  (8*m)*z 7*z 12 +
  (2*m)*z 4*z 15 +
  (-4*m)*z 11*z 11 +
  (8*m)*z 11*z 12

theorem flat_formula (c : Domain s u a) (z : V) (h13 : z 13 = 0) (h16 : z 16 = 0) :
    quad a z (condition s u 34) = section41 a (gap s u) z := by
  rw [read41 c z h13 h16]
  simp only [Quadratic.next,polar,speed0_eq c,speed1_eq c,c.m,c.h]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  generalize radius s a = r at rn bn ⊢
  simp [section41,Quadratic.q5,Quadratic.q8,rate,speed0,speed1,h13,h16]
  field_simp (config := {maxDischargeDepth := 60}) [an,rn,bn]
  ring

end
end Ericksen.AppendixJ.Minus
