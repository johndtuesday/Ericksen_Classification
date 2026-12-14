import AppendixJ.PencilFlow

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}


def variation0 (m a : ℂ) (z : V) : V :=
  ![2*a*z 1 + z 0 + z 9, z 1, 2*a*z 3*(m + 1)/m - z 2 + 2*z 10*(m + 1)/m + 2*z 6*(m + 1)/m, a*z 4 + z
    11, -2*a*z 3/m + z 4 - 2*z 10/m - 2*z 6/m, 0, z 6, -a*z 4 - z 11 - z 3 - z 7, 0, -a*z 1 + z 0 + z 9,
    -a^2*z 4 + 2*a*z 11 + a*z 3 + z 15, -a*z 4 + z 3, 0, 0, 0, 2*a^2*z 4 - a*z 11 - 2*a*z 3 + z 10, 0]

theorem move0 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    shift s u a 0 z = variation0 m a z := by
  have b := sub_ne_zero.mpr d.spec.u1
  have g := sub_ne_zero.mpr d.spec.su
  unfold shift
  rw [last_lin d.spec (Normal.forcing d.spec a) z 0 (by decide),← d.em]
  funext i
  fin_cases i <;>
    simp [turn,weight_value,bracketLin,gradientLin,terminalLin,rate,variation0,gap,
      e.x5,e.x8,e.x12,e.x13,e.x14,e.x16] <;> (try field_simp) <;> ring

def variation1 (m a : ℂ) (z : V) : V :=
  ![-a*z 0, a*z 1 + z 9, a*z 2 + 2*a*z 4*(m + 1) + 2*z 11*(m + 1) + 2*z 7*(m + 1), a*z 3 + a*z 7 + z 10
    + z 6, -a*z 4, 0, 2*a*m*z 4 - a*z 6 + 2*m*z 11 + 2*m*z 7, -z 10 - z 6, 0, -3*a^2*z 1 - a*z 0 - 3*a*z
    9, -2*a^2*z 3 - 2*a*m*z 4 - 2*a*z 10 - a*z 6 - 2*m*z 11 + z 7*(-a^2 - 2*m), 2*a*z 11 - a*z 7 + z 15
    + z 6, 0, 0, 0, 2*a^2*z 3 + 2*a*m*z 4 + 3*a*z 10 - 4*a*z 15 + z 11*(-9*a^2 + 2*m) + 2*z 7*(a^2 + m),
    0]

theorem move1 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    shift s u a 1 z = variation1 m a z := by
  have b := sub_ne_zero.mpr d.spec.u1
  have g := sub_ne_zero.mpr d.spec.su
  unfold shift
  rw [last_lin d.spec (Normal.forcing d.spec a) z 1 (by decide),← d.em]
  funext i
  fin_cases i <;>
    simp [turn,weight_value,bracketLin,gradientLin,terminalLin,rate,variation1,gap,
      e.x5,e.x8,e.x12,e.x13,e.x14,e.x16] <;> (try field_simp) <;> ring

end
end Ericksen.AppendixJ.Pencil
