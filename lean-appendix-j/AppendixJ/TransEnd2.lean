import AppendixJ.TransLinear1
import AppendixJ.TransLinear2
import AppendixJ.TransLinear3
import AppendixJ.TransVelocity1
import AppendixJ.TransVelocity2
import AppendixJ.TransVelocity3
import AppendixJ.TransVelocity4
import AppendixJ.TransVelocity5
import AppendixJ.TransVelocity6
import AppendixJ.TransVelocity7
import AppendixJ.TransVelocity8
import AppendixJ.PencilFlow

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def e2_0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  3*a^2*(m⁻¹)*z 13 - 3*a*(p⁻¹)*z 5 - 3*a*z 5 + 1/2*(m⁻¹)*(p⁻¹)*z 13 + 1/2*(m⁻¹)*z 13 - (p⁻¹)*z 8 +
    1/2*(p⁻¹)*z 13 - z 8 - 1/2*z 13

theorem read_e2_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 2 0) = e2_0 m p a z := by
  have f := Normal.forcing d.spec a
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul,top_lin d.spec f,trans_lin d.spec f,transportLin]
  simp only [read_lift17 d a,read_lift25 d a,read_lift9 d a,lift17,lift25,lift9]
  simp only [turn,weight_value,rate]
  try simp only [read_l0_0 d a, read_l0_1 d a, read_l0_2 d a, read_l0_3 d a, read_l0_4 d a, read_l0_5 d a, read_l0_6
    d a, read_l0_7 d a, read_l0_8 d a, read_l0_9 d a, read_l0_10 d a, read_l0_11 d a, read_l0_12 d
    a, read_l0_13 d a, read_l0_14 d a, read_l2_0 d a, read_l2_1 d a, read_l2_3 d a, read_l2_4 d a,
    read_l2_5 d a, read_l2_6 d a, read_l2_7 d a, read_l2_8 d a, read_l2_9 d a, read_l2_10 d a,
    read_l2_11 d a, read_l2_12 d a, read_l2_13 d a, read_l2_14 d a, l0_0, l0_1, l0_2, l0_3, l0_4,
    l0_5, l0_6, l0_7, l0_8, l0_9, l0_10, l0_11, l0_12, l0_13, l0_14, l2_0, l2_1, l2_3, l2_4, l2_5,
    l2_6, l2_7, l2_8, l2_9, l2_10, l2_11, l2_12, l2_13, l2_14]
  simp [rate,bracketLin,gradientLin]
  unfold e2_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
