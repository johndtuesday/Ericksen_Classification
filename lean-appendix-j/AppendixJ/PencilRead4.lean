import AppendixJ.PencilTop4
import AppendixJ.PencilTransport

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



def n01 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_n01 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (lastField (metric s u) bx qx tx 0 1) = n01 m p a z := by
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul,scale_eq,d.eh,
    read_t0_3 d a z e,t0_3,read_t0_7 d a z e,t0_7,read_t1_14 d a z e,t1_14,read_t0_17 d a z e,t0_17,
    read_c0_3 d a z e,c0_3,n01]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  ring

end
end Ericksen.AppendixJ.Pencil
