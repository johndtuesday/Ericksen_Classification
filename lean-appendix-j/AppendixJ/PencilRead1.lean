import AppendixJ.PencilForms
import AppendixJ.PencilTop1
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



theorem read_n44 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (condition s u 37) = n44 m p a z := by
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul,scale_eq,d.eh,
    read_t0_16 d a z e,t0_16,read_t0_12 d a z e,t0_12,read_t2_14 d a z e,t2_14,
    read_c1_3 d a z e,c1_3,n44]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  generalize inv0 : m⁻¹ = im
  generalize inv1 : p⁻¹ = ip
  generalize inv2 : (m+1)⁻¹ = jm
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  linear_combination
    (2*a*p*(a*z 3^2 + a*z 3*z 7 + 2*z 10*z 3 - z 10*z 7 - 2*z 11*z 6 - 2*z 6*z 7)) * h0 +
    ((2*a^2*jm*m*p^2*z 2^2 + 2*a^2*jm*m*p*z 2^2 - 2*a^2*jm*p*z 2^2 - 2*a^2*jm*z 2^2 + 6*a^2*m*p*z 4^2 -
      2*a^2*m*z 4^2 - 4*a^2*p*z 2*z 4 - 2*a^2*p*z 4^2 - 4*a^2*z 2*z 4 - 2*a^2*z 4^2 - jm*m*p*z 2^2 -
      jm*m*z 2^2 + 45*m*z 4^2)/4) * h1

end
end Ericksen.AppendixJ.Pencil
