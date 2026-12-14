import AppendixJ.PencilForms
import AppendixJ.PencilTop2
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



theorem read_n51 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (condition s u 44) = n51 m p a z := by
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul,scale_eq,d.eh,
    read_t2_26 d a z e,t2_26,read_t1_25 d a z e,t1_25,read_t1_11 d a z e,t1_11,
    read_c2_5 d a z e,c2_5,n51]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  generalize inv0 : m⁻¹ = im
  generalize inv1 : p⁻¹ = ip
  generalize inv2 : (m+1)⁻¹ = jm
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  linear_combination
    (-(2*a^2*im*jm*m^2*p*z 6^2 + 2*a^2*im*jm*m^2*z 6^2 + 4*a^2*im*jm*m*p*z 6^2 - a^2*im*jm*m*z 6^2 +
      2*a^2*im*jm*p*z 6^2 - 3*a^2*im*jm*z 6^2 + 38*a^2*ip*jm*m^2*p*z 4^2 - a^2*ip*jm*m^2*z 4^2 +
      2*a^2*ip*jm*m*p^2*z 2^2 + 2*a^2*ip*jm*m*p*z 2^2 - 2*a^2*ip*jm*m*p*z 2*z 4 + 37*a^2*ip*jm*m*p*z 4^2 -
      2*a^2*ip*jm*m*z 2*z 4 - 2*a^2*ip*jm*m*z 4^2 - a^2*ip*jm*p*z 2^2 - 2*a^2*ip*jm*p*z 2*z 4 -
      a^2*ip*jm*p*z 4^2 - a^2*ip*jm*z 2^2 - 2*a^2*ip*jm*z 2*z 4 - a^2*ip*jm*z 4^2 - 2*a^2*ip*p^2*z 6^2 -
      2*a^2*ip*p*z 6^2 - 4*a^2*jm*m*p*z 2*z 6 + 2*a^2*jm*m*p*z 6^2 - 4*a^2*jm*m*z 2*z 6 + 40*a^2*jm*m*z
      3^2 + 32*a^2*jm*m*z 3*z 7 - 6*a^2*jm*m*z 4*z 6 + 2*a^2*jm*m*z 6^2 - 4*a^2*jm*p*z 2*z 6 +
      2*a^2*jm*p*z 6^2 - 4*a^2*jm*z 2*z 6 + 40*a^2*jm*z 3^2 + 32*a^2*jm*z 3*z 7 - 6*a^2*jm*z 4*z 6 +
      2*a^2*jm*z 6^2 - 52*a*ip*p*z 3*z 6 + 56*a*jm*m*z 10*z 3 + 16*a*jm*m*z 10*z 7 + 12*a*jm*m*z 11*z 6 +
      52*a*jm*m*z 3*z 6 + 36*a*jm*m*z 6*z 7 + 56*a*jm*z 10*z 3 + 16*a*jm*z 10*z 7 + 12*a*jm*z 11*z 6 +
      52*a*jm*z 3*z 6 + 36*a*jm*z 6*z 7 - 8*im*jm*m^2*z 6^2 - 8*im*jm*m*z 6^2 - 4*ip*p*z 10*z 6 + 8*ip*p*z
      6^2 + 24*jm*m^2*z 3*z 7 - 8*jm*m*z 10^2 + 4*jm*m*z 10*z 6 - 4*jm*m*z 15*z 6 + 24*jm*m*z 3*z 7 -
      8*jm*m*z 6^2 - 8*jm*z 10^2 + 4*jm*z 10*z 6 - 4*jm*z 15*z 6 - 8*jm*z 6^2)/4) * h0 +
    ((2*a^2*im*p*z 6^2 - 3*a^2*im*z 6^2 + 2*a^2*ip*jm*m*p^2*z 2^2 + 2*a^2*ip*jm*m*p*z 2^2 -
      a^2*ip*jm*p*z 2^2 - a^2*ip*jm*z 2^2 + 38*a^2*ip*m*p*z 4^2 - a^2*ip*m*z 4^2 - 2*a^2*ip*p*z 2*z 4 -
      a^2*ip*p*z 4^2 - 2*a^2*ip*z 2*z 4 - a^2*ip*z 4^2 - 38*a^2*jm*m^2*z 4^2 + 2*a^2*jm*m*z 2*z 4 -
      37*a^2*jm*m*z 4^2 + 2*a^2*jm*z 2*z 4 + a^2*jm*z 4^2 + 38*a^2*m*z 4^2 - 4*a^2*p*z 2*z 6 + 2*a^2*p*z
      6^2 - 2*a^2*z 2*z 4 - 4*a^2*z 2*z 6 + 40*a^2*z 3^2 + 32*a^2*z 3*z 7 - a^2*z 4^2 - 152*a^2*z 4*z 6 +
      2*a^2*z 6^2 + 4*a*m*z 11*z 4 + 24*a*m*z 3*z 4 + 104*a*m*z 4*z 7 + 52*a*z 3*z 6 + 4*m*z 10*z 4 -
      8*m*z 11^2 + 24*m*z 11*z 3 + 8*m*z 11*z 7 - 4*m*z 15*z 4 + 24*m*z 3*z 7 + 16*m*z 7^2 + 4*z 10*z 6 -
      8*z 6^2)/4) * h1 +
    ((-2*a^2*im*p*z 6^2 + 3*a^2*im*z 6^2 + a^2*ip*m*z 4^2 + 2*a^2*ip*z 2*z 4 + a^2*ip*z 4^2 - 38*a^2*m*z
      4^2 + 4*a^2*p*z 2*z 6 - 2*a^2*p*z 6^2 + 2*a^2*z 2*z 4 + 4*a^2*z 2*z 6 - 40*a^2*z 3^2 - 32*a^2*z 3*z
      7 + a^2*z 4^2 + 6*a^2*z 4*z 6 - 2*a^2*z 6^2 - 4*a*m*z 11*z 4 - 24*a*m*z 3*z 4 - 40*a*m*z 4*z 7 -
      56*a*z 10*z 3 - 16*a*z 10*z 7 - 12*a*z 11*z 6 - 52*a*z 3*z 6 - 36*a*z 6*z 7 - 4*m*z 10*z 4 + 8*m*z
      11^2 - 24*m*z 11*z 3 - 8*m*z 11*z 7 + 4*m*z 15*z 4 - 24*m*z 3*z 7 - 16*m*z 7^2 + 8*z 10^2 - 4*z 10*z
      6 + 4*z 15*z 6 + 8*z 6^2)/4) * h2

end
end Ericksen.AppendixJ.Pencil
