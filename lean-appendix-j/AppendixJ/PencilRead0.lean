import AppendixJ.PencilForms
import AppendixJ.PencilTop0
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



theorem read_n40 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (condition s u 33) = n40 m p a z := by
  simp only [condition,Jet.residual,map_add,map_smul,smul_eq_mul,scale_eq,d.eh,
    read_t0_0 d a z e,t0_0,read_t0_8 d a z e,t0_8,read_t1_1 d a z e,t1_1,
    read_c0_0 d a z e,c0_0,n40]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  generalize inv0 : m⁻¹ = im
  generalize inv1 : p⁻¹ = ip
  generalize inv3 : (p+1)⁻¹ = jp
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  linear_combination
    (-(4*a^2*jp*p*z 3^2 + 6*a^2*jp*p*z 3*z 7 - 14*a^2*jp*p*z 4*z 6 + 8*a^2*jp*z 3*z 7 + 8*a^2*jp*z 4*z 6
      - 8*a^2*z 3*z 7 - 8*a^2*z 4*z 6 + 6*a*jp*p*z 10*z 3 - 6*a*jp*p*z 10*z 7 - 12*a*jp*p*z 11*z 6 -
      6*a*jp*p*z 3*z 6 - 26*a*jp*p*z 6*z 7 + 8*a*jp*z 10*z 7 - 4*a*jp*z 11*z 6 - 6*a*jp*z 3*z 6 + 2*a*jp*z
      6*z 7 - 8*a*z 10*z 7 + 4*a*z 11*z 6 + 6*a*z 3*z 6 - 2*a*z 6*z 7 - 4*jp*m*p*z 3*z 7 - 4*jp*m*z 3*z 7
      - 4*jp*p*z 10^2 - 16*jp*p*z 10*z 6 - 2*jp*p*z 15*z 6 - 4*jp*p*z 3*z 7 - 16*jp*z 10*z 6 - 4*jp*z 15*z
      6 + 8*jp*z 3^2 + 10*jp*z 3*z 7 + 17*jp*z 4*z 6 + 4*m*z 3*z 7 + 16*z 10*z 6 + 4*z 15*z 6 + 4*z 3*z
      7)/2) * h0 +
    (-2*a^2*jp*z 4^2*(m + 1)*(p + 1)) * h1 +
    (-4*a^2*im*z 3*z 7 - 4*a^2*im*z 4*z 6 - 2*a^2*m*z 4^2 - 4*a^2*z 3*z 7 - 2*a^2*z 4^2 - 4*a^2*z 4*z 6
      - 4*a*im*z 10*z 7 + 2*a*im*z 11*z 6 + 3*a*im*z 3*z 6 - a*im*z 6*z 7 + 2*a*m*z 11*z 4 + 2*a*m*z 3*z 4
      + 4*a*m*z 4*z 7 - 4*a*z 10*z 7 + 2*a*z 11*z 4 + 2*a*z 11*z 6 + 2*a*z 3*z 4 + 3*a*z 3*z 6 + 4*a*z 4*z
      7 - a*z 6*z 7 + 8*im*z 10*z 6 + 2*im*z 15*z 6 + 4*m*z 11*z 3 + 2*m*z 3*z 7 + 2*m*z 7^2 + 8*z 10*z 6
      + 4*z 11*z 3 + 2*z 15*z 6 + 2*z 3*z 7 + 2*z 7^2) * h3

end
end Ericksen.AppendixJ.Pencil
