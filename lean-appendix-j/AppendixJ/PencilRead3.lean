import AppendixJ.PencilTop3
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



def n21 (m p a : ℂ) (z : V) : ℂ :=
  28*a^2*m*z 3*z 4/(m + 1) - 16*a*m^2*z 4^2/(m + 1) - 4*a*m*z 10*z 2*(p + 1)/(m + 1) + 8*a*m*z 10*z
    4/(m + 1) - 8*a*m*z 11*z 3/(m + 1) - 8*a*m*z 11*z 7/(m + 1) - 12*a*m*z 3^2/(m + 1) - 8*a*m*z 3*z
    7/(m + 1) + 68*a*m*z 4*z 6/(m + 1) + 4*a*m*z 7^2/(m + 1) + 4*a*z 10*z 6*(m*p + m + p - 6)/(m + 1) -
    52*a*z 6^2/(m + 1) - 4*m*z 10*z 11/(m + 1) - 28*m*z 10*z 3/(m + 1) + 16*m*z 10*z 7/(m + 1) + 28*m*z
    11*z 6/(m + 1) - 8*m*z 15*z 3/(m + 1) + 4*m*z 15*z 7/(m + 1) + 32*m*z 6*z 7/(m + 1) + 4*m*z 11*z
    2*(p + 1)/(p*(m + 1)) - 4*m*z 11*z 4*(2*m*p - m - p - 1)/(p*(m + 1)) - 4*m*z 2*z 3*(p + 1)*(a^2*p -
    1)/(p*(m + 1)) - 4*m*z 2*z 7*(p + 1)*(a^2*p - 1)/(p*(m + 1)) - 4*m*z 4*z 7*(5*a^2*p + 2*m*p - m - p
    - 1)/(p*(m + 1)) - 4*z 3*z 6*(7*a^2*p + 5*m*p + m + p + 1)/(p*(m + 1))

theorem read_n21 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (lastField (metric s u) bx qx tx 2 1) = n21 m p a z := by
  simp only [lastField,terminal,map_add,map_smul,smul_eq_mul,scale_eq,d.eh,
    read_t0_25 d a z e,t0_25,read_t0_11 d a z e,t0_11,read_t2_17 d a z e,t2_17,
    read_c1_5 d a z e,c1_5,n21]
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
    (-jm*(4*a^2*im*jm*m^2*z 3*z 6 + 4*a^2*im*jm*m*z 3*z 6 + 44*a^2*ip*p*z 3*z 6 + 4*a^2*jm*m^2*p*z 2*z 3
      + 4*a^2*jm*m^2*p*z 2*z 7 + 4*a^2*jm*m^2*z 2*z 3 + 4*a^2*jm*m^2*z 2*z 7 - 36*a^2*jm*m^2*z 3*z 4 +
      4*a^2*jm*m*p*z 2*z 3 + 4*a^2*jm*m*p*z 2*z 7 + 4*a^2*jm*m*z 2*z 3 + 4*a^2*jm*m*z 2*z 7 -
      36*a^2*jm*m*z 3*z 4 + 4*a^2*jm*m*z 3*z 6 + 4*a^2*jm*z 3*z 6 + 8*a^2*z 3*z 6 - 4*a*im*jm*m^3*p*z 10*z
      6 + a*im*jm*m^3*p*z 6^2 - 4*a*im*jm*m^3*z 10*z 6 + a*im*jm*m^3*z 6^2 - 8*a*im*jm*m^2*p*z 10*z 6 +
      2*a*im*jm*m^2*p*z 6^2 - 4*a*im*jm*m^2*z 10*z 6 + a*im*jm*m^2*z 6^2 - 4*a*im*jm*m*p*z 10*z 6 +
      a*im*jm*m*p*z 6^2 + 4*a*jm*m^2*p*z 10*z 2 - 4*a*jm*m^2*p*z 10*z 6 - 2*a*jm*m^2*p*z 2*z 6 +
      a*jm*m^2*p*z 6^2 + 4*a*jm*m^2*z 10*z 2 - 20*a*jm*m^2*z 10*z 4 - 4*a*jm*m^2*z 10*z 6 + 32*a*jm*m^2*z
      11*z 3 + 24*a*jm*m^2*z 11*z 7 - 2*a*jm*m^2*z 2*z 6 + 48*a*jm*m^2*z 3^2 + 16*a*jm*m^2*z 3*z 7 -
      46*a*jm*m^2*z 4*z 6 + a*jm*m^2*z 6^2 + 4*a*jm*m*p*z 10*z 2 - 8*a*jm*m*p*z 10*z 6 - 2*a*jm*m*p*z 2*z
      6 + 2*a*jm*m*p*z 6^2 + 4*a*jm*m*z 10*z 2 - 20*a*jm*m*z 10*z 4 - 4*a*jm*m*z 10*z 6 + 32*a*jm*m*z 11*z
      3 + 24*a*jm*m*z 11*z 7 - 2*a*jm*m*z 2*z 6 + 48*a*jm*m*z 3^2 + 16*a*jm*m*z 3*z 7 - 46*a*jm*m*z 4*z 6
      + a*jm*m*z 6^2 - 4*a*jm*p*z 10*z 6 + a*jm*p*z 6^2 - 4*a*m*p*z 10*z 6 - a*m*p*z 6^2 - 4*a*m*z 10*z 6
      - a*m*z 6^2 - 4*a*p*z 10*z 6 - a*p*z 6^2 + 48*a*z 10*z 6 + 104*a*z 6^2 + 52*im*jm*m^3*z 3*z 6 +
      52*im*jm*m^2*z 3*z 6 - 12*ip*m*p*z 3*z 6 + 8*ip*m*z 3*z 6 + 8*ip*p*z 3*z 6 + 8*ip*z 3*z 6 +
      56*jm*m^2*z 10*z 3 + 8*jm*m^2*z 10*z 7 + 4*jm*m^2*z 11*z 6 + 16*jm*m^2*z 15*z 3 + 8*jm*m^2*z 15*z 7
      + 52*jm*m^2*z 3*z 6 + 16*jm*m^2*z 6*z 7 + 56*jm*m*z 10*z 3 + 8*jm*m*z 10*z 7 + 4*jm*m*z 11*z 6 +
      16*jm*m*z 15*z 3 + 8*jm*m*z 15*z 7 + 52*jm*m*z 3*z 6 + 16*jm*m*z 6*z 7)/2) * h0 +
    (jm*(8*a^2*m*p*z 2*z 3 + 8*a^2*m*p*z 2*z 7 + 8*a^2*m*z 2*z 3 + 8*a^2*m*z 2*z 7 + 8*a^2*m*z 4*z 7 +
      12*a^2*z 3*z 6 + a*jm*m^2*p*z 2^2 + a*jm*m^2*z 2^2 - 13*a*m^2*z 4^2 + 20*m^2*z 11*z 4 + 20*m^2*z 4*z
      7 + 52*m*z 3*z 6)/2) * h1 +
    (-jm*(4*a^2*m*p*z 2*z 3 + 4*a^2*m*p*z 2*z 7 + 4*a^2*m*z 2*z 3 + 4*a^2*m*z 2*z 7 - 36*a^2*m*z 3*z 4 +
      4*a^2*z 3*z 6 + 19*a*m^2*z 4^2 + 4*a*m*p*z 10*z 2 - 4*a*m*p*z 10*z 6 - 2*a*m*p*z 2*z 6 + a*m*p*z 6^2
      + 4*a*m*z 10*z 2 - 20*a*m*z 10*z 4 - 4*a*m*z 10*z 6 + 32*a*m*z 11*z 3 + 24*a*m*z 11*z 7 - 2*a*m*z
      2*z 6 + 48*a*m*z 3^2 + 16*a*m*z 3*z 7 - 46*a*m*z 4*z 6 + a*m*z 6^2 - 4*a*p*z 10*z 6 + a*p*z 6^2 +
      20*m^2*z 11*z 4 + 20*m^2*z 4*z 7 + 56*m*z 10*z 3 + 8*m*z 10*z 7 + 4*m*z 11*z 6 + 16*m*z 15*z 3 +
      8*m*z 15*z 7 + 52*m*z 3*z 6 + 16*m*z 6*z 7)/2) * h2

end
end Ericksen.AppendixJ.Pencil
