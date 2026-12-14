import AppendixJ.PencilForms
import AppendixJ.PencilFlow

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

theorem read_v40 (d : Data s u m p) (a : ℂ) (z : V) :
    varC a z (condition s u 33) = v40 m p a z := by
  apply mul_left_cancel₀ d.hp
  rw [← d.ep,Normal.row40 d.spec (Normal.forcing d.spec a) z]
  simp [v40,d.em,d.ep,d.eh,profile,terminalLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv1 : p⁻¹ = ip
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  linear_combination
    (2*z 5*(3*a^2*p + 1)) * h1

theorem read_v44 (d : Data s u m p) (a : ℂ) (z : V) :
    varC a z (condition s u 37) = v44 m p a z := by
  apply mul_left_cancel₀ d.hp
  rw [← d.ep,Normal.row44 d.spec (Normal.forcing d.spec a) z]
  simp [v44,d.em,d.ep,d.eh,profile,terminalLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  linear_combination
    (-2*(p + 1)*(a^3*jm*m*p^2*z 8 + a^3*jm*p^2*z 8 + a^2*jm*m*p*z 5 + a^2*jm*p*z 5 + a*im*jm*m^2*p*z 13
      + 2*a*im*jm*m*p*z 13 + a*im*jm*p*z 13 + a*jm*m*p*z 13 - a*jm*m*p*z 8 + a*jm*p*z 13 - a*jm*p*z 8 -
      a*p*z 13 - jm*m*z 5 - jm*z 5)) * h0 +
    (2*z 5*(p + 1)*(a^2*p - 1)) * h1 +
    (-2*(p + 1)*(a^3*p^2*z 8 + a^2*p*z 5 + a*im*p*z 13 + a*p*z 13 - a*p*z 8 - z 5)) * h2

theorem read_v51 (d : Data s u m p) (a : ℂ) (z : V) :
    varC a z (condition s u 44) = v51 m p a z := by
  have f := Normal.forcing d.spec a
  simp [condition,Jet.residual,trans_lin d.spec f,transportLin,top_lin d.spec f,
    turn,forceLin,gradientLin,bracketLin,weight_value,rate,scale_eq,d.eh,v51]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-(4*a^3*idd^2*im*jm^2*m^5*p*z 8 + 4*a^3*idd^2*im*jm^2*m^5*z 8 - 8*a^3*idd^2*im*jm^2*m^4*p^2*z 8 +
      8*a^3*idd^2*im*jm^2*m^4*z 8 + 4*a^3*idd^2*im*jm^2*m^3*p^3*z 8 - 12*a^3*idd^2*im*jm^2*m^3*p^2*z 8 -
      12*a^3*idd^2*im*jm^2*m^3*p*z 8 + 4*a^3*idd^2*im*jm^2*m^3*z 8 + 8*a^3*idd^2*im*jm^2*m^2*p^3*z 8 -
      8*a^3*idd^2*im*jm^2*m^2*p*z 8 + 4*a^3*idd^2*im*jm^2*m*p^3*z 8 + 4*a^3*idd^2*im*jm^2*m*p^2*z 8 +
      4*a^3*idd^2*jm^2*m^4*p*z 8 + 4*a^3*idd^2*jm^2*m^4*z 8 - 8*a^3*idd^2*jm^2*m^3*p^2*z 8 +
      8*a^3*idd^2*jm^2*m^3*z 8 + 4*a^3*idd^2*jm^2*m^2*p^3*z 8 - 12*a^3*idd^2*jm^2*m^2*p^2*z 8 -
      12*a^3*idd^2*jm^2*m^2*p*z 8 + 4*a^3*idd^2*jm^2*m^2*z 8 + 8*a^3*idd^2*jm^2*m*p^3*z 8 -
      8*a^3*idd^2*jm^2*m*p*z 8 + 4*a^3*idd^2*jm^2*p^3*z 8 + 4*a^3*idd^2*jm^2*p^2*z 8 +
      2*a^2*idd^3*im^2*ip^2*jm^3*m^7*p^3*z 5 + 4*a^2*idd^3*im^2*ip^2*jm^3*m^7*p^2*z 5 +
      2*a^2*idd^3*im^2*ip^2*jm^3*m^7*p*z 5 - 4*a^2*idd^3*im^2*ip^2*jm^3*m^6*p^4*z 5 -
      2*a^2*idd^3*im^2*ip^2*jm^3*m^6*p^3*z 5 + 8*a^2*idd^3*im^2*ip^2*jm^3*m^6*p^2*z 5 +
      6*a^2*idd^3*im^2*ip^2*jm^3*m^6*p*z 5 + 2*a^2*idd^3*im^2*ip^2*jm^3*m^5*p^5*z 5 -
      8*a^2*idd^3*im^2*ip^2*jm^3*m^5*p^4*z 5 - 16*a^2*idd^3*im^2*ip^2*jm^3*m^5*p^3*z 5 +
      6*a^2*idd^3*im^2*ip^2*jm^3*m^5*p*z 5 + 6*a^2*idd^3*im^2*ip^2*jm^3*m^4*p^5*z 5 -
      16*a^2*idd^3*im^2*ip^2*jm^3*m^4*p^3*z 5 - 8*a^2*idd^3*im^2*ip^2*jm^3*m^4*p^2*z 5 +
      2*a^2*idd^3*im^2*ip^2*jm^3*m^4*p*z 5 + 6*a^2*idd^3*im^2*ip^2*jm^3*m^3*p^5*z 5 +
      8*a^2*idd^3*im^2*ip^2*jm^3*m^3*p^4*z 5 - 2*a^2*idd^3*im^2*ip^2*jm^3*m^3*p^3*z 5 -
      4*a^2*idd^3*im^2*ip^2*jm^3*m^3*p^2*z 5 + 2*a^2*idd^3*im^2*ip^2*jm^3*m^2*p^5*z 5 +
      4*a^2*idd^3*im^2*ip^2*jm^3*m^2*p^4*z 5 + 2*a^2*idd^3*im^2*ip^2*jm^3*m^2*p^3*z 5 -
      2*a^2*idd^3*im^2*ip^2*jm^2*m^7*p^2*z 5 - 2*a^2*idd^3*im^2*ip^2*jm^2*m^7*p*z 5 +
      4*a^2*idd^3*im^2*ip^2*jm^2*m^6*p^3*z 5 - 2*a^2*idd^3*im^2*ip^2*jm^2*m^6*p^2*z 5 -
      6*a^2*idd^3*im^2*ip^2*jm^2*m^6*p*z 5 - 2*a^2*idd^3*im^2*ip^2*jm^2*m^5*p^4*z 5 +
      10*a^2*idd^3*im^2*ip^2*jm^2*m^5*p^3*z 5 + 6*a^2*idd^3*im^2*ip^2*jm^2*m^5*p^2*z 5 -
      6*a^2*idd^3*im^2*ip^2*jm^2*m^5*p*z 5 - 6*a^2*idd^3*im^2*ip^2*jm^2*m^4*p^4*z 5 +
      6*a^2*idd^3*im^2*ip^2*jm^2*m^4*p^3*z 5 + 10*a^2*idd^3*im^2*ip^2*jm^2*m^4*p^2*z 5 -
      2*a^2*idd^3*im^2*ip^2*jm^2*m^4*p*z 5 - 6*a^2*idd^3*im^2*ip^2*jm^2*m^3*p^4*z 5 -
      2*a^2*idd^3*im^2*ip^2*jm^2*m^3*p^3*z 5 + 4*a^2*idd^3*im^2*ip^2*jm^2*m^3*p^2*z 5 -
      2*a^2*idd^3*im^2*ip^2*jm^2*m^2*p^4*z 5 - 2*a^2*idd^3*im^2*ip^2*jm^2*m^2*p^3*z 5 -
      2*a^2*idd^3*im^2*ip*jm^3*m^8*p*z 5 - 2*a^2*idd^3*im^2*ip*jm^3*m^8*z 5 +
      6*a^2*idd^3*im^2*ip*jm^3*m^7*p^2*z 5 - 6*a^2*idd^3*im^2*ip*jm^3*m^7*z 5 -
      6*a^2*idd^3*im^2*ip*jm^3*m^6*p^3*z 5 + 12*a^2*idd^3*im^2*ip*jm^3*m^6*p^2*z 5 +
      12*a^2*idd^3*im^2*ip*jm^3*m^6*p*z 5 - 6*a^2*idd^3*im^2*ip*jm^3*m^6*z 5 +
      2*a^2*idd^3*im^2*ip*jm^3*m^5*p^4*z 5 - 16*a^2*idd^3*im^2*ip*jm^3*m^5*p^3*z 5 +
      16*a^2*idd^3*im^2*ip*jm^3*m^5*p*z 5 - 2*a^2*idd^3*im^2*ip*jm^3*m^5*z 5 +
      6*a^2*idd^3*im^2*ip*jm^3*m^4*p^4*z 5 - 12*a^2*idd^3*im^2*ip*jm^3*m^4*p^3*z 5 -
      12*a^2*idd^3*im^2*ip*jm^3*m^4*p^2*z 5 + 6*a^2*idd^3*im^2*ip*jm^3*m^4*p*z 5 +
      6*a^2*idd^3*im^2*ip*jm^3*m^3*p^4*z 5 - 6*a^2*idd^3*im^2*ip*jm^3*m^3*p^2*z 5 +
      2*a^2*idd^3*im^2*ip*jm^3*m^2*p^4*z 5 + 2*a^2*idd^3*im^2*ip*jm^3*m^2*p^3*z 5 +
      2*a^2*idd^3*im*ip^2*jm^3*m^6*p^3*z 5 + 4*a^2*idd^3*im*ip^2*jm^3*m^6*p^2*z 5 +
      2*a^2*idd^3*im*ip^2*jm^3*m^6*p*z 5 - 4*a^2*idd^3*im*ip^2*jm^3*m^5*p^4*z 5 -
      2*a^2*idd^3*im*ip^2*jm^3*m^5*p^3*z 5 + 8*a^2*idd^3*im*ip^2*jm^3*m^5*p^2*z 5 +
      6*a^2*idd^3*im*ip^2*jm^3*m^5*p*z 5 + 2*a^2*idd^3*im*ip^2*jm^3*m^4*p^5*z 5 -
      8*a^2*idd^3*im*ip^2*jm^3*m^4*p^4*z 5 - 16*a^2*idd^3*im*ip^2*jm^3*m^4*p^3*z 5 +
      6*a^2*idd^3*im*ip^2*jm^3*m^4*p*z 5 + 6*a^2*idd^3*im*ip^2*jm^3*m^3*p^5*z 5 -
      16*a^2*idd^3*im*ip^2*jm^3*m^3*p^3*z 5 - 8*a^2*idd^3*im*ip^2*jm^3*m^3*p^2*z 5 +
      2*a^2*idd^3*im*ip^2*jm^3*m^3*p*z 5 + 6*a^2*idd^3*im*ip^2*jm^3*m^2*p^5*z 5 +
      8*a^2*idd^3*im*ip^2*jm^3*m^2*p^4*z 5 - 2*a^2*idd^3*im*ip^2*jm^3*m^2*p^3*z 5 -
      4*a^2*idd^3*im*ip^2*jm^3*m^2*p^2*z 5 + 2*a^2*idd^3*im*ip^2*jm^3*m*p^5*z 5 +
      4*a^2*idd^3*im*ip^2*jm^3*m*p^4*z 5 + 2*a^2*idd^3*im*ip^2*jm^3*m*p^3*z 5 -
      2*a^2*idd^3*im*ip^2*jm^2*m^6*p^2*z 5 - 2*a^2*idd^3*im*ip^2*jm^2*m^6*p*z 5 +
      4*a^2*idd^3*im*ip^2*jm^2*m^5*p^3*z 5 - 2*a^2*idd^3*im*ip^2*jm^2*m^5*p^2*z 5 -
      6*a^2*idd^3*im*ip^2*jm^2*m^5*p*z 5 - 2*a^2*idd^3*im*ip^2*jm^2*m^4*p^4*z 5 +
      10*a^2*idd^3*im*ip^2*jm^2*m^4*p^3*z 5 + 6*a^2*idd^3*im*ip^2*jm^2*m^4*p^2*z 5 -
      6*a^2*idd^3*im*ip^2*jm^2*m^4*p*z 5 - 6*a^2*idd^3*im*ip^2*jm^2*m^3*p^4*z 5 +
      6*a^2*idd^3*im*ip^2*jm^2*m^3*p^3*z 5 + 10*a^2*idd^3*im*ip^2*jm^2*m^3*p^2*z 5 -
      2*a^2*idd^3*im*ip^2*jm^2*m^3*p*z 5 - 6*a^2*idd^3*im*ip^2*jm^2*m^2*p^4*z 5 -
      2*a^2*idd^3*im*ip^2*jm^2*m^2*p^3*z 5 + 4*a^2*idd^3*im*ip^2*jm^2*m^2*p^2*z 5 -
      2*a^2*idd^3*im*ip^2*jm^2*m*p^4*z 5 - 2*a^2*idd^3*im*ip^2*jm^2*m*p^3*z 5 -
      2*a^2*idd^3*im*ip*jm^3*m^7*p*z 5 - 2*a^2*idd^3*im*ip*jm^3*m^7*z 5 + 6*a^2*idd^3*im*ip*jm^3*m^6*p^2*z
      5 - 6*a^2*idd^3*im*ip*jm^3*m^6*z 5 - 6*a^2*idd^3*im*ip*jm^3*m^5*p^3*z 5 +
      12*a^2*idd^3*im*ip*jm^3*m^5*p^2*z 5 + 12*a^2*idd^3*im*ip*jm^3*m^5*p*z 5 -
      6*a^2*idd^3*im*ip*jm^3*m^5*z 5 + 2*a^2*idd^3*im*ip*jm^3*m^4*p^4*z 5 -
      16*a^2*idd^3*im*ip*jm^3*m^4*p^3*z 5 + 16*a^2*idd^3*im*ip*jm^3*m^4*p*z 5 -
      2*a^2*idd^3*im*ip*jm^3*m^4*z 5 + 6*a^2*idd^3*im*ip*jm^3*m^3*p^4*z 5 -
      12*a^2*idd^3*im*ip*jm^3*m^3*p^3*z 5 - 12*a^2*idd^3*im*ip*jm^3*m^3*p^2*z 5 +
      6*a^2*idd^3*im*ip*jm^3*m^3*p*z 5 + 6*a^2*idd^3*im*ip*jm^3*m^2*p^4*z 5 -
      6*a^2*idd^3*im*ip*jm^3*m^2*p^2*z 5 + 2*a^2*idd^3*im*ip*jm^3*m*p^4*z 5 +
      2*a^2*idd^3*im*ip*jm^3*m*p^3*z 5 + 2*a^2*idd^3*ip^2*jm^3*m^5*p^3*z 5 +
      4*a^2*idd^3*ip^2*jm^3*m^5*p^2*z 5 + 2*a^2*idd^3*ip^2*jm^3*m^5*p*z 5 -
      4*a^2*idd^3*ip^2*jm^3*m^4*p^4*z 5 - 2*a^2*idd^3*ip^2*jm^3*m^4*p^3*z 5 +
      8*a^2*idd^3*ip^2*jm^3*m^4*p^2*z 5 + 6*a^2*idd^3*ip^2*jm^3*m^4*p*z 5 +
      2*a^2*idd^3*ip^2*jm^3*m^3*p^5*z 5 - 8*a^2*idd^3*ip^2*jm^3*m^3*p^4*z 5 -
      16*a^2*idd^3*ip^2*jm^3*m^3*p^3*z 5 + 6*a^2*idd^3*ip^2*jm^3*m^3*p*z 5 +
      6*a^2*idd^3*ip^2*jm^3*m^2*p^5*z 5 - 16*a^2*idd^3*ip^2*jm^3*m^2*p^3*z 5 -
      8*a^2*idd^3*ip^2*jm^3*m^2*p^2*z 5 + 2*a^2*idd^3*ip^2*jm^3*m^2*p*z 5 + 6*a^2*idd^3*ip^2*jm^3*m*p^5*z
      5 + 8*a^2*idd^3*ip^2*jm^3*m*p^4*z 5 - 2*a^2*idd^3*ip^2*jm^3*m*p^3*z 5 -
      4*a^2*idd^3*ip^2*jm^3*m*p^2*z 5 + 2*a^2*idd^3*ip^2*jm^3*p^5*z 5 + 4*a^2*idd^3*ip^2*jm^3*p^4*z 5 +
      2*a^2*idd^3*ip^2*jm^3*p^3*z 5 - 2*a^2*idd^3*ip^2*jm^2*m^5*p^2*z 5 - 2*a^2*idd^3*ip^2*jm^2*m^5*p*z 5
      + 4*a^2*idd^3*ip^2*jm^2*m^4*p^3*z 5 - 2*a^2*idd^3*ip^2*jm^2*m^4*p^2*z 5 -
      6*a^2*idd^3*ip^2*jm^2*m^4*p*z 5 - 2*a^2*idd^3*ip^2*jm^2*m^3*p^4*z 5 +
      10*a^2*idd^3*ip^2*jm^2*m^3*p^3*z 5 + 6*a^2*idd^3*ip^2*jm^2*m^3*p^2*z 5 -
      6*a^2*idd^3*ip^2*jm^2*m^3*p*z 5 - 6*a^2*idd^3*ip^2*jm^2*m^2*p^4*z 5 +
      6*a^2*idd^3*ip^2*jm^2*m^2*p^3*z 5 + 10*a^2*idd^3*ip^2*jm^2*m^2*p^2*z 5 -
      2*a^2*idd^3*ip^2*jm^2*m^2*p*z 5 - 6*a^2*idd^3*ip^2*jm^2*m*p^4*z 5 - 2*a^2*idd^3*ip^2*jm^2*m*p^3*z 5
      + 4*a^2*idd^3*ip^2*jm^2*m*p^2*z 5 - 2*a^2*idd^3*ip^2*jm^2*p^4*z 5 - 2*a^2*idd^3*ip^2*jm^2*p^3*z 5 -
      2*a^2*idd^3*ip*jm^3*m^6*p*z 5 - 2*a^2*idd^3*ip*jm^3*m^6*z 5 + 6*a^2*idd^3*ip*jm^3*m^5*p^2*z 5 -
      6*a^2*idd^3*ip*jm^3*m^5*z 5 - 6*a^2*idd^3*ip*jm^3*m^4*p^3*z 5 + 12*a^2*idd^3*ip*jm^3*m^4*p^2*z 5 +
      12*a^2*idd^3*ip*jm^3*m^4*p*z 5 - 6*a^2*idd^3*ip*jm^3*m^4*z 5 + 2*a^2*idd^3*ip*jm^3*m^3*p^4*z 5 -
      16*a^2*idd^3*ip*jm^3*m^3*p^3*z 5 + 16*a^2*idd^3*ip*jm^3*m^3*p*z 5 - 2*a^2*idd^3*ip*jm^3*m^3*z 5 +
      6*a^2*idd^3*ip*jm^3*m^2*p^4*z 5 - 12*a^2*idd^3*ip*jm^3*m^2*p^3*z 5 - 12*a^2*idd^3*ip*jm^3*m^2*p^2*z
      5 + 6*a^2*idd^3*ip*jm^3*m^2*p*z 5 + 6*a^2*idd^3*ip*jm^3*m*p^4*z 5 - 6*a^2*idd^3*ip*jm^3*m*p^2*z 5 +
      2*a^2*idd^3*ip*jm^3*p^4*z 5 + 2*a^2*idd^3*ip*jm^3*p^3*z 5 - a*idd^3*im^2*ip*jm^2*m^7*p*z 13 -
      a*idd^3*im^2*ip*jm^2*m^7*z 13 + 3*a*idd^3*im^2*ip*jm^2*m^6*p^2*z 13 - 3*a*idd^3*im^2*ip*jm^2*m^6*z
      13 - 3*a*idd^3*im^2*ip*jm^2*m^5*p^3*z 13 + 6*a*idd^3*im^2*ip*jm^2*m^5*p^2*z 13 +
      6*a*idd^3*im^2*ip*jm^2*m^5*p*z 13 - 3*a*idd^3*im^2*ip*jm^2*m^5*z 13 + a*idd^3*im^2*ip*jm^2*m^4*p^4*z
      13 - 8*a*idd^3*im^2*ip*jm^2*m^4*p^3*z 13 + 8*a*idd^3*im^2*ip*jm^2*m^4*p*z 13 -
      a*idd^3*im^2*ip*jm^2*m^4*z 13 + 3*a*idd^3*im^2*ip*jm^2*m^3*p^4*z 13 -
      6*a*idd^3*im^2*ip*jm^2*m^3*p^3*z 13 - 6*a*idd^3*im^2*ip*jm^2*m^3*p^2*z 13 +
      3*a*idd^3*im^2*ip*jm^2*m^3*p*z 13 + 3*a*idd^3*im^2*ip*jm^2*m^2*p^4*z 13 -
      3*a*idd^3*im^2*ip*jm^2*m^2*p^2*z 13 + a*idd^3*im^2*ip*jm^2*m*p^4*z 13 + a*idd^3*im^2*ip*jm^2*m*p^3*z
      13 - a*idd^3*im*ip*jm^2*m^6*p*z 13 - a*idd^3*im*ip*jm^2*m^6*z 13 + 3*a*idd^3*im*ip*jm^2*m^5*p^2*z 13
      - 3*a*idd^3*im*ip*jm^2*m^5*z 13 - 3*a*idd^3*im*ip*jm^2*m^4*p^3*z 13 + 6*a*idd^3*im*ip*jm^2*m^4*p^2*z
      13 + 6*a*idd^3*im*ip*jm^2*m^4*p*z 13 - 3*a*idd^3*im*ip*jm^2*m^4*z 13 + a*idd^3*im*ip*jm^2*m^3*p^4*z
      13 - 8*a*idd^3*im*ip*jm^2*m^3*p^3*z 13 + 8*a*idd^3*im*ip*jm^2*m^3*p*z 13 - a*idd^3*im*ip*jm^2*m^3*z
      13 + 3*a*idd^3*im*ip*jm^2*m^2*p^4*z 13 - 6*a*idd^3*im*ip*jm^2*m^2*p^3*z 13 -
      6*a*idd^3*im*ip*jm^2*m^2*p^2*z 13 + 3*a*idd^3*im*ip*jm^2*m^2*p*z 13 + 3*a*idd^3*im*ip*jm^2*m*p^4*z
      13 - 3*a*idd^3*im*ip*jm^2*m*p^2*z 13 + a*idd^3*im*ip*jm^2*p^4*z 13 + a*idd^3*im*ip*jm^2*p^3*z 13 -
      a*idd^3*ip*jm^2*m^5*p*z 13 - a*idd^3*ip*jm^2*m^5*z 13 + 3*a*idd^3*ip*jm^2*m^4*p^2*z 13 -
      3*a*idd^3*ip*jm^2*m^4*z 13 - 3*a*idd^3*ip*jm^2*m^3*p^3*z 13 + 6*a*idd^3*ip*jm^2*m^3*p^2*z 13 +
      6*a*idd^3*ip*jm^2*m^3*p*z 13 - 3*a*idd^3*ip*jm^2*m^3*z 13 + a*idd^3*ip*jm^2*m^2*p^4*z 13 -
      8*a*idd^3*ip*jm^2*m^2*p^3*z 13 + 8*a*idd^3*ip*jm^2*m^2*p*z 13 - a*idd^3*ip*jm^2*m^2*z 13 +
      3*a*idd^3*ip*jm^2*m*p^4*z 13 - 6*a*idd^3*ip*jm^2*m*p^3*z 13 - 6*a*idd^3*ip*jm^2*m*p^2*z 13 +
      3*a*idd^3*ip*jm^2*m*p*z 13 + 3*a*idd^3*ip*jm^2*p^4*z 13 - 3*a*idd^3*ip*jm^2*p^2*z 13 -
      a*idd^3*jm^2*p^3*z 13 - a*idd^3*jm^2*p^2*z 13 - a*idd^3*jm*p^3*z 13 - a*idd^3*jm*p^2*z 13 +
      a*idd^3*p^2*z 13 + a*idd^3*p*z 13 + 3*a*idd^2*im*ip*jm*m^2*p^3*z 13 + 3*a*idd^2*im*ip*jm*m^2*p^2*z
      13 + 6*a*idd^2*im*ip*jm*m*p^3*z 13 + 6*a*idd^2*im*ip*jm*m*p^2*z 13 + 3*a*idd^2*im*ip*jm*p^3*z 13 +
      3*a*idd^2*im*ip*jm*p^2*z 13 - 6*a*idd^2*ip*jm^2*m^2*p^3*z 13 - 12*a*idd^2*ip*jm^2*m^2*p^2*z 13 -
      6*a*idd^2*ip*jm^2*m^2*p*z 13 - 12*a*idd^2*ip*jm^2*m*p^3*z 13 - 24*a*idd^2*ip*jm^2*m*p^2*z 13 -
      12*a*idd^2*ip*jm^2*m*p*z 13 - 6*a*idd^2*ip*jm^2*p^3*z 13 - 12*a*idd^2*ip*jm^2*p^2*z 13 -
      6*a*idd^2*ip*jm^2*p*z 13 + 6*a*idd^2*ip*jm*m^2*p^2*z 13 + 6*a*idd^2*ip*jm*m^2*p*z 13 +
      3*a*idd^2*ip*jm*m*p^3*z 13 + 15*a*idd^2*ip*jm*m*p^2*z 13 + 12*a*idd^2*ip*jm*m*p*z 13 +
      6*a*idd^2*ip*jm*p^3*z 13 + 12*a*idd^2*ip*jm*p^2*z 13 + 6*a*idd^2*ip*jm*p*z 13 - 6*a*idd^2*ip*m^2*p*z
      13 - 12*a*idd^2*ip*m*p*z 13 - 6*a*idd^2*ip*p*z 13 - 3*a*idd^2*jm*p^2*z 13 - 3*a*idd^2*jm*p*z 13 +
      4*a*idd^2*p*z 13 + 4*a*idd^2*z 13 + 4*a*idd*ip*jm*m^2*p*z 8 + 4*a*idd*ip*jm*m^2*z 8 -
      4*a*idd*ip*jm*m*p^2*z 8 + 4*a*idd*ip*jm*m*z 8 - 4*a*idd*ip*jm*p^2*z 8 - 4*a*idd*ip*jm*p*z 8 +
      4*a*idd*ip*z 13 - 6*a*idd*jm*m^2*z 13 + 6*a*idd*jm*m*p*z 13 - 6*a*idd*jm*m*z 13 + 6*a*idd*jm*p*z 13
      + 4*a*idd*z 13 - 4*a*ip*p*z 13 - 4*a*ip*z 13 - 2*idd^3*im^2*ip^2*jm^2*m^7*p^2*z 5 -
      2*idd^3*im^2*ip^2*jm^2*m^7*p*z 5 + 4*idd^3*im^2*ip^2*jm^2*m^6*p^3*z 5 -
      2*idd^3*im^2*ip^2*jm^2*m^6*p^2*z 5 - 6*idd^3*im^2*ip^2*jm^2*m^6*p*z 5 -
      2*idd^3*im^2*ip^2*jm^2*m^5*p^4*z 5 + 10*idd^3*im^2*ip^2*jm^2*m^5*p^3*z 5 +
      6*idd^3*im^2*ip^2*jm^2*m^5*p^2*z 5 - 6*idd^3*im^2*ip^2*jm^2*m^5*p*z 5 -
      6*idd^3*im^2*ip^2*jm^2*m^4*p^4*z 5 + 6*idd^3*im^2*ip^2*jm^2*m^4*p^3*z 5 +
      10*idd^3*im^2*ip^2*jm^2*m^4*p^2*z 5 - 2*idd^3*im^2*ip^2*jm^2*m^4*p*z 5 -
      6*idd^3*im^2*ip^2*jm^2*m^3*p^4*z 5 - 2*idd^3*im^2*ip^2*jm^2*m^3*p^3*z 5 +
      4*idd^3*im^2*ip^2*jm^2*m^3*p^2*z 5 - 2*idd^3*im^2*ip^2*jm^2*m^2*p^4*z 5 -
      2*idd^3*im^2*ip^2*jm^2*m^2*p^3*z 5 + 2*idd^3*im*ip^2*jm^3*m^7*p^2*z 5 + 4*idd^3*im*ip^2*jm^3*m^7*p*z
      5 + 2*idd^3*im*ip^2*jm^3*m^7*z 5 - 4*idd^3*im*ip^2*jm^3*m^6*p^3*z 5 - 2*idd^3*im*ip^2*jm^3*m^6*p^2*z
      5 + 8*idd^3*im*ip^2*jm^3*m^6*p*z 5 + 6*idd^3*im*ip^2*jm^3*m^6*z 5 + 2*idd^3*im*ip^2*jm^3*m^5*p^4*z 5
      - 8*idd^3*im*ip^2*jm^3*m^5*p^3*z 5 - 16*idd^3*im*ip^2*jm^3*m^5*p^2*z 5 + 6*idd^3*im*ip^2*jm^3*m^5*z
      5 + 6*idd^3*im*ip^2*jm^3*m^4*p^4*z 5 - 16*idd^3*im*ip^2*jm^3*m^4*p^2*z 5 -
      8*idd^3*im*ip^2*jm^3*m^4*p*z 5 + 2*idd^3*im*ip^2*jm^3*m^4*z 5 + 6*idd^3*im*ip^2*jm^3*m^3*p^4*z 5 +
      8*idd^3*im*ip^2*jm^3*m^3*p^3*z 5 - 2*idd^3*im*ip^2*jm^3*m^3*p^2*z 5 - 4*idd^3*im*ip^2*jm^3*m^3*p*z 5
      + 2*idd^3*im*ip^2*jm^3*m^2*p^4*z 5 + 4*idd^3*im*ip^2*jm^3*m^2*p^3*z 5 +
      2*idd^3*im*ip^2*jm^3*m^2*p^2*z 5 - 2*idd^3*im*ip^2*jm^2*m^6*p^2*z 5 - 2*idd^3*im*ip^2*jm^2*m^6*p*z 5
      + 4*idd^3*im*ip^2*jm^2*m^5*p^3*z 5 - 2*idd^3*im*ip^2*jm^2*m^5*p^2*z 5 - 6*idd^3*im*ip^2*jm^2*m^5*p*z
      5 - 2*idd^3*im*ip^2*jm^2*m^4*p^4*z 5 + 10*idd^3*im*ip^2*jm^2*m^4*p^3*z 5 +
      6*idd^3*im*ip^2*jm^2*m^4*p^2*z 5 - 6*idd^3*im*ip^2*jm^2*m^4*p*z 5 - 6*idd^3*im*ip^2*jm^2*m^3*p^4*z 5
      + 6*idd^3*im*ip^2*jm^2*m^3*p^3*z 5 + 10*idd^3*im*ip^2*jm^2*m^3*p^2*z 5 -
      2*idd^3*im*ip^2*jm^2*m^3*p*z 5 - 6*idd^3*im*ip^2*jm^2*m^2*p^4*z 5 - 2*idd^3*im*ip^2*jm^2*m^2*p^3*z 5
      + 4*idd^3*im*ip^2*jm^2*m^2*p^2*z 5 - 2*idd^3*im*ip^2*jm^2*m*p^4*z 5 - 2*idd^3*im*ip^2*jm^2*m*p^3*z 5
      + 2*idd^3*ip^2*jm^3*m^6*p^2*z 5 + 4*idd^3*ip^2*jm^3*m^6*p*z 5 + 2*idd^3*ip^2*jm^3*m^6*z 5 -
      4*idd^3*ip^2*jm^3*m^5*p^3*z 5 - 2*idd^3*ip^2*jm^3*m^5*p^2*z 5 + 8*idd^3*ip^2*jm^3*m^5*p*z 5 +
      6*idd^3*ip^2*jm^3*m^5*z 5 + 2*idd^3*ip^2*jm^3*m^4*p^4*z 5 - 8*idd^3*ip^2*jm^3*m^4*p^3*z 5 -
      16*idd^3*ip^2*jm^3*m^4*p^2*z 5 + 6*idd^3*ip^2*jm^3*m^4*z 5 + 6*idd^3*ip^2*jm^3*m^3*p^4*z 5 -
      16*idd^3*ip^2*jm^3*m^3*p^2*z 5 - 8*idd^3*ip^2*jm^3*m^3*p*z 5 + 2*idd^3*ip^2*jm^3*m^3*z 5 +
      6*idd^3*ip^2*jm^3*m^2*p^4*z 5 + 8*idd^3*ip^2*jm^3*m^2*p^3*z 5 - 2*idd^3*ip^2*jm^3*m^2*p^2*z 5 -
      4*idd^3*ip^2*jm^3*m^2*p*z 5 + 2*idd^3*ip^2*jm^3*m*p^4*z 5 + 4*idd^3*ip^2*jm^3*m*p^3*z 5 +
      2*idd^3*ip^2*jm^3*m*p^2*z 5 - 2*idd^3*ip^2*jm^2*m^5*p^2*z 5 - 2*idd^3*ip^2*jm^2*m^5*p*z 5 +
      4*idd^3*ip^2*jm^2*m^4*p^3*z 5 - 2*idd^3*ip^2*jm^2*m^4*p^2*z 5 - 6*idd^3*ip^2*jm^2*m^4*p*z 5 -
      2*idd^3*ip^2*jm^2*m^3*p^4*z 5 + 10*idd^3*ip^2*jm^2*m^3*p^3*z 5 + 6*idd^3*ip^2*jm^2*m^3*p^2*z 5 -
      6*idd^3*ip^2*jm^2*m^3*p*z 5 - 6*idd^3*ip^2*jm^2*m^2*p^4*z 5 + 6*idd^3*ip^2*jm^2*m^2*p^3*z 5 +
      10*idd^3*ip^2*jm^2*m^2*p^2*z 5 - 2*idd^3*ip^2*jm^2*m^2*p*z 5 - 6*idd^3*ip^2*jm^2*m*p^4*z 5 -
      2*idd^3*ip^2*jm^2*m*p^3*z 5 + 4*idd^3*ip^2*jm^2*m*p^2*z 5 - 2*idd^3*ip^2*jm^2*p^4*z 5 -
      2*idd^3*ip^2*jm^2*p^3*z 5 - 2*idd^2*im*ip^2*jm^2*m^5*p*z 5 - 2*idd^2*im*ip^2*jm^2*m^5*z 5 +
      4*idd^2*im*ip^2*jm^2*m^4*p^2*z 5 - 4*idd^2*im*ip^2*jm^2*m^4*z 5 - 2*idd^2*im*ip^2*jm^2*m^3*p^3*z 5 +
      6*idd^2*im*ip^2*jm^2*m^3*p^2*z 5 + 6*idd^2*im*ip^2*jm^2*m^3*p*z 5 - 2*idd^2*im*ip^2*jm^2*m^3*z 5 -
      4*idd^2*im*ip^2*jm^2*m^2*p^3*z 5 + 4*idd^2*im*ip^2*jm^2*m^2*p*z 5 - 2*idd^2*im*ip^2*jm^2*m*p^3*z 5 -
      2*idd^2*im*ip^2*jm^2*m*p^2*z 5 - 2*idd^2*ip^2*jm^2*m^4*p*z 5 - 2*idd^2*ip^2*jm^2*m^4*z 5 +
      4*idd^2*ip^2*jm^2*m^3*p^2*z 5 - 4*idd^2*ip^2*jm^2*m^3*z 5 - 2*idd^2*ip^2*jm^2*m^2*p^3*z 5 +
      6*idd^2*ip^2*jm^2*m^2*p^2*z 5 + 6*idd^2*ip^2*jm^2*m^2*p*z 5 - 2*idd^2*ip^2*jm^2*m^2*z 5 -
      4*idd^2*ip^2*jm^2*m*p^3*z 5 + 4*idd^2*ip^2*jm^2*m*p*z 5 - 2*idd^2*ip^2*jm^2*p^3*z 5 -
      2*idd^2*ip^2*jm^2*p^2*z 5)/2) * h0 +
    (-(-4*a^3*p*z 8 - 4*a^3*z 8 + 2*a^2*idd^3*ip*jm^3*m^5*p^2*z 5 + 4*a^2*idd^3*ip*jm^3*m^5*p*z 5 +
      2*a^2*idd^3*ip*jm^3*m^5*z 5 - 4*a^2*idd^3*ip*jm^3*m^4*p^3*z 5 - 2*a^2*idd^3*ip*jm^3*m^4*p^2*z 5 +
      8*a^2*idd^3*ip*jm^3*m^4*p*z 5 + 6*a^2*idd^3*ip*jm^3*m^4*z 5 + 2*a^2*idd^3*ip*jm^3*m^3*p^4*z 5 -
      8*a^2*idd^3*ip*jm^3*m^3*p^3*z 5 - 16*a^2*idd^3*ip*jm^3*m^3*p^2*z 5 + 6*a^2*idd^3*ip*jm^3*m^3*z 5 +
      6*a^2*idd^3*ip*jm^3*m^2*p^4*z 5 - 16*a^2*idd^3*ip*jm^3*m^2*p^2*z 5 - 8*a^2*idd^3*ip*jm^3*m^2*p*z 5 +
      2*a^2*idd^3*ip*jm^3*m^2*z 5 + 6*a^2*idd^3*ip*jm^3*m*p^4*z 5 + 8*a^2*idd^3*ip*jm^3*m*p^3*z 5 -
      2*a^2*idd^3*ip*jm^3*m*p^2*z 5 - 4*a^2*idd^3*ip*jm^3*m*p*z 5 + 2*a^2*idd^3*ip*jm^3*p^4*z 5 +
      4*a^2*idd^3*ip*jm^3*p^3*z 5 + 2*a^2*idd^3*ip*jm^3*p^2*z 5 - 2*a^2*idd^3*ip*jm^2*m^5*p*z 5 -
      2*a^2*idd^3*ip*jm^2*m^5*z 5 + 4*a^2*idd^3*ip*jm^2*m^4*p^2*z 5 - 2*a^2*idd^3*ip*jm^2*m^4*p*z 5 -
      6*a^2*idd^3*ip*jm^2*m^4*z 5 - 2*a^2*idd^3*ip*jm^2*m^3*p^3*z 5 + 10*a^2*idd^3*ip*jm^2*m^3*p^2*z 5 +
      6*a^2*idd^3*ip*jm^2*m^3*p*z 5 - 6*a^2*idd^3*ip*jm^2*m^3*z 5 - 6*a^2*idd^3*ip*jm^2*m^2*p^3*z 5 +
      6*a^2*idd^3*ip*jm^2*m^2*p^2*z 5 + 10*a^2*idd^3*ip*jm^2*m^2*p*z 5 - 2*a^2*idd^3*ip*jm^2*m^2*z 5 -
      6*a^2*idd^3*ip*jm^2*m*p^3*z 5 - 2*a^2*idd^3*ip*jm^2*m*p^2*z 5 + 4*a^2*idd^3*ip*jm^2*m*p*z 5 -
      2*a^2*idd^3*ip*jm^2*p^3*z 5 - 2*a^2*idd^3*ip*jm^2*p^2*z 5 - 2*a^2*idd^3*jm^3*m^6*z 5 +
      8*a^2*idd^3*jm^3*m^5*p*z 5 + 4*a^2*idd^3*jm^3*m^5*z 5 - 10*a^2*idd^3*jm^3*m^4*p^2*z 5 +
      10*a^2*idd^3*jm^3*m^4*p*z 5 + 20*a^2*idd^3*jm^3*m^4*z 5 + 4*a^2*idd^3*jm^3*m^3*p^3*z 5 -
      24*a^2*idd^3*jm^3*m^3*p^2*z 5 - 16*a^2*idd^3*jm^3*m^3*p*z 5 + 16*a^2*idd^3*jm^3*m^3*z 5 +
      12*a^2*idd^3*jm^3*m^2*p^3*z 5 - 12*a^2*idd^3*jm^3*m^2*p^2*z 5 - 28*a^2*idd^3*jm^3*m^2*p*z 5 -
      2*a^2*idd^3*jm^3*m^2*z 5 + 12*a^2*idd^3*jm^3*m*p^3*z 5 + 8*a^2*idd^3*jm^3*m*p^2*z 5 -
      8*a^2*idd^3*jm^3*m*p*z 5 - 4*a^2*idd^3*jm^3*m*z 5 + 4*a^2*idd^3*jm^3*p^3*z 5 +
      6*a^2*idd^3*jm^3*p^2*z 5 + 2*a^2*idd^3*jm^3*p*z 5 - 2*a^2*idd^3*jm^2*m^5*z 5 +
      4*a^2*idd^3*jm^2*m^4*p*z 5 - 2*a^2*idd^3*jm^2*m^4*z 5 - 2*a^2*idd^3*jm^2*m^3*p^2*z 5 +
      10*a^2*idd^3*jm^2*m^3*p*z 5 + 6*a^2*idd^3*jm^2*m^3*z 5 - 6*a^2*idd^3*jm^2*m^2*p^2*z 5 +
      6*a^2*idd^3*jm^2*m^2*p*z 5 + 10*a^2*idd^3*jm^2*m^2*z 5 - 6*a^2*idd^3*jm^2*m*p^2*z 5 -
      2*a^2*idd^3*jm^2*m*p*z 5 + 4*a^2*idd^3*jm^2*m*z 5 - 2*a^2*idd^3*jm^2*p^2*z 5 - 2*a^2*idd^3*jm^2*p*z
      5 - 4*a^2*idd^3*m^2*z 5 + 4*a^2*idd^2*m*z 5 - 4*a^2*idd*z 5 - 4*a^2*ip*p*z 5 - 4*a^2*ip*z 5 -
      4*a^2*z 5 + a*idd^3*im*jm^2*p^3*z 13 + a*idd^3*im*jm^2*p^2*z 13 - a*idd^3*jm^2*m^5*z 13 +
      3*a*idd^3*jm^2*m^4*p*z 13 - 3*a*idd^3*jm^2*m^3*p^2*z 13 + 6*a*idd^3*jm^2*m^3*p*z 13 +
      6*a*idd^3*jm^2*m^3*z 13 + a*idd^3*jm^2*m^2*p^3*z 13 - 8*a*idd^3*jm^2*m^2*p^2*z 13 +
      8*a*idd^3*jm^2*m^2*z 13 + 3*a*idd^3*jm^2*m*p^3*z 13 - 6*a*idd^3*jm^2*m*p^2*z 13 -
      6*a*idd^3*jm^2*m*p*z 13 + 3*a*idd^3*jm^2*m*z 13 + 3*a*idd^3*jm^2*p^3*z 13 - 3*a*idd^3*jm^2*p*z 13 -
      a*idd^3*m^2*z 13 - a*idd^3*m*z 13 + 3*a*idd^2*im*jm*p^2*z 13 + 3*a*idd^2*im*jm*p*z 13 -
      6*a*idd^2*jm^2*m^2*p^2*z 13 - 12*a*idd^2*jm^2*m^2*p*z 13 - 6*a*idd^2*jm^2*m^2*z 13 -
      12*a*idd^2*jm^2*m*p^2*z 13 - 24*a*idd^2*jm^2*m*p*z 13 - 12*a*idd^2*jm^2*m*z 13 -
      6*a*idd^2*jm^2*p^2*z 13 - 12*a*idd^2*jm^2*p*z 13 - 6*a*idd^2*jm^2*z 13 + 3*a*idd^2*jm*m^3*z 13 +
      6*a*idd^2*jm*m^2*p*z 13 + 12*a*idd^2*jm*m^2*z 13 + 3*a*idd^2*jm*m*p^2*z 13 + 15*a*idd^2*jm*m*p*z 13
      + 15*a*idd^2*jm*m*z 13 + 6*a*idd^2*jm*p^2*z 13 + 12*a*idd^2*jm*p*z 13 + 6*a*idd^2*jm*z 13 -
      6*a*idd^2*m^2*z 13 - 8*a*idd^2*m*z 13 - 2*a*idd^2*z 13 - 4*a*idd*im*z 13 + 4*a*idd*jm*m^2*z 8 -
      4*a*idd*jm*m*p*z 8 - 4*a*idd*jm*p*z 8 - 4*a*idd*jm*z 8 - 4*a*idd*z 13 + 4*a*idd*z 8 - 4*a*im*z 13 -
      4*a*z 13 + 4*a*z 8 + 2*idd^3*ip*jm^3*m^6*p*z 5 + 4*idd^3*ip*jm^3*m^6*z 5 - 4*idd^3*ip*jm^3*m^5*p^2*z
      5 - 2*idd^3*ip*jm^3*m^5*p*z 5 + 8*idd^3*ip*jm^3*m^5*z 5 + 2*idd^3*ip*jm^3*m^4*p^3*z 5 -
      8*idd^3*ip*jm^3*m^4*p^2*z 5 - 16*idd^3*ip*jm^3*m^4*p*z 5 + 6*idd^3*ip*jm^3*m^3*p^3*z 5 -
      16*idd^3*ip*jm^3*m^3*p*z 5 - 8*idd^3*ip*jm^3*m^3*z 5 + 6*idd^3*ip*jm^3*m^2*p^3*z 5 +
      8*idd^3*ip*jm^3*m^2*p^2*z 5 - 2*idd^3*ip*jm^3*m^2*p*z 5 - 4*idd^3*ip*jm^3*m^2*z 5 +
      2*idd^3*ip*jm^3*m*p^3*z 5 + 4*idd^3*ip*jm^3*m*p^2*z 5 + 2*idd^3*ip*jm^3*m*p*z 5 -
      2*idd^3*ip*jm^2*m^5*p*z 5 - 2*idd^3*ip*jm^2*m^5*z 5 + 4*idd^3*ip*jm^2*m^4*p^2*z 5 -
      2*idd^3*ip*jm^2*m^4*p*z 5 - 6*idd^3*ip*jm^2*m^4*z 5 - 2*idd^3*ip*jm^2*m^3*p^3*z 5 +
      10*idd^3*ip*jm^2*m^3*p^2*z 5 + 6*idd^3*ip*jm^2*m^3*p*z 5 - 6*idd^3*ip*jm^2*m^3*z 5 -
      6*idd^3*ip*jm^2*m^2*p^3*z 5 + 6*idd^3*ip*jm^2*m^2*p^2*z 5 + 10*idd^3*ip*jm^2*m^2*p*z 5 -
      2*idd^3*ip*jm^2*m^2*z 5 - 6*idd^3*ip*jm^2*m*p^3*z 5 - 2*idd^3*ip*jm^2*m*p^2*z 5 +
      4*idd^3*ip*jm^2*m*p*z 5 - 2*idd^3*ip*jm^2*p^3*z 5 - 2*idd^3*ip*jm^2*p^2*z 5 + 2*idd^3*ip*m^2*z 5 +
      2*idd^3*jm^3*m^6*z 5 - 4*idd^3*jm^3*m^5*p*z 5 - 2*idd^3*jm^3*m^5*z 5 + 2*idd^3*jm^3*m^4*p^2*z 5 -
      8*idd^3*jm^3*m^4*p*z 5 - 16*idd^3*jm^3*m^4*z 5 + 6*idd^3*jm^3*m^3*p^2*z 5 - 16*idd^3*jm^3*m^3*z 5 +
      6*idd^3*jm^3*m^2*p^2*z 5 + 8*idd^3*jm^3*m^2*p*z 5 - 2*idd^3*jm^3*m^2*z 5 + 2*idd^3*jm^3*m*p^2*z 5 +
      4*idd^3*jm^3*m*p*z 5 + 2*idd^3*jm^3*m*z 5 - 2*idd^3*jm^2*m^5*z 5 + 4*idd^3*jm^2*m^4*p*z 5 -
      2*idd^3*jm^2*m^4*z 5 - 2*idd^3*jm^2*m^3*p^2*z 5 + 10*idd^3*jm^2*m^3*p*z 5 + 6*idd^3*jm^2*m^3*z 5 -
      6*idd^3*jm^2*m^2*p^2*z 5 + 6*idd^3*jm^2*m^2*p*z 5 + 10*idd^3*jm^2*m^2*z 5 - 6*idd^3*jm^2*m*p^2*z 5 -
      2*idd^3*jm^2*m*p*z 5 + 4*idd^3*jm^2*m*z 5 - 2*idd^3*jm^2*p^2*z 5 - 2*idd^3*jm^2*p*z 5 +
      2*idd^3*m^2*z 5 - 4*idd^3*m*z 5 - 2*idd^2*ip*jm^2*m^4*z 5 + 4*idd^2*ip*jm^2*m^3*p*z 5 -
      2*idd^2*ip*jm^2*m^2*p^2*z 5 + 6*idd^2*ip*jm^2*m^2*p*z 5 + 6*idd^2*ip*jm^2*m^2*z 5 -
      4*idd^2*ip*jm^2*m*p^2*z 5 + 4*idd^2*ip*jm^2*m*z 5 - 2*idd^2*ip*jm^2*p^2*z 5 - 2*idd^2*ip*jm^2*p*z 5
      - 4*idd^2*ip*m*z 5 + 4*idd^2*jm^2*m^3*z 5 - 2*idd^2*jm^2*m^2*p*z 5 + 6*idd^2*jm^2*m^2*z 5 -
      4*idd^2*jm^2*m*p*z 5 - 2*idd^2*jm^2*p*z 5 - 2*idd^2*jm^2*z 5 - 4*idd^2*m*z 5 + 4*idd^2*z 5 +
      4*idd*ip*z 5 + 4*idd*z 5 + 4*ip*z 5)/2) * h1 +
    (-idd*(4*a^3*idd*jm*m^3*p*z 8 + 4*a^3*idd*jm*m^3*z 8 - 8*a^3*idd*jm*m^2*p^2*z 8 -
      4*a^3*idd*jm*m^2*p*z 8 + 4*a^3*idd*jm*m^2*z 8 + 4*a^3*idd*jm*m*p^3*z 8 - 4*a^3*idd*jm*m*p^2*z 8 -
      8*a^3*idd*jm*m*p*z 8 + 4*a^3*idd*jm*p^3*z 8 + 4*a^3*idd*jm*p^2*z 8 + 4*a^3*idd*m^2*p*z 8 +
      4*a^3*idd*m^2*z 8 - 8*a^3*idd*m*p^2*z 8 - 8*a^3*idd*m*p*z 8 + 4*a^3*idd*p^3*z 8 + 4*a^3*idd*p^2*z 8
      - 2*a^2*idd^2*ip*jm^2*m^5*z 5 - 2*a^2*idd^2*ip*jm^2*m^4*z 5 + 2*a^2*idd^2*ip*jm^2*m^3*z 5 +
      2*a^2*idd^2*ip*jm^2*m^2*z 5 - 4*a^2*idd^2*ip*jm*m^4*z 5 - 4*a^2*idd^2*ip*jm*m^3*z 5 -
      4*a^2*idd^2*ip*m^3*z 5 - 2*a^2*idd^2*jm^2*m^5*z 5 + 8*a^2*idd^2*jm^2*m^4*p*z 5 +
      6*a^2*idd^2*jm^2*m^4*z 5 - 10*a^2*idd^2*jm^2*m^3*p^2*z 5 + 2*a^2*idd^2*jm^2*m^3*p*z 5 +
      14*a^2*idd^2*jm^2*m^3*z 5 + 4*a^2*idd^2*jm^2*m^2*p^3*z 5 - 14*a^2*idd^2*jm^2*m^2*p^2*z 5 -
      18*a^2*idd^2*jm^2*m^2*p*z 5 + 2*a^2*idd^2*jm^2*m^2*z 5 + 8*a^2*idd^2*jm^2*m*p^3*z 5 +
      2*a^2*idd^2*jm^2*m*p^2*z 5 - 10*a^2*idd^2*jm^2*m*p*z 5 - 4*a^2*idd^2*jm^2*m*z 5 +
      4*a^2*idd^2*jm^2*p^3*z 5 + 6*a^2*idd^2*jm^2*p^2*z 5 + 2*a^2*idd^2*jm^2*p*z 5 - 4*a^2*idd^2*jm*m^4*z
      5 + 12*a^2*idd^2*jm*m^3*p*z 5 + 8*a^2*idd^2*jm*m^3*z 5 - 12*a^2*idd^2*jm*m^2*p^2*z 5 +
      12*a^2*idd^2*jm*m^2*z 5 + 4*a^2*idd^2*jm*m*p^3*z 5 - 8*a^2*idd^2*jm*m*p^2*z 5 -
      12*a^2*idd^2*jm*m*p*z 5 + 4*a^2*idd^2*jm*p^3*z 5 + 4*a^2*idd^2*jm*p^2*z 5 - 4*a^2*idd^2*m^3*z 5 +
      12*a^2*idd^2*m^2*p*z 5 + 12*a^2*idd^2*m^2*z 5 - 12*a^2*idd^2*m*p^2*z 5 - 12*a^2*idd^2*m*p*z 5 +
      4*a^2*idd^2*p^3*z 5 + 4*a^2*idd^2*p^2*z 5 + a*idd^2*im*jm*p^3*z 13 + a*idd^2*im*jm*p^2*z 13 +
      a*idd^2*im*p^3*z 13 + a*idd^2*im*p^2*z 13 - a*idd^2*ip*jm*m^4*z 13 - 2*a*idd^2*ip*jm*m^3*z 13 -
      a*idd^2*ip*jm*m^2*z 13 - a*idd^2*ip*m^3*z 13 - a*idd^2*ip*m^2*z 13 - a*idd^2*jm*m^4*z 13 +
      3*a*idd^2*jm*m^3*p*z 13 + a*idd^2*jm*m^3*z 13 - 3*a*idd^2*jm*m^2*p^2*z 13 + 3*a*idd^2*jm*m^2*p*z 13
      + 5*a*idd^2*jm*m^2*z 13 + a*idd^2*jm*m*p^3*z 13 - 5*a*idd^2*jm*m*p^2*z 13 - 3*a*idd^2*jm*m*p*z 13 +
      3*a*idd^2*jm*m*z 13 + 2*a*idd^2*jm*p^3*z 13 - a*idd^2*jm*p^2*z 13 - 3*a*idd^2*jm*p*z 13 -
      a*idd^2*m^3*z 13 + 3*a*idd^2*m^2*p*z 13 + 2*a*idd^2*m^2*z 13 - 3*a*idd^2*m*p^2*z 13 + 3*a*idd^2*m*z
      13 + a*idd^2*p^3*z 13 - 2*a*idd^2*p^2*z 13 - 3*a*idd^2*p*z 13 + 3*a*idd*im*p^2*z 13 + 3*a*idd*im*p*z
      13 + 3*a*idd*ip*m^2*z 13 + 3*a*idd*ip*m*z 13 - 6*a*idd*jm*m*p^2*z 13 - 12*a*idd*jm*m*p*z 13 -
      6*a*idd*jm*m*z 13 - 6*a*idd*jm*p^2*z 13 - 12*a*idd*jm*p*z 13 - 6*a*idd*jm*z 13 + 3*a*idd*m^2*z 13 +
      6*a*idd*m*p*z 13 + 9*a*idd*m*z 13 - 3*a*idd*p^2*z 13 - 3*a*idd*p*z 13 + 4*a*ip*m*z 8 - 6*a*m*z 13 +
      4*a*m*z 8 + 6*a*p*z 13 - 4*a*p*z 8 - 4*a*z 8 + 2*idd^2*ip^2*jm^2*m^5*z 5 + 4*idd^2*ip^2*jm^2*m^4*z 5
      + 2*idd^2*ip^2*jm^2*m^3*z 5 + 2*idd^2*ip^2*jm*m^4*z 5 + 2*idd^2*ip^2*jm*m^3*z 5 + 2*idd^2*ip^2*m^3*z
      5 + 4*idd^2*ip*jm^2*m^5*z 5 + 4*idd^2*ip*jm^2*m^4*z 5 - 4*idd^2*ip*jm^2*m^3*z 5 -
      4*idd^2*ip*jm^2*m^2*z 5 + 2*idd^2*ip*jm*m^4*z 5 - 4*idd^2*ip*jm*m^3*z 5 - 6*idd^2*ip*jm*m^2*z 5 +
      2*idd^2*ip*m^3*z 5 - 6*idd^2*ip*m^2*z 5 + 2*idd^2*jm^2*m^5*z 5 - 4*idd^2*jm^2*m^4*p*z 5 -
      4*idd^2*jm^2*m^4*z 5 + 2*idd^2*jm^2*m^3*p^2*z 5 - 4*idd^2*jm^2*m^3*p*z 5 - 12*idd^2*jm^2*m^3*z 5 +
      4*idd^2*jm^2*m^2*p^2*z 5 + 4*idd^2*jm^2*m^2*p*z 5 - 4*idd^2*jm^2*m^2*z 5 + 2*idd^2*jm^2*m*p^2*z 5 +
      4*idd^2*jm^2*m*p*z 5 + 2*idd^2*jm^2*m*z 5 - 6*idd^2*jm*m^3*z 5 + 6*idd^2*jm*m^2*p*z 5 -
      2*idd^2*jm*m*p^2*z 5 + 4*idd^2*jm*m*p*z 5 + 6*idd^2*jm*m*z 5 - 2*idd^2*jm*p^2*z 5 - 2*idd^2*jm*p*z 5
      - 6*idd^2*m^2*z 5 + 6*idd^2*m*p*z 5 + 6*idd^2*m*z 5 - 2*idd^2*p^2*z 5 - 2*idd^2*p*z 5 -
      2*idd*ip^2*jm*m^3*z 5 - 2*idd*ip^2*jm*m^2*z 5 - 2*idd*ip^2*m^2*z 5 - 2*idd*ip*jm*m^3*z 5 +
      2*idd*ip*jm*m^2*z 5 + 4*idd*ip*jm*m*z 5 - 2*idd*ip*m^2*z 5 + 4*idd*ip*m*z 5 + 4*idd*jm*m^2*z 5 -
      2*idd*jm*m*p*z 5 + 2*idd*jm*m*z 5 - 2*idd*jm*p*z 5 - 2*idd*jm*z 5 + 4*idd*m*z 5 - 2*idd*p*z 5 -
      2*idd*z 5)/2) * h2 +
    (-(-4*a^3*idd*m*p*z 8 - 4*a^3*idd*m*z 8 + 4*a^3*idd*p^2*z 8 + 4*a^3*idd*p*z 8 + 4*a^3*p*z 8 +
      4*a^3*z 8 + 4*a^2*idd^2*ip*m^2*z 5 + 4*a^2*idd^2*m^2*z 5 - 8*a^2*idd^2*m*p*z 5 - 8*a^2*idd^2*m*z 5 +
      4*a^2*idd^2*p^2*z 5 + 4*a^2*idd^2*p*z 5 - 4*a^2*idd*ip*m*z 5 - 4*a^2*idd*m*z 5 + 4*a^2*idd*p*z 5 +
      4*a^2*idd*z 5 + 4*a^2*ip*z 5 + 4*a^2*z 5 + a*idd^2*im*p^2*z 13 + a*idd^2*im*p*z 13 +
      a*idd^2*ip*m^2*z 13 + a*idd^2*ip*m*z 13 + a*idd^2*m^2*z 13 - 2*a*idd^2*m*p*z 13 - a*idd^2*m*z 13 +
      a*idd^2*p^2*z 13 - a*idd^2*p*z 13 - 2*a*idd^2*z 13 + 4*a*idd*im*p*z 13 + 4*a*idd*im*z 13 -
      4*a*idd*ip*m*z 13 - 4*a*idd*ip*z 13 + 2*a*idd*m*z 13 - 2*a*idd*p*z 13 + 4*a*im*ip*z 13 + 4*a*im*z 13
      + 4*a*ip*z 13 - 4*a*ip*z 8 + 4*a*z 13 - 4*a*z 8 - 2*idd^2*ip^2*m^2*z 5 - 2*idd^2*ip*m^2*z 5 +
      4*idd^2*ip*m*z 5 + 4*idd^2*m*z 5 - 2*idd^2*p*z 5 - 2*idd^2*z 5 + 4*idd*ip^2*m*z 5 + 4*idd*ip*m*z 5 -
      4*idd*ip*z 5 - 4*idd*z 5 - 4*ip^2*z 5 - 4*ip*z 5)/2) * h4

theorem read_v21 (d : Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 2 1) = v21 m p a z := by
  rw [last21 d.spec]
  simp [v21,d.em,d.ep,d.eh,profile,terminalLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  linear_combination
    (-2*ip*jm*z 13*(m + 1)*(p + 1)*(a^2*p + 1)) * h0 +
    (-2*z 13*(a^2*p + a^2 + 1)*(jm*m + jm - 1)) * h1 +
    (-2*z 13*(a^2*p + a^2 + ip + 1)) * h2

end
end Ericksen.AppendixJ.Pencil
