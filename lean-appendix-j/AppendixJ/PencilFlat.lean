import AppendixJ.PencilCorrection
import AppendixJ.PencilLinear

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

theorem flat51 (d : Data s u m p) (_g : Regular m p a) (z : V) :
    varC a z (subtract s u 51 0 (1/p)) = 0 := by
  simp only [subtract,map_sub,map_add,map_smul,smul_eq_mul,as51,
    read_v40 d a z,read_v44 d a z]
  rw [read_v51 d]
  simp [v51,v40,v44]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  ring_nf

theorem flat55 (d : Data s u m p) (g : Regular m p a) (z : V) :
    varC a z (subtract s u 55 (b55 m p a) (c55 m p a)) = 0 := by
  have f := Normal.forcing d.spec a
  simp only [subtract,map_sub,map_add,map_smul,smul_eq_mul,as55,
    read_v40 d a z,read_v44 d a z]
  rw [defect,map_sub,map_sub,dir_t,dir_t,
    (split_radial a z (along f 0) (grade_last _ 2 1)).2,
    (split_radial a z (along f 2) (grade_last _ 0 1)).2,shift_eq d.spec,shift_eq d.spec]
  simp only [Fin.sum_univ_three,dir_t,map_add,var_mul,last_base f,mul_zero,add_zero,
    labelCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    read_v21 d a,end01 d.spec f]
  simp [rate,base_b,cylinderPoint,cylinderPolynomials,v21,terminalLin,shift,turn,
    bracketLin,gradientLin,last21 d.spec,d.ep,d.eh,v40,v44,b55,c55,weight_value]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  have h5 := mul_inv_cancel₀ g.ha
  rw [inv5] at h5
  have h6 := mul_inv_cancel₀ g.hr
  rw [inv6] at h6
  linear_combination
    (-2*ip*jm*(m + 1)*(p + 1)*(-3*a^5*ia*ir*p^2*z 13 - 2*a^4*idd*jm*m^2*p^2*z 8 + 2*a^4*idd*jm*m*p^3*z 8
      - 4*a^3*ia*ir*p*z 13 + 2*a^2*idd*jm*m^2*p*z 8 - 2*a^2*idd*jm*m*p^2*z 8 - a^2*idd*m*p*z 13 +
      a^2*idd*p^2*z 13 - 2*a^2*p*z 13 - a*ia*ir*z 13 + idd*m*z 13 - idd*p*z 13 - 2*z 13)) * h0 +
    (2*(2*a^7*ia*ir*jm*m*p^3*z 8 + 2*a^7*ia*ir*jm*m*p^2*z 8 + 4*a^6*ia*ip*ir*jm*m*p^3*z 5 +
      4*a^6*ia*ip*ir*jm*m*p^2*z 5 + 4*a^6*ia*ir*jm*m*p^2*z 5 + 4*a^6*ia*ir*jm*m*p*z 5 +
      3*a^5*ia*ir*jm*m*p^2*z 13 + 2*a^5*ia*ir*jm*m*p^2*z 8 + 3*a^5*ia*ir*jm*m*p*z 13 +
      2*a^5*ia*ir*jm*m*p*z 8 + 3*a^5*ia*ir*jm*p^2*z 13 + 3*a^5*ia*ir*jm*p*z 13 + 2*a^4*idd*jm^2*m^3*p^2*z
      8 + 2*a^4*idd*jm^2*m^3*p*z 8 - 2*a^4*idd*jm^2*m^2*p^3*z 8 + 2*a^4*idd*jm^2*m^2*p*z 8 -
      2*a^4*idd*jm^2*m*p^3*z 8 - 2*a^4*idd*jm^2*m*p^2*z 8 + 4*a^3*ia*ir*jm*m*p*z 13 - 2*a^3*ia*ir*jm*m*p*z
      8 + 4*a^3*ia*ir*jm*m*z 13 - 2*a^3*ia*ir*jm*m*z 8 + 4*a^3*ia*ir*jm*p*z 13 + 4*a^3*ia*ir*jm*z 13 -
      4*a^3*ir*jm*z 5 + 4*a^3*ir*z 5 - 4*a^3*jm*m*p*z 5 - 4*a^3*jm*m*z 5 - 4*a^2*ia*ip*ir*jm*m*p*z 5 -
      4*a^2*ia*ip*ir*jm*m*z 5 - 4*a^2*ia*ir*jm*m*z 5 - 2*a^2*idd*jm^2*m^3*p*z 8 - 2*a^2*idd*jm^2*m^3*z 8 +
      2*a^2*idd*jm^2*m^2*p^2*z 8 - 2*a^2*idd*jm^2*m^2*z 8 + 2*a^2*idd*jm^2*m*p^2*z 8 +
      2*a^2*idd*jm^2*m*p*z 8 + a^2*idd*jm*m^2*p*z 13 + a^2*idd*jm*m^2*z 13 - a^2*idd*jm*m*p^2*z 13 +
      a^2*idd*jm*m*z 13 - a^2*idd*jm*p^2*z 13 - a^2*idd*jm*p*z 13 - 2*a^2*ir*jm*z 8 - a^2*ir*z 13 +
      2*a^2*ir*z 8 + 2*a^2*jm*m*p*z 13 - 2*a^2*jm*m*p*z 8 + 2*a^2*jm*m*z 13 - 2*a^2*jm*m*z 8 +
      2*a^2*jm*p*z 13 + 2*a^2*jm*z 13 - 4*a^2*p*z 13 - 4*a^2*z 13 + a*ia*ir*jm*m*z 13 - 2*a*ia*ir*jm*m*z 8
      + a*ia*ir*jm*z 13 + 4*a*jm*m*z 5 - idd*jm*m^2*z 13 + idd*jm*m*p*z 13 + idd*jm*p*z 13 + idd*jm*z 13 -
      idd*z 13 + 2*jm*m*z 13 + 2*jm*m*z 8 + 2*jm*z 13 - 4*z 13)) * h1 +
    (2*(2*a^7*ia*ir*p^3*z 8 + 2*a^7*ia*ir*p^2*z 8 + 4*a^6*ia*ir*p^2*z 5 + 4*a^6*ia*ir*p*z 5 +
      3*a^5*ia*ir*p^2*z 13 + 2*a^5*ia*ir*p^2*z 8 + 3*a^5*ia*ir*p*z 13 + 2*a^5*ia*ir*p*z 8 +
      2*a^4*idd*jm*m^2*p^2*z 8 + 2*a^4*idd*jm*m^2*p*z 8 - 2*a^4*idd*jm*m*p^3*z 8 - 2*a^4*idd*jm*m*p^2*z 8
      + 2*a^4*idd*m*p^2*z 8 + 2*a^4*idd*m*p*z 8 - 2*a^4*idd*p^3*z 8 - 2*a^4*idd*p^2*z 8 + 4*a^3*ia*ir*p*z
      13 - 2*a^3*ia*ir*p*z 8 + 4*a^3*ia*ir*z 13 - 2*a^3*ia*ir*z 8 - 4*a^3*p*z 5 - 4*a^3*z 5 -
      4*a^2*ia*ip*ir*z 5 - 4*a^2*ia*ir*z 5 - 2*a^2*idd*jm*m^2*p*z 8 - 2*a^2*idd*jm*m^2*z 8 +
      2*a^2*idd*jm*m*p^2*z 8 + 2*a^2*idd*jm*m*p*z 8 + a^2*idd*m*p*z 13 - 2*a^2*idd*m*p*z 8 + a^2*idd*m*z
      13 - 2*a^2*idd*m*z 8 - a^2*idd*p^2*z 13 + 2*a^2*idd*p^2*z 8 - a^2*idd*p*z 13 + 2*a^2*idd*p*z 8 +
      2*a^2*p*z 13 - 2*a^2*p*z 8 + 2*a^2*z 13 - 2*a^2*z 8 + a*ia*ip*ir*z 13 - 2*a*ia*ip*ir*z 8 + a*ia*ir*z
      13 - 2*a*ia*ir*z 8 + 4*a*ip*z 5 + 4*a*z 5 - idd*ip*m*z 13 - idd*m*z 13 + idd*p*z 13 + idd*z 13 +
      2*ip*z 13 + 2*ip*z 8 + 2*z 13 + 2*z 8)) * h2 +
    (2*(2*a^4*jm*p^2*z 8 + 2*a^4*jm*p*z 8 - 2*a^4*p^2*z 8 - 2*a^4*p*z 8 - 2*a^2*jm*p*z 8 - 2*a^2*jm*z 8
      - a^2*p*z 13 + 2*a^2*p*z 8 - a^2*z 13 + 2*a^2*z 8 + ip*z 13 + z 13)) * h4 +
    (-2*ir*(2*a^6*jm*p^3*z 8 + 2*a^6*jm*p^2*z 8 - 2*a^6*p^3*z 8 - 2*a^6*p^2*z 8 + 4*a^5*jm*p^2*z 5 +
      4*a^5*jm*p*z 5 - 4*a^5*p^2*z 5 - 4*a^5*p*z 5 + 2*a^4*jm*p^2*z 8 + 2*a^4*jm*p*z 8 - 3*a^4*p^2*z 13 -
      2*a^4*p^2*z 8 - 3*a^4*p*z 13 - 2*a^4*p*z 8 - 2*a^2*jm*p*z 8 - 2*a^2*jm*z 8 - 4*a^2*p*z 13 +
      2*a^2*p*z 8 - 4*a^2*z 13 + 2*a^2*z 8 - 4*a*ip*jm*z 5 + 4*a*ip*z 5 - 4*a*jm*z 5 + 4*a*z 5 - 2*ip*jm*z
      8 - ip*z 13 + 2*ip*z 8 - 2*jm*z 8 - z 13 + 2*z 8)) * h5 +
    (-2*(2*a^4*jm*p^2*z 8 + 2*a^4*jm*p*z 8 - 2*a^4*p^2*z 8 - 2*a^4*p*z 8 + 4*a^3*jm*p*z 5 + 4*a^3*jm*z 5
      - 4*a^3*p*z 5 - 4*a^3*z 5 - 3*a^2*p*z 13 - 3*a^2*z 13 - 4*a*ip*jm*z 5 + 4*a*ip*z 5 - 4*a*jm*z 5 +
      4*a*z 5 - 2*ip*jm*z 8 - ip*z 13 + 2*ip*z 8 - 2*jm*z 8 - z 13 + 2*z 8)) * h6

theorem flat178 (d : Data s u m p) (g : Regular m p a) (z : V) :
    varC a z (subtract s u 178 (b178 p a) (c178 p a)) = 0 := by
  have f := Normal.forcing d.spec a
  simp only [subtract,map_sub,map_add,map_smul,smul_eq_mul,as178,
    read_v40 d a z,read_v44 d a z]
  rw [differentiate d.spec f z (grade40 s u) 0 (by decide)]
  simp [read_v40 d a,move,turn,rate,weight_value,bracketLin,gradientLin,v40,v44,b178,c178]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  have h6 := mul_inv_cancel₀ g.hr
  rw [inv6] at h6
  linear_combination
    (-a*(a^4*ir*jp*p^3*z 13 + a^4*ir*jp*p^2*z 13 + a^4*ir*p^2*z 13 - 12*a^2*idd*ip*jm*m^2*p^2*z 8 +
      12*a^2*idd*ip*jm*m*p^3*z 8 - 12*a^2*idd*ip*jm*m*p^2*z 8 + 12*a^2*idd*ip*jm*p^3*z 8 + 2*a^2*idd*m*p*z
      13 - 2*a^2*idd*p^2*z 13 - 2*a^2*ir*jp*p^2*z 13 - 2*a^2*ir*jp*p*z 13 - 6*a^2*ir*p*z 13 -
      4*idd*ip*jm*m^2*p*z 8 + 4*idd*ip*jm*m*p^2*z 8 - 4*idd*ip*jm*m*p*z 8 + 4*idd*ip*jm*p^2*z 8 +
      6*idd*m*z 13 - 6*idd*p*z 13 + ir*jp*p*z 13 + ir*jp*z 13 - 11*ir*z 13 + 16*z 13)/2) * h0 +
    (-a*(a^5*ir*jp*p^3*z 5 + a^5*ir*jp*p^2*z 5 + 3*a^5*ir*p^2*z 5 - 3*a^3*ir*jp*p^2*z 5 -
      3*a^3*ir*jp*p*z 5 - 17*a^3*ir*p*z 5 - 12*a^2*idd*jm*m^2*p*z 8 + 12*a^2*idd*jm*m*p^2*z 8 -
      12*a^2*idd*jm*m*p*z 8 + 12*a^2*idd*jm*p^2*z 8 + 3*a*ir*jp*p*z 5 + 3*a*ir*jp*z 5 - 27*a*ir*z 5 +
      36*a*z 5 - 4*idd*jm*m^2*z 8 + 4*idd*jm*m*p*z 8 - 4*idd*jm*m*z 8 + 4*idd*jm*p*z 8)/2) * h1 +
    (-2*a*idd*z 8*(-m + p)*(3*a^2*p + 1)) * h2 +
    (-ir*(a^7*p^3*z 8 + a^6*p^2*z 5 + a^5*im*p^2*z 13 + a^5*p^2*z 13 - 3*a^5*p^2*z 8 - 3*a^4*p*z 5 -
      2*a^3*im*p*z 13 - 2*a^3*p*z 13 + 3*a^3*p*z 8 + 3*a^2*z 5 + a*im*z 13 + a*z 13 - a*z 8 - ip*z 5)/2) *
      h3 +
    (-a*(-a^2*im*p*z 13 - a^2*p*z 13 + 6*a^2*p*z 8 - 3*im*z 13 - 3*z 13 + 2*z 8)) * h4 +
    (-2*a^4*p*z 5 - a^3*im*p*z 13 - a^3*p*z 13 + 12*a^2*z 5 + 5*a*im*z 13 + 5*a*z 13 - 16*a*z 8 + 6*ip*z
      5) * h6

end
end Ericksen.AppendixJ.Pencil
