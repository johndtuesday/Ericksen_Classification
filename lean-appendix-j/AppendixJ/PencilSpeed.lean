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

theorem speed0 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 0)) = 2*z 0*z 1 + z 3*z 6*(m + 1)/m := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (z 3*z 6*(idd*p + idd - 1)) * h0 +
    (z 3*z 6*(im + 1)) * h4

theorem speed1 (d : Data s u m p) (a : ℂ) (z : V) (_e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 1)) = p*z 3*z 7/(p + 1) - p*z 4*z 6/(2*(p+1)) + z 1^2 + 3*z 2^2/(4*(m+1)) + z 2*z 4/2 - z 4^2*(m + p +
      1)/(4*(p+1)) + p*z 6^2/(4*m*(p + 1)) := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    _e.x5,_e.x8,_e.x12,_e.x13,_e.x14,_e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (idd*(-im*jm*jp*m^2*p*z 6^2 + im*jm*jp*m*p^2*z 6^2 - im*jm*jp*m*p*z 6^2 + im*jm*jp*p^2*z 6^2 -
      4*jm*jp*m^2*p*z 3*z 7 + 2*jm*jp*m^2*p*z 4*z 6 + 4*jm*jp*m*p^2*z 3*z 7 - jm*jp*m*p^2*z 4^2 -
      2*jm*jp*m*p^2*z 4*z 6 - 4*jm*jp*m*p*z 3*z 7 - jm*jp*m*p*z 4^2 + 2*jm*jp*m*p*z 4*z 6 - jm*jp*m*p*z
      6^2 + 4*jm*jp*p^2*z 3*z 7 - jm*jp*p^2*z 4^2 - 2*jm*jp*p^2*z 4*z 6 + jm*jp*p^2*z 6^2 - jm*jp*p*z 4^2
      - jm*jp*p*z 6^2 - jm*jp*z 6^2 - jm*p*z 6^2 + jm*z 6^2 - jp*z 6^2 + 3*p*z 2^2 + z 6^2)/4) * h0 +
    (-idd*(-im*jp*z 6^2 - im*p*z 6^2 + im*z 6^2 + 4*jp*m*p*z 3*z 7 - 2*jp*m*p*z 4*z 6 - 4*jp*p^2*z 3*z 7
      + jp*p^2*z 4^2 + 2*jp*p^2*z 4*z 6 + jp*p*z 4^2 + jp*p*z 6^2 + 3*p*z 2^2)/4) * h2 +
    ((idd*im*jm*p*z 6^2 - idd*im*jm*z 6^2 + idd*im*z 6^2 + idd*jm*p*z 6^2 - idd*jm*z 6^2 - 4*idd*m*z 3*z
      7 + idd*m*z 4^2 + 2*idd*m*z 4*z 6 + 4*idd*p*z 3*z 7 - idd*p*z 4^2 - 2*idd*p*z 4*z 6 - idd*z 6^2 -
      im*z 6^2 - 4*z 3*z 7 + z 4^2 + 2*z 4*z 6)/4) * h3 +
    ((-im*jp*z 6^2 + im*z 6^2 + 3*jm*z 2^2 - jp*m*z 4^2 - 4*jp*z 3*z 7 + 2*jp*z 4*z 6 + 4*z 3*z 7 - z
      4^2 - 2*z 4*z 6)/4) * h4

theorem speed3 (_d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 3)) = z 0*z 4 + z 1*z 3 := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]

theorem speed4 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 4)) = 2*z 1*z 4 - 2*z 0*z 3/m - 2*z 1*z 6/m := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-2*idd*(p + 1)*(z 0*z 3 + z 1*z 6)) * h0 +
    (2*idd*(p + 1)*(z 0*z 3 + z 1*z 6)) * h2 +
    (-2*im*(z 0*z 3 + z 1*z 6)) * h4

theorem speed5 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 5)) = -p*z 2*z 6/2 + z 2^2*(m*p - 1)/(4*(m+1)) + z 2*z 4/2 + 3*z 4^2*(m + 1)/4 + p*z 6^2*(m + 1)/(4*m) := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-p*(idd*im*m^2*z 6^2 - idd*im*m*p*z 6^2 + idd*im*m*z 6^2 - idd*im*p*z 6^2 - 2*idd*jm*m^2*z 2*z 6 +
      2*idd*jm*m*p*z 2*z 6 - 2*idd*jm*m*z 2*z 6 + 2*idd*jm*p*z 2*z 6 + idd*m*z 2^2 - 3*idd*m*z 4^2 +
      idd*m*z 6^2 - idd*p*z 6^2 + idd*z 2^2 - 3*idd*z 4^2 + z 6^2)/4) * h0 +
    (z 2*(idd*jm*m*p^2*z 2 + 2*idd*jm*m*p*z 2 + idd*jm*m*z 2 + 2*idd*m*p*z 6 + idd*p^2*z 2 - 2*idd*p^2*z
      6 + idd*p*z 2 - p*z 2)/4) * h2 +
    (-(-im*p*z 6^2 + jm*p*z 2^2 + jm*z 2^2 - 3*m*z 4^2 - p*z 2^2 + 2*p*z 2*z 6 - p*z 6^2 - 3*z 4^2)/4) *
      h4

theorem speed6 (_d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 6)) = 2*z 1*z 6 := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  ring

theorem speed7 (_d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 7)) = -z 0*z 4 - z 1*z 3 := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  ring

theorem speed8 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (X 8)) = z 2*z 7 + z 3*z 6*(m + 1)/m := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (z 3*z 6*(idd*p + idd - 1)) * h0 +
    (z 3*z 6*(im + 1)) * h4

theorem speed9 (d : Data s u m p) (a : ℂ) (z : V) (_e : Quiet z) :
    quad a z (spatial (metric s u) 1 (X 0)) = -3*m*z 2^2/(4*(m+1)) - m*z 4^2/(4*(p+1)) - z 0^2 + z 2*z 6/2 - z 3*z 7/(p + 1) + z 4*z 6/(2*(p+1)) +
      z 6^2*(m*p + m + p)/(4*m*(p + 1)) := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    _e.x5,_e.x8,_e.x12,_e.x13,_e.x14,_e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-(-idd*im*jp*m*p^2*z 6^2 - idd*im*jp*p^2*z 6^2 - 4*idd*jm*jp*m^2*z 3*z 7 + 2*idd*jm*jp*m^2*z 4*z 6
      + 4*idd*jm*jp*m*p*z 3*z 7 - 2*idd*jm*jp*m*p*z 4*z 6 - 4*idd*jm*jp*m*z 3*z 7 + 2*idd*jm*jp*m*z 4*z 6
      + 4*idd*jm*jp*p*z 3*z 7 - 2*idd*jm*jp*p*z 4*z 6 - idd*jp*p^2*z 6^2 + idd*jp*z 6^2 - idd*z 6^2 +
      jp*p*z 6^2 + jp*z 6^2)/4) * h0 +
    (-(-idd*jp*m^2*z 4^2 + idd*jp*m*p*z 4^2 + idd*jp*m*p*z 6^2 - 4*idd*jp*m*z 3*z 7 + 2*idd*jp*m*z 4*z 6
      + idd*jp*m*z 6^2 + 4*idd*jp*p*z 3*z 7 - 2*idd*jp*p*z 4*z 6 + 3*idd*p*z 2^2 - 3*z 2^2)/4) * h2 +
    (z 6^2*(idd*im*p - idd*m + idd*p - idd - im - 1)/4) * h3 +
    ((-im*jp*z 6^2 + im*z 6^2 + 3*jm*z 2^2 - jp*m*z 4^2 - 4*jp*z 3*z 7 + 2*jp*z 4*z 6 - 3*z 2^2 + z
      6^2)/4) * h4

theorem speed10 (_d : Data s u m p) (a : ℂ) (z : V) (_e : Quiet z) :
    quad a z (spatial (metric s u) 1 (X 1)) = 0 := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    _e.x5,_e.x8,_e.x12,_e.x13,_e.x14,_e.x16]

theorem speed17 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 1 (X 8)) = -z 2*z 6/2 - z 2^2*(m*p - 1)/(4*p*(m + 1)) + z 2*z 4/(2*p) + z 4^2*(m + 1)/(4*p) + 3*z 6^2*(m +
      1)/(4*m) := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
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
    ((-2*idd*ip*jm*m^2*z 2*z 4 + 2*idd*ip*jm*m*p*z 2*z 4 - 2*idd*ip*jm*m*z 2*z 4 + 2*idd*ip*jm*p*z 2*z 4
      - idd*ip*m^2*z 4^2 + idd*ip*m*p*z 2^2 + idd*ip*m*p*z 4^2 - idd*ip*m*z 4^2 + idd*ip*p*z 2^2 +
      idd*ip*p*z 4^2 + 3*idd*p*z 6^2 + 3*idd*z 6^2 - 3*z 6^2)/4) * h0 +
    (-z 2*(idd*jm^2*m^2*p*z 2 + 2*idd*jm^2*m^2*z 2 + idd*jm^2*m*p*z 2 + 2*idd*jm^2*m*z 2 - 2*idd*jm*m*z
      4 + idd*jm*z 2 - 2*idd*jm*z 4 - idd*m*z 2 - idd*z 2 + 2*idd*z 4 - jm*m*z 2)/4) * h1 +
    (-z 2*(idd*ip*jm*m*z 2 + 2*idd*ip*m*z 4 + idd*jm*m*p*z 2 + 2*idd*jm*m*z 2 + idd*p*z 2 + idd*z 2 -
      2*idd*z 4 - z 2)/4) * h2 +
    ((3*im*z 6^2 + ip*jm*z 2^2 + ip*m*z 4^2 + 2*ip*z 2*z 4 + ip*z 4^2 + jm*z 2^2 - z 2^2 + 3*z 6^2)/4) *
      h4

end
end Ericksen.AppendixJ.Pencil
