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

theorem force_0 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 0 = -3*a^2*z 1 - a*z 0 + 3*a*z 8 - 5*a*z 9 - 2*a*z 13*(m + 1)/m - z 5*(2*a^2*p + 1)/p := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    (-2*a^2*idd*ip*jm*m*p^2*z 5 - 2*a^2*idd*ip*jm*m*p*z 5 - 2*a^2*idd*ip*jm*p^2*z 5 -
      2*a^2*idd*ip*jm*p*z 5 + 2*a^2*idd*ip*m*p*z 5 + 2*a^2*idd*ip*p*z 5 + 2*a*idd*m*z 13 - 2*a*idd*p*z 13
      + 2*a*z 13 - idd*ip*m*p*z 5 - idd*ip*p*z 5) * h0 +
    (-z 5*(2*a^2*idd*jm*m*p + 2*a^2*idd*jm*m + 2*a^2*idd*jm*p + 2*a^2*idd*jm - 2*a^2*idd*m - 2*a^2*idd -
      2*a^2 - idd*jm*m^2 - idd*jm*m + idd*m)) * h1 +
    (-idd*z 5*(2*a^2*p + 2*a^2 - ip*m - m)) * h2 +
    (-2*a^2*z 5 - 2*a*im*z 13 - 2*a*z 13 - ip*z 5) * h4

theorem force_8 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 8 = -a*z 13*(m + 1)/m := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-a*z 13*(-idd*m + idd*p - 1)) * h0 +
    (-a*z 13*(im + 1)) * h4

theorem force_11 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 11 = -2*a^2*z 8*(m + 1)*(p + 1)/m - 2*z 13*(m + 1)/m := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    (-2*(a^2*idd^2*im*jm*m^4*p*z 8 + a^2*idd^2*im*jm*m^4*z 8 - 2*a^2*idd^2*im*jm*m^3*p^2*z 8 +
      2*a^2*idd^2*im*jm*m^3*z 8 + a^2*idd^2*im*jm*m^2*p^3*z 8 - 3*a^2*idd^2*im*jm*m^2*p^2*z 8 -
      3*a^2*idd^2*im*jm*m^2*p*z 8 + a^2*idd^2*im*jm*m^2*z 8 + 2*a^2*idd^2*im*jm*m*p^3*z 8 -
      2*a^2*idd^2*im*jm*m*p*z 8 + a^2*idd^2*im*jm*p^3*z 8 + a^2*idd^2*im*jm*p^2*z 8 + a^2*idd^2*jm*m^3*p*z
      8 + a^2*idd^2*jm*m^3*z 8 - 2*a^2*idd^2*jm*m^2*p^2*z 8 + 2*a^2*idd^2*jm*m^2*z 8 +
      a^2*idd^2*jm*m*p^3*z 8 - 3*a^2*idd^2*jm*m*p^2*z 8 - 3*a^2*idd^2*jm*m*p*z 8 + a^2*idd^2*jm*m*z 8 +
      a^2*idd^2*jm*p^3*z 8 - a^2*idd^2*jm*p^2*z 8 - 2*a^2*idd^2*jm*p*z 8 + a^2*idd^2*p^2*z 8 +
      a^2*idd^2*p*z 8 + a^2*idd*p*z 8 + a^2*idd*z 8 - a^2*p*z 8 - a^2*z 8 - idd*m*z 13 + idd*p*z 13 - z
      13)) * h0 +
    (-2*a^2*idd^2*z 8*(p + 1)*(im*p^2 + m^2 - 2*m*p + m + p^2 - 2*p)) * h2 +
    (-2*(a^2*idd*im*p^2*z 8 + a^2*idd*im*p*z 8 - a^2*idd*m*p*z 8 - a^2*idd*m*z 8 + a^2*idd*p^2*z 8 -
      a^2*idd*z 8 + a^2*im*p*z 8 + a^2*im*z 8 + a^2*p*z 8 + a^2*z 8 + im*z 13 + z 13)) * h4

theorem force_12 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 12 = a^2*z 5*(p + 1) + a*z 13*(m*p + m + p - 1)/(2*m) := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    (a*(-2*a*idd*jm*m^2*p*z 5 - 2*a*idd*jm*m^2*z 5 + 2*a*idd*jm*m*p^2*z 5 - 2*a*idd*jm*m*z 5 +
      2*a*idd*jm*p^2*z 5 + 2*a*idd*jm*p*z 5 + idd^2*im*jm*m^2*p^3*z 13 + idd^2*im*jm*m^2*p^2*z 13 +
      2*idd^2*im*jm*m*p^3*z 13 + 2*idd^2*im*jm*m*p^2*z 13 + idd^2*im*jm*p^3*z 13 + idd^2*im*jm*p^2*z 13 -
      2*idd^2*im*m^2*p^2*z 13 - 4*idd^2*im*m*p^2*z 13 - 2*idd^2*im*p^2*z 13 + 2*idd^2*jm*m^2*p^2*z 13 +
      2*idd^2*jm*m^2*p*z 13 + idd^2*jm*m*p^3*z 13 + 5*idd^2*jm*m*p^2*z 13 + 4*idd^2*jm*m*p*z 13 +
      idd^2*jm*p^3*z 13 + 3*idd^2*jm*p^2*z 13 + 2*idd^2*jm*p*z 13 - 2*idd^2*m*p^2*z 13 - 3*idd^2*p^2*z 13
      - idd^2*p*z 13 + idd*p*z 13 - idd*z 13 - p*z 13 - z 13)/2) * h0 +
    (a*idd*(p + 1)*(-2*a*m*z 5 + 2*a*p*z 5 + idd*im*p^2*z 13 - 2*idd*jm*m^2*p*z 13 - 2*idd*jm*m^2*z 13 -
      2*idd*jm*m*p*z 13 - 2*idd*jm*m*z 13 + idd*m^2*z 13 - idd*m*z 13 + idd*p^2*z 13 + 2*idd*p*z 13)/2) *
      h2 +
    (a*(2*a*p*z 5 + 2*a*z 5 + idd*im*p^2*z 13 - idd*im*p*z 13 - idd*m*p*z 13 - idd*m*z 13 + idd*p^2*z 13
      + idd*z 13 + im*p*z 13 - im*z 13 + p*z 13 + z 13)/2) * h4

theorem force_14 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 14 = -a*p*z 14 := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    (-a*idd*jm*p*z 14*(-m + p)*(m + 1)) * h0 +
    (-a*idd*p*z 14*(-m + p)) * h2 +
    (-a*p*z 14) * h4

theorem force_16 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 16 = a*z 13/m - z 5*(p + 1)/p := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    (-idd*(a*jm*m*z 13 + a*jm*z 13 - a*z 13 - ip*jm*m^2*p*z 5 - ip*jm*m^2*z 5 + ip*jm*m*p^2*z 5 -
      ip*jm*m*z 5 + ip*jm*p^2*z 5 + ip*jm*p*z 5)) * h0 +
    (-z 5*(-idd*jm*m^2 + idd*jm*m*p + idd*jm*p + idd*jm - idd - 1)) * h1 +
    (-idd*(-a*im*p*z 13 + a*z 13 - ip*m*z 5 - m*z 5 + p*z 5 + z 5)) * h2 +
    (a*im*z 13 - ip*z 5 - z 5) * h4

theorem force_25 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 25 = z 8*(p + 1)/p + z 13*(m*p - m - p - 1)/(2*m*p) := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    ((-idd^2*im*ip*jm*m^2*p^3*z 13 - idd^2*im*ip*jm*m^2*p^2*z 13 - 2*idd^2*im*ip*jm*m*p^3*z 13 -
      2*idd^2*im*ip*jm*m*p^2*z 13 - idd^2*im*ip*jm*p^3*z 13 - idd^2*im*ip*jm*p^2*z 13 +
      2*idd^2*ip*jm^2*m^2*p^3*z 13 + 4*idd^2*ip*jm^2*m^2*p^2*z 13 + 2*idd^2*ip*jm^2*m^2*p*z 13 +
      4*idd^2*ip*jm^2*m*p^3*z 13 + 8*idd^2*ip*jm^2*m*p^2*z 13 + 4*idd^2*ip*jm^2*m*p*z 13 +
      2*idd^2*ip*jm^2*p^3*z 13 + 4*idd^2*ip*jm^2*p^2*z 13 + 2*idd^2*ip*jm^2*p*z 13 -
      2*idd^2*ip*jm*m^2*p^2*z 13 - 2*idd^2*ip*jm*m^2*p*z 13 - idd^2*ip*jm*m*p^3*z 13 -
      5*idd^2*ip*jm*m*p^2*z 13 - 4*idd^2*ip*jm*m*p*z 13 - 2*idd^2*ip*jm*p^3*z 13 - 4*idd^2*ip*jm*p^2*z 13
      - 2*idd^2*ip*jm*p*z 13 + 2*idd^2*ip*m^2*p*z 13 + 4*idd^2*ip*m*p*z 13 + 2*idd^2*ip*p*z 13 +
      idd^2*jm*p^2*z 13 + idd^2*jm*p*z 13 - idd^2*p*z 13 - idd^2*z 13 - 2*idd*ip*jm*m^2*p*z 8 -
      2*idd*ip*jm*m^2*z 8 + 2*idd*ip*jm*m*p^2*z 8 - 2*idd*ip*jm*m*z 8 + 2*idd*ip*jm*p^2*z 8 +
      2*idd*ip*jm*p*z 8 - idd*ip*z 13 - idd*z 13 - ip*p*z 13 + ip*z 13)/2) * h0 +
    ((-idd^2*im*jm*p^2*z 13 - idd^2*im*jm*p*z 13 + 2*idd^2*jm^2*m^2*p^2*z 13 + 4*idd^2*jm^2*m^2*p*z 13 +
      2*idd^2*jm^2*m^2*z 13 + 4*idd^2*jm^2*m*p^2*z 13 + 8*idd^2*jm^2*m*p*z 13 + 4*idd^2*jm^2*m*z 13 +
      2*idd^2*jm^2*p^2*z 13 + 4*idd^2*jm^2*p*z 13 + 2*idd^2*jm^2*z 13 - idd^2*jm*m^3*z 13 -
      2*idd^2*jm*m^2*p*z 13 - 4*idd^2*jm*m^2*z 13 - idd^2*jm*m*p^2*z 13 - 5*idd^2*jm*m*p*z 13 -
      5*idd^2*jm*m*z 13 - 2*idd^2*jm*p^2*z 13 - 4*idd^2*jm*p*z 13 - 2*idd^2*jm*z 13 + 2*idd^2*m^2*z 13 +
      3*idd^2*m*z 13 + idd^2*z 13 + idd*im*z 13 - 2*idd*jm*m^2*z 8 + 2*idd*jm*m*p*z 8 + 2*idd*jm*p*z 8 +
      2*idd*jm*z 8 + idd*z 13 - 2*idd*z 8 + im*z 13 - z 13 - 2*z 8)/2) * h1 +
    (idd*(-idd*im*p^2*z 13 - idd*im*p*z 13 - idd*ip*m^2*z 13 - idd*ip*m*z 13 + 2*idd*jm*m*p^2*z 13 +
      4*idd*jm*m*p*z 13 + 2*idd*jm*m*z 13 + 2*idd*jm*p^2*z 13 + 4*idd*jm*p*z 13 + 2*idd*jm*z 13 -
      idd*m^2*z 13 - 2*idd*m*p*z 13 - 3*idd*m*z 13 + idd*p^2*z 13 + idd*p*z 13 - 2*ip*m*z 8 - 2*m*z 8 +
      2*p*z 8 + 2*z 8)/2) * h2 +
    ((-idd*im*p*z 13 - idd*im*z 13 + idd*ip*m*z 13 + idd*ip*z 13 - idd*m*z 13 + idd*p*z 13 - im*ip*z 13
      - im*z 13 - ip*z 13 + 2*ip*z 8 + z 13 + 2*z 8)/2) * h4

theorem force_26 (d : Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 26 = z 12/p := by
  simp [forceLin]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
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
    (idd*ip*jm*z 12*(-m + p)*(m + 1)) * h0 +
    (idd*z 12*(jm*m + jm - 1)) * h1 +
    (-idd*z 12*(ip*m - 1)) * h2 +
    (ip*z 12) * h4

end
end Ericksen.AppendixJ.Pencil
