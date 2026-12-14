import AppendixJ.PencilChart

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}



theorem next_scalar (d : Data s u m p) (_g : Regular m p a) :
    nextFactor s u a = 32*(p*a^2-1)/p := by
  simp only [nextFactor,Angle.gm,Angle.eval_step,Polynomial.eval_C]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  ring_nf
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (32*idd*ip*jm*(-m + p)*(m + 1)*(a^2*p - 1)) * h0 +
    (32*(-a^2*idd*jm*m^2 + a^2*idd*jm*m*p - a^2*idd*jm*m + a^2*idd*jm*p - a^2 - idd*jm*m - idd*jm +
      idd)) * h1 +
    (32*idd*(-a^2*m + a^2*p + ip*m - 1)) * h2 +
    (32*(a^2 - ip)) * h4

theorem head_scalar (d : Data s u m p) (g : Regular m p a) :
    headCoeff s u a = (3*a^4*p+a^2*m*p-a^2-3*m)/((m+1)*(p*a^2+1)) := by
  simp only [headCoeff,r,d.ep,Angle.D,Angle.eval_step,Polynomial.eval_C,Angle.H]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  ring_nf
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  have h6 := mul_inv_cancel₀ g.hr
  rw [inv6] at h6
  linear_combination
    (idd^2*ir*(-m + p)*(m + 1)*(-3*a^4*im*jm^2*m^2*p + 3*a^4*im*jm^2*m*p^2 - 3*a^4*jm^2*m*p +
      3*a^4*jm^2*p^2 - a^2*im*m*p + a^2*jm^2*m*p^2 + 2*a^2*jm^2*m*p + a^2*jm^2*m - a^2*p + 3*jm^2*m^2 -
      3*jm^2*m*p)) * h0 +
    (4*(idd + 1)*(a^2*idd*ir*jm - a^2*idd*ir - a^2*ir*jm - idd*ir*jm + idd*jm)) * h1 +
    (3*a^4*idd^2*ir*jm*m^2*p - 6*a^4*idd^2*ir*jm*m*p^2 + 3*a^4*idd^2*ir*jm*p^3 + 3*a^4*idd^2*ir*m*p -
      6*a^4*idd^2*ir*p^2 - 3*a^4*idd^2*ir*p - a^2*idd^2*ir*jm*m^2*p^2 - 2*a^2*idd^2*ir*jm*m^2*p -
      a^2*idd^2*ir*jm*m^2 + a^2*idd^2*ir*jm*m*p^3 + 2*a^2*idd^2*ir*jm*m*p^2 + a^2*idd^2*ir*jm*m*p -
      a^2*idd^2*ir*m*p^2 - 2*a^2*idd^2*ir*m*p - a^2*idd^2*ir*m + a^2*idd^2*ir*p^3 + 3*a^2*idd^2*ir*p^2 +
      3*a^2*idd^2*ir*p + a^2*idd^2*ir + 3*a^2*idd^2*p + 3*a^2*idd^2 + 3*a^2*idd - a^2*ir*p + 4*idd^2*ip*ir
      - 4*idd^2*ip - 3*idd^2*ir*jm*m^3 + 6*idd^2*ir*jm*m^2*p - 3*idd^2*ir*jm*m*p^2 - 3*idd^2*ir*m^2 +
      6*idd^2*ir*m*p + 3*idd^2*ir*m - 3*idd^2*ir*p^2 - 2*idd^2*ir*p + 5*idd^2*ir - idd^2*p - 5*idd^2 +
      4*idd*ip*ir - 4*idd*ip + 4*idd*ir - idd + 3*ir) * h2 +
    (-3*a^4*idd*ir*p - a^2*idd*ir*m*p + a^2*idd*ir*p^2 + a^2*idd*ir*p + a^2*idd*ir + 3*a^2*idd*jm*p +
      3*a^2*idd*jm + a^2*ir*p + 3*a^2*jm + 4*idd*ip*ir*jm - 4*idd*ip*jm + 4*idd*ir*jm*p + 8*idd*ir*jm +
      3*idd*ir*m - 3*idd*ir*p - 3*idd*ir - idd*jm*p - 5*idd*jm + 4*ip*ir*jm - 4*ip*jm + 4*ir*jm - 3*ir -
      jm) * h4 +
    (3*a^2*idd^2*jm*p^2 + 6*a^2*idd^2*jm*p + 3*a^2*idd^2*jm - 3*a^2*idd^2*p - 3*a^2*idd^2 - 3*a^2*idd -
      3*a^2*jm - 4*idd^2*ip*jm + 4*idd^2*ip - idd^2*jm*p^2 - 6*idd^2*jm*p - 9*idd^2*jm + idd^2*p + 5*idd^2
      + 4*idd*ip + idd + 4*ip*jm + jm) * h6

theorem tail_scalar (d : Data s u m p) (_g : Regular m p a) :
    tailCoeff s u a = (p*a^2-1)/((p+1)*a^2) := by
  simp only [tailCoeff,r,d.ep]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  ring_nf
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (ia^2*idd*jm*jp*(-m + p)*(m + 1)*(a^2*p - 1)) * h0 +
    (ia^2*idd*jp*(-m + p)*(a^2*p - 1)) * h2 +
    (a^2*ia^2*(-idd*m + idd*p - 1)) * h3 +
    (-ia^2*(a^2*jp - a^2 + jp)) * h4

theorem lead_scalar (d : Data s u m p) (_g : Regular m p a) :
    lead s u a = factor55 m p a := by
  simp only [lead,r,d.ep,factor55]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  ring_nf

theorem pencil_scalar (d : Data s u m p) (g : Regular m p a) (y : F) :
    eval y (pencil s u a) = form m p a (y 0) (y 6) := by
  simp [pencil,head_scalar d g,tail_scalar d g,form]

end
end Ericksen.AppendixJ.Pencil
