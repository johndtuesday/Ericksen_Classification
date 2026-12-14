import AppendixJ.PencilPlane

namespace Ericksen.AppendixJ.Pencil
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 9000
variable {m p a : ℂ}

theorem plane55 (d : Regular m p a) (x b t : ℂ) :
    n55 m p a (plane m a x b t) -
      (b55 m p a*n40 m p a (plane m a x b t) + c55 m p a*n44 m p a (plane m a x b t)) =
    factor55 m p a*form m p a x t + 4*factor55 m p a*(p*a^2-1)/(p*a^2+1)*b^2 := by
  rw [reduce_n55 d,reduce_n40 d,reduce_n44 d]
  simp only [rn55,rn40,rn44,b55,c55,form,factor55]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h5 := mul_inv_cancel₀ d.ha
  rw [inv5] at h5
  have h6 := mul_inv_cancel₀ d.hr
  rw [inv6] at h6
  linear_combination
    (-a^6*ia^3*ir*jm*jp*m*p^3*t^2 - a^6*ia^3*ir*jm*jp*m*p^2*t^2 + a^6*ia*ip*ir*jm^2*m^2*p^4*x^2 +
      a^6*ia*ip*ir*jm^2*m^2*p^3*x^2 - 4*a^6*ia*ip*ir*jm^2*m*p^3*x^2 - 4*a^6*ia*ip*ir*jm^2*m*p^2*x^2 +
      a^6*ia*ir*jm^2*m^2*p^3*x^2 + a^6*ia*ir*jm^2*m^2*p^2*x^2 - a^6*ia*ir*jm^2*m*p^2*x^2 -
      a^6*ia*ir*jm^2*m*p*x^2 + a^4*ia^3*ir*jm*jp*m*p^2*t^2 + a^4*ia^3*ir*jm*jp*m*p*t^2 +
      a^4*ia^3*jm*jp*m*p^2*t^2 + a^4*ia^3*jm*jp*m*p*t^2 - a^4*ia*ip*ir*jm^2*m^2*p^3*x^2 -
      a^4*ia*ip*ir*jm^2*m^2*p^2*x^2 + 4*a^4*ia*ip*ir*jm^2*m*p^2*x^2 + 4*a^4*ia*ip*ir*jm^2*m*p*x^2 +
      a^3*ir*jm^2*x^2 - a^3*ir*jm*x^2 - a^3*jm^2*m^2*p^2*x^2 - a^3*jm^2*m^2*p*x^2 + a^3*jm^2*m*p*x^2 +
      a^3*jm^2*m*x^2 + a^2*ia^3*ir*jm*jp*m*p*t^2 + a^2*ia^3*ir*jm*jp*m*t^2 - a^2*ia^3*ir*jm*t^2 +
      a^2*ia^3*ir*t^2 - 2*a^2*ia^3*jm*jp*m*p*t^2 - 2*a^2*ia^3*jm*jp*m*t^2 +
      3*a^2*ia*ip*ir*jm^2*m^2*p^2*x^2 + 3*a^2*ia*ip*ir*jm^2*m^2*p*x^2 - a^2*ia*ir*jm^2*m^2*p*x^2 -
      a^2*ia*ir*jm^2*m^2*x^2 + a^2*ia*ir*jm^2*m*x^2 + a*jm^2*m^2*p*x^2 + a*jm^2*m^2*x^2 - a*jm^2*m*x^2 -
      ia^3*ir*jm*jp*m*t^2 - ia^3*ir*jm*jp*t^2 + ia^3*ir*jp*t^2 + ia^3*jm*jp*m*t^2 + ia^3*jm*jp*t^2 -
      ia^3*jp*t^2 - 3*ia*ip*ir*jm^2*m^2*p*x^2 - 3*ia*ip*ir*jm^2*m^2*x^2) * h1 +
    (-a^6*ia^3*ir*jp*p^3*t^2 - a^6*ia^3*ir*jp*p^2*t^2 + a^6*ia*ir*jm*m*p^3*x^2 + a^6*ia*ir*jm*m*p^2*x^2
      - a^6*ia*ir*jm*p^3*x^2 - 2*a^6*ia*ir*jm*p^2*x^2 - a^6*ia*ir*jm*p*x^2 + a^6*ia*ir*p^3*x^2 +
      a^6*ia*ir*p^2*x^2 + a^4*ia^3*ir*jp*p^2*t^2 + a^4*ia^3*ir*jp*p*t^2 + a^4*ia^3*jp*p^2*t^2 +
      a^4*ia^3*jp*p*t^2 - a^3*jm*m*p^2*x^2 - a^3*jm*m*p*x^2 + a^3*jm*p^2*x^2 + 2*a^3*jm*p*x^2 + a^3*jm*x^2
      - a^3*p^2*x^2 - a^3*p*x^2 + a^2*ia^3*ir*jp*p*t^2 + a^2*ia^3*ir*jp*t^2 - 2*a^2*ia^3*jp*p*t^2 -
      2*a^2*ia^3*jp*t^2 + a^2*ia*ip*ir*jm*x^2 - a^2*ia*ir*jm*m*p*x^2 - a^2*ia*ir*jm*m*x^2 +
      a^2*ia*ir*jm*p*x^2 + 2*a^2*ia*ir*jm*x^2 - a^2*ia*ir*p*x^2 - a^2*ia*ir*x^2 - a*ip*jm*x^2 +
      a*jm*m*p*x^2 + a*jm*m*x^2 - a*jm*p*x^2 - 2*a*jm*x^2 + a*p*x^2 + a*x^2 - ia^3*ip*ir*jp*t^2 +
      ia^3*ip*jp*t^2 - ia^3*ir*jp*t^2 + ia^3*jp*t^2) * h2 +
    (ia^3*t^2*(jm - 1)*(a^6*ir*p^2 - a^4*ir*p - a^4*p - a^2*ir + 2*a^2 + ip*ir - ip)) * h3 +
    ((jm - 1)*(a^5*ia^2*ir*p^2*t^2 + a^5*ir*jm*p^3*x^2 + 2*a^5*ir*jm*p^2*x^2 + a^5*ir*jm*p*x^2 -
      a^5*ir*p^3*x^2 - a^5*ir*p^2*x^2 + a^4*ia*ir*p^2*t^2 - a^3*ia^2*ir*p*t^2 - a^3*ia^2*p*t^2 +
      a^3*ir*p^2*t^2 - a^2*ia*ir*p*t^2 - a^2*ia*p*t^2 - 2*a*ia^2*ir*t^2 + 2*a*ia^2*t^2 - a*ip*ir*jm*x^2 -
      a*ir*jm*p*x^2 - 2*a*ir*jm*x^2 + a*ir*p*t^2 + a*ir*p*x^2 + a*ir*x^2 - a*p*t^2 - 2*ia*ir*t^2 +
      2*ia*t^2)) * h5 +
    ((jm - 1)*(a^3*jm*p^2*x^2 + 2*a^3*jm*p*x^2 + a^3*jm*x^2 - a^3*p^2*x^2 - a^3*p*x^2 - a*ip*jm*x^2 -
      a*jm*p*x^2 - 2*a*jm*x^2 + a*p*t^2 + a*p*x^2 + a*x^2 + ia^3*ip*t^2 - 2*ia*t^2)) * h6

end
end Ericksen.AppendixJ.Pencil
