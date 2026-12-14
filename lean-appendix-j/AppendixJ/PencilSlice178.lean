import AppendixJ.PencilPlane

namespace Ericksen.AppendixJ.Pencil
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 9000
variable {m p a : ℂ}

theorem plane178 (d : Regular m p a) (x b t : ℂ) :
    n178 m p a (plane m a x b t) -
      (b178 p a*n40 m p a (plane m a x b t) + c178 p a*n44 m p a (plane m a x b t)) =
    ((p*a^2+3)/2)*form m p a x t + 2*((p*a^2)^2+26*p*a^2+21)/(p*a^2+1)*b^2 := by
  rw [reduce_n178 d,reduce_n40 d,reduce_n44 d]
  simp only [rn178,rn40,rn44,b178,c178,form,factor55]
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
    (-(a^6*ir*jm*jp*m*p^4*x^2 + a^6*ir*jm*jp*m*p^3*x^2 - a^6*ir*jm*jp*p^3*x^2 - a^6*ir*jm*jp*p^2*x^2 -
      a^6*ir*jm*m*p^3*x^2 - 11*a^6*ir*jm*p^2*x^2 - 3*a^4*ir*jm*jp*m*p^3*x^2 - 3*a^4*ir*jm*jp*m*p^2*x^2 +
      3*a^4*ir*jm*jp*p^2*x^2 + 3*a^4*ir*jm*jp*p*x^2 - 5*a^4*ir*jm*m*p^2*x^2 + 65*a^4*ir*jm*p*x^2 -
      4*a^4*ir*jp*t^2 + 4*a^4*ir*t^2 + 3*a^2*ir*jm*jp*m*p^2*x^2 + 3*a^2*ir*jm*jp*m*p*x^2 -
      3*a^2*ir*jm*jp*p*x^2 - 3*a^2*ir*jm*jp*x^2 + 77*a^2*ir*jm*m*p*x^2 + 115*a^2*ir*jm*x^2 -
      20*a^2*ir*jp*t^2 + 24*a^2*ir*t^2 + 4*a^2*jm*m*p*x^2 - 100*a^2*jm*x^2 - 4*a^2*jp*t^2 -
      ir*jm*jp*m*p*x^2 - ir*jm*jp*m*x^2 + 121*ir*jm*m*x^2 + 24*ir*jp*t^2 - 84*jm*m*x^2 - 24*jp*t^2)/8) *
      h1 +
    (-x^2*(a^6*ir*jp*p^4 + a^6*ir*jp*p^3 - a^6*ir*p^3 - 3*a^4*ir*jp*p^3 - 3*a^4*ir*jp*p^2 - a^4*ir*p^2 +
      3*a^2*ir*jp*p^2 + 3*a^2*ir*jp*p + 77*a^2*ir*p + 4*a^2*p - ir*jp*p - ir*jp + 85*ir - 84)/8) * h2 +
    ((4*a^6*ia^2*ir*p^2*t^2 - 4*a^6*ia^2*ir*p*t^2 + 4*a^6*ia^2*ir*t^2 + a^6*ir*jm*p^3*x^2 +
      a^6*ir*jm*p^2*x^2 - a^6*ir*p^3*x^2 - 20*a^4*ia^2*ir*p*t^2 + 20*a^4*ia^2*ir*t^2 - 4*a^4*ia^2*p*t^2 +
      4*a^4*ia^2*t^2 - 3*a^4*ir*jm*p^2*x^2 - 3*a^4*ir*jm*p*x^2 + 3*a^4*ir*p^2*x^2 - 68*a^2*ia^2*ir*t^2 +
      24*a^2*ia^2*t^2 + 4*a^2*ip*ir*t^2 - 4*a^2*ip*t^2 + 3*a^2*ir*jm*p*x^2 + 3*a^2*ir*jm*x^2 -
      3*a^2*ir*p*x^2 - ip*ir*jm*x^2 + 24*ip*ir*t^2 - 24*ip*t^2 - ir*jm*x^2 + 44*ir*t^2 + ir*x^2)/8) * h3 +
    (t^2*(a*ia + 1)*(-a^4*ir*jp + a^4*ir*p^2 - a^4*ir*p + a^4*ir - 5*a^2*ir*jp - 5*a^2*ir*p + 5*a^2*ir -
      a^2*jp - a^2*p + a^2 + 11*ir*jp*p + 17*ir*jp - 17*ir - 6*jp + 6)/2) * h5 +
    (-(a^2*ip*jp*t^2 - a^2*ip*t^2 + a^2*jm*p*x^2 + 25*a^2*jm*x^2 - a^2*p*t^2 - a^2*p*x^2 + a^2*t^2 +
      128*b^2 + 11*ia^2*jp*t^2 + 3*ip*jm*x^2 + 6*ip*jp*t^2 - 6*ip*t^2 - 21*jm*x^2 + 6*t^2 + 21*x^2)/2) *
      h6

end
end Ericksen.AppendixJ.Pencil
