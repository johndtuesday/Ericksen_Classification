import AppendixJ.PencilForms

namespace Ericksen.AppendixJ.Pencil
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
variable {m p a : ℂ}

/-- The remainder is explicitly in the span of the three earlier products. -/
theorem slice51 (d : Regular m p a) (x b w l t : ℂ) :
    n51 m p a (slice m a x b w l t) - 1/p*n44 m p a (slice m a x b w l t) =
    32*(p*a^2-1)/p*(l+1/(2*a)*t)^2 + ww m p a*w^2 + wl m p a*(w*l) + wt m p a*(w*t) := by
  simp [slice,n51,n44,ww,wl,wt]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv5 : a⁻¹ = ia
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h5 := mul_inv_cancel₀ d.ha
  rw [inv5] at h5
  linear_combination
    (2*ip*(27*a^6*ia^4*l^2*p + 18*a^6*ia^4*l^2 + 18*a^5*ia^4*l*p*t + 12*a^5*ia^4*l*t - 45*a^4*ia^4*l^2 +
      18*a^4*ia^4*l*m*p*w + 12*a^4*ia^4*l*m*w + 12*a^4*ia^4*l*p*w + 36*a^4*ia^4*l*w + 3*a^4*ia^4*p*t^2 +
      2*a^4*ia^4*t^2 - 39*a^4*ia^2*l^2*p - 24*a^4*ia^2*l^2 - 6*a^4*ia^2*l*p*w - 3*a^4*ia^2*l*w -
      30*a^3*ia^4*l*t + 6*a^3*ia^4*m*p*t*w + 4*a^3*ia^4*m*t*w + 4*a^3*ia^4*p*t*w + 12*a^3*ia^4*t*w -
      28*a^3*ia^2*l*p*t - 17*a^3*ia^2*l*t - 2*a^3*ia^2*p*t*w - a^3*ia^2*t*w - 30*a^2*ia^4*l*m*w +
      3*a^2*ia^4*m^2*p*w^2 + 2*a^2*ia^4*m^2*w^2 + 2*a^2*ia^4*m*p*w^2 + 6*a^2*ia^4*m*w^2 - 5*a^2*ia^4*t^2 +
      9*a^2*ia^2*l^2 - 13*a^2*ia^2*l*m*p*w - 8*a^2*ia^2*l*m*w - 8*a^2*ia^2*l*p*w - 37*a^2*ia^2*l*w -
      2*a^2*ia^2*m*p*w^2 - a^2*ia^2*m*w^2 - 5*a^2*ia^2*p*t^2 - a^2*ia^2*p*w^2 - 3*a^2*ia^2*t^2 +
      a^2*ia^2*w^2 + 9*a^2*l^2*p + 6*a^2*l^2 + 3*a^2*l*w - 10*a*ia^4*m*t*w + 3*a*ia^2*l*t -
      5*a*ia^2*m*p*t*w - 3*a*ia^2*m*t*w - 3*a*ia^2*p*t*w - 12*a*ia^2*t*w + 6*a*l*p*t + 5*a*l*t + a*t*w -
      5*ia^4*m^2*w^2 + 3*ia^2*l*m*w - 3*ia^2*m*w^2 + p*t^2 + t^2)) * h0 +
    (2*(18*a^6*ia^4*im*l^2 - 18*a^6*ia^4*l^2 - 4*a^6*ia^4*w^2 + 12*a^5*ia^4*im*l*t - 12*a^5*ia^4*l*t +
      2*a^4*ia^4*im*t^2 - 12*a^4*ia^4*l*m*w + 12*a^4*ia^4*l*w + 6*a^4*ia^4*m*w^2 - 2*a^4*ia^4*t^2 +
      3*a^4*ia^4*w^2 - 8*a^4*ia^3*t*w - 24*a^4*ia^2*im*l^2 - 3*a^4*ia^2*im*l*w - 39*a^4*ia^2*l^2 -
      22*a^4*ia^2*l*w - 4*a^3*ia^4*m*t*w + 4*a^3*ia^4*t*w - 17*a^3*ia^2*im*l*t - a^3*ia^2*im*t*w -
      28*a^3*ia^2*l*t - 2*a^3*ia^2*t*w - 3*a^2*ia^4*m^2*w^2 - a^2*ia^4*m*w^2 - a^2*ia^3*m*t*w -
      2*a^2*ia^3*t*w - 3*a^2*ia^2*im*t^2 - 8*a^2*ia^2*l*m*w - 13*a^2*ia^2*l*w - 2*a^2*ia^2*m*w^2 -
      9*a^2*ia^2*t^2 - a^2*ia^2*w^2 - 16*a^2*ia*l*t + 6*a^2*im*l^2 + 3*a^2*im*l*w - 3*a^2*l^2 - 8*a^2*l*w
      + 4*a^2*w^2 - 2*a*ia^2*m*t*w - 2*a*ia^2*t*w + 5*a*im*l*t + a*im*t*w + 6*a*l*t + 3*ia^2*m^2*w^2 +
      ia^2*m*w^2 + im*t^2 - l*m*w + l*w - 4*m*w^2 + t^2 - 2*w^2)) * h1 +
    (2*(54*a^5*ia^3*im*ip*l^2 + 18*a^5*ia^3*im*l^2 + 18*a^5*ia^3*ip*l^2 - 18*a^5*ia^3*l^2 -
      4*a^5*ia^3*w^2 + 36*a^4*ia^3*im*ip*l*t + 12*a^4*ia^3*im*l*t + 12*a^4*ia^3*ip*l*t - 12*a^4*ia^3*l*t +
      54*a^4*ia^2*im*ip*l^2 + 18*a^4*ia^2*im*l^2 + 18*a^4*ia^2*ip*l^2 - 18*a^4*ia^2*l^2 - 4*a^4*ia^2*w^2 +
      6*a^3*ia^3*im*ip*t^2 + 2*a^3*ia^3*im*t^2 - 36*a^3*ia^3*ip*l^2 + 12*a^3*ia^3*ip*l*m*w +
      36*a^3*ia^3*ip*l*w + 3*a^3*ia^3*ip*m*w^2 + 2*a^3*ia^3*ip*t^2 + a^3*ia^3*ip*w^2 - 12*a^3*ia^3*l*m*w +
      12*a^3*ia^3*l*w + 6*a^3*ia^3*m*w^2 - 2*a^3*ia^3*t^2 + 3*a^3*ia^3*w^2 + 36*a^3*ia^2*im*ip*l*t +
      12*a^3*ia^2*im*l*t + 12*a^3*ia^2*ip*l*t - 12*a^3*ia^2*l*t - 8*a^3*ia^2*t*w - 30*a^3*ia*im*ip*l^2 +
      3*a^3*ia*im*ip*l*w - 6*a^3*ia*im*l^2 - 3*a^3*ia*im*l*w - 6*a^3*ia*ip*l^2 - 3*a^3*ia*ip*l*w +
      6*a^3*ia*l^2 - 22*a^3*ia*l*w - 4*a^3*ia*w^2 - 24*a^2*ia^3*ip*l*t + 4*a^2*ia^3*ip*m*t*w +
      12*a^2*ia^3*ip*t*w - 4*a^2*ia^3*m*t*w + 4*a^2*ia^3*t*w + 6*a^2*ia^2*im*ip*t^2 + 2*a^2*ia^2*im*t^2 -
      36*a^2*ia^2*ip*l^2 + 12*a^2*ia^2*ip*l*m*w + 36*a^2*ia^2*ip*l*w + 3*a^2*ia^2*ip*m*w^2 +
      2*a^2*ia^2*ip*t^2 + a^2*ia^2*ip*w^2 - 12*a^2*ia^2*l*m*w + 12*a^2*ia^2*l*w + 6*a^2*ia^2*m*w^2 -
      2*a^2*ia^2*t^2 + 3*a^2*ia^2*w^2 - 19*a^2*ia*im*ip*l*t + a^2*ia*im*ip*t*w - 5*a^2*ia*im*l*t -
      a^2*ia*im*t*w - 5*a^2*ia*ip*l*t - a^2*ia*ip*t*w + 2*a^2*ia*l*t - 10*a^2*ia*t*w - 30*a^2*im*ip*l^2 +
      3*a^2*im*ip*l*w - 6*a^2*im*l^2 - 3*a^2*im*l*w - 6*a^2*ip*l^2 - 3*a^2*ip*l*w + 6*a^2*l^2 - 22*a^2*l*w
      - 4*a^2*w^2 - 24*a*ia^3*ip*l*m*w - a*ia^3*ip*m^2*w^2 + a*ia^3*ip*m*w^2 - 4*a*ia^3*ip*t^2 -
      3*a*ia^3*m^2*w^2 - a*ia^3*m*w^2 - 24*a*ia^2*ip*l*t + 2*a*ia^2*ip*m*t*w + 10*a*ia^2*ip*t*w -
      5*a*ia^2*m*t*w + 2*a*ia^2*t*w - 3*a*ia*im*ip*t^2 - a*ia*im*t^2 - 12*a*ia*ip*l^2 - a*ia*ip*l*m*w -
      3*a*ia*ip*l*w + 2*a*ia*ip*m*w^2 - a*ia*ip*t^2 + 2*a*ia*ip*w^2 + a*ia*l*m*w - a*ia*l*w + 4*a*ia*m*w^2
      - 4*a*ia*t^2 + 2*a*ia*w^2 - 19*a*im*ip*l*t + a*im*ip*t*w - 5*a*im*l*t - a*im*t*w - 5*a*ip*l*t -
      a*ip*t*w - 14*a*l*t - 10*a*t*w - 8*ia^3*ip*m*t*w - 24*ia^2*ip*l*m*w - ia^2*ip*m^2*w^2 +
      ia^2*ip*m*w^2 - 4*ia^2*ip*t^2 - 3*ia^2*m^2*w^2 - ia^2*m*w^2 - 16*ia*ip*l*t - 3*im*ip*t^2 - im*t^2 -
      12*ip*l^2 - ip*l*m*w - 3*ip*l*w + 2*ip*m*w^2 - ip*t^2 + 2*ip*w^2 + l*m*w - l*w + 4*m*w^2 - 4*t^2 +
      2*w^2)) * h5

end
end Ericksen.AppendixJ.Pencil
