import AppendixJ.PencilForms
namespace Ericksen.AppendixJ.Pencil
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 9000
variable {m p a : ℂ}

def reduced (a x b t : ℂ) : Fin 17 → ℂ :=
  ![0,0,x,t/(2*a),0,0,0,t/(2*a),0,b,-t/2,-(t/(2*a)),0,0,0,t,0]

theorem plane_eq (d : Regular m p a) (x b t : ℂ) :
    plane m a x b t = reduced a x b t := by
  funext i
  fin_cases i <;> simp [plane,slice,reduced] <;> field_simp [d.ha] <;> ring_nf <;> simp

def rn40 (m p a x b t : ℂ) : ℂ :=
  8*b^2 + x^2*(a^2*m*p^2 + 11*a^2*p + 11*m*p + 1)/(2*p*(m + 1)) + 2*t^2*(a^2*p + 1)/(a^2*(p + 1))

theorem reduce_n40 (d : Regular m p a) (x b t : ℂ) :
    n40 m p a (plane m a x b t) = rn40 m p a x b t := by
  rw [plane_eq d]
  simp [reduced,n40,rn40]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h5 := mul_inv_cancel₀ d.ha
  rw [inv5] at h5
  linear_combination
    (jp*t^2*(8*a^2*ia^2*p + 6*a^2*ia^2 - 8*a*ia*p - 10*a*ia + ia^2*m*p + ia^2*m + ia^2*p + 4*ia^2 + 3*p
      + 4)/2) * h0 +
    (t^2*(6*a^2*ia^2*im + 5*a^2*ia^2 - 10*a*ia*im - 8*a*ia + ia^2*m + ia^2 + 4*im + 3)/2) * h3 +
    (-t*(-a*ia*im*jp*t - 6*a*ia*im*t - a*ia*jp*t - 5*a*ia*t + im*jp*t + 4*im*t + jp*t + 3*t + 37*x)/2) *
      h5

def rn44 (m p a x _b _t : ℂ) : ℂ :=
  -x^2*(p + 1)*(a^2*p - 1)*(m*p - 1)/(2*p*(m + 1))

theorem reduce_n44 (d : Regular m p a) (x b t : ℂ) :
    n44 m p a (plane m a x b t) = rn44 m p a x b t := by
  rw [plane_eq d]
  simp [reduced,n44,rn44]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h5 := mul_inv_cancel₀ d.ha
  rw [inv5] at h5
  linear_combination
    (-t^2*(5*a^2*ia^2*p + 3*a^2*ia^2 - 5*a*ia*p - 4*a*ia - 2*ia^2 + p + 1)/2) * h0 +
    (t*(-3*a*ia*im*p*t - 5*a*ia*im*t - 4*a*ia*p*t - 3*a*ia*t + im*p*t + 3*im*t + p*t + p*x + t + x)/2) *
      h5

def rn55 (m p a x _b t : ℂ) : ℂ :=
  -a*m*x^2*(p + 1)*(a^2*p - 1)*(m*p - 1)/(p*(m + 1)^2) - 2*m*t*x*(p + 1)*(a^2*p - 1)/(a*p*(m + 1))

theorem reduce_n55 (d : Regular m p a) (x b t : ℂ) :
    n55 m p a (plane m a x b t) = rn55 m p a x b t := by
  rw [plane_eq d]
  simp [reduced,n55,rn55]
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
  have h5 := mul_inv_cancel₀ d.ha
  rw [inv5] at h5
  linear_combination
    (2*a^2*ia*jm*m*t*x*(p + 1)) * h1 +
    (t*(a*ia - 1)*(-6*a^2*ia*p*t - 6*a^2*ia*t + 2*a*p*t + 2*a*p*x + 2*a*t + 2*a*x + 3*ia*t)) * h2 +
    (-t*(4*a^2*ia*jm*t + 6*a^2*ia*p*t + 6*a^2*ia*t + 2*a*jm*p*x - 4*a*jm*t + 2*a*jm*x - 2*a*p*t -
      2*a*p*x - 2*a*t - 2*a*x + 3*ia*jm*t - 3*ia*t)) * h5

def rn178 (m p a x b t : ℂ) : ℂ :=
  64*b^2 + t*x*(a^2*p + 3) - x^2*(a^2*m*p^2 - 25*a^2*p - 21*m*p - 3)/(2*p*(m + 1)) + 4*t^2*(a^2*p +
    1)/(a^2*(p + 1))

theorem reduce_n178 (d : Regular m p a) (x b t : ℂ) :
    n178 m p a (plane m a x b t) = rn178 m p a x b t := by
  rw [plane_eq d]
  simp [reduced,n178,rn178]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,neg_inv,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv5 : a⁻¹ = ia
  try generalize inv6 : (p*a^2+1)⁻¹ = ir
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h5 := mul_inv_cancel₀ d.ha
  rw [inv5] at h5
  linear_combination
    (-jp*t^2*(37*a^2*ia^2*p + 40*a^2*ia^2 - 80*a*ia*p - 74*a*ia + 26*ia^2*m*p + 22*ia^2*m + 22*ia^2*p +
      12*ia^2 + 37*p + 34)/2) * h0 +
    (-t^2*(a*ia - 1)*(40*a*ia*im + 43*a*ia - 34*im - 37)/2) * h3 +
    (t*(4*a^2*p*x - a*ia*im*jp*t - 40*a*ia*im*t + 3*a*ia*jp*t - 43*a*ia*t + im*jp*t + 34*im*t - 3*jp*t +
      37*t - 36*x)/2) * h5

end
end Ericksen.AppendixJ.Pencil
