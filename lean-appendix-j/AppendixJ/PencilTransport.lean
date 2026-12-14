import AppendixJ.PencilForce0
import AppendixJ.PencilForce1
import AppendixJ.PencilForce2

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

def c0_0 (m p a : ℂ) (z : V) : ℂ :=
  -2*a^2*z 1^2 - a*p*z 10*z 3/(p + 1) + a*p*z 10*z 7/(p + 1) + a*p*z 11*z 6/(p + 1) + 2*a*p*z 6*z 7/(p
    + 1) - 6*a*z 0*z 1 - 2*a*z 1*z 9 + 4*a*z 11*z 2 + a*z 11*z 4*(m + p + 1)/(p + 1) - 2*a*z 2*z 3 +
    3*a*z 2*z 7 + 2*a*z 3*z 4/(p + 1) + a*z 4*z 7*(2*m*p + 3*m + 3*p + 2)/(p + 1) - a*z 3*z 6*(m*p +
    1)/(m*(p + 1)) - 2*z 0^2 - 2*z 0*z 9 - 4*z 10*z 2 + z 10*z 4/(p + 1) + z 11*z 3/(p + 1) + z 11*z
    7*(2*m*p + 2*m + 2*p + 1)/(p + 1) + z 15*z 2 - 4*z 2*z 6 + z 3^2/(p + 1) + 2*z 3*z 7/(p + 1) + z 4*z
    6*(5*a^2*p + 3)/(2*(p + 1)) + z 7^2*(a^2*p + 2*m*p + 2*m + 2*p + 2)/(p + 1) + z 2^2*(3*a^2*p + 8*m*p
    + 1)/(4*p*(m + 1)) + z 2*z 4*(5*a^2*p + 1)/(2*p) + z 4^2*(7*a^2*p + 1)*(m + p + 1)/(4*p*(p + 1)) + z
    10*z 6*(2*m*p + 2*m + 2*p + 1)/(m*(p + 1)) - z 6^2*(3*a^2*p - 4*m*p - 4*m - 4*p + 1)/(4*m*(p + 1))

theorem read_c0_0 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 0) = c0_0 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,gradientLin,cylinderPoint,cylinderPolynomials,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16,c0_0]
  try simp [second,restore,show labelRatio (metric s u) = -((m+1)/m) by rw [← d.eh,← scale_eq,neg_neg],
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    read_f1 d a z e,f1,read_f0 d a z e,f0,read_f8 d a z e,f8,smul_eq_mul]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  linear_combination
    (-z 6*(a*jp*z 3 - a*z 3 + 2*jp*p*z 10 + 2*jp*z 10 - 2*z 10)) * h0 +
    (-a^2*(3*jm*z 2^2 + 7*jp*m*z 4^2 + 7*jp*p*z 4^2 + 7*jp*z 4^2 + 10*z 2*z 4)/4) * h1 +
    (-a*im*z 3*z 6 - 2*a*m*z 3*z 4 - 2*a*m*z 4*z 7 - 2*a*z 3*z 4 - a*z 3*z 6 - 2*a*z 4*z 7 - 2*im*z 10*z
      6 - 2*m*z 11*z 3 - 2*m*z 11*z 7 - 2*m*z 3*z 7 - 2*m*z 7^2 - 2*z 10*z 6 - 2*z 11*z 3 - 2*z 11*z 7 -
      2*z 3*z 7 - 2*z 7^2) * h3

def c1_3 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_c1_3 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (transport bx (second (metric s u) bx qx tx) 1 3) = c1_3 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,gradientLin,cylinderPoint,cylinderPolynomials,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16,c1_3]

def c2_5 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_c2_5 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (transport bx (second (metric s u) bx qx tx) 2 5) = c2_5 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,gradientLin,cylinderPoint,cylinderPolynomials,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16,c2_5]

def c1_5 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_c1_5 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (transport bx (second (metric s u) bx qx tx) 1 5) = c1_5 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,gradientLin,cylinderPoint,cylinderPolynomials,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16,c1_5]

def c0_3 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_c0_3 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 3) = c0_3 m p a z := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec z f,gradientLin,cylinderPoint,cylinderPolynomials,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16,c0_3]
  try simp [second,restore,show labelRatio (metric s u) = -((m+1)/m) by rw [← d.eh,← scale_eq,neg_neg],
    show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    read_f14 d a z e,f14,read_f3 d a z e,f3,read_f7 d a z e,f7,read_f17 d a z e,f17,smul_eq_mul]

end
end Ericksen.AppendixJ.Pencil
