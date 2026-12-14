import AppendixJ.PencilFactors
import AppendixJ.PencilMotion
import AppendixJ.PencilSpeed
import AppendixJ.PencilForce1
import AppendixJ.PencilForce2
import AppendixJ.PencilForce3
import AppendixJ.PencilForce4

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

def t0_25 (m p a : ℂ) (z : V) : ℂ :=
  a^2*z 3*z 4 - 3*a*z 10*z 4 + 2*a*z 11*z 3 + 4*a*z 11*z 7 + 4*a*z 3^2 + 2*a*z 3*z 7 + 33*a*z 4*z 6/2
    + 2*a*z 7^2 + a*z 2^2*(p + 1)/(4*p*(m + 1)) + a*z 2*z 4*(p + 1)/(2*p) - a*z 4^2*(4*m*p - m - p -
    1)/(4*p) - 11*a*z 10*z 6/m - 89*a*z 6^2/(4*m) - 2*z 10*z 11 + 10*z 10*z 7 + 15*z 11*z 6 + 4*z 15*z 7
    + 20*z 6*z 7 + 2*z 11*z 2*(p + 1)/p + z 11*z 4*(m*p + 2*m + 2*p + 2)/p + 2*z 2*z 3*(p + 1)/p + 2*z
    2*z 7*(p + 1)/p - z 4*z 7*(8*a^2*p - m*p - 2*m - 2*p - 2)/p - z 3*z 6*(11*a^2*p - 3*m*p + 2*m + 2*p
    + 2)/(m*p)

theorem read_t0_25 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 25) = t0_25 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 25]
  simp only [polar,read_f25 d a z e,read_f25 d a _ hw,read_f25 d a _ (e.add hw),
    force_25 d a,f25,Pi.add_apply,t0_25]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed8 d a z e,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f5 d a z e,f5,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp [move0 d a z e,variation0,rate]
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
    (a^2*ip*jm*p*z 2*z 3 + a^2*ip*p*z 3*z 4 - a^2*jm*z 2*z 3 + 2*a*im*ip*jm*m^2*p*z 3^2 -
      a*im*ip*jm*m^2*p*z 4*z 6 - 2*a*im*ip*jm*m^2*z 3^2 + a*im*ip*jm*m^2*z 4*z 6 - 4*a*im*ip*jm*m*z 3^2 +
      2*a*im*ip*jm*m*z 4*z 6 - 2*a*im*ip*jm*p*z 3^2 + a*im*ip*jm*p*z 4*z 6 - 2*a*im*ip*jm*z 3^2 +
      a*im*ip*jm*z 4*z 6 - a*ip*jm*m^2*p*z 4^2 + a*ip*jm*m^2*z 4^2 + 2*a*ip*jm*m*p*z 3^2 - a*ip*jm*m*p*z
      4*z 6 - 2*a*ip*jm*m*z 3^2 + 2*a*ip*jm*m*z 4^2 + a*ip*jm*m*z 4*z 6 + a*ip*jm*p*z 10*z 2 + a*ip*jm*p*z
      2*z 6 + a*ip*jm*p*z 4^2 - 2*a*ip*jm*z 3^2 + a*ip*jm*z 4^2 + a*ip*jm*z 4*z 6 + a*ip*p*z 10*z 4 +
      2*a*ip*p*z 11*z 3 + 2*a*ip*p*z 3^2 + 2*a*ip*p*z 3*z 7 + a*ip*p*z 4*z 6 + 2*a*ip*z 3^2 - a*ip*z 4*z 6
      - a*jm*z 10*z 2 - a*jm*z 2*z 6 + 2*a*jm*z 3^2 - a*jm*z 4*z 6 + 2*im*ip*jm*m^2*p*z 10*z 3 -
      im*ip*jm*m^2*p*z 11*z 6 + im*ip*jm*m^2*p*z 3*z 6 - 2*im*ip*jm*m^2*z 10*z 3 + im*ip*jm*m^2*z 11*z 6 -
      im*ip*jm*m^2*z 3*z 6 - 4*im*ip*jm*m*z 10*z 3 + 2*im*ip*jm*m*z 11*z 6 - 2*im*ip*jm*m*z 3*z 6 -
      2*im*ip*jm*p*z 10*z 3 + im*ip*jm*p*z 11*z 6 - im*ip*jm*p*z 3*z 6 - 2*im*ip*jm*z 10*z 3 + im*ip*jm*z
      11*z 6 - im*ip*jm*z 3*z 6 + ip*jm*m^2*p*z 11*z 4 + ip*jm*m^2*p*z 4*z 7 - ip*jm*m^2*z 11*z 4 -
      ip*jm*m^2*z 4*z 7 + 2*ip*jm*m*p*z 10*z 3 - ip*jm*m*p*z 11*z 6 + ip*jm*m*p*z 3*z 6 - 2*ip*jm*m*z 10*z
      3 - 2*ip*jm*m*z 11*z 4 + ip*jm*m*z 11*z 6 - ip*jm*m*z 3*z 6 - 2*ip*jm*m*z 4*z 7 - ip*jm*p*z 11*z 4 -
      ip*jm*p*z 4*z 7 - 2*ip*jm*z 10*z 3 - ip*jm*z 11*z 4 + ip*jm*z 11*z 6 - ip*jm*z 3*z 6 - ip*jm*z 4*z 7
      + 2*ip*p*z 10*z 11 + 2*ip*p*z 10*z 3 + 2*ip*p*z 10*z 7 + 2*ip*p*z 11*z 6 + 2*ip*p*z 6*z 7 + 2*ip*z
      10*z 3 - ip*z 11*z 6 + ip*z 3*z 6 + 2*jm*z 10*z 3 - jm*z 11*z 6 + jm*z 3*z 6) * h0 +
    (a^2*im*jm*z 2*z 3 - a^2*im*z 2*z 3 + 11*a^2*im*z 3*z 6 + a^2*jm*z 2*z 3 + a^2*z 3*z 4 + 8*a^2*z 4*z
      7 + a*im*jm*z 10*z 2 + a*im*jm*z 2*z 6 - 2*a*im*jm*z 3^2 + a*im*jm*z 4*z 6 - a*im*z 10*z 2 - a*im*z
      2*z 6 + 2*a*im*z 3^2 - a*im*z 4*z 6 - a*jm*m^2*z 4^2 + 2*a*jm*m*z 3^2 - a*jm*m*z 4*z 6 + a*jm*z 10*z
      2 + a*jm*z 2*z 6 + a*jm*z 4^2 + a*m*z 4^2 + a*z 10*z 4 + 2*a*z 11*z 3 + 2*a*z 3^2 + 2*a*z 3*z 7 -
      a*z 4^2 + a*z 4*z 6 - 2*im*jm*z 10*z 3 + im*jm*z 11*z 6 - im*jm*z 3*z 6 + 2*im*z 10*z 3 - im*z 11*z
      6 + im*z 3*z 6 + jm*m^2*z 11*z 4 + jm*m^2*z 4*z 7 + 2*jm*m*z 10*z 3 - jm*m*z 11*z 6 + jm*m*z 3*z 6 -
      jm*z 11*z 4 - jm*z 4*z 7 - m*z 11*z 4 - m*z 4*z 7 + 2*z 10*z 11 + 2*z 10*z 3 + 2*z 10*z 7 + z 11*z 4
      + 2*z 11*z 6 + z 4*z 7 + 2*z 6*z 7) * h1 +
    (a^2*im*ip*z 2*z 3 + a^2*im*z 2*z 3 + a*im*ip*z 10*z 2 + a*im*ip*z 2*z 6 - 2*a*im*ip*z 3^2 +
      a*im*ip*z 4*z 6 + a*im*z 10*z 2 + a*im*z 2*z 6 - 2*a*im*z 3^2 + a*im*z 4*z 6 + a*ip*m*z 4^2 -
      2*a*ip*z 3^2 + a*ip*z 4^2 + a*ip*z 4*z 6 - a*m*z 4^2 + 2*a*z 3^2 + a*z 4^2 - a*z 4*z 6 - 2*im*ip*z
      10*z 3 + im*ip*z 11*z 6 - im*ip*z 3*z 6 - 2*im*z 10*z 3 + im*z 11*z 6 - im*z 3*z 6 - ip*m*z 11*z 4 -
      ip*m*z 4*z 7 - 2*ip*z 10*z 3 - ip*z 11*z 4 + ip*z 11*z 6 - ip*z 3*z 6 - ip*z 4*z 7 + m*z 11*z 4 +
      m*z 4*z 7 + 2*z 10*z 3 - z 11*z 4 - z 11*z 6 + z 3*z 6 - z 4*z 7) * h2

def t0_11 (m p a : ℂ) (z : V) : ℂ :=
  -2*a^2*z 2*z 3*(m + 1)*(p + 1)/m - 2*a^2*z 2*z 7*(m + 1)*(p + 1)/m + 18*a^2*z 3*z 4*(m + 1)/m - a*z
    2^2*(p + 1)/2 - 19*a*z 4^2*(m + 1)/2 - 2*a*z 10*z 2*(m + 1)*(p + 1)/m + 10*a*z 10*z 4*(m + 1)/m -
    16*a*z 11*z 3*(m + 1)/m - 12*a*z 11*z 7*(m + 1)/m + a*z 2*z 6*(m + 1)*(p + 1)/m - 24*a*z 3^2*(m +
    1)/m - 8*a*z 3*z 7*(m + 1)/m + 23*a*z 4*z 6*(m + 1)/m + 2*a*z 10*z 6*(m + 1)*(m*p + m + p)/m^2 - a*z
    6^2*(m + 1)*(m*p + m + p)/(2*m^2) - 10*z 11*z 4*(m + 1) - 10*z 4*z 7*(m + 1) - 28*z 10*z 3*(m + 1)/m
    - 4*z 10*z 7*(m + 1)/m - 2*z 11*z 6*(m + 1)/m - 8*z 15*z 3*(m + 1)/m - 4*z 15*z 7*(m + 1)/m - 8*z
    6*z 7*(m + 1)/m - 2*z 3*z 6*(a^2 + 13*m)*(m + 1)/m^2

theorem read_t0_11 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 11) = t0_11 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 11]
  simp only [polar,read_f11 d a z e,read_f11 d a _ hw,read_f11 d a _ (e.add hw),
    force_11 d a,f11,Pi.add_apply,t0_11]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed8 d a z e,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f5 d a z e,f5,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp [move0 d a z e,variation0,rate]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  linear_combination
    (-2*(4*a*im*jm*m^2*z 3^2 - 2*a*im*jm*m^2*z 4*z 6 + 8*a*im*jm*m*z 3^2 - 4*a*im*jm*m*z 4*z 6 +
      4*a*im*jm*z 3^2 - 2*a*im*jm*z 4*z 6 - 2*a*jm*m^2*z 4^2 + 4*a*jm*m*z 3^2 - 4*a*jm*m*z 4^2 -
      2*a*jm*m*z 4*z 6 + 4*a*jm*z 3^2 - 2*a*jm*z 4^2 - 2*a*jm*z 4*z 6 - 4*a*z 3^2 + 2*a*z 4*z 6 +
      4*im*jm*m^2*z 10*z 3 - 2*im*jm*m^2*z 11*z 6 + 2*im*jm*m^2*z 3*z 6 + 8*im*jm*m*z 10*z 3 - 4*im*jm*m*z
      11*z 6 + 4*im*jm*m*z 3*z 6 + 4*im*jm*z 10*z 3 - 2*im*jm*z 11*z 6 + 2*im*jm*z 3*z 6 - 13*im*m*z 3*z 6
      - 13*im*z 3*z 6 + 2*jm*m^2*z 11*z 4 + 2*jm*m^2*z 4*z 7 + 4*jm*m*z 10*z 3 + 4*jm*m*z 11*z 4 -
      2*jm*m*z 11*z 6 + 2*jm*m*z 3*z 6 + 4*jm*m*z 4*z 7 + 4*jm*z 10*z 3 + 2*jm*z 11*z 4 - 2*jm*z 11*z 6 +
      2*jm*z 3*z 6 + 2*jm*z 4*z 7 - 4*z 10*z 3 + 2*z 11*z 6 - 2*z 3*z 6)) * h0 +
    (-4*(2*a*im*z 3^2 - a*im*z 4*z 6 - a*m*z 4^2 + 2*a*z 3^2 - a*z 4^2 - a*z 4*z 6 + 2*im*z 10*z 3 -
      im*z 11*z 6 + im*z 3*z 6 + m*z 11*z 4 + m*z 4*z 7 + 2*z 10*z 3 + z 11*z 4 - z 11*z 6 + z 3*z 6 + z
      4*z 7)) * h2

def t2_17 (m p a : ℂ) (z : V) : ℂ :=
  -a^2*z 2*z 3*(p + 1) - a^2*z 2*z 7*(p + 1) + 4*a^2*z 3*z 4 - 2*a^2*z 4*z 7 - 2*a^2*z 3*z 6/m - a*z
    10*z 2*(p + 1) + 2*a*z 10*z 4 + 2*a*z 11*z 3 - 2*a*z 11*z 7 - a*z 2*z 6*(p + 1)/2 + 2*a*z 3^2 -
    2*a*z 3*z 7 + 6*a*z 4*z 6 + a*z 2^2*(p + 1)*(m*p - 1)/(4*p*(m + 1)) - a*z 2*z 4*(p + 1)/(2*p) - a*z
    4^2*(9*m*p + m + p + 1)/(4*p) + a*z 10*z 6*(m*p + m + p - 1)/m + a*z 6^2*(m*p + m + p - 15)/(4*m)

theorem read_t2_17 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 17) = t2_17 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 2 z) := keep2 d e
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 17]
  simp only [polar,read_f17 d a z e,read_f17 d a _ hw,read_f17 d a _ (e.add hw),
    forceLin,f17,Pi.add_apply,t2_17]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f12 d a z e,f12,read_f16 d a z e,f16,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try unfold shift
  try simp [turn,rate,bracketLin,gradientLin,terminalLin,weight_value,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  linear_combination
    (-a*m*(jm*p*z 2^2 + jm*z 2^2 - 9*z 4^2)/4) * h1

end
end Ericksen.AppendixJ.Pencil
