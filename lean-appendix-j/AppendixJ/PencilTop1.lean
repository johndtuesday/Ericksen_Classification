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

def t0_16 (m p a : ℂ) (z : V) : ℂ :=
  9*a*z 11*z 4 + 7*a*z 3*z 4 + 5*a*z 4*z 7 - 6*a*z 10*z 3/m - 2*a*z 10*z 7/m + 3*a*z 11*z 6/m + 12*a*z
    3*z 6/m - 2*a*z 6*z 7/m + 13*z 10*z 4 + 2*z 11*z 3 + 6*z 11*z 7 + 3*z 15*z 4 + z 2*z 6*(p + 1)/2 -
    3*z 4*z 6/2 - z 2^2*(p + 1)*(m*p - 2)/(4*p*(m + 1)) + z 2*z 4*(p + 1)/p - z 4^2*(16*a^2*p + 3*m*p -
    2*m - 2*p - 2)/(4*p) - 6*z 10^2/m - z 10*z 6/m + z 15*z 6/m - 2*z 3*z 7*(a^2 - 3*m)/m - z 6^2*(m*p +
    m + p - 78)/(4*m)

theorem read_t0_16 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 16) = t0_16 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 16]
  simp only [polar,read_f16 d a z e,read_f16 d a _ hw,read_f16 d a _ (e.add hw),
    force_16 d a,f16,Pi.add_apply,t0_16]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed5 d a z e,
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
    ((16*a^2*im*jm*m*z 3^2 - 8*a^2*im*jm*m*z 4*z 6 + 16*a^2*im*jm*z 3^2 - 8*a^2*im*jm*z 4*z 6 -
      8*a^2*jm*m*z 4^2 - 8*a^2*jm*z 4^2 + 16*a*im*jm*m*z 10*z 3 - 8*a*im*jm*m*z 11*z 6 + 8*a*im*jm*m*z 3*z
      6 + 16*a*im*jm*z 10*z 3 - 8*a*im*jm*z 11*z 6 + 8*a*im*jm*z 3*z 6 + 4*a*ip*jm*p*z 2*z 3 + 4*a*ip*p*z
      3*z 4 + 8*a*jm*m*z 11*z 4 + 8*a*jm*m*z 4*z 7 + 8*a*jm*z 11*z 4 - 4*a*jm*z 2*z 3 + 8*a*jm*z 4*z 7 +
      4*ip*jm*p*z 10*z 2 + 4*ip*jm*p*z 2*z 6 - ip*p^2*z 6^2 + 4*ip*p*z 10*z 4 + 4*ip*p*z 4*z 6 - ip*p*z
      6^2 - 4*jm*z 10*z 2 - 4*jm*z 2*z 6 + p*z 6^2 - 24*z 3*z 7 + z 6^2)/4) * h0 +
    ((16*a^2*z 4^2 + 4*a*im*jm*z 2*z 3 - 4*a*im*z 2*z 3 + 4*a*jm*z 2*z 3 + 4*a*z 3*z 4 + 4*im*jm*z 10*z
      2 + 4*im*jm*z 2*z 6 - im*p*z 6^2 - 4*im*z 10*z 2 - 4*im*z 2*z 6 - im*z 6^2 + 4*jm*z 10*z 2 + 4*jm*z
      2*z 6 + 2*p*z 2*z 6 - p*z 6^2 + 4*z 10*z 4 + 2*z 2*z 6 + 4*z 4*z 6 - z 6^2)/4) * h1 +
    (4*a^2*im*z 3^2 - 2*a^2*im*z 4*z 6 - 2*a^2*z 4^2 + a*im*ip*z 2*z 3 + 4*a*im*z 10*z 3 - 2*a*im*z 11*z
      6 + a*im*z 2*z 3 + 2*a*im*z 3*z 6 + 2*a*z 11*z 4 + 2*a*z 4*z 7 + im*ip*z 10*z 2 + im*ip*z 2*z 6 +
      im*z 10*z 2 + im*z 2*z 6) * h2

def t0_12 (m p a : ℂ) (z : V) : ℂ :=
  -a^2*z 2*z 4*(p + 1)/2 + 2*a^2*z 3*z 7*(m*p + m + p)/m + 2*a*z 11*z 2*(p + 1) + a*z 11*z 4*(m*p + m
    + p - 22) + a*z 2*z 3*(p + 1) + a*z 2*z 7*(p + 1) - 39*a*z 3*z 4 + a*z 4*z 7*(m*p + m + p + 2) +
    6*a*z 10*z 3*(m*p + m + p + 4)/m + 2*a*z 10*z 7*(m*p + m + p)/m - 3*a*z 11*z 6*(m*p + m + p)/m +
    3*a*z 3*z 6*(m*p + m + p + 7)/m + 2*a*z 6*z 7*(m*p + m + p)/m + z 10*z 2*(p + 1) - 29*z 10*z 4 - 4*z
    11^2 - 16*z 11*z 3 + z 15*z 2*(p + 1) - 5*z 15*z 4 + z 2^2*(p + 1)*(a^2*m*p - a^2 - m)/(4*(m + 1)) -
    z 2*z 6*(p + 1)*(a^2*p - 1)/2 - z 4^2*(a^2*m*p + a^2*m + a^2*p + a^2 - 45*m)/4 - 73*z 4*z 6/2 + 2*z
    10^2*(m*p + m + p + 6)/m - z 10*z 6*(m*p + m + p - 24)/m - z 15*z 6*(m*p + m + p)/m + 2*z
    3^2*(2*a^2*m*p + 2*a^2*m + 2*a^2*p + 6*a^2 - 5*m)/m + z 6^2*(a^2*m*p^2 + a^2*m*p + a^2*p^2 + a^2*p -
    m*p - m - p + 48)/(4*m)

theorem read_t0_12 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 12) = t0_12 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 12]
  simp only [polar,read_f12 d a z e,read_f12 d a _ hw,read_f12 d a _ (e.add hw),
    force_12 d a,f12,Pi.add_apply,t0_12]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed5 d a z e,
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
    (2*a^2*im*jm*m^2*p*z 3^2 - a^2*im*jm*m^2*p*z 4*z 6 + 2*a^2*im*jm*m^2*z 3^2 - a^2*im*jm*m^2*z 4*z 6 +
      4*a^2*im*jm*m*p*z 3^2 - 2*a^2*im*jm*m*p*z 4*z 6 + 2*a^2*im*jm*p*z 3^2 - a^2*im*jm*p*z 4*z 6 -
      2*a^2*im*jm*z 3^2 + a^2*im*jm*z 4*z 6 - a^2*jm*m^2*p*z 4^2 - a^2*jm*m^2*z 4^2 + 2*a^2*jm*m*p*z 3^2 -
      2*a^2*jm*m*p*z 4^2 - a^2*jm*m*p*z 4*z 6 + 2*a^2*jm*m*z 3^2 - a^2*jm*m*z 4*z 6 + 2*a^2*jm*p*z 3^2 -
      a^2*jm*p*z 4^2 - a^2*jm*p*z 4*z 6 + 2*a^2*jm*z 3^2 + a^2*jm*z 4^2 - a^2*jm*z 4*z 6 - 2*a^2*p*z 3^2 +
      a^2*p*z 4*z 6 - 2*a^2*z 3^2 + a^2*z 4*z 6 + 2*a*im*jm*m^2*p*z 10*z 3 - a*im*jm*m^2*p*z 11*z 6 +
      a*im*jm*m^2*p*z 3*z 6 + 2*a*im*jm*m^2*z 10*z 3 - a*im*jm*m^2*z 11*z 6 + a*im*jm*m^2*z 3*z 6 +
      4*a*im*jm*m*p*z 10*z 3 - 2*a*im*jm*m*p*z 11*z 6 + 2*a*im*jm*m*p*z 3*z 6 + 2*a*im*jm*p*z 10*z 3 -
      a*im*jm*p*z 11*z 6 + a*im*jm*p*z 3*z 6 - 2*a*im*jm*z 10*z 3 + a*im*jm*z 11*z 6 - a*im*jm*z 3*z 6 +
      a*jm*m^2*p*z 11*z 4 + a*jm*m^2*p*z 4*z 7 + a*jm*m^2*z 11*z 4 + a*jm*m^2*z 4*z 7 + 2*a*jm*m*p*z 10*z
      3 + 2*a*jm*m*p*z 11*z 4 - a*jm*m*p*z 11*z 6 - a*jm*m*p*z 2*z 3 + a*jm*m*p*z 3*z 6 + 2*a*jm*m*p*z 4*z
      7 + 2*a*jm*m*z 10*z 3 - a*jm*m*z 11*z 6 - a*jm*m*z 2*z 3 + a*jm*m*z 3*z 6 + 2*a*jm*p*z 10*z 3 +
      a*jm*p*z 11*z 4 - a*jm*p*z 11*z 6 - a*jm*p*z 2*z 3 + a*jm*p*z 3*z 6 + a*jm*p*z 4*z 7 + 2*a*jm*z 10*z
      3 - a*jm*z 11*z 4 - a*jm*z 11*z 6 - a*jm*z 2*z 3 + a*jm*z 3*z 6 - a*jm*z 4*z 7 - 2*a*p*z 10*z 3 +
      a*p*z 11*z 6 - a*p*z 3*z 6 - 2*a*z 10*z 3 + a*z 11*z 6 - 9*a*z 3*z 4 - a*z 3*z 6 - jm*m*p*z 10*z 2 -
      jm*m*p*z 2*z 6 - jm*m*z 10*z 2 - jm*m*z 2*z 6 - jm*p*z 10*z 2 - jm*p*z 2*z 6 - jm*z 10*z 2 - jm*z
      2*z 6 - 9*z 10*z 4 + 10*z 3^2 - 9*z 4*z 6) * h0 +
    (2*a^2*im*p*z 3^2 - a^2*im*p*z 4*z 6 - 2*a^2*im*z 3^2 + a^2*im*z 4*z 6 - a^2*m*p*z 4^2 - a^2*m*z 4^2
      + 2*a^2*p*z 3^2 - a^2*p*z 4^2 - a^2*p*z 4*z 6 + 2*a^2*z 3^2 + a^2*z 4^2 - a^2*z 4*z 6 + 2*a*im*p*z
      10*z 3 - a*im*p*z 11*z 6 + a*im*p*z 3*z 6 - 2*a*im*z 10*z 3 + a*im*z 11*z 6 - a*im*z 3*z 6 + a*m*p*z
      11*z 4 + a*m*p*z 4*z 7 + a*m*z 11*z 4 + a*m*z 4*z 7 + 2*a*p*z 10*z 3 + a*p*z 11*z 4 - a*p*z 11*z 6 -
      a*p*z 2*z 3 + a*p*z 3*z 6 + a*p*z 4*z 7 + 2*a*z 10*z 3 - a*z 11*z 4 - a*z 11*z 6 - a*z 2*z 3 + a*z
      3*z 6 - a*z 4*z 7 - p*z 10*z 2 - p*z 2*z 6 - z 10*z 2 - z 2*z 6) * h2

def t2_14 (m p a : ℂ) (z : V) : ℂ :=
  -a^2*p*z 2*z 6*(p + 1)/2 + 2*a^2*p*z 3^2 + 2*a^2*p*z 3*z 7 - 6*a^2*p*z 4*z 6 - 2*a^2*p*z 7^2 + a^2*z
    2^2*(p + 1)*(m*p - 1)/(4*(m + 1)) - a^2*z 2*z 4*(p + 1)/2 + a^2*z 4^2*(7*m*p - m - p - 1)/4 +
    a^2*p*z 6^2*(m*p + m + p + 9)/(4*m) + 4*a*p*z 10*z 3 - 2*a*p*z 10*z 7 - 4*a*p*z 11*z 6 - 4*a*p*z 6*z
    7 - a*z 11*z 2*(p + 1) + a*z 11*z 4*(m*p - m - p - 1) - a*z 2*z 3*(p + 1) - a*z 2*z 7*(p + 1) + a*z
    4*z 7*(m*p - m - p - 1) + a*z 3*z 6*(3*m*p + m + p + 1)/m

theorem read_t2_14 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 14) = t2_14 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 2 z) := keep2 d e
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 14]
  simp only [polar,read_f14 d a z e,read_f14 d a _ hw,read_f14 d a _ (e.add hw),
    force_14 d a,f14,Pi.add_apply,t2_14]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (14 : Fin 17) : P) = qx 5 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f11 d a z e,f11,read_f25 d a z e,f25,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try unfold shift
  try simp [turn,rate,bracketLin,gradientLin,terminalLin,weight_value,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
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
    (-a*(-a*im*jm*m^2*p^2*z 6^2 - a*im*jm*m^2*p*z 6^2 - 2*a*im*jm*m*p^2*z 6^2 - a*im*jm*m*p*z 6^2 -
      a*im*jm*p^2*z 6^2 + 2*a*jm*m*p^2*z 2*z 6 - a*jm*m*p^2*z 6^2 + 2*a*jm*m*p*z 2*z 6 - 8*a*jm*m*p*z 3^2
      - 8*a*jm*m*p*z 3*z 7 + 2*a*jm*m*p*z 4*z 6 - a*jm*m*p*z 6^2 + 2*a*jm*p^2*z 2*z 6 - a*jm*p^2*z 6^2 +
      2*a*jm*p*z 2*z 6 - 8*a*jm*p*z 3^2 - 8*a*jm*p*z 3*z 7 + 2*a*jm*p*z 4*z 6 - a*jm*p*z 6^2 + a*p^2*z 6^2
      + a*p*z 6^2 - 4*ip*p*z 3*z 6 - 16*jm*m*p*z 10*z 3 - 8*jm*m*p*z 10*z 7 - 4*jm*m*p*z 11*z 6 -
      12*jm*m*p*z 3*z 6 - 8*jm*m*p*z 6*z 7 - 16*jm*p*z 10*z 3 - 8*jm*p*z 10*z 7 - 4*jm*p*z 11*z 6 -
      12*jm*p*z 3*z 6 - 8*jm*p*z 6*z 7 + 12*p*z 3*z 6 + 4*z 3*z 6)/4) * h0 +
    (-a*(a*jm*p*z 2^2 + a*jm*z 2^2 + a*m*z 4^2 + 2*a*p*z 2*z 4 + a*p*z 4^2 + 2*a*z 2*z 4 + a*z 4^2 -
      4*im*p*z 3*z 6 - 4*im*z 3*z 6 + 4*m*z 11*z 4 + 4*m*z 4*z 7 + 4*p*z 11*z 2 + 4*p*z 11*z 4 + 4*p*z 2*z
      3 + 4*p*z 2*z 7 + 4*p*z 4*z 7 + 4*z 11*z 2 + 4*z 11*z 4 + 4*z 2*z 3 + 4*z 2*z 7 - 4*z 3*z 6 + 4*z
      4*z 7)/4) * h1 +
    (-a*p*(-a*im*p*z 6^2 - 7*a*m*z 4^2 + 2*a*p*z 2*z 6 - a*p*z 6^2 + 2*a*z 2*z 6 - 8*a*z 3^2 - 8*a*z 3*z
      7 + 2*a*z 4*z 6 - a*z 6^2 - 4*m*z 11*z 4 - 4*m*z 4*z 7 - 16*z 10*z 3 - 8*z 10*z 7 - 4*z 11*z 6 -
      12*z 3*z 6 - 8*z 6*z 7)/4) * h2

end
end Ericksen.AppendixJ.Pencil
