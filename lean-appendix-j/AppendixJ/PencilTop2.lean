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

def t2_26 (m p a : ℂ) (z : V) : ℂ :=
  a*z 2*z 3*(p + 1)/p + a*z 2*z 7*(p + 1)/p - 4*a*z 3*z 4/p + 2*a*z 4*z 7/p + 2*a*z 3*z 6/(m*p) + z
    10*z 2*(p + 1)/p - 2*z 10*z 4/p - 2*z 11*z 3/p + 2*z 11*z 7/p + z 2*z 6*(p + 1)/(2*p) - 2*z 3^2/p +
    2*z 3*z 7/p - 6*z 4*z 6/p - z 2^2*(p + 1)*(m*p - 1)/(4*p^2*(m + 1)) + z 2*z 4*(p + 1)/(2*p^2) + z
    4^2*(9*m*p + m + p + 1)/(4*p^2) - z 10*z 6*(m*p + m + p - 1)/(m*p) - z 6^2*(m*p + m + p -
    15)/(4*m*p)

theorem read_t2_26 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 26) = t2_26 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 2 z) := keep2 d e
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 26]
  simp only [polar,read_f26 d a z e,read_f26 d a _ hw,read_f26 d a _ (e.add hw),
    force_26 d a,f26,Pi.add_apply,t2_26]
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
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  linear_combination
    (ip*m*(jm*p*z 2^2 + jm*z 2^2 - 9*z 4^2)/4) * h1

def t1_25 (m p a : ℂ) (z : V) : ℂ :=
  -73*a^2*z 4*z 6/2 + 16*a*m*z 4*z 7 - 24*a*z 10*z 7 - 19*a*z 11*z 6 - 47*a*z 6*z 7 + a*z 11*z 2*(p +
    1)/p + a*z 11*z 4*(24*m*p + m + p + 1)/p - a*z 2*z 3*(p + 1)/p - a*z 2*z 7*(p + 1)/p + 2*a*z 3*z
    4*(m + p + 1)/p - a*z 3*z 6*(m*p - 4*m - 4*p - 4)/(m*p) - 4*z 10^2 + 5*z 15*z 6 - z 10*z 4*(m + p +
    1)/p + 2*z 11^2*(6*m*p + m + p + 1)/p + 2*z 11*z 3*(m + p + 1)/p + 2*z 11*z 7*(8*m*p + 3*m + 3*p +
    3)/p + z 15*z 2*(p + 1)/p + z 15*z 4*(m + p + 1)/p + z 2*z 6*(p + 1)/(2*p) - 2*z 3*z 7*(4*a^2*p - m
    - p - 1)/p - 2*z 7^2*(5*a^2*p - 2*m*p - 2*m - 2*p - 2)/p - z 2^2*(p + 1)*(a^2*p + m*p - 1)/(4*p^2*(m
    + 1)) - z 2*z 4*(p + 1)*(a^2*p - 1)/(2*p^2) + z 4^2*(48*a^2*m*p^2 - a^2*m*p - a^2*p^2 - a^2*p + m*p
    + m + p + 1)/(4*p^2) - z 10*z 6*(12*m*p - m - p - 1)/(m*p) + z 6^2*(45*a^2*p - m*p - m - p -
    1)/(4*m*p)

theorem read_t1_25 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 25) = t1_25 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 1 z) := e.keep d.spec 1 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 25]
  simp only [polar,read_f25 d a z e,read_f25 d a _ hw,read_f25 d a _ (e.add hw),
    force_25 d a,f25,Pi.add_apply,t1_25]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed17 d a z e,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f8 d a z e,f8,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp [move1 d a z e,variation1,rate]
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
    (-9*a^2*z 4*z 6 - a*im*ip*jm*m^2*p*z 3*z 6 - a*im*ip*jm*m^2*p*z 6*z 7 + a*im*ip*jm*m^2*z 3*z 6 +
      a*im*ip*jm*m^2*z 6*z 7 + 2*a*im*ip*jm*m*z 3*z 6 + 2*a*im*ip*jm*m*z 6*z 7 + a*im*ip*jm*p*z 3*z 6 +
      a*im*ip*jm*p*z 6*z 7 + a*im*ip*jm*z 3*z 6 + a*im*ip*jm*z 6*z 7 - 2*a*ip*jm*m^2*p*z 3*z 4 -
      2*a*ip*jm*m^2*p*z 4*z 7 + 2*a*ip*jm*m^2*z 3*z 4 + 2*a*ip*jm*m^2*z 4*z 7 - a*ip*jm*m*p*z 3*z 6 -
      a*ip*jm*m*p*z 6*z 7 + 4*a*ip*jm*m*z 3*z 4 + a*ip*jm*m*z 3*z 6 + 4*a*ip*jm*m*z 4*z 7 + a*ip*jm*m*z
      6*z 7 + 2*a*ip*jm*p*z 3*z 4 + 2*a*ip*jm*p*z 4*z 7 + 2*a*ip*jm*z 3*z 4 + a*ip*jm*z 3*z 6 +
      2*a*ip*jm*z 4*z 7 + a*ip*jm*z 6*z 7 - 2*a*ip*m*z 3*z 4 - 2*a*ip*p*z 3*z 4 + a*ip*p*z 3*z 6 -
      2*a*ip*z 3*z 4 - a*ip*z 3*z 6 - a*ip*z 6*z 7 - a*jm*z 3*z 6 - a*jm*z 6*z 7 - 9*a*z 11*z 6 - 9*a*z
      6*z 7 - 2*im*ip*jm*m^2*p*z 10*z 6 + 2*im*ip*jm*m^2*z 10*z 6 + 4*im*ip*jm*m*z 10*z 6 + 2*im*ip*jm*p*z
      10*z 6 + 2*im*ip*jm*z 10*z 6 - 2*ip*jm*m^2*p*z 11*z 3 - 2*ip*jm*m^2*p*z 11*z 7 - 2*ip*jm*m^2*p*z 3*z
      7 - 2*ip*jm*m^2*p*z 7^2 + 2*ip*jm*m^2*z 11*z 3 + 2*ip*jm*m^2*z 11*z 7 + 2*ip*jm*m^2*z 3*z 7 +
      2*ip*jm*m^2*z 7^2 - 2*ip*jm*m*p*z 10*z 6 + 2*ip*jm*m*z 10*z 6 + 4*ip*jm*m*z 11*z 3 + 4*ip*jm*m*z
      11*z 7 + 4*ip*jm*m*z 3*z 7 + 4*ip*jm*m*z 7^2 + 2*ip*jm*p*z 11*z 3 + 2*ip*jm*p*z 11*z 7 + 2*ip*jm*p*z
      3*z 7 + 2*ip*jm*p*z 7^2 + 2*ip*jm*z 10*z 6 + 2*ip*jm*z 11*z 3 + 2*ip*jm*z 11*z 7 + 2*ip*jm*z 3*z 7 +
      2*ip*jm*z 7^2 - 2*ip*m*z 11*z 3 - 2*ip*m*z 3*z 7 + 12*ip*p*z 10*z 6 - 2*ip*p*z 11*z 3 - 2*ip*p*z 3*z
      7 + ip*p*z 6^2 - 2*ip*z 10*z 6 - 2*ip*z 11*z 3 - 2*ip*z 3*z 7 - 2*jm*z 10*z 6) * h0 +
    ((-45*a^2*im*z 6^2 + a^2*ip*jm*p*z 2^2 + a^2*ip*jm*z 2^2 - 48*a^2*ip*m*p*z 4^2 + a^2*ip*m*z 4^2 +
      2*a^2*ip*p*z 2*z 4 + a^2*ip*p*z 4^2 + 2*a^2*ip*z 2*z 4 + a^2*ip*z 4^2 + 4*a^2*jm*m*z 2*z 4 +
      4*a^2*jm*z 2*z 4 - 44*a^2*m*z 4^2 - 4*a^2*z 2*z 4 + 32*a^2*z 3*z 7 + 40*a^2*z 7^2 + 4*a*im*jm*z 3*z
      6 + 4*a*im*jm*z 6*z 7 - 4*a*im*z 3*z 6 - 4*a*im*z 6*z 7 - 8*a*jm*m^2*z 3*z 4 - 8*a*jm*m^2*z 4*z 7 +
      4*a*jm*m*z 11*z 2 + 4*a*jm*m*z 2*z 7 - 4*a*jm*m*z 3*z 6 - 4*a*jm*m*z 6*z 7 + 4*a*jm*z 11*z 2 +
      4*a*jm*z 2*z 7 + 8*a*jm*z 3*z 4 + 8*a*jm*z 4*z 7 - 84*a*m*z 11*z 4 + 8*a*m*z 3*z 4 + 12*a*m*z 4*z 7
      - 4*a*z 11*z 2 - 4*a*z 2*z 7 - 8*a*z 3*z 4 + 4*a*z 3*z 6 - 8*a*z 4*z 7 + 8*im*jm*z 10*z 6 - 8*im*z
      10*z 6 - 8*jm*m^2*z 11*z 3 - 8*jm*m^2*z 11*z 7 - 8*jm*m^2*z 3*z 7 - 8*jm*m^2*z 7^2 - 8*jm*m*z 10*z 6
      + 8*jm*z 11*z 3 + 8*jm*z 11*z 7 + 8*jm*z 3*z 7 + 8*jm*z 7^2 - 40*m*z 11^2 + 8*m*z 11*z 3 - 48*m*z
      11*z 7 + 8*m*z 3*z 7 - 8*m*z 7^2 + 48*z 10*z 6 - 8*z 11*z 3 - 8*z 11*z 7 - 8*z 3*z 7 + 4*z 6^2 - 8*z
      7^2)/4) * h1 +
    (a^2*ip*z 2*z 4 + a^2*z 2*z 4 + a*im*ip*z 3*z 6 + a*im*ip*z 6*z 7 + a*im*z 3*z 6 + a*im*z 6*z 7 +
      2*a*ip*m*z 3*z 4 + 2*a*ip*m*z 4*z 7 + a*ip*z 11*z 2 + a*ip*z 2*z 7 + 2*a*ip*z 3*z 4 + a*ip*z 3*z 6 +
      2*a*ip*z 4*z 7 + a*ip*z 6*z 7 - 2*a*m*z 3*z 4 - 2*a*m*z 4*z 7 + a*z 11*z 2 + a*z 2*z 7 + 2*a*z 3*z 4
      - a*z 3*z 6 + 2*a*z 4*z 7 - a*z 6*z 7 + 2*im*ip*z 10*z 6 + 2*im*z 10*z 6 + 2*ip*m*z 11*z 3 +
      2*ip*m*z 11*z 7 + 2*ip*m*z 3*z 7 + 2*ip*m*z 7^2 + 2*ip*z 10*z 6 + 2*ip*z 11*z 3 + 2*ip*z 11*z 7 +
      2*ip*z 3*z 7 + 2*ip*z 7^2 - 2*m*z 11*z 3 - 2*m*z 11*z 7 - 2*m*z 3*z 7 - 2*m*z 7^2 - 2*z 10*z 6 + 2*z
      11*z 3 + 2*z 11*z 7 + 2*z 3*z 7 + 2*z 7^2) * h2

def t1_11 (m p a : ℂ) (z : V) : ℂ :=
  -2*a^2*z 2*z 6*(m + 1)*(p + 1)/m + 20*a^2*z 3^2*(m + 1)/m - 3*a^2*z 4*z 6*(m + 1)/m + a^2*z 2^2*(p +
    1)*(2*m*p - 1)/(2*m*p) - a^2*z 2*z 4*(m + 1)*(p + 1)/(m*p) + a^2*z 4^2*(m + 1)*(38*m*p - m - p -
    1)/(2*m*p) + 2*a*z 11*z 4*(m + 1) + 12*a*z 3*z 4*(m + 1) + 20*a*z 4*z 7*(m + 1) + 28*a*z 10*z 3*(m +
    1)/m + 8*a*z 10*z 7*(m + 1)/m + 6*a*z 11*z 6*(m + 1)/m + 26*a*z 3*z 6*(m + 1)/m + 18*a*z 6*z 7*(m +
    1)/m + 2*z 10*z 4*(m + 1) - 4*z 11^2*(m + 1) + 12*z 11*z 3*(m + 1) + 4*z 11*z 7*(m + 1) - 2*z 15*z
    4*(m + 1) + 8*z 7^2*(m + 1) - 4*z 10^2*(m + 1)/m + 2*z 10*z 6*(m + 1)/m - 2*z 15*z 6*(m + 1)/m + 4*z
    3*z 7*(4*a^2 + 3*m)*(m + 1)/m + z 6^2*(m + 1)*(2*a^2*m*p + 2*a^2*m + 2*a^2*p - 3*a^2 - 8*m)/(2*m^2)

theorem read_t1_11 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 11) = t1_11 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 1 z) := e.keep d.spec 1 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 11]
  simp only [polar,read_f11 d a z e,read_f11 d a _ hw,read_f11 d a _ (e.add hw),
    force_11 d a,f11,Pi.add_apply,t1_11]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed17 d a z e,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f8 d a z e,f8,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp [move1 d a z e,variation1,rate]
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
    ((-4*a^2*im*m^2*p*z 4*z 6 - 4*a^2*im*m^2*z 4*z 6 - 8*a^2*im*m*p*z 4*z 6 - 4*a^2*im*m*z 4*z 6 -
      4*a^2*im*p*z 4*z 6 + a^2*ip*jm*m*p^2*z 2^2 + a^2*ip*jm*m*p*z 2^2 + a^2*ip*jm*p^2*z 2^2 -
      39*a^2*ip*m*p*z 4^2 - 2*a^2*ip*p^2*z 2^2 - 2*a^2*ip*p*z 2^2 - 39*a^2*ip*p*z 4^2 + a^2*jm*z 2^2 +
      4*a^2*m*p*z 2*z 4 + 4*a^2*m*z 2*z 4 + 4*a^2*m*z 4^2 + 4*a^2*p*z 2*z 4 + 4*a^2*z 2*z 4 + 4*a^2*z 4^2
      + 8*a*im*jm*m^2*z 3*z 6 + 8*a*im*jm*m^2*z 6*z 7 + 16*a*im*jm*m*z 3*z 6 + 16*a*im*jm*m*z 6*z 7 +
      8*a*im*jm*z 3*z 6 + 8*a*im*jm*z 6*z 7 - 4*a*im*m^2*p*z 11*z 6 - 4*a*im*m^2*p*z 6*z 7 - 4*a*im*m^2*z
      11*z 6 - 4*a*im*m^2*z 6*z 7 - 8*a*im*m*p*z 11*z 6 - 8*a*im*m*p*z 6*z 7 - 4*a*im*m*z 11*z 6 -
      4*a*im*m*z 6*z 7 - 4*a*im*p*z 11*z 6 - 4*a*im*p*z 6*z 7 + 16*a*jm*m^2*z 3*z 4 + 16*a*jm*m^2*z 4*z 7
      + 32*a*jm*m*z 3*z 4 + 8*a*jm*m*z 3*z 6 + 32*a*jm*m*z 4*z 7 + 8*a*jm*m*z 6*z 7 + 16*a*jm*z 3*z 4 +
      8*a*jm*z 3*z 6 + 16*a*jm*z 4*z 7 + 8*a*jm*z 6*z 7 + 4*a*m*p*z 11*z 2 + 4*a*m*p*z 2*z 7 + 4*a*m*z
      11*z 2 - 4*a*m*z 11*z 4 + 4*a*m*z 2*z 7 + 8*a*m*z 3*z 4 + 4*a*m*z 4*z 7 + 4*a*p*z 11*z 2 + 4*a*p*z
      2*z 7 + 4*a*z 11*z 2 - 4*a*z 11*z 4 + 4*a*z 2*z 7 + 8*a*z 3*z 4 - 8*a*z 3*z 6 + 4*a*z 4*z 7 - 8*a*z
      6*z 7 + 16*im*jm*m^2*z 10*z 6 + 32*im*jm*m*z 10*z 6 + 16*im*jm*z 10*z 6 + 8*im*m*z 6^2 + 8*im*z 6^2
      + 16*jm*m^2*z 11*z 3 + 16*jm*m^2*z 11*z 7 + 16*jm*m^2*z 3*z 7 + 16*jm*m^2*z 7^2 + 16*jm*m*z 10*z 6 +
      32*jm*m*z 11*z 3 + 32*jm*m*z 11*z 7 + 32*jm*m*z 3*z 7 + 32*jm*m*z 7^2 + 16*jm*z 10*z 6 + 16*jm*z
      11*z 3 + 16*jm*z 11*z 7 + 16*jm*z 3*z 7 + 16*jm*z 7^2 - 8*m*z 11^2 + 8*m*z 11*z 3 - 8*m*z 11*z 7 -
      16*m*z 3*z 7 - 16*z 10*z 6 - 8*z 11^2 + 8*z 11*z 3 - 8*z 11*z 7 - 16*z 3*z 7)/2) * h0 +
    (a^2*(-im*jm*z 2^2 + im*z 2^2 + jm*m*p*z 2^2 + jm*m*z 2^2 + jm*p*z 2^2 - 39*m*z 4^2 - 2*p*z 2^2 -
      2*z 2^2 - 39*z 4^2)/2) * h1 +
    ((-a^2*im*ip*z 2^2 - a^2*im*z 2^2 + a^2*p*z 2^2 + a^2*z 2^2 + 8*a*im*z 3*z 6 + 8*a*im*z 6*z 7 +
      16*a*m*z 3*z 4 + 16*a*m*z 4*z 7 + 16*a*z 3*z 4 + 8*a*z 3*z 6 + 16*a*z 4*z 7 + 8*a*z 6*z 7 + 16*im*z
      10*z 6 + 16*m*z 11*z 3 + 16*m*z 11*z 7 + 16*m*z 3*z 7 + 16*m*z 7^2 + 16*z 10*z 6 + 16*z 11*z 3 +
      16*z 11*z 7 + 16*z 3*z 7 + 16*z 7^2)/2) * h2

end
end Ericksen.AppendixJ.Pencil
