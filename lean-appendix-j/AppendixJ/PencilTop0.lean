import AppendixJ.PencilFactors
import AppendixJ.PencilMotion
import AppendixJ.PencilSpeed
import AppendixJ.PencilForce0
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

def t0_0 (m p a : ℂ) (z : V) : ℂ :=
  -5*a^2*p*z 7^2/(p + 1) - 20*a^2*z 1^2 - 49*a*z 0*z 1 - 31*a*z 1*z 9 - 30*a*z 11*z 2 - a*z 11*z
    4*(8*m*p + 13*m + 13*p + 6)/(p + 1) - 12*a*z 2*z 7 - 2*a*z 3*z 4*(2*m*p + 2*m + 2*p - 3)/(p + 1) -
    a*z 4*z 7*(6*m*p + 11*m + 11*p + 11)/(p + 1) - a*z 10*z 3*(11*m*p + 16*m + 16*p + 22)/(m*(p + 1)) -
    a*z 10*z 7*(5*m*p - 2)/(m*(p + 1)) - a*z 11*z 6*(m*p - 4*m - 4*p - 1)/(m*(p + 1)) - a*z 3*z 6*(8*m*p
    + 13*m + 13*p + 25)/(m*(p + 1)) - a*z 6*z 7*(13*m*p + 3*m + 3*p + 1)/(m*(p + 1)) - 20*z 0^2 - 31*z
    0*z 9 + 5*z 10*z 4/(p + 1) - 2*z 11^2*(m*p + m + p)/(p + 1) - 4*z 11*z 3*(m*p + m + p)/(p + 1) - 2*z
    11*z 7*(m + 1) - 4*z 15*z 2 + z 15*z 4/(p + 1) + z 2*z 6*(2*a^2*p - 7)/2 - 5*z 9^2 - z
    2^2*(2*a^2*m*p^2 + 22*a^2*p - 7*m*p - 2)/(4*p*(m + 1)) - z 2*z 4*(13*a^2*p - 1)/p + z
    4^2*(2*a^2*m*p^2 - 30*a^2*m*p - 30*a^2*p^2 - 22*a^2*p - 3*m*p + 2*m + 2*p + 2)/(4*p*(p + 1)) - 2*z
    10^2*(4*m*p + 4*m + 4*p + 5)/(m*(p + 1)) - z 10*z 6*(16*m*p + 16*m + 16*p + 25)/(m*(p + 1)) - z 15*z
    6/(m*(p + 1)) - 2*z 3^2*(4*a^2*m*p + 4*a^2*m + 4*a^2*p + 6*a^2 - m)/(m*(p + 1)) - z 3*z 7*(3*a^2*m*p
    - 2*a^2 + 4*m^2*p + 4*m^2 + 4*m*p + m)/(m*(p + 1)) - z 4*z 6*(14*a^2*m*p - 8*a^2*m - 8*a^2*p - 8*a^2
    - 17*m)/(2*m*(p + 1)) - z 6^2*(2*a^2*m*p^2 + 2*a^2*m*p + 2*a^2*p^2 - 10*a^2*p + 13*m*p + 13*m + 13*p
    + 50)/(4*m*(p + 1))

theorem read_t0_0 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 0) = t0_0 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 0]
  simp only [polar,read_f0 d a z e,read_f0 d a _ hw,read_f0 d a _ (e.add hw),
    force_0 d a,f0,Pi.add_apply,t0_0]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed0 d a z e,
    speed1 d a z e,
    speed5 d a z e,
    speed8 d a z e,
    show (X (9 : Fin 17) : P) = qx 0 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f1 d a z e,f1,read_f5 d a z e,f5,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp [move0 d a z e,variation0,rate]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  linear_combination
    ((-32*a^2*im*jm*m^2*z 3^2 + 16*a^2*im*jm*m^2*z 4*z 6 - 64*a^2*im*jm*m*z 3^2 + 32*a^2*im*jm*m*z 4*z 6
      - 32*a^2*im*jm*z 3^2 + 16*a^2*im*jm*z 4*z 6 - 2*a^2*ip*p^2*z 6^2 + 16*a^2*jm*m^2*z 4^2 -
      32*a^2*jm*m*z 3^2 + 32*a^2*jm*m*z 4^2 + 16*a^2*jm*m*z 4*z 6 - 32*a^2*jm*z 3^2 + 16*a^2*jm*z 4^2 +
      16*a^2*jm*z 4*z 6 + 2*a^2*jp*p^2*z 6^2 + 48*a^2*jp*p*z 3^2 + 12*a^2*jp*p*z 3*z 7 + 24*a^2*jp*p*z 4*z
      6 + 2*a^2*jp*p*z 6^2 + 48*a^2*jp*z 3^2 - 20*a^2*jp*z 4*z 6 - 16*a^2*z 3^2 + 4*a^2*z 4*z 6 -
      32*a*im*jm*m^2*z 10*z 3 + 16*a*im*jm*m^2*z 11*z 6 - 16*a*im*jm*m^2*z 3*z 6 - 64*a*im*jm*m*z 10*z 3 +
      32*a*im*jm*m*z 11*z 6 - 32*a*im*jm*m*z 3*z 6 - 32*a*im*jm*z 10*z 3 + 16*a*im*jm*z 11*z 6 -
      16*a*im*jm*z 3*z 6 + 32*a*ip*jm*m*p*z 2*z 3 + 32*a*ip*jm*p*z 2*z 3 - 4*a*ip*jp*z 3*z 4 + 4*a*ip*z
      3*z 4 - 16*a*jm*m^2*z 11*z 4 - 16*a*jm*m^2*z 4*z 7 - 32*a*jm*m*z 10*z 3 - 32*a*jm*m*z 11*z 4 +
      16*a*jm*m*z 11*z 6 - 16*a*jm*m*z 3*z 6 - 32*a*jm*m*z 4*z 7 - 32*a*jm*z 10*z 3 - 16*a*jm*z 11*z 4 +
      16*a*jm*z 11*z 6 - 16*a*jm*z 3*z 6 - 16*a*jm*z 4*z 7 + 60*a*jp*p*z 10*z 3 + 20*a*jp*p*z 10*z 7 +
      32*a*jp*p*z 3*z 6 + 52*a*jp*p*z 6*z 7 + 80*a*jp*z 10*z 3 - 20*a*jp*z 11*z 6 + 52*a*jp*z 3*z 6 +
      12*a*jp*z 6*z 7 - 48*a*z 10*z 3 + 4*a*z 11*z 6 - 36*a*z 3*z 6 - 12*a*z 6*z 7 + 32*ip*jm*m*p*z 10*z 2
      + 32*ip*jm*m*p*z 2*z 6 + 32*ip*jm*p*z 10*z 2 + 32*ip*jm*p*z 2*z 6 - 4*ip*jp*z 10*z 4 - 4*ip*jp*z 4*z
      6 - ip*p*z 6^2 + 4*ip*z 10*z 4 + 4*ip*z 4*z 6 + 16*jp*m*p*z 3*z 7 + 16*jp*m*z 3*z 7 + 32*jp*p*z 10^2
      + 64*jp*p*z 10*z 6 + 16*jp*p*z 3*z 7 + 33*jp*p*z 6^2 + 32*jp*z 10^2 + 64*jp*z 10*z 6 - 8*jp*z 3^2 +
      4*jp*z 3*z 7 - 34*jp*z 4*z 6 + 33*jp*z 6^2 - 32*z 10^2 - 64*z 10*z 6 - 32*z 6^2)/4) * h0 +
    ((-2*a^2*im*p*z 6^2 + 24*a^2*jm*z 2^2 - 2*a^2*jp*m*p*z 4^2 + 30*a^2*jp*m*z 4^2 + 30*a^2*jp*p*z 4^2 +
      22*a^2*jp*z 4^2 - 6*a^2*m*z 4^2 + 4*a^2*p*z 2*z 6 - 2*a^2*p*z 6^2 + 48*a^2*z 2*z 4 - 6*a^2*z 4^2 +
      32*a*jm*m*z 2*z 3 + 32*a*jm*z 2*z 3 + 4*a*jp*z 3*z 4 - im*z 6^2 + 32*jm*m*z 10*z 2 + 32*jm*m*z 2*z 6
      + 32*jm*z 10*z 2 + 32*jm*z 2*z 6 + 4*jp*z 10*z 4 + 4*jp*z 4*z 6 + 2*z 2*z 6 - z 6^2)/4) * h1 +
    (-8*a^2*im*z 3^2 + 4*a^2*im*z 4*z 6 + 4*a^2*m*z 4^2 - 8*a^2*z 3^2 + 4*a^2*z 4^2 + 4*a^2*z 4*z 6 +
      a*im*ip*z 2*z 3 - 8*a*im*z 10*z 3 + 4*a*im*z 11*z 6 - 4*a*im*z 3*z 6 - 4*a*m*z 11*z 4 - 4*a*m*z 4*z
      7 - 8*a*z 10*z 3 - 4*a*z 11*z 4 + 4*a*z 11*z 6 + 8*a*z 2*z 3 - 4*a*z 3*z 6 - 4*a*z 4*z 7 + im*ip*z
      10*z 2 + im*ip*z 2*z 6 + 8*z 10*z 2 + 8*z 2*z 6) * h2 +
    ((2*a^2*im*p*z 6^2 + 48*a^2*im*z 3^2 - 20*a^2*im*z 4*z 6 - 10*a^2*m*z 4^2 + 2*a^2*p*z 6^2 + 48*a^2*z
      3^2 - 10*a^2*z 4^2 - 20*a^2*z 4*z 6 - 4*a*im*ip*z 3*z 4 + 80*a*im*z 10*z 3 - 20*a*im*z 11*z 6 +
      52*a*im*z 3*z 6 + 12*a*im*z 6*z 7 - 4*a*ip*z 3*z 4 + 16*a*m*z 11*z 4 + 16*a*m*z 4*z 7 + 80*a*z 10*z
      3 + 16*a*z 11*z 4 - 20*a*z 11*z 6 + 52*a*z 3*z 6 + 16*a*z 4*z 7 + 12*a*z 6*z 7 - 4*im*ip*z 10*z 4 -
      4*im*ip*z 4*z 6 + 32*im*z 10^2 + 64*im*z 10*z 6 + 33*im*z 6^2 + 3*ip*m*z 4^2 - 4*ip*z 10*z 4 +
      3*ip*z 4^2 - 4*ip*z 4*z 6 - 8*m*z 11*z 7 + 32*z 10^2 + 64*z 10*z 6 - 8*z 11*z 7 + 33*z 6^2)/4) * h3

def t0_8 (m _p a : ℂ) (z : V) : ℂ :=
  2*a^2*z 4^2*(m + 1) + 4*a^2*z 4*z 6*(m + 1)/m - 2*a*z 11*z 4*(m + 1) - 2*a*z 3*z 4*(m + 1) - 4*a*z
    4*z 7*(m + 1) + 4*a*z 10*z 7*(m + 1)/m - 2*a*z 11*z 6*(m + 1)/m - 3*a*z 3*z 6*(m + 1)/m + a*z 6*z
    7*(m + 1)/m - 2*z 11*z 3*(m + 1) - 2*z 11*z 7*(m + 1) - 2*z 7^2*(m + 1) - 8*z 10*z 6*(m + 1)/m - 2*z
    15*z 6*(m + 1)/m + 2*z 3*z 7*(2*a^2 - m)*(m + 1)/m

theorem read_t0_8 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 8) = t0_8 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 8]
  simp only [polar,read_f8 d a z e,read_f8 d a _ hw,read_f8 d a _ (e.add hw),
    force_8 d a,f8,Pi.add_apply,t0_8]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (13 : Fin 17) : P) = qx 4 by rfl,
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
    (-2*(2*a^2*im*jm*m^2*z 3^2 - a^2*im*jm*m^2*z 4*z 6 + 4*a^2*im*jm*m*z 3^2 - 2*a^2*im*jm*m*z 4*z 6 +
      2*a^2*im*jm*z 3^2 - a^2*im*jm*z 4*z 6 - a^2*jm*m^2*z 4^2 + 2*a^2*jm*m*z 3^2 - 2*a^2*jm*m*z 4^2 -
      a^2*jm*m*z 4*z 6 + 2*a^2*jm*z 3^2 - a^2*jm*z 4^2 - a^2*jm*z 4*z 6 - 2*a^2*z 3^2 + a^2*z 4*z 6 +
      2*a*im*jm*m^2*z 10*z 3 - a*im*jm*m^2*z 11*z 6 + a*im*jm*m^2*z 3*z 6 + 4*a*im*jm*m*z 10*z 3 -
      2*a*im*jm*m*z 11*z 6 + 2*a*im*jm*m*z 3*z 6 + 2*a*im*jm*z 10*z 3 - a*im*jm*z 11*z 6 + a*im*jm*z 3*z 6
      + a*jm*m^2*z 11*z 4 + a*jm*m^2*z 4*z 7 + 2*a*jm*m*z 10*z 3 + 2*a*jm*m*z 11*z 4 - a*jm*m*z 11*z 6 +
      a*jm*m*z 3*z 6 + 2*a*jm*m*z 4*z 7 + 2*a*jm*z 10*z 3 + a*jm*z 11*z 4 - a*jm*z 11*z 6 + a*jm*z 3*z 6 +
      a*jm*z 4*z 7 - 2*a*z 10*z 3 + a*z 11*z 6 - a*z 3*z 6 - m*z 3*z 7 - z 3*z 7)) * h0 +
    (-2*a*(2*a*im*z 3^2 - a*im*z 4*z 6 - a*m*z 4^2 + 2*a*z 3^2 - a*z 4^2 - a*z 4*z 6 + 2*im*z 10*z 3 -
      im*z 11*z 6 + im*z 3*z 6 + m*z 11*z 4 + m*z 4*z 7 + 2*z 10*z 3 + z 11*z 4 - z 11*z 6 + z 3*z 6 + z
      4*z 7)) * h2

def t1_1 (m p a : ℂ) (z : V) : ℂ :=
  10*a^2*z 1^2 - 4*a*p*z 10*z 3/(p + 1) + 8*a*p*z 10*z 7/(p + 1) + 5*a*p*z 11*z 6/(p + 1) + 16*a*p*z
    6*z 7/(p + 1) + 27*a*z 0*z 1 + 13*a*z 1*z 9 - 3*a*z 11*z 2 - a*z 11*z 4*(20*m*p + 11*m + 11*p +
    11)/(p + 1) + 6*a*z 2*z 3 + 7*a*z 2*z 7 - 6*a*z 3*z 4/(p + 1) - 3*a*z 4*z 7*(8*m*p + 4*m + 4*p +
    3)/(p + 1) - a*z 3*z 6*(4*m*p - 3)/(m*(p + 1)) + 2*p*z 10^2/(p + 1) - p*z 15*z 6/(p + 1) + 10*z 0^2
    + 13*z 0*z 9 + 15*z 10*z 2 + z 10*z 4*(m + p - 2)/(p + 1) - 2*z 11^2*(5*m*p + 4*m + 4*p + 4)/(p + 1)
    - 3*z 11*z 3/(p + 1) - z 11*z 7*(24*m*p + 20*m + 20*p + 17)/(p + 1) - 4*z 15*z 2 - z 15*z 4*(m + p +
    1)/(p + 1) + 21*z 2*z 6/2 - z 3^2*(2*a^2*p + 3)/(p + 1) + z 3*z 7*(a^2*p - 5)/(p + 1) + z 4*z
    6*(31*a^2*p - 10)/(2*(p + 1)) + 2*z 7^2*(2*a^2*p - 7*m*p - 6*m - 6*p - 6)/(p + 1) - 3*z 9^2 + 3*z
    2^2*(a^2*p - 7*m*p - 1)/(4*p*(m + 1)) + 3*z 2*z 4*(3*a^2*p - 1)/(2*p) - z 4^2*(40*a^2*m*p^2 -
    15*a^2*m*p - 15*a^2*p^2 - 15*a^2*p - m*p + 3*m + 3*p + 3)/(4*p*(p + 1)) - z 10*z 6*(m*p + 6*m + 6*p
    + 3)/(m*(p + 1)) - z 6^2*(15*a^2*p + 5*m*p + 13*m + 13*p - 3)/(4*m*(p + 1))

theorem read_t1_1 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 1) = t1_1 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 1 z) := e.keep d.spec 1 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 1]
  simp only [polar,read_f1 d a z e,read_f1 d a _ hw,read_f1 d a _ (e.add hw),
    forceLin,f1,Pi.add_apply,t1_1]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed9 d a z e,
    speed10 d a z e,
    show (X (9 : Fin 17) : P) = qx 0 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f0 d a z e,f0,read_f8 d a z e,f8,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp [move1 d a z e,variation1,rate]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  linear_combination
    (z 6*(3*a^2*jp*p*z 4 + 3*a*jp*p*z 11 + 7*a*jp*p*z 3 + 3*a*jp*p*z 7 + 3*a*jp*z 3 - 3*a*z 3 + jp*p*z
      10 - 2*jp*p*z 6 + 6*jp*z 10 - 6*z 10)) * h0 +
    (-(3*a^2*jm*z 2^2 - 40*a^2*jp*m*p*z 4^2 + 15*a^2*jp*m*z 4^2 + 15*a^2*jp*p*z 4^2 + 15*a^2*jp*z 4^2 +
      18*a^2*z 2*z 4 + 3*jm*m*z 2^2 + jp*m*z 4^2)/4) * h1 +
    (-3*a*z 2*(a*z 4 + z 11 + z 7)) * h2 +
    (5*a^2*m*z 4^2 + 5*a^2*z 4^2 + 3*a*im*z 3*z 6 + 13*a*m*z 11*z 4 + 6*a*m*z 3*z 4 + 17*a*m*z 4*z 7 +
      13*a*z 11*z 4 + 6*a*z 3*z 4 + 3*a*z 3*z 6 + 17*a*z 4*z 7 + 6*im*z 10*z 6 + 8*m*z 11^2 + 6*m*z 11*z 3
      + 20*m*z 11*z 7 + 6*m*z 3*z 7 + 12*m*z 7^2 + 6*z 10*z 6 + 8*z 11^2 + 6*z 11*z 3 + 20*z 11*z 7 + 6*z
      3*z 7 + 12*z 7^2) * h3

end
end Ericksen.AppendixJ.Pencil
