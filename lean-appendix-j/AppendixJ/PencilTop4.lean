import AppendixJ.PencilForce1
import AppendixJ.PencilForce5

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

def t0_3 (m _p a : ℂ) (z : V) : ℂ :=
  6*a^2*z 1*z 4 + 14*a*z 0*z 4 - 14*a*z 1*z 11 - 21*a*z 1*z 3 - a*z 1*z 7 - 2*a*z 4*z 9 - 4*a*z 0*z
    10/m - 4*a*z 0*z 6/m - 14*z 0*z 11 + z 0*z 7 - 12*z 1*z 10 - 2*z 1*z 15 - 4*z 11*z 9 - 9*z 3*z 9 +
    3*z 7*z 9 - 3*z 0*z 3*(2*a^2 + 5*m)/m - 2*z 1*z 6*(a^2 - 6*m)/m

theorem read_t0_3 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 3) = t0_3 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 3]
  simp only [polar,read_f3 d a z e,read_f3 d a _ hw,read_f3 d a _ (e.add hw),
    forceLin,f3,Pi.add_apply,t0_3]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f2 d a z e,f2,read_f4 d a z e,f4,read_f9 d a z e,f9,read_f14 d a z e,f14,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try unfold shift
  try rw [last_lin d.spec (Normal.forcing d.spec a) z 0 (by decide)]
  try simp [turn,rate,bracketLin,gradientLin,terminalLin,weight_value,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (4*a^2*idd*jm*m*z 0*z 3 + 4*a^2*idd*jm*z 0*z 3 - 2*a^2*idd*p*z 0*z 3 - 2*a^2*idd*p*z 1*z 6 -
      6*a^2*idd*z 0*z 3 - 2*a^2*idd*z 1*z 6 - 8*a^2*im*jm*m^2*z 0*z 3 - 4*a^2*im*jm*m^2*z 0*z 7 -
      4*a^2*im*jm*m^2*z 1*z 6 - 16*a^2*im*jm*m*z 0*z 3 - 8*a^2*im*jm*m*z 0*z 7 - 8*a^2*im*jm*m*z 1*z 6 -
      8*a^2*im*jm*z 0*z 3 - 4*a^2*im*jm*z 0*z 7 - 4*a^2*im*jm*z 1*z 6 + 4*a*idd*jm*m*z 0*z 10 +
      4*a*idd*jm*m*z 0*z 6 + 4*a*idd*jm*z 0*z 10 + 4*a*idd*jm*z 0*z 6 - 4*a*idd*z 0*z 10 - 4*a*idd*z 0*z 6
      - 8*a*im*jm*m^2*z 0*z 10 - 4*a*im*jm*m^2*z 0*z 6 - 2*a*im*jm*m^2*z 6*z 9 - 16*a*im*jm*m*z 0*z 10 -
      8*a*im*jm*m*z 0*z 6 - 4*a*im*jm*m*z 6*z 9 - 8*a*im*jm*z 0*z 10 - 4*a*im*jm*z 0*z 6 - 2*a*im*jm*z 6*z
      9 - 8*a*jm*m^2*z 1*z 11 - 4*a*jm*m^2*z 1*z 3 - 8*a*jm*m^2*z 1*z 7 + 2*a*jm*m^2*z 4*z 9 - 16*a*jm*m*z
      1*z 11 - 8*a*jm*m*z 1*z 3 - 16*a*jm*m*z 1*z 7 + 4*a*jm*m*z 4*z 9 - 8*a*jm*z 1*z 11 - 4*a*jm*z 1*z 3
      - 8*a*jm*z 1*z 7 + 2*a*jm*z 4*z 9 + 15*z 0*z 3 - 12*z 1*z 6) * h0 +
    (-2*a*(2*a*idd*im*p*z 0*z 3 - a*idd*p*z 0*z 3 - a*idd*p*z 1*z 6 - 3*a*idd*z 0*z 3 - a*idd*z 1*z 6 +
      4*a*im*z 0*z 3 + 2*a*im*z 0*z 7 + 2*a*im*z 1*z 6 + 2*idd*im*p*z 0*z 10 + 2*idd*im*p*z 0*z 6 -
      2*idd*z 0*z 10 - 2*idd*z 0*z 6 + 4*im*z 0*z 10 + 2*im*z 0*z 6 + im*z 6*z 9 + 4*z 1*z 11 + 2*z 1*z 3
      + 4*z 1*z 7 - z 4*z 9)) * h2 +
    (-2*a*im*(3*a*z 0*z 3 + a*z 1*z 6 + 2*z 0*z 10 + 2*z 0*z 6)) * h4

def t0_7 (m _p a : ℂ) (z : V) : ℂ :=
  -6*a^2*z 1*z 4 - 14*a*z 0*z 4 + 14*a*z 1*z 11 + 21*a*z 1*z 3 + a*z 1*z 7 + 2*a*z 4*z 9 + 4*a*z 0*z
    10/m + 4*a*z 0*z 6/m + 14*z 0*z 11 - z 0*z 7 + 12*z 1*z 10 + 2*z 1*z 15 + 4*z 11*z 9 + 9*z 3*z 9 -
    3*z 7*z 9 + 3*z 0*z 3*(2*a^2 + 5*m)/m + 2*z 1*z 6*(a^2 - 6*m)/m

theorem read_t0_7 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 7) = t0_7 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 7]
  simp only [polar,read_f7 d a z e,read_f7 d a _ hw,read_f7 d a _ (e.add hw),
    forceLin,f7,Pi.add_apply,t0_7]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f2 d a z e,f2,read_f4 d a z e,f4,read_f9 d a z e,f9,read_f17 d a z e,f17,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try unfold shift
  try rw [last_lin d.spec (Normal.forcing d.spec a) z 0 (by decide)]
  try simp [turn,rate,bracketLin,gradientLin,terminalLin,weight_value,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-4*a^2*idd*jm*m*z 0*z 3 - 4*a^2*idd*jm*z 0*z 3 + 2*a^2*idd*p*z 0*z 3 + 2*a^2*idd*p*z 1*z 6 +
      6*a^2*idd*z 0*z 3 + 2*a^2*idd*z 1*z 6 + 8*a^2*im*jm*m^2*z 0*z 3 + 4*a^2*im*jm*m^2*z 0*z 7 +
      4*a^2*im*jm*m^2*z 1*z 6 + 16*a^2*im*jm*m*z 0*z 3 + 8*a^2*im*jm*m*z 0*z 7 + 8*a^2*im*jm*m*z 1*z 6 +
      8*a^2*im*jm*z 0*z 3 + 4*a^2*im*jm*z 0*z 7 + 4*a^2*im*jm*z 1*z 6 - 4*a*idd*jm*m*z 0*z 10 -
      4*a*idd*jm*m*z 0*z 6 - 4*a*idd*jm*z 0*z 10 - 4*a*idd*jm*z 0*z 6 + 4*a*idd*z 0*z 10 + 4*a*idd*z 0*z 6
      + 8*a*im*jm*m^2*z 0*z 10 + 4*a*im*jm*m^2*z 0*z 6 + 2*a*im*jm*m^2*z 6*z 9 + 16*a*im*jm*m*z 0*z 10 +
      8*a*im*jm*m*z 0*z 6 + 4*a*im*jm*m*z 6*z 9 + 8*a*im*jm*z 0*z 10 + 4*a*im*jm*z 0*z 6 + 2*a*im*jm*z 6*z
      9 + 8*a*jm*m^2*z 1*z 11 + 4*a*jm*m^2*z 1*z 3 + 8*a*jm*m^2*z 1*z 7 - 2*a*jm*m^2*z 4*z 9 + 16*a*jm*m*z
      1*z 11 + 8*a*jm*m*z 1*z 3 + 16*a*jm*m*z 1*z 7 - 4*a*jm*m*z 4*z 9 + 8*a*jm*z 1*z 11 + 4*a*jm*z 1*z 3
      + 8*a*jm*z 1*z 7 - 2*a*jm*z 4*z 9 - 15*z 0*z 3 + 12*z 1*z 6) * h0 +
    (2*a*(2*a*idd*im*p*z 0*z 3 - a*idd*p*z 0*z 3 - a*idd*p*z 1*z 6 - 3*a*idd*z 0*z 3 - a*idd*z 1*z 6 +
      4*a*im*z 0*z 3 + 2*a*im*z 0*z 7 + 2*a*im*z 1*z 6 + 2*idd*im*p*z 0*z 10 + 2*idd*im*p*z 0*z 6 -
      2*idd*z 0*z 10 - 2*idd*z 0*z 6 + 4*im*z 0*z 10 + 2*im*z 0*z 6 + im*z 6*z 9 + 4*z 1*z 11 + 2*z 1*z 3
      + 4*z 1*z 7 - z 4*z 9)) * h2 +
    (2*a*im*(3*a*z 0*z 3 + a*z 1*z 6 + 2*z 0*z 10 + 2*z 0*z 6)) * h4

def t1_14 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_t1_14 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 14) = t1_14 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 1 z) := e.keep d.spec 1 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 14]
  simp only [polar,read_f14 d a z e,read_f14 d a _ hw,read_f14 d a _ (e.add hw),
    forceLin,f14,Pi.add_apply,t1_14]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (14 : Fin 17) : P) = qx 5 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f26 d a z e,f26,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]

def t0_17 (_m _p _a : ℂ) (_z : V) : ℂ :=
  0

theorem read_t0_17 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 17) = t0_17 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [as_derivative,radial_second a z (along f _) (grade_r _ _),shift_eq d.spec,f _ 17]
  simp only [polar,read_f17 d a z e,read_f17 d a _ hw,read_f17 d a _ (e.add hw),
    forceLin,f17,Pi.add_apply,t0_17]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [show (X (12 : Fin 17) : P) = qx 3 by rfl,
    dir_b,dir_q,quad_y]
  simp [second,restore,neg,show ∀ j, quad a z (tx j) = 0 from fun _ => quad_X _ _ _,
    labelPart,labelIndex,finProdFinEquiv,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    read_f14 d a z e,f14,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]

end
end Ericksen.AppendixJ.Pencil
