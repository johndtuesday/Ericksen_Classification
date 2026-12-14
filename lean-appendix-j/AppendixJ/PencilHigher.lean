import AppendixJ.PencilFactors
import AppendixJ.PencilMotion
import AppendixJ.PencilSpeed
import AppendixJ.PencilCorrection
import AppendixJ.PencilForms
import AppendixJ.PencilRead0
import AppendixJ.PencilRead3
import AppendixJ.PencilRead4
import AppendixJ.PencilLinear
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

theorem read_n178 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (spatial (metric s u) 0 (condition s u 33)) = n178 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  rw [radial_second a z (along f 0) (grade40 s u),shift_eq d.spec]
  simp only [polar,read_n40 d a z e,read_n40 d a _ hw,read_n40 d a _ (e.add hw),
    read_v40 d a,v40,n40,Pi.add_apply,n178]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed5 d a z e,
    speed8 d a z e,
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
    ((4*a^3*ip*jm*m*p^2*z 2*z 3 + 4*a^3*ip*jm*p^2*z 2*z 3 + 44*a^3*ip*jm*p*z 2*z 3 - 92*a^3*ip*jp*p^2*z
      3*z 4 - 60*a^3*ip*jp*p*z 3*z 4 + 44*a^3*ip*p*z 3*z 4 - 44*a^3*jm*z 2*z 3 + 48*a^3*jp*p*z 3*z 4 +
      8*a^3*jp*p*z 4*z 7 + 16*a^3*jp*z 3*z 4 - 16*a^2*im*jm*m^2*z 3^2 + 8*a^2*im*jm*m^2*z 4*z 6 -
      32*a^2*im*jm*m*z 3^2 + 16*a^2*im*jm*m*z 4*z 6 - 16*a^2*im*jm*z 3^2 + 8*a^2*im*jm*z 4*z 6 +
      4*a^2*ip*jm*m*p^2*z 10*z 2 + 4*a^2*ip*jm*m*p^2*z 2*z 6 + 4*a^2*ip*jm*p^2*z 10*z 2 +
      4*a^2*ip*jm*p^2*z 2*z 6 + 44*a^2*ip*jm*p*z 10*z 2 + 44*a^2*ip*jm*p*z 2*z 6 - 92*a^2*ip*jp*p^2*z 10*z
      4 - 92*a^2*ip*jp*p^2*z 4*z 6 - 60*a^2*ip*jp*p*z 10*z 4 - 60*a^2*ip*jp*p*z 4*z 6 - 3*a^2*ip*p^2*z 6^2
      + 44*a^2*ip*p*z 10*z 4 + 44*a^2*ip*p*z 4*z 6 + 8*a^2*jm*m^2*z 4^2 - 16*a^2*jm*m*z 3^2 +
      16*a^2*jm*m*z 4^2 + 8*a^2*jm*m*z 4*z 6 - 44*a^2*jm*z 10*z 2 - 44*a^2*jm*z 2*z 6 - 16*a^2*jm*z 3^2 +
      8*a^2*jm*z 4^2 + 8*a^2*jm*z 4*z 6 + 4*a^2*jp*p^2*z 10*z 6 + 7*a^2*jp*p^2*z 6^2 + 48*a^2*jp*p*z 10*z
      4 + 4*a^2*jp*p*z 10*z 6 - 148*a^2*jp*p*z 11*z 3 + 8*a^2*jp*p*z 11*z 7 + 48*a^2*jp*p*z 3^2 -
      24*a^2*jp*p*z 3*z 7 + 64*a^2*jp*p*z 4*z 6 + 7*a^2*jp*p*z 6^2 + 16*a^2*jp*z 10*z 4 - 148*a^2*jp*z
      11*z 3 + 48*a^2*jp*z 3^2 - 32*a^2*jp*z 3*z 7 + 8*a^2*jp*z 4*z 6 - 4*a^2*p*z 10*z 6 - 4*a^2*p*z 6^2 +
      148*a^2*z 11*z 3 - 32*a^2*z 3^2 + 32*a^2*z 3*z 7 - 16*a*im*jm*m^2*z 10*z 3 + 8*a*im*jm*m^2*z 11*z 6
      - 8*a*im*jm*m^2*z 3*z 6 - 32*a*im*jm*m*z 10*z 3 + 16*a*im*jm*m*z 11*z 6 - 16*a*im*jm*m*z 3*z 6 -
      16*a*im*jm*z 10*z 3 + 8*a*im*jm*z 11*z 6 - 8*a*im*jm*z 3*z 6 + 44*a*ip*jm*m*p*z 2*z 3 +
      44*a*ip*jm*p*z 2*z 3 - 4*a*ip*jp*p*z 3*z 4 - 4*a*ip*jp*z 3*z 4 + 4*a*ip*z 3*z 4 - 8*a*jm*m^2*z 11*z
      4 - 8*a*jm*m^2*z 4*z 7 - 16*a*jm*m*z 10*z 3 - 16*a*jm*m*z 11*z 4 + 8*a*jm*m*z 11*z 6 - 8*a*jm*m*z
      3*z 6 - 16*a*jm*m*z 4*z 7 - 16*a*jm*z 10*z 3 - 8*a*jm*z 11*z 4 + 8*a*jm*z 11*z 6 - 8*a*jm*z 3*z 6 -
      8*a*jm*z 4*z 7 - 12*a*jp*m*p*z 3*z 4 + 4*a*jp*m*p*z 4*z 7 - 12*a*jp*m*z 3*z 4 + 4*a*jp*m*z 4*z 7 -
      148*a*jp*p*z 10*z 11 + 124*a*jp*p*z 10*z 3 - 32*a*jp*p*z 10*z 7 - 156*a*jp*p*z 11*z 6 - 36*a*jp*p*z
      15*z 3 - 12*a*jp*p*z 3*z 4 + 72*a*jp*p*z 3*z 6 + 4*a*jp*p*z 4*z 7 - 32*a*jp*p*z 6*z 7 - 148*a*jp*z
      10*z 11 + 124*a*jp*z 10*z 3 - 32*a*jp*z 10*z 7 - 156*a*jp*z 11*z 6 - 36*a*jp*z 15*z 3 + 12*a*jp*z
      3*z 4 + 72*a*jp*z 3*z 6 + 12*a*jp*z 4*z 7 - 32*a*jp*z 6*z 7 + 148*a*z 10*z 11 - 108*a*z 10*z 3 +
      32*a*z 10*z 7 + 148*a*z 11*z 6 + 36*a*z 15*z 3 - 64*a*z 3*z 6 + 32*a*z 6*z 7 + 44*ip*jm*m*p*z 10*z 2
      + 44*ip*jm*m*p*z 2*z 6 + 44*ip*jm*p*z 10*z 2 + 44*ip*jm*p*z 2*z 6 - 4*ip*jp*p*z 10*z 4 - 4*ip*jp*p*z
      4*z 6 - 4*ip*jp*z 10*z 4 - 4*ip*jp*z 4*z 6 - ip*p*z 6^2 + 4*ip*z 10*z 4 + 4*ip*z 4*z 6 - 12*jp*m*p*z
      11*z 3 - 100*jp*m*p*z 11*z 7 - 4*jp*m*p*z 3^2 + 4*jp*m*p*z 3*z 7 + 8*jp*m*z 10*z 4 - 12*jp*m*z 11*z
      3 - 84*jp*m*z 11*z 7 - 4*jp*m*z 3^2 + 4*jp*m*z 3*z 7 + 76*jp*p*z 10^2 - 36*jp*p*z 10*z 15 + 8*jp*p*z
      10*z 4 + 120*jp*p*z 10*z 6 - 12*jp*p*z 11*z 3 - 84*jp*p*z 11*z 7 - 36*jp*p*z 15*z 6 - 4*jp*p*z 3^2 +
      4*jp*p*z 3*z 7 + 45*jp*p*z 6^2 + 76*jp*z 10^2 - 36*jp*z 10*z 15 + 20*jp*z 10*z 4 + 120*jp*z 10*z 6 -
      12*jp*z 11*z 3 - 60*jp*z 11*z 7 - 36*jp*z 15*z 6 - 4*jp*z 3^2 + 12*jp*z 3*z 7 + 24*jp*z 4*z 6 +
      45*jp*z 6^2 - 76*z 10^2 + 36*z 10*z 15 - 120*z 10*z 6 + 36*z 15*z 6 - 44*z 6^2)/2) * h0 +
    ((44*a^3*im*jm*z 2*z 3 - 60*a^3*im*jp*p*z 3*z 4 - 44*a^3*im*jp*z 3*z 4 - 44*a^3*im*z 2*z 3 +
      44*a^3*im*z 3*z 4 + 4*a^3*jm*m*p*z 2*z 3 + 4*a^3*jm*p*z 2*z 3 + 44*a^3*jm*z 2*z 3 - 92*a^3*jp*p*z
      3*z 4 - 60*a^3*jp*z 3*z 4 + 44*a^3*z 3*z 4 + 44*a^2*im*jm*z 10*z 2 + 44*a^2*im*jm*z 2*z 6 -
      60*a^2*im*jp*p*z 10*z 4 - 60*a^2*im*jp*p*z 4*z 6 - 44*a^2*im*jp*z 10*z 4 - 44*a^2*im*jp*z 4*z 6 -
      3*a^2*im*p*z 6^2 - 44*a^2*im*z 10*z 2 + 44*a^2*im*z 10*z 4 - 44*a^2*im*z 2*z 6 + 44*a^2*im*z 4*z 6 +
      4*a^2*jm*m*p*z 10*z 2 + 4*a^2*jm*m*p*z 2*z 6 + 4*a^2*jm*p*z 10*z 2 + 4*a^2*jm*p*z 2*z 6 +
      44*a^2*jm*z 10*z 2 + 44*a^2*jm*z 2*z 6 + 105*a^2*jp*m*p*z 4^2 + 81*a^2*jp*m*z 4^2 - 92*a^2*jp*p*z
      10*z 4 + 81*a^2*jp*p*z 4^2 - 92*a^2*jp*p*z 4*z 6 - 60*a^2*jp*z 10*z 4 + 65*a^2*jp*z 4^2 -
      60*a^2*jp*z 4*z 6 - 9*a^2*m*z 4^2 + 6*a^2*p*z 2*z 6 - 3*a^2*p*z 6^2 + 44*a^2*z 10*z 4 + 32*a^2*z 2*z
      4 - 9*a^2*z 4^2 + 44*a^2*z 4*z 6 + 44*a*jm*m*z 2*z 3 + 44*a*jm*z 2*z 3 - im*z 6^2 + 44*jm*m*z 10*z 2
      + 44*jm*m*z 2*z 6 + 44*jm*z 10*z 2 + 44*jm*z 2*z 6 + 2*z 2*z 6 - z 6^2)/2) * h1 +
    (2*(11*a^3*im*z 2*z 3 + a^3*p*z 2*z 3 + 11*a^2*im*z 10*z 2 + 11*a^2*im*z 2*z 6 - 4*a^2*im*z 3^2 +
      2*a^2*im*z 4*z 6 + 2*a^2*m*z 4^2 + a^2*p*z 10*z 2 + a^2*p*z 2*z 6 - 4*a^2*z 3^2 + 2*a^2*z 4^2 +
      2*a^2*z 4*z 6 + a*im*ip*z 2*z 3 - 4*a*im*z 10*z 3 + 2*a*im*z 11*z 6 - 2*a*im*z 3*z 6 - 2*a*m*z 11*z
      4 - 2*a*m*z 4*z 7 - 4*a*z 10*z 3 - 2*a*z 11*z 4 + 2*a*z 11*z 6 + 11*a*z 2*z 3 - 2*a*z 3*z 6 - 2*a*z
      4*z 7 + im*ip*z 10*z 2 + im*ip*z 2*z 6 + 11*z 10*z 2 + 11*z 2*z 6)) * h2 +
    ((-44*a^3*im*z 3*z 4 - 44*a^3*z 3*z 4 + 4*a^2*im*p*z 10*z 6 + 7*a^2*im*p*z 6^2 - 44*a^2*im*z 10*z 4
      - 148*a^2*im*z 11*z 3 + 48*a^2*im*z 3^2 - 32*a^2*im*z 3*z 7 - 52*a^2*im*z 4*z 6 + a^2*m*z 4^2 +
      4*a^2*p*z 10*z 6 + 7*a^2*p*z 6^2 - 44*a^2*z 10*z 4 - 148*a^2*z 11*z 3 + 48*a^2*z 3^2 - 32*a^2*z 3*z
      7 + a^2*z 4^2 - 52*a^2*z 4*z 6 - 4*a*im*ip*z 3*z 4 - 148*a*im*z 10*z 11 + 124*a*im*z 10*z 3 -
      32*a*im*z 10*z 7 - 156*a*im*z 11*z 6 - 36*a*im*z 15*z 3 + 72*a*im*z 3*z 6 - 32*a*im*z 6*z 7 -
      4*a*ip*z 3*z 4 + 4*a*m*z 11*z 4 + 4*a*m*z 3*z 4 + 8*a*m*z 4*z 7 - 148*a*z 10*z 11 + 124*a*z 10*z 3 -
      32*a*z 10*z 7 + 4*a*z 11*z 4 - 156*a*z 11*z 6 - 36*a*z 15*z 3 + 4*a*z 3*z 4 + 72*a*z 3*z 6 + 8*a*z
      4*z 7 - 32*a*z 6*z 7 - 4*im*ip*z 10*z 4 - 4*im*ip*z 4*z 6 + 76*im*z 10^2 - 36*im*z 10*z 15 +
      120*im*z 10*z 6 - 36*im*z 15*z 6 + 45*im*z 6^2 + 3*ip*m*z 4^2 - 4*ip*z 10*z 4 + 3*ip*z 4^2 - 4*ip*z
      4*z 6 - 4*m*z 11^2 - 16*m*z 11*z 3 - 4*m*z 3^2 + 76*z 10^2 - 36*z 10*z 15 + 120*z 10*z 6 - 4*z 11^2
      - 16*z 11*z 3 - 36*z 15*z 6 - 4*z 3^2 + 45*z 6^2)/2) * h3

theorem read_n55 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (defect (metric s u) 0 2 (tx 1)) = n55 m p a z := by
  have f := Normal.forcing d.spec a
  have hw : Quiet (shift s u a 0 z) := e.keep d.spec 0 (by decide)
  have hv : Quiet (shift s u a 2 z) := keep2 d e
  rw [defect,map_sub,map_sub,dir_t,dir_t,
    radial_second a z (along f 0) (grade_last _ 2 1),
    radial_second a z (along f 2) (grade_last _ 0 1),shift_eq d.spec,shift_eq d.spec]
  simp only [Fin.sum_univ_three,dir_t,map_add,quad_mul,
    labelCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,base_b,var_b,quad_b,last_base f,polar,
    read_n01 d a z e,read_n01 d a _ hv,read_n01 d a _ (e.add hv),n01,
    end11 d.spec f,end01 d.spec f,terminalLin,show spatial (metric s u) 2 (X 16) =
      lastField (metric s u) bx qx tx 2 1 from dir_t _ 2 1]
  simp [base_b,end11 d.spec f,terminalLin,cylinderPoint,cylinderPolynomials,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  simp only [polar,read_n21 d a z e,read_n21 d a _ hw,read_n21 d a _ (e.add hw),
    read_v21 d a,v21,n21,Pi.add_apply,n55]
  have neg : labelRatio (metric s u) = -((m+1)/m) := by
    rw [← d.eh,← scale_eq,neg_neg]
  simp only [speed5 d a z e,
    speed8 d a z e,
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
  linear_combination
    (-jm*(a^3*ip*m*p^3*z 6^2 + 16*a^3*ip*m*p^2*z 3^2 + 8*a^3*ip*m*p^2*z 3*z 7 - 4*a^3*ip*m*p^2*z 4*z 6 +
      a^3*ip*m*p^2*z 6^2 + 16*a^3*ip*m*p*z 3^2 + 8*a^3*ip*m*p*z 3*z 7 - 4*a^3*ip*m*p*z 4*z 6 +
      a^3*ip*p^3*z 6^2 + 16*a^3*ip*p^2*z 3^2 + 8*a^3*ip*p^2*z 3*z 7 - 4*a^3*ip*p^2*z 4*z 6 + a^3*ip*p^2*z
      6^2 + 16*a^3*ip*p*z 3^2 - 32*a^3*ip*p*z 3*z 7 - 4*a^3*ip*p*z 4*z 6 + 56*a^3*z 3^2 +
      16*a^2*ip*m*p^2*z 10*z 3 + 8*a^2*ip*m*p^2*z 10*z 7 - 4*a^2*ip*m*p^2*z 11*z 6 + 16*a^2*ip*m*p^2*z 3*z
      6 + 8*a^2*ip*m*p^2*z 6*z 7 + 16*a^2*ip*m*p*z 10*z 3 + 8*a^2*ip*m*p*z 10*z 7 - 4*a^2*ip*m*p*z 11*z 6
      + 16*a^2*ip*m*p*z 3*z 6 + 8*a^2*ip*m*p*z 6*z 7 + 16*a^2*ip*p^2*z 10*z 3 + 8*a^2*ip*p^2*z 10*z 7 -
      4*a^2*ip*p^2*z 11*z 6 + 16*a^2*ip*p^2*z 3*z 6 + 8*a^2*ip*p^2*z 6*z 7 + 16*a^2*ip*p*z 10*z 3 -
      32*a^2*ip*p*z 10*z 7 - 4*a^2*ip*p*z 11*z 6 + 16*a^2*ip*p*z 3*z 6 - 32*a^2*ip*p*z 6*z 7 + 8*a^2*m*p*z
      10*z 3 + 8*a^2*m*z 10*z 3 - 64*a^2*m*z 3*z 4 + 8*a^2*p*z 10*z 3 + 80*a^2*z 10*z 3 + 192*a^2*z 3*z 6
      - a*ip*m*p^2*z 6^2 - 24*a*ip*m*p*z 11*z 3 - 24*a*ip*m*p*z 3*z 7 - 4*a*ip*m*p*z 4*z 6 - a*ip*m*p*z
      6^2 - 4*a*ip*m*z 4*z 6 - a*ip*p^2*z 6^2 - 4*a*ip*p*z 4*z 6 - a*ip*p*z 6^2 - 4*a*ip*z 4*z 6 +
      8*a*m*p*z 10^2 + 8*a*m*p*z 10*z 6 + 8*a*m*z 10^2 - 64*a*m*z 10*z 4 + 8*a*m*z 10*z 6 - 64*a*m*z 4*z 6
      + 8*a*p*z 10^2 + 8*a*p*z 10*z 6 + 24*a*z 10^2 + 160*a*z 10*z 6 + 136*a*z 6^2 - 24*ip*m*p*z 10*z 11 -
      24*ip*m*p*z 10*z 7 - 28*ip*m*p*z 11*z 6 - 8*ip*m*p*z 3*z 6 - 24*ip*m*p*z 6*z 7 - 4*ip*m*z 11*z 6 -
      8*ip*m*z 3*z 6 - 4*ip*p*z 11*z 6 - 8*ip*p*z 3*z 6 - 4*ip*z 11*z 6 - 8*ip*z 3*z 6)) * h0 +
    (jm*(2*a^3*m*p^2*z 2*z 6 - a^3*m*p^2*z 6^2 - 4*a^3*m*p*z 2*z 4 + 2*a^3*m*p*z 2*z 6 - 16*a^3*m*p*z
      3^2 - 8*a^3*m*p*z 3*z 7 + 4*a^3*m*p*z 4*z 6 - a^3*m*p*z 6^2 - 4*a^3*m*z 2*z 4 - 16*a^3*m*z 3^2 -
      8*a^3*m*z 3*z 7 - 20*a^3*m*z 4^2 + 4*a^3*m*z 4*z 6 - a^3*p^2*z 6^2 - 16*a^3*p*z 3^2 - 8*a^3*p*z 3*z
      7 + 4*a^3*p*z 4*z 6 - a^3*p*z 6^2 - 16*a^3*z 3^2 + 32*a^3*z 3*z 7 - 24*a^3*z 4*z 6 - 16*a^2*m*p*z
      10*z 3 - 8*a^2*m*p*z 10*z 7 + 8*a^2*m*p*z 11*z 2 + 4*a^2*m*p*z 11*z 6 + 4*a^2*m*p*z 2*z 3 -
      4*a^2*m*p*z 3*z 6 - 8*a^2*m*p*z 6*z 7 - 16*a^2*m*z 10*z 3 - 8*a^2*m*z 10*z 7 + 8*a^2*m*z 11*z 2 -
      48*a^2*m*z 11*z 4 + 4*a^2*m*z 11*z 6 + 4*a^2*m*z 2*z 3 + 20*a^2*m*z 3*z 4 - 4*a^2*m*z 3*z 6 +
      16*a^2*m*z 4*z 7 - 8*a^2*m*z 6*z 7 - 16*a^2*p*z 10*z 3 - 8*a^2*p*z 10*z 7 + 4*a^2*p*z 11*z 6 -
      4*a^2*p*z 3*z 6 - 8*a^2*p*z 6*z 7 - 16*a^2*z 10*z 3 + 32*a^2*z 10*z 7 - 24*a^2*z 11*z 6 + 216*a^2*z
      3*z 6 + 32*a^2*z 6*z 7 + 64*a*m^2*z 4^2 - 2*a*m*p*z 2*z 6 + a*m*p*z 6^2 + 24*a*m*z 11*z 3 - 2*a*m*z
      2*z 6 + 24*a*m*z 3*z 7 - 16*a*m*z 4*z 6 + a*m*z 6^2 + a*p*z 6^2 + a*z 6^2 + 24*m*z 10*z 11 + 24*m*z
      10*z 7 + 8*m*z 11*z 6 + 4*m*z 3*z 6 + 24*m*z 6*z 7)) * h1

end
end Ericksen.AppendixJ.Pencil
