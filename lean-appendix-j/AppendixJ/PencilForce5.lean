import AppendixJ.PencilFlow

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

def f2 (m _p a : ℂ) (z : V) : ℂ :=
  -8*a*z 0*z 3*(m + 1)/m - 4*a*z 0*z 7*(m + 1)/m - 4*a*z 1*z 6*(m + 1)/m - 8*z 1*z 11*(m + 1) - 4*z
    1*z 3*(m + 1) - 8*z 1*z 7*(m + 1) + 2*z 4*z 9*(m + 1) - 8*z 0*z 10*(m + 1)/m - 4*z 0*z 6*(m + 1)/m -
    2*z 6*z 9*(m + 1)/m

theorem read_f2 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (forceAt (metric s u) bx qx 2) = f2 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin d.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    f2,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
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
    (-2*(-2*a*idd^2*im*jm*m^3*p*z 0*z 3 + 2*a*idd^2*im*jm*m^2*p^2*z 0*z 3 - 4*a*idd^2*im*jm*m^2*p*z 0*z
      3 + 4*a*idd^2*im*jm*m*p^2*z 0*z 3 - 2*a*idd^2*im*jm*m*p*z 0*z 3 + 2*a*idd^2*im*jm*p^2*z 0*z 3 +
      2*a*idd^2*im*m^2*p^2*z 0*z 3 + 2*a*idd^2*im*m^2*p^2*z 1*z 6 + 4*a*idd^2*im*m*p^2*z 0*z 3 +
      4*a*idd^2*im*m*p^2*z 1*z 6 + 2*a*idd^2*im*p^2*z 0*z 3 + 2*a*idd^2*im*p^2*z 1*z 6 -
      2*a*idd^2*jm*m^3*p*z 1*z 4 + 2*a*idd^2*jm*m^3*z 0*z 3 - 2*a*idd^2*jm*m^2*p^2*z 0*z 3 +
      2*a*idd^2*jm*m^2*p^2*z 1*z 4 - 2*a*idd^2*jm*m^2*p^2*z 1*z 6 - 6*a*idd^2*jm*m^2*p*z 0*z 3 -
      4*a*idd^2*jm*m^2*p*z 1*z 4 - 2*a*idd^2*jm*m^2*p*z 1*z 6 + 4*a*idd^2*jm*m^2*z 0*z 3 -
      2*a*idd^2*jm*m*p^2*z 0*z 3 + 4*a*idd^2*jm*m*p^2*z 1*z 4 - 4*a*idd^2*jm*m*p^2*z 1*z 6 -
      12*a*idd^2*jm*m*p*z 0*z 3 - 2*a*idd^2*jm*m*p*z 1*z 4 - 4*a*idd^2*jm*m*p*z 1*z 6 + 2*a*idd^2*jm*m*z
      0*z 3 + 2*a*idd^2*jm*p^2*z 1*z 4 - 2*a*idd^2*jm*p^2*z 1*z 6 - 6*a*idd^2*jm*p*z 0*z 3 -
      2*a*idd^2*jm*p*z 1*z 6 - 2*a*idd^2*m^2*p*z 0*z 3 - 2*a*idd^2*m^2*p*z 1*z 6 + 2*a*idd^2*m*p^2*z 0*z 3
      + 2*a*idd^2*m*p^2*z 1*z 6 - 4*a*idd^2*m*p*z 0*z 3 - 4*a*idd^2*m*p*z 1*z 6 + 4*a*idd^2*p^2*z 0*z 3 +
      4*a*idd^2*p^2*z 1*z 6 + 2*a*idd^2*p*z 0*z 3 - a*idd*m^2*z 1*z 4 - 2*a*idd*m*p*z 1*z 4 - a*idd*m*z
      0*z 3 - a*idd*m*z 1*z 4 + 2*a*idd*p*z 0*z 7 - 2*a*idd*p*z 1*z 4 + 3*a*idd*z 0*z 3 + 2*a*idd*z 0*z 7
      + 2*a*idd*z 1*z 6 - 4*a*z 0*z 3 - 2*a*z 0*z 7 - 2*a*z 1*z 6 - 2*idd^2*im*jm*m^3*p*z 0*z 10 -
      2*idd^2*im*jm*m^3*p*z 0*z 6 + 2*idd^2*im*jm*m^2*p^2*z 0*z 10 + 2*idd^2*im*jm*m^2*p^2*z 0*z 6 -
      4*idd^2*im*jm*m^2*p*z 0*z 10 - 4*idd^2*im*jm*m^2*p*z 0*z 6 + 4*idd^2*im*jm*m*p^2*z 0*z 10 +
      4*idd^2*im*jm*m*p^2*z 0*z 6 - 2*idd^2*im*jm*m*p*z 0*z 10 - 2*idd^2*im*jm*m*p*z 0*z 6 +
      2*idd^2*im*jm*p^2*z 0*z 10 + 2*idd^2*im*jm*p^2*z 0*z 6 - 2*idd^2*jm*m^3*p*z 1*z 11 -
      2*idd^2*jm*m^3*p*z 1*z 7 + 2*idd^2*jm*m^3*z 0*z 10 + 2*idd^2*jm*m^3*z 0*z 6 + 2*idd^2*jm*m^2*p^2*z
      0*z 4 + 2*idd^2*jm*m^2*p^2*z 1*z 11 + 4*idd^2*jm*m^2*p^2*z 1*z 7 - 4*idd^2*jm*m^2*p*z 0*z 10 +
      2*idd^2*jm*m^2*p*z 0*z 4 - 4*idd^2*jm*m^2*p*z 0*z 6 - 4*idd^2*jm*m^2*p*z 1*z 11 - 2*idd^2*jm*m^2*p*z
      1*z 7 + 4*idd^2*jm*m^2*z 0*z 10 + 4*idd^2*jm*m^2*z 0*z 6 + 2*idd^2*jm*m*p^2*z 0*z 10 +
      4*idd^2*jm*m*p^2*z 0*z 4 + 2*idd^2*jm*m*p^2*z 0*z 6 + 4*idd^2*jm*m*p^2*z 1*z 11 + 8*idd^2*jm*m*p^2*z
      1*z 7 - 8*idd^2*jm*m*p*z 0*z 10 + 4*idd^2*jm*m*p*z 0*z 4 - 8*idd^2*jm*m*p*z 0*z 6 - 2*idd^2*jm*m*p*z
      1*z 11 + 2*idd^2*jm*m*p*z 1*z 7 + 2*idd^2*jm*m*z 0*z 10 + 2*idd^2*jm*m*z 0*z 6 + 2*idd^2*jm*p^2*z
      0*z 10 + 2*idd^2*jm*p^2*z 0*z 4 + 2*idd^2*jm*p^2*z 0*z 6 + 2*idd^2*jm*p^2*z 1*z 11 +
      4*idd^2*jm*p^2*z 1*z 7 - 4*idd^2*jm*p*z 0*z 10 + 2*idd^2*jm*p*z 0*z 4 - 4*idd^2*jm*p*z 0*z 6 +
      2*idd^2*jm*p*z 1*z 7 - 2*idd^2*m^2*p*z 0*z 4 - 2*idd^2*m^2*p*z 1*z 7 - 4*idd^2*m*p*z 0*z 4 -
      4*idd^2*m*p*z 1*z 7 + 2*idd^2*p*z 0*z 10 - 2*idd^2*p*z 0*z 4 + 2*idd^2*p*z 0*z 6 - 2*idd^2*p*z 1*z 7
      - idd*m^2*z 1*z 11 - idd*m^2*z 1*z 7 - 2*idd*m*p*z 0*z 4 + 2*idd*m*p*z 1*z 11 + 2*idd*m*p*z 1*z 3 -
      idd*m*p*z 4*z 9 - idd*m*z 0*z 10 - idd*m*z 0*z 6 - idd*m*z 1*z 11 - idd*m*z 1*z 7 + 2*idd*p*z 0*z 10
      - 2*idd*p*z 0*z 4 + 2*idd*p*z 1*z 11 + 2*idd*p*z 1*z 3 - idd*p*z 4*z 9 + idd*p*z 6*z 9 + 3*idd*z 0*z
      10 + idd*z 0*z 6 + idd*z 6*z 9 - 4*z 0*z 10 - 2*z 0*z 6 - z 6*z 9)) * h0 +
    (4*idd^2*(-a*im*p^2*z 0*z 3 - a*m^3*z 1*z 4 - a*m^2*p*z 0*z 3 + 2*a*m^2*p*z 1*z 4 - a*m^2*p*z 1*z 6
      - 2*a*m^2*z 0*z 3 - a*m^2*z 1*z 4 - a*m^2*z 1*z 6 + a*m*p^2*z 0*z 3 - a*m*p^2*z 1*z 4 + a*m*p^2*z
      1*z 6 + 2*a*m*p*z 0*z 3 + 2*a*m*p*z 1*z 4 - 2*a*m*z 0*z 3 - a*m*z 1*z 6 - a*p^2*z 1*z 4 + a*p^2*z
      1*z 6 + 3*a*p*z 0*z 3 + a*p*z 1*z 6 - im*p^2*z 0*z 10 - im*p^2*z 0*z 6 - m^3*z 1*z 11 - m^3*z 1*z 7
      + m^2*p*z 0*z 4 + 2*m^2*p*z 1*z 11 + 3*m^2*p*z 1*z 7 - m^2*z 0*z 10 + m^2*z 0*z 4 - m^2*z 0*z 6 -
      m^2*z 1*z 11 - m*p^2*z 0*z 4 - m*p^2*z 1*z 11 - 2*m*p^2*z 1*z 7 + 2*m*p*z 0*z 10 + 2*m*p*z 0*z 6 +
      2*m*p*z 1*z 11 + 2*m*p*z 1*z 7 - m*z 0*z 10 + m*z 0*z 4 - m*z 0*z 6 + m*z 1*z 7 - p^2*z 0*z 10 -
      p^2*z 0*z 4 - p^2*z 0*z 6 - p^2*z 1*z 11 - 2*p^2*z 1*z 7 + 2*p*z 0*z 10 - p*z 0*z 4 + 2*p*z 0*z 6 -
      p*z 1*z 7)) * h2 +
    (-2*(4*a*idd*im*p*z 0*z 3 + 2*a*idd*im*p*z 1*z 6 - 2*a*idd*m^2*z 1*z 4 + 2*a*idd*m*p*z 1*z 4 -
      4*a*idd*m*z 0*z 3 - 2*a*idd*m*z 1*z 4 - 2*a*idd*m*z 1*z 6 + 4*a*idd*p*z 0*z 3 + 2*a*idd*p*z 1*z 4 +
      2*a*idd*p*z 1*z 6 - 4*a*idd*z 0*z 3 - 2*a*idd*z 1*z 6 + 4*a*im*z 0*z 3 + 2*a*im*z 0*z 7 + 2*a*im*z
      1*z 6 + 4*a*z 0*z 3 + 2*a*z 0*z 7 + 2*a*z 1*z 6 + 2*idd*im*p*z 0*z 10 + 2*idd*im*p*z 0*z 6 -
      2*idd*m^2*z 0*z 4 - 2*idd*m^2*z 1*z 11 - 4*idd*m^2*z 1*z 7 + 2*idd*m*p*z 0*z 4 + 2*idd*m*p*z 1*z 11
      + 4*idd*m*p*z 1*z 7 - 2*idd*m*z 0*z 10 - 2*idd*m*z 0*z 4 - 2*idd*m*z 0*z 6 - 2*idd*m*z 1*z 11 -
      4*idd*m*z 1*z 7 + 2*idd*p*z 0*z 10 + 2*idd*p*z 0*z 4 + 2*idd*p*z 0*z 6 + 2*idd*p*z 1*z 11 +
      4*idd*p*z 1*z 7 - 2*idd*z 0*z 10 - 2*idd*z 0*z 6 + 4*im*z 0*z 10 + 2*im*z 0*z 6 + im*z 6*z 9 + 4*m*z
      1*z 11 + 2*m*z 1*z 3 + 4*m*z 1*z 7 - m*z 4*z 9 + 4*z 0*z 10 + 2*z 0*z 6 + 4*z 1*z 11 + 2*z 1*z 3 +
      4*z 1*z 7 - z 4*z 9 + z 6*z 9)) * h4

def f4 (m _p a : ℂ) (z : V) : ℂ :=
  8*a*z 0*z 3/m + 4*a*z 0*z 7/m + 4*a*z 1*z 6/m + 4*z 1*z 11 + 8*z 1*z 7 - 4*z 4*z 9 + 8*z 0*z 10/m +
    4*z 0*z 6/m + 2*z 6*z 9/m

theorem read_f4 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (forceAt (metric s u) bx qx 4) = f4 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin d.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    f4,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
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
    (2*idd*(-2*a*idd*jm*m^3*p*z 1*z 4 + 2*a*idd*jm*m^2*p^2*z 1*z 4 - 4*a*idd*jm*m^2*p*z 1*z 4 +
      4*a*idd*jm*m*p^2*z 1*z 4 - 2*a*idd*jm*m*p*z 1*z 4 + 2*a*idd*jm*p^2*z 1*z 4 - 3*a*jm*m*z 0*z 3 -
      3*a*jm*z 0*z 3 + a*p*z 0*z 3 + 2*a*p*z 0*z 7 + 2*a*p*z 1*z 6 + 4*a*z 0*z 3 + 2*a*z 0*z 7 + 2*a*z 1*z
      6 - 2*idd*jm*m^3*p*z 1*z 11 - 2*idd*jm*m^3*p*z 1*z 7 + 2*idd*jm*m^2*p^2*z 0*z 4 + 2*idd*jm*m^2*p^2*z
      1*z 11 + 4*idd*jm*m^2*p^2*z 1*z 7 + 2*idd*jm*m^2*p*z 0*z 4 - 4*idd*jm*m^2*p*z 1*z 11 -
      2*idd*jm*m^2*p*z 1*z 7 + 4*idd*jm*m*p^2*z 0*z 4 + 4*idd*jm*m*p^2*z 1*z 11 + 8*idd*jm*m*p^2*z 1*z 7 +
      4*idd*jm*m*p*z 0*z 4 - 2*idd*jm*m*p*z 1*z 11 + 2*idd*jm*m*p*z 1*z 7 + 2*idd*jm*p^2*z 0*z 4 +
      2*idd*jm*p^2*z 1*z 11 + 4*idd*jm*p^2*z 1*z 7 + 2*idd*jm*p*z 0*z 4 + 2*idd*jm*p*z 1*z 7 -
      2*idd*m^2*p*z 0*z 4 - 2*idd*m^2*p*z 1*z 7 - 4*idd*m*p*z 0*z 4 - 4*idd*m*p*z 1*z 7 - 2*idd*p*z 0*z 4
      - 2*idd*p*z 1*z 7 - 3*jm*m*z 0*z 10 - 3*jm*m*z 0*z 6 - 3*jm*z 0*z 10 - 3*jm*z 0*z 6 + p*z 0*z 10 -
      p*z 0*z 6 + p*z 6*z 9 + 4*z 0*z 10 + 2*z 0*z 6 + z 6*z 9)) * h0 +
    (2*idd*(2*a*idd*jm*m^3*p*z 1*z 4 + 2*a*idd*jm*m^3*z 1*z 4 - 2*a*idd*jm*m^2*p^2*z 1*z 4 +
      2*a*idd*jm*m^2*z 1*z 4 - 2*a*idd*jm*m*p^2*z 1*z 4 - 2*a*idd*jm*m*p*z 1*z 4 + 2*a*idd*m^2*z 1*z 4 -
      4*a*idd*m*p*z 1*z 4 + 2*a*idd*p^2*z 1*z 4 + 3*a*im*p*z 0*z 3 - a*p*z 0*z 3 - 2*a*p*z 0*z 7 - 2*a*p*z
      1*z 6 - 4*a*z 0*z 3 - 2*a*z 0*z 7 - 2*a*z 1*z 6 + 2*idd*jm*m^3*p*z 1*z 11 + 2*idd*jm*m^3*p*z 1*z 7 +
      2*idd*jm*m^3*z 1*z 11 + 2*idd*jm*m^3*z 1*z 7 - 2*idd*jm*m^2*p^2*z 0*z 4 - 2*idd*jm*m^2*p^2*z 1*z 11
      - 4*idd*jm*m^2*p^2*z 1*z 7 - 4*idd*jm*m^2*p*z 0*z 4 - 4*idd*jm*m^2*p*z 1*z 7 - 2*idd*jm*m^2*z 0*z 4
      + 2*idd*jm*m^2*z 1*z 11 - 2*idd*jm*m*p^2*z 0*z 4 - 2*idd*jm*m*p^2*z 1*z 11 - 4*idd*jm*m*p^2*z 1*z 7
      - 4*idd*jm*m*p*z 0*z 4 - 2*idd*jm*m*p*z 1*z 11 - 6*idd*jm*m*p*z 1*z 7 - 2*idd*jm*m*z 0*z 4 -
      2*idd*jm*m*z 1*z 7 + 2*idd*m^2*p*z 0*z 4 + 2*idd*m^2*p*z 1*z 7 + 2*idd*m^2*z 0*z 4 + 2*idd*m^2*z 1*z
      11 + 4*idd*m^2*z 1*z 7 - 4*idd*m*p*z 1*z 11 - 4*idd*m*p*z 1*z 7 + 2*idd*p^2*z 0*z 4 + 2*idd*p^2*z
      1*z 11 + 4*idd*p^2*z 1*z 7 + 2*idd*p*z 0*z 4 + 2*idd*p*z 1*z 7 + 3*im*p*z 0*z 10 + 3*im*p*z 0*z 6 -
      p*z 0*z 10 + p*z 0*z 6 - p*z 6*z 9 - 4*z 0*z 10 - 2*z 0*z 6 - z 6*z 9)) * h2 +
    (2*(-2*a*idd*m*z 1*z 4 + 2*a*idd*p*z 1*z 4 + 4*a*im*z 0*z 3 + 2*a*im*z 0*z 7 + 2*a*im*z 1*z 6 +
      2*a*z 1*z 4 - 2*idd*m*z 0*z 4 - 2*idd*m*z 1*z 11 - 4*idd*m*z 1*z 7 + 2*idd*p*z 0*z 4 + 2*idd*p*z 1*z
      11 + 4*idd*p*z 1*z 7 + 4*im*z 0*z 10 + 2*im*z 0*z 6 + im*z 6*z 9 + 2*z 0*z 4 + 2*z 1*z 11 + 4*z 1*z
      7)) * h4

end
end Ericksen.AppendixJ.Pencil
