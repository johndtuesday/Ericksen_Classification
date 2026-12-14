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

def f12 (m p a : ℂ) (z : V) : ℂ :=
  a*z 2*z 3*(p + 1) + a*z 2*z 7*(p + 1) - 6*a*z 3*z 4 + a*z 4*z 7 - a*z 3*z 6/m - m*z 2^2*(p +
    1)/(4*(m + 1)) + 9*m*z 4^2/4 + z 10*z 2*(p + 1) - 5*z 10*z 4 - 4*z 11*z 3 + z 2*z 6*(p + 1)/2 - 2*z
    3^2 - 11*z 4*z 6/2 - z 10*z 6*(m*p + m + p)/m - z 6^2*(m*p + m + p)/(4*m)

theorem read_f12 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (forceAt (metric s u) bx qx 12) = f12 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin d.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    f12,smul_eq_mul,show metric s u 0 = s from rfl,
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
    ((-4*a*idd^2*im*jm*m^4*p*z 3*z 6 - 4*a*idd^2*im*jm*m^4*z 3*z 6 + 4*a*idd^2*im*jm*m^3*p^2*z 3*z 6 -
      4*a*idd^2*im*jm*m^3*p*z 3*z 6 - 8*a*idd^2*im*jm*m^3*z 3*z 6 + 8*a*idd^2*im*jm*m^2*p^2*z 3*z 6 +
      4*a*idd^2*im*jm*m^2*p*z 3*z 6 - 4*a*idd^2*im*jm*m^2*z 3*z 6 + 4*a*idd^2*im*jm*m*p^2*z 3*z 6 +
      4*a*idd^2*im*jm*m*p*z 3*z 6 + 4*a*idd^2*jm^2*m^4*p*z 2*z 3 + 4*a*idd^2*jm^2*m^4*z 2*z 3 -
      8*a*idd^2*jm^2*m^3*p^2*z 2*z 3 + 12*a*idd^2*jm^2*m^3*p*z 3*z 4 + 8*a*idd^2*jm^2*m^3*z 2*z 3 +
      12*a*idd^2*jm^2*m^3*z 3*z 4 + 4*a*idd^2*jm^2*m^2*p^3*z 2*z 3 - 12*a*idd^2*jm^2*m^2*p^2*z 2*z 3 -
      12*a*idd^2*jm^2*m^2*p^2*z 3*z 4 - 12*a*idd^2*jm^2*m^2*p*z 2*z 3 + 12*a*idd^2*jm^2*m^2*p*z 3*z 4 +
      4*a*idd^2*jm^2*m^2*z 2*z 3 + 24*a*idd^2*jm^2*m^2*z 3*z 4 + 8*a*idd^2*jm^2*m*p^3*z 2*z 3 -
      24*a*idd^2*jm^2*m*p^2*z 3*z 4 - 8*a*idd^2*jm^2*m*p*z 2*z 3 - 12*a*idd^2*jm^2*m*p*z 3*z 4 +
      12*a*idd^2*jm^2*m*z 3*z 4 + 4*a*idd^2*jm^2*p^3*z 2*z 3 + 4*a*idd^2*jm^2*p^2*z 2*z 3 -
      12*a*idd^2*jm^2*p^2*z 3*z 4 - 12*a*idd^2*jm^2*p*z 3*z 4 - 12*a*idd^2*jm*m^3*z 3*z 4 +
      12*a*idd^2*jm*m^2*p*z 3*z 4 - 24*a*idd^2*jm*m^2*z 3*z 4 + 24*a*idd^2*jm*m*p*z 3*z 4 -
      12*a*idd^2*jm*m*z 3*z 4 + 12*a*idd^2*jm*p*z 3*z 4 - 4*a*idd*jm*m^2*p*z 2*z 7 - 4*a*idd*jm*m^2*z 2*z
      7 + 4*a*idd*jm*m*p^2*z 2*z 7 - 4*a*idd*jm*m*z 2*z 7 - 4*a*idd*jm*m*z 3*z 6 + 4*a*idd*jm*p^2*z 2*z 7
      + 4*a*idd*jm*p*z 2*z 7 - 4*a*idd*jm*z 3*z 6 - 8*a*idd*p*z 3*z 6 - 4*a*idd*z 3*z 6 -
      4*idd^2*im*jm*m^4*p*z 10*z 6 - 4*idd^2*im*jm*m^4*p*z 6^2 - 4*idd^2*im*jm*m^4*z 10*z 6 -
      4*idd^2*im*jm*m^4*z 6^2 + 8*idd^2*im*jm*m^3*p^2*z 10*z 6 + 8*idd^2*im*jm*m^3*p^2*z 6^2 -
      8*idd^2*im*jm*m^3*z 10*z 6 - 8*idd^2*im*jm*m^3*z 6^2 - 4*idd^2*im*jm*m^2*p^3*z 10*z 6 -
      4*idd^2*im*jm*m^2*p^3*z 6^2 + 12*idd^2*im*jm*m^2*p^2*z 10*z 6 + 12*idd^2*im*jm*m^2*p^2*z 6^2 +
      12*idd^2*im*jm*m^2*p*z 10*z 6 + 12*idd^2*im*jm*m^2*p*z 6^2 - 4*idd^2*im*jm*m^2*z 10*z 6 -
      4*idd^2*im*jm*m^2*z 6^2 - 8*idd^2*im*jm*m*p^3*z 10*z 6 - 8*idd^2*im*jm*m*p^3*z 6^2 +
      8*idd^2*im*jm*m*p*z 10*z 6 + 8*idd^2*im*jm*m*p*z 6^2 - 4*idd^2*im*jm*p^3*z 10*z 6 -
      4*idd^2*im*jm*p^3*z 6^2 - 4*idd^2*im*jm*p^2*z 10*z 6 - 4*idd^2*im*jm*p^2*z 6^2 +
      4*idd^2*jm^2*m^4*p*z 10*z 2 + 4*idd^2*jm^2*m^4*p*z 2*z 6 + 4*idd^2*jm^2*m^4*z 10*z 2 +
      4*idd^2*jm^2*m^4*z 2*z 6 - 8*idd^2*jm^2*m^3*p^2*z 10*z 2 - 8*idd^2*jm^2*m^3*p^2*z 2*z 6 +
      12*idd^2*jm^2*m^3*p*z 10*z 4 + 12*idd^2*jm^2*m^3*p*z 4*z 6 + 8*idd^2*jm^2*m^3*z 10*z 2 +
      12*idd^2*jm^2*m^3*z 10*z 4 + 8*idd^2*jm^2*m^3*z 2*z 6 + 12*idd^2*jm^2*m^3*z 4*z 6 +
      4*idd^2*jm^2*m^2*p^3*z 10*z 2 + 4*idd^2*jm^2*m^2*p^3*z 2*z 6 - 12*idd^2*jm^2*m^2*p^2*z 10*z 2 -
      12*idd^2*jm^2*m^2*p^2*z 10*z 4 - 12*idd^2*jm^2*m^2*p^2*z 2*z 6 - 12*idd^2*jm^2*m^2*p^2*z 4*z 6 -
      12*idd^2*jm^2*m^2*p*z 10*z 2 + 12*idd^2*jm^2*m^2*p*z 10*z 4 - 12*idd^2*jm^2*m^2*p*z 2*z 6 +
      12*idd^2*jm^2*m^2*p*z 4*z 6 + 4*idd^2*jm^2*m^2*z 10*z 2 + 24*idd^2*jm^2*m^2*z 10*z 4 +
      4*idd^2*jm^2*m^2*z 2*z 6 + 24*idd^2*jm^2*m^2*z 4*z 6 + 8*idd^2*jm^2*m*p^3*z 10*z 2 +
      8*idd^2*jm^2*m*p^3*z 2*z 6 - 24*idd^2*jm^2*m*p^2*z 10*z 4 - 24*idd^2*jm^2*m*p^2*z 4*z 6 -
      8*idd^2*jm^2*m*p*z 10*z 2 - 12*idd^2*jm^2*m*p*z 10*z 4 - 8*idd^2*jm^2*m*p*z 2*z 6 -
      12*idd^2*jm^2*m*p*z 4*z 6 + 12*idd^2*jm^2*m*z 10*z 4 + 12*idd^2*jm^2*m*z 4*z 6 + 4*idd^2*jm^2*p^3*z
      10*z 2 + 4*idd^2*jm^2*p^3*z 2*z 6 + 4*idd^2*jm^2*p^2*z 10*z 2 - 12*idd^2*jm^2*p^2*z 10*z 4 +
      4*idd^2*jm^2*p^2*z 2*z 6 - 12*idd^2*jm^2*p^2*z 4*z 6 - 12*idd^2*jm^2*p*z 10*z 4 - 12*idd^2*jm^2*p*z
      4*z 6 - 4*idd^2*jm*m^3*p*z 10*z 6 - 4*idd^2*jm*m^3*p*z 6^2 - 12*idd^2*jm*m^3*z 10*z 4 -
      4*idd^2*jm*m^3*z 10*z 6 - 12*idd^2*jm*m^3*z 4*z 6 - 4*idd^2*jm*m^3*z 6^2 + 8*idd^2*jm*m^2*p^2*z 10*z
      6 + 8*idd^2*jm*m^2*p^2*z 6^2 + 12*idd^2*jm*m^2*p*z 10*z 4 + 12*idd^2*jm*m^2*p*z 4*z 6 -
      24*idd^2*jm*m^2*z 10*z 4 - 8*idd^2*jm*m^2*z 10*z 6 - 24*idd^2*jm*m^2*z 4*z 6 - 8*idd^2*jm*m^2*z 6^2
      - 4*idd^2*jm*m*p^3*z 10*z 6 - 4*idd^2*jm*m*p^3*z 6^2 + 12*idd^2*jm*m*p^2*z 10*z 6 +
      12*idd^2*jm*m*p^2*z 6^2 + 24*idd^2*jm*m*p*z 10*z 4 + 12*idd^2*jm*m*p*z 10*z 6 + 24*idd^2*jm*m*p*z
      4*z 6 + 12*idd^2*jm*m*p*z 6^2 - 12*idd^2*jm*m*z 10*z 4 - 4*idd^2*jm*m*z 10*z 6 - 12*idd^2*jm*m*z 4*z
      6 - 4*idd^2*jm*m*z 6^2 - 4*idd^2*jm*p^3*z 10*z 6 - 4*idd^2*jm*p^3*z 6^2 + 4*idd^2*jm*p^2*z 10*z 6 +
      4*idd^2*jm*p^2*z 6^2 + 12*idd^2*jm*p*z 10*z 4 + 8*idd^2*jm*p*z 10*z 6 + 12*idd^2*jm*p*z 4*z 6 +
      8*idd^2*jm*p*z 6^2 - 4*idd^2*p^2*z 10*z 6 - 4*idd^2*p^2*z 6^2 - 4*idd^2*p*z 10*z 6 - 4*idd^2*p*z 6^2
      + 3*idd*im*m*p^2*z 6^2 + 3*idd*im*p^2*z 6^2 + 2*idd*jm*m^2*p*z 2*z 6 + 2*idd*jm*m^2*z 2*z 6 -
      2*idd*jm*m*p^2*z 2*z 6 - 4*idd*jm*m*z 10*z 6 + 2*idd*jm*m*z 2*z 6 - 4*idd*jm*m*z 6^2 -
      2*idd*jm*p^2*z 2*z 6 - 2*idd*jm*p*z 2*z 6 - 4*idd*jm*z 10*z 6 - 4*idd*jm*z 6^2 + 3*idd*p^2*z 6^2 -
      4*idd*p*z 10*z 6 - idd*p*z 6^2 + 4*p*z 10*z 6 + p*z 6^2 + 4*z 10*z 6 + z 6^2)/4) * h0 +
    (-(-4*a*idd^2*jm*m^3*p*z 2*z 3 - 4*a*idd^2*jm*m^3*z 2*z 3 + 8*a*idd^2*jm*m^2*p^2*z 2*z 3 +
      4*a*idd^2*jm*m^2*p*z 2*z 3 - 12*a*idd^2*jm*m^2*p*z 3*z 4 - 4*a*idd^2*jm*m^2*z 2*z 3 -
      12*a*idd^2*jm*m^2*z 3*z 4 - 4*a*idd^2*jm*m*p^3*z 2*z 3 + 4*a*idd^2*jm*m*p^2*z 2*z 3 +
      12*a*idd^2*jm*m*p^2*z 3*z 4 + 8*a*idd^2*jm*m*p*z 2*z 3 - 12*a*idd^2*jm*m*z 3*z 4 -
      4*a*idd^2*jm*p^3*z 2*z 3 - 4*a*idd^2*jm*p^2*z 2*z 3 + 12*a*idd^2*jm*p^2*z 3*z 4 + 12*a*idd^2*jm*p*z
      3*z 4 - 4*a*idd^2*m^2*p*z 2*z 3 - 4*a*idd^2*m^2*z 2*z 3 + 12*a*idd^2*m^2*z 3*z 4 + 8*a*idd^2*m*p^2*z
      2*z 3 + 8*a*idd^2*m*p*z 2*z 3 - 24*a*idd^2*m*p*z 3*z 4 - 4*a*idd^2*p^3*z 2*z 3 - 4*a*idd^2*p^2*z 2*z
      3 + 12*a*idd^2*p^2*z 3*z 4 - 4*a*idd*im*p*z 3*z 6 + 4*a*idd*m*p*z 2*z 7 + 4*a*idd*m*z 2*z 7 -
      4*a*idd*p^2*z 2*z 7 - 4*a*idd*p*z 2*z 7 - 8*a*idd*p*z 3*z 6 - 4*a*idd*z 3*z 6 + 4*idd^2*im*p^3*z
      10*z 6 + 4*idd^2*im*p^3*z 6^2 + 4*idd^2*im*p^2*z 10*z 6 + 4*idd^2*im*p^2*z 6^2 - 4*idd^2*jm*m^3*p*z
      10*z 2 - 4*idd^2*jm*m^3*p*z 2*z 6 - 4*idd^2*jm*m^3*z 10*z 2 - 4*idd^2*jm*m^3*z 2*z 6 +
      8*idd^2*jm*m^2*p^2*z 10*z 2 + 8*idd^2*jm*m^2*p^2*z 2*z 6 + 4*idd^2*jm*m^2*p*z 10*z 2 -
      12*idd^2*jm*m^2*p*z 10*z 4 + 4*idd^2*jm*m^2*p*z 2*z 6 - 12*idd^2*jm*m^2*p*z 4*z 6 - 4*idd^2*jm*m^2*z
      10*z 2 - 12*idd^2*jm*m^2*z 10*z 4 - 4*idd^2*jm*m^2*z 2*z 6 - 12*idd^2*jm*m^2*z 4*z 6 -
      4*idd^2*jm*m*p^3*z 10*z 2 - 4*idd^2*jm*m*p^3*z 2*z 6 + 4*idd^2*jm*m*p^2*z 10*z 2 +
      12*idd^2*jm*m*p^2*z 10*z 4 + 4*idd^2*jm*m*p^2*z 2*z 6 + 12*idd^2*jm*m*p^2*z 4*z 6 + 8*idd^2*jm*m*p*z
      10*z 2 + 8*idd^2*jm*m*p*z 2*z 6 - 12*idd^2*jm*m*z 10*z 4 - 12*idd^2*jm*m*z 4*z 6 - 4*idd^2*jm*p^3*z
      10*z 2 - 4*idd^2*jm*p^3*z 2*z 6 - 4*idd^2*jm*p^2*z 10*z 2 + 12*idd^2*jm*p^2*z 10*z 4 -
      4*idd^2*jm*p^2*z 2*z 6 + 12*idd^2*jm*p^2*z 4*z 6 + 12*idd^2*jm*p*z 10*z 4 + 12*idd^2*jm*p*z 4*z 6 -
      4*idd^2*m^2*p*z 10*z 2 + 4*idd^2*m^2*p*z 10*z 6 - 4*idd^2*m^2*p*z 2*z 6 + 4*idd^2*m^2*p*z 6^2 -
      4*idd^2*m^2*z 10*z 2 + 12*idd^2*m^2*z 10*z 4 + 4*idd^2*m^2*z 10*z 6 - 4*idd^2*m^2*z 2*z 6 +
      12*idd^2*m^2*z 4*z 6 + 4*idd^2*m^2*z 6^2 + 8*idd^2*m*p^2*z 10*z 2 - 8*idd^2*m*p^2*z 10*z 6 +
      8*idd^2*m*p^2*z 2*z 6 - 8*idd^2*m*p^2*z 6^2 + 8*idd^2*m*p*z 10*z 2 - 24*idd^2*m*p*z 10*z 4 -
      4*idd^2*m*p*z 10*z 6 + 8*idd^2*m*p*z 2*z 6 - 24*idd^2*m*p*z 4*z 6 - 4*idd^2*m*p*z 6^2 + 4*idd^2*m*z
      10*z 6 + 4*idd^2*m*z 6^2 - 4*idd^2*p^3*z 10*z 2 + 4*idd^2*p^3*z 10*z 6 - 4*idd^2*p^3*z 2*z 6 +
      4*idd^2*p^3*z 6^2 - 4*idd^2*p^2*z 10*z 2 + 12*idd^2*p^2*z 10*z 4 - 4*idd^2*p^2*z 10*z 6 -
      4*idd^2*p^2*z 2*z 6 + 12*idd^2*p^2*z 4*z 6 - 4*idd^2*p^2*z 6^2 - 8*idd^2*p*z 10*z 6 - 8*idd^2*p*z
      6^2 - 4*idd*im*p*z 10*z 6 - 4*idd*im*p*z 6^2 - idd*jm*m^2*p*z 2^2 - idd*jm*m^2*z 2^2 +
      idd*jm*m*p^2*z 2^2 + idd*jm*m*p*z 2^2 - idd*m*p*z 2^2 - 2*idd*m*p*z 2*z 6 - 9*idd*m*p*z 4^2 +
      3*idd*m*p*z 6^2 - idd*m*z 2^2 - 2*idd*m*z 2*z 6 - 9*idd*m*z 4^2 + 3*idd*m*z 6^2 + idd*p^2*z 2^2 +
      2*idd*p^2*z 2*z 6 + idd*p*z 2^2 + 2*idd*p*z 2*z 6 + 4*idd*z 10*z 6 + 4*idd*z 6^2 - p*z 2^2 - z
      2^2)/4) * h2 +
    ((-4*a*idd*m*p*z 2*z 3 - 4*a*idd*m*z 2*z 3 + 12*a*idd*m*z 3*z 4 + 4*a*idd*p^2*z 2*z 3 + 4*a*idd*p*z
      2*z 3 - 12*a*idd*p*z 3*z 4 - 4*a*im*z 3*z 6 + 4*a*p*z 2*z 3 + 4*a*p*z 2*z 7 + 4*a*z 2*z 3 + 4*a*z
      2*z 7 - 12*a*z 3*z 4 - 4*idd*im*p^2*z 10*z 6 - 4*idd*im*p^2*z 6^2 - 4*idd*im*p*z 10*z 6 -
      4*idd*im*p*z 6^2 - 4*idd*m*p*z 10*z 2 + 4*idd*m*p*z 10*z 6 - 4*idd*m*p*z 2*z 6 + 4*idd*m*p*z 6^2 -
      4*idd*m*z 10*z 2 + 12*idd*m*z 10*z 4 + 4*idd*m*z 10*z 6 - 4*idd*m*z 2*z 6 + 12*idd*m*z 4*z 6 +
      4*idd*m*z 6^2 + 4*idd*p^2*z 10*z 2 - 4*idd*p^2*z 10*z 6 + 4*idd*p^2*z 2*z 6 - 4*idd*p^2*z 6^2 +
      4*idd*p*z 10*z 2 - 12*idd*p*z 10*z 4 + 4*idd*p*z 2*z 6 - 12*idd*p*z 4*z 6 + 4*idd*z 10*z 6 + 4*idd*z
      6^2 - 4*im*p*z 10*z 6 - im*p*z 6^2 + jm*p*z 2^2 + jm*z 2^2 + 9*m*z 4^2 + 4*p*z 10*z 2 - 4*p*z 10*z 6
      - p*z 2^2 + 2*p*z 2*z 6 - p*z 6^2 + 4*z 10*z 2 - 12*z 10*z 4 - 4*z 10*z 6 - z 2^2 + 2*z 2*z 6 - 12*z
      4*z 6 - z 6^2)/4) * h4

def f16 (m p a : ℂ) (z : V) : ℂ :=
  2*a*z 3*z 4 + a*z 4*z 7 + 3*a*z 3*z 6/m + 3*z 10*z 4 + 2*z 11*z 3 + 2*z 11*z 7 + 2*z 3*z 7 - z 4*z
    6/2 + z 2^2*(p + 1)/(4*p*(m + 1)) + z 2*z 4*(p + 1)/(2*p) + z 4^2*(m + p + 1)/(4*p) + z 10*z 6/m +
    15*z 6^2/(4*m)

theorem read_f16 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (forceAt (metric s u) bx qx 16) = f16 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin d.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    f16,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-idd*(-4*a*idd*im*ip*jm^2*m^3*p^2*z 3*z 4 - 4*a*idd*im*ip*jm^2*m^3*p*z 3*z 4 +
      4*a*idd*im*ip*jm^2*m^2*p^3*z 3*z 4 - 4*a*idd*im*ip*jm^2*m^2*p^2*z 3*z 4 - 8*a*idd*im*ip*jm^2*m^2*p*z
      3*z 4 + 8*a*idd*im*ip*jm^2*m*p^3*z 3*z 4 + 4*a*idd*im*ip*jm^2*m*p^2*z 3*z 4 -
      4*a*idd*im*ip*jm^2*m*p*z 3*z 4 + 4*a*idd*im*ip*jm^2*p^3*z 3*z 4 + 4*a*idd*im*ip*jm^2*p^2*z 3*z 4 -
      4*a*idd*im*ip*jm*m^4*p*z 3*z 4 - 4*a*idd*im*ip*jm*m^4*z 3*z 4 + 8*a*idd*im*ip*jm*m^3*p^2*z 3*z 4 -
      8*a*idd*im*ip*jm*m^3*z 3*z 4 - 4*a*idd*im*ip*jm*m^2*p^3*z 3*z 4 + 12*a*idd*im*ip*jm*m^2*p^2*z 3*z 4
      + 12*a*idd*im*ip*jm*m^2*p*z 3*z 4 - 4*a*idd*im*ip*jm*m^2*z 3*z 4 - 8*a*idd*im*ip*jm*m*p^3*z 3*z 4 +
      8*a*idd*im*ip*jm*m*p*z 3*z 4 - 4*a*idd*im*ip*jm*p^3*z 3*z 4 - 4*a*idd*im*ip*jm*p^2*z 3*z 4 -
      4*a*idd*ip*jm^2*m^2*p^2*z 3*z 4 - 4*a*idd*ip*jm^2*m^2*p*z 3*z 4 + 4*a*idd*ip*jm^2*m*p^3*z 3*z 4 -
      4*a*idd*ip*jm^2*m*p^2*z 3*z 4 - 8*a*idd*ip*jm^2*m*p*z 3*z 4 + 8*a*idd*ip*jm^2*p^3*z 3*z 4 +
      4*a*idd*ip*jm^2*p^2*z 3*z 4 - 4*a*idd*ip*jm^2*p*z 3*z 4 - 4*a*idd*ip*jm*m^3*p*z 3*z 4 +
      8*a*idd*ip*jm*m^2*p^2*z 3*z 4 - 4*a*idd*ip*jm*m^2*p*z 3*z 4 - 4*a*idd*ip*jm*m*p^3*z 3*z 4 +
      12*a*idd*ip*jm*m*p^2*z 3*z 4 + 4*a*idd*ip*jm*m*p*z 3*z 4 - 8*a*idd*ip*jm*p^3*z 3*z 4 +
      4*a*idd*ip*jm*p*z 3*z 4 - 4*a*idd*jm^2*p^2*z 3*z 4 - 4*a*idd*jm^2*p*z 3*z 4 + 4*a*jm*m*z 3*z 6 +
      4*a*jm*z 3*z 6 - 8*a*p*z 3*z 6 - 12*a*z 3*z 6 + idd*im^2*ip*jm*m^5*p^2*z 6^2 +
      idd*im^2*ip*jm*m^5*p*z 6^2 - 2*idd*im^2*ip*jm*m^4*p^3*z 6^2 + 2*idd*im^2*ip*jm*m^4*p*z 6^2 +
      idd*im^2*ip*jm*m^3*p^4*z 6^2 - 3*idd*im^2*ip*jm*m^3*p^3*z 6^2 - 3*idd*im^2*ip*jm*m^3*p^2*z 6^2 +
      idd*im^2*ip*jm*m^3*p*z 6^2 + 2*idd*im^2*ip*jm*m^2*p^4*z 6^2 - 2*idd*im^2*ip*jm*m^2*p^2*z 6^2 +
      idd*im^2*ip*jm*m*p^4*z 6^2 + idd*im^2*ip*jm*m*p^3*z 6^2 - 2*idd*im*ip*jm^2*m^5*p^2*z 2*z 6 -
      2*idd*im*ip*jm^2*m^5*p*z 2*z 6 + 4*idd*im*ip*jm^2*m^4*p^3*z 2*z 6 - 4*idd*im*ip*jm^2*m^4*p*z 2*z 6 -
      2*idd*im*ip*jm^2*m^3*p^4*z 2*z 6 + 6*idd*im*ip*jm^2*m^3*p^3*z 2*z 6 - 4*idd*im*ip*jm^2*m^3*p^2*z
      10*z 4 + 6*idd*im*ip*jm^2*m^3*p^2*z 2*z 6 - 4*idd*im*ip*jm^2*m^3*p^2*z 4*z 6 -
      4*idd*im*ip*jm^2*m^3*p*z 10*z 4 - 2*idd*im*ip*jm^2*m^3*p*z 2*z 6 - 4*idd*im*ip*jm^2*m^3*p*z 4*z 6 -
      4*idd*im*ip*jm^2*m^2*p^4*z 2*z 6 + 4*idd*im*ip*jm^2*m^2*p^3*z 10*z 4 + 4*idd*im*ip*jm^2*m^2*p^3*z
      4*z 6 - 4*idd*im*ip*jm^2*m^2*p^2*z 10*z 4 + 4*idd*im*ip*jm^2*m^2*p^2*z 2*z 6 -
      4*idd*im*ip*jm^2*m^2*p^2*z 4*z 6 - 8*idd*im*ip*jm^2*m^2*p*z 10*z 4 - 8*idd*im*ip*jm^2*m^2*p*z 4*z 6
      - 2*idd*im*ip*jm^2*m*p^4*z 2*z 6 + 8*idd*im*ip*jm^2*m*p^3*z 10*z 4 - 2*idd*im*ip*jm^2*m*p^3*z 2*z 6
      + 8*idd*im*ip*jm^2*m*p^3*z 4*z 6 + 4*idd*im*ip*jm^2*m*p^2*z 10*z 4 + 4*idd*im*ip*jm^2*m*p^2*z 4*z 6
      - 4*idd*im*ip*jm^2*m*p*z 10*z 4 - 4*idd*im*ip*jm^2*m*p*z 4*z 6 + 4*idd*im*ip*jm^2*p^3*z 10*z 4 +
      4*idd*im*ip*jm^2*p^3*z 4*z 6 + 4*idd*im*ip*jm^2*p^2*z 10*z 4 + 4*idd*im*ip*jm^2*p^2*z 4*z 6 +
      idd*im*ip*jm*m^4*p^2*z 2^2 - 3*idd*im*ip*jm*m^4*p^2*z 4^2 + idd*im*ip*jm*m^4*p^2*z 6^2 -
      4*idd*im*ip*jm*m^4*p*z 10*z 4 + idd*im*ip*jm*m^4*p*z 2^2 - 3*idd*im*ip*jm*m^4*p*z 4^2 -
      4*idd*im*ip*jm*m^4*p*z 4*z 6 + idd*im*ip*jm*m^4*p*z 6^2 - 4*idd*im*ip*jm*m^4*z 10*z 4 -
      4*idd*im*ip*jm*m^4*z 4*z 6 - idd*im*ip*jm*m^3*p^3*z 2^2 + 3*idd*im*ip*jm*m^3*p^3*z 4^2 -
      2*idd*im*ip*jm*m^3*p^3*z 6^2 + 8*idd*im*ip*jm*m^3*p^2*z 10*z 4 + idd*im*ip*jm*m^3*p^2*z 2^2 -
      3*idd*im*ip*jm*m^3*p^2*z 4^2 + 8*idd*im*ip*jm*m^3*p^2*z 4*z 6 + 2*idd*im*ip*jm*m^3*p*z 2^2 -
      6*idd*im*ip*jm*m^3*p*z 4^2 + 2*idd*im*ip*jm*m^3*p*z 6^2 - 8*idd*im*ip*jm*m^3*z 10*z 4 -
      8*idd*im*ip*jm*m^3*z 4*z 6 + idd*im*ip*jm*m^2*p^4*z 6^2 - 4*idd*im*ip*jm*m^2*p^3*z 10*z 4 -
      2*idd*im*ip*jm*m^2*p^3*z 2^2 + 6*idd*im*ip*jm*m^2*p^3*z 4^2 - 4*idd*im*ip*jm*m^2*p^3*z 4*z 6 -
      3*idd*im*ip*jm*m^2*p^3*z 6^2 + 12*idd*im*ip*jm*m^2*p^2*z 10*z 4 - idd*im*ip*jm*m^2*p^2*z 2^2 +
      3*idd*im*ip*jm*m^2*p^2*z 4^2 + 12*idd*im*ip*jm*m^2*p^2*z 4*z 6 - 3*idd*im*ip*jm*m^2*p^2*z 6^2 +
      12*idd*im*ip*jm*m^2*p*z 10*z 4 + idd*im*ip*jm*m^2*p*z 2^2 - 3*idd*im*ip*jm*m^2*p*z 4^2 +
      12*idd*im*ip*jm*m^2*p*z 4*z 6 + idd*im*ip*jm*m^2*p*z 6^2 - 4*idd*im*ip*jm*m^2*z 10*z 4 -
      4*idd*im*ip*jm*m^2*z 4*z 6 + 2*idd*im*ip*jm*m*p^4*z 6^2 - 8*idd*im*ip*jm*m*p^3*z 10*z 4 -
      idd*im*ip*jm*m*p^3*z 2^2 + 3*idd*im*ip*jm*m*p^3*z 4^2 - 8*idd*im*ip*jm*m*p^3*z 4*z 6 -
      idd*im*ip*jm*m*p^2*z 2^2 + 3*idd*im*ip*jm*m*p^2*z 4^2 - 2*idd*im*ip*jm*m*p^2*z 6^2 +
      8*idd*im*ip*jm*m*p*z 10*z 4 + 8*idd*im*ip*jm*m*p*z 4*z 6 + idd*im*ip*jm*p^4*z 6^2 -
      4*idd*im*ip*jm*p^3*z 10*z 4 - 4*idd*im*ip*jm*p^3*z 4*z 6 + idd*im*ip*jm*p^3*z 6^2 -
      4*idd*im*ip*jm*p^2*z 10*z 4 - 4*idd*im*ip*jm*p^2*z 4*z 6 - idd*ip*jm^3*m^4*p^3*z 2^2 -
      3*idd*ip*jm^3*m^4*p^2*z 2^2 - 3*idd*ip*jm^3*m^4*p*z 2^2 - idd*ip*jm^3*m^4*z 2^2 +
      idd*ip*jm^3*m^3*p^4*z 2^2 + idd*ip*jm^3*m^3*p^3*z 2^2 - 3*idd*ip*jm^3*m^3*p^2*z 2^2 -
      5*idd*ip*jm^3*m^3*p*z 2^2 - 2*idd*ip*jm^3*m^3*z 2^2 + 2*idd*ip*jm^3*m^2*p^4*z 2^2 +
      5*idd*ip*jm^3*m^2*p^3*z 2^2 + 3*idd*ip*jm^3*m^2*p^2*z 2^2 - idd*ip*jm^3*m^2*p*z 2^2 -
      idd*ip*jm^3*m^2*z 2^2 + idd*ip*jm^3*m*p^4*z 2^2 + 3*idd*ip*jm^3*m*p^3*z 2^2 + 3*idd*ip*jm^3*m*p^2*z
      2^2 + idd*ip*jm^3*m*p*z 2^2 - 2*idd*ip*jm^2*m^4*p^2*z 2*z 6 - 2*idd*ip*jm^2*m^4*p*z 2*z 6 +
      4*idd*ip*jm^2*m^3*p^3*z 2*z 6 - 4*idd*ip*jm^2*m^3*p*z 2*z 6 - 2*idd*ip*jm^2*m^2*p^4*z 2*z 6 +
      6*idd*ip*jm^2*m^2*p^3*z 2*z 6 - 4*idd*ip*jm^2*m^2*p^2*z 10*z 4 + 6*idd*ip*jm^2*m^2*p^2*z 2*z 6 -
      4*idd*ip*jm^2*m^2*p^2*z 4*z 6 - 4*idd*ip*jm^2*m^2*p*z 10*z 4 - 2*idd*ip*jm^2*m^2*p*z 2*z 6 -
      4*idd*ip*jm^2*m^2*p*z 4*z 6 - 4*idd*ip*jm^2*m*p^4*z 2*z 6 + 4*idd*ip*jm^2*m*p^3*z 10*z 4 +
      4*idd*ip*jm^2*m*p^3*z 4*z 6 - 4*idd*ip*jm^2*m*p^2*z 10*z 4 + 4*idd*ip*jm^2*m*p^2*z 2*z 6 -
      4*idd*ip*jm^2*m*p^2*z 4*z 6 - 8*idd*ip*jm^2*m*p*z 10*z 4 - 8*idd*ip*jm^2*m*p*z 4*z 6 -
      2*idd*ip*jm^2*p^4*z 2*z 6 + 8*idd*ip*jm^2*p^3*z 10*z 4 - 2*idd*ip*jm^2*p^3*z 2*z 6 +
      8*idd*ip*jm^2*p^3*z 4*z 6 + 4*idd*ip*jm^2*p^2*z 10*z 4 + 4*idd*ip*jm^2*p^2*z 4*z 6 -
      4*idd*ip*jm^2*p*z 10*z 4 - 4*idd*ip*jm^2*p*z 4*z 6 + 3*idd*ip*jm*m^4*p*z 4^2 + 3*idd*ip*jm*m^4*z 4^2
      + idd*ip*jm*m^3*p^2*z 2^2 - 6*idd*ip*jm*m^3*p^2*z 4^2 + idd*ip*jm*m^3*p^2*z 6^2 -
      4*idd*ip*jm*m^3*p*z 10*z 4 + idd*ip*jm*m^3*p*z 2^2 - 4*idd*ip*jm*m^3*p*z 4*z 6 + idd*ip*jm*m^3*p*z
      6^2 + 6*idd*ip*jm*m^3*z 4^2 - idd*ip*jm*m^2*p^3*z 2^2 + 3*idd*ip*jm*m^2*p^3*z 4^2 -
      2*idd*ip*jm*m^2*p^3*z 6^2 + 8*idd*ip*jm*m^2*p^2*z 10*z 4 + idd*ip*jm*m^2*p^2*z 2^2 -
      9*idd*ip*jm*m^2*p^2*z 4^2 + 8*idd*ip*jm*m^2*p^2*z 4*z 6 - 4*idd*ip*jm*m^2*p*z 10*z 4 +
      2*idd*ip*jm*m^2*p*z 2^2 - 9*idd*ip*jm*m^2*p*z 4^2 - 4*idd*ip*jm*m^2*p*z 4*z 6 + 2*idd*ip*jm*m^2*p*z
      6^2 + 3*idd*ip*jm*m^2*z 4^2 + idd*ip*jm*m*p^4*z 6^2 - 4*idd*ip*jm*m*p^3*z 10*z 4 -
      2*idd*ip*jm*m*p^3*z 2^2 + 6*idd*ip*jm*m*p^3*z 4^2 - 4*idd*ip*jm*m*p^3*z 4*z 6 - 3*idd*ip*jm*m*p^3*z
      6^2 + 12*idd*ip*jm*m*p^2*z 10*z 4 - idd*ip*jm*m*p^2*z 2^2 + 12*idd*ip*jm*m*p^2*z 4*z 6 -
      3*idd*ip*jm*m*p^2*z 6^2 + 4*idd*ip*jm*m*p*z 10*z 4 + idd*ip*jm*m*p*z 2^2 - 6*idd*ip*jm*m*p*z 4^2 +
      4*idd*ip*jm*m*p*z 4*z 6 + idd*ip*jm*m*p*z 6^2 + 2*idd*ip*jm*p^4*z 6^2 - 8*idd*ip*jm*p^3*z 10*z 4 -
      idd*ip*jm*p^3*z 2^2 + 3*idd*ip*jm*p^3*z 4^2 - 8*idd*ip*jm*p^3*z 4*z 6 - idd*ip*jm*p^2*z 2^2 +
      3*idd*ip*jm*p^2*z 4^2 - 2*idd*ip*jm*p^2*z 6^2 + 4*idd*ip*jm*p*z 10*z 4 + 4*idd*ip*jm*p*z 4*z 6 -
      4*idd*jm^2*p^2*z 10*z 4 - 4*idd*jm^2*p^2*z 4*z 6 - 4*idd*jm^2*p*z 10*z 4 - 4*idd*jm^2*p*z 4*z 6 -
      idd*jm*p^3*z 6^2 - idd*jm*p^2*z 6^2 + idd*p^2*z 6^2 + idd*p*z 6^2 - im*m*p^2*z 6^2 - im*p^2*z 6^2 +
      2*ip*jm*m^2*p*z 2*z 4 + 2*ip*jm*m^2*z 2*z 4 - 2*ip*jm*m*p^2*z 2*z 4 - 4*ip*jm*m*p^2*z 4^2 -
      4*ip*jm*m*p*z 4^2 + 2*ip*jm*m*z 2*z 4 - 2*ip*jm*p^2*z 2*z 4 - 4*ip*jm*p^2*z 4^2 - 2*ip*jm*p*z 2*z 4
      - 4*ip*jm*p*z 4^2 - 2*jm*m^2*p*z 2*z 6 - 2*jm*m^2*z 2*z 6 + 2*jm*m*p^2*z 2*z 6 + 4*jm*m*z 10*z 6 -
      2*jm*m*z 2*z 6 + 4*jm*m*z 6^2 + 2*jm*p^2*z 2*z 6 + 2*jm*p*z 2*z 6 + 4*jm*z 10*z 6 + 4*jm*z 6^2 -
      p^2*z 6^2 - 12*p*z 6^2 - 4*z 10*z 6 - 15*z 6^2)/4) * h0 +
    (-(4*a*idd^2*im*jm^2*p^2*z 3*z 4 + 4*a*idd^2*im*jm^2*p*z 3*z 4 - 4*a*idd^2*im*jm*p^2*z 3*z 4 -
      4*a*idd^2*im*jm*p*z 3*z 4 - 4*a*idd^2*jm^2*m^2*p*z 3*z 4 - 4*a*idd^2*jm^2*m^2*z 3*z 4 +
      4*a*idd^2*jm^2*m*p^2*z 3*z 4 - 4*a*idd^2*jm^2*m*p*z 3*z 4 - 8*a*idd^2*jm^2*m*z 3*z 4 +
      8*a*idd^2*jm^2*p^2*z 3*z 4 + 4*a*idd^2*jm^2*p*z 3*z 4 - 4*a*idd^2*jm^2*z 3*z 4 - 4*a*idd^2*jm*m^3*z
      3*z 4 + 8*a*idd^2*jm*m^2*p*z 3*z 4 - 4*a*idd^2*jm*m^2*z 3*z 4 - 4*a*idd^2*jm*m*p^2*z 3*z 4 +
      12*a*idd^2*jm*m*p*z 3*z 4 + 4*a*idd^2*jm*m*z 3*z 4 - 8*a*idd^2*jm*p^2*z 3*z 4 + 4*a*idd^2*jm*z 3*z 4
      + 4*idd^2*im*jm^2*p^2*z 10*z 4 + 4*idd^2*im*jm^2*p^2*z 4*z 6 + 4*idd^2*im*jm^2*p*z 10*z 4 +
      4*idd^2*im*jm^2*p*z 4*z 6 + idd^2*im*jm*p^3*z 6^2 - 4*idd^2*im*jm*p^2*z 10*z 4 - 4*idd^2*im*jm*p^2*z
      4*z 6 + idd^2*im*jm*p^2*z 6^2 - 4*idd^2*im*jm*p*z 10*z 4 - 4*idd^2*im*jm*p*z 4*z 6 -
      idd^2*jm^3*m^4*p^2*z 2^2 - 3*idd^2*jm^3*m^4*p*z 2^2 - 3*idd^2*jm^3*m^4*z 2^2 + idd^2*jm^3*m^3*p^3*z
      2^2 + idd^2*jm^3*m^3*p^2*z 2^2 - 3*idd^2*jm^3*m^3*p*z 2^2 - 5*idd^2*jm^3*m^3*z 2^2 +
      2*idd^2*jm^3*m^2*p^3*z 2^2 + 5*idd^2*jm^3*m^2*p^2*z 2^2 + 3*idd^2*jm^3*m^2*p*z 2^2 -
      idd^2*jm^3*m^2*z 2^2 + idd^2*jm^3*m*p^3*z 2^2 + 3*idd^2*jm^3*m*p^2*z 2^2 + 3*idd^2*jm^3*m*p*z 2^2 +
      idd^2*jm^3*m*z 2^2 - 2*idd^2*jm^2*m^4*p*z 2*z 6 - 2*idd^2*jm^2*m^4*z 2*z 6 + 4*idd^2*jm^2*m^3*p^2*z
      2*z 6 - 4*idd^2*jm^2*m^3*z 2*z 6 - 2*idd^2*jm^2*m^2*p^3*z 2*z 6 + 6*idd^2*jm^2*m^2*p^2*z 2*z 6 -
      4*idd^2*jm^2*m^2*p*z 10*z 4 + 6*idd^2*jm^2*m^2*p*z 2*z 6 - 4*idd^2*jm^2*m^2*p*z 4*z 6 -
      4*idd^2*jm^2*m^2*z 10*z 4 - 2*idd^2*jm^2*m^2*z 2*z 6 - 4*idd^2*jm^2*m^2*z 4*z 6 -
      4*idd^2*jm^2*m*p^3*z 2*z 6 + 4*idd^2*jm^2*m*p^2*z 10*z 4 + 4*idd^2*jm^2*m*p^2*z 4*z 6 -
      4*idd^2*jm^2*m*p*z 10*z 4 + 4*idd^2*jm^2*m*p*z 2*z 6 - 4*idd^2*jm^2*m*p*z 4*z 6 - 8*idd^2*jm^2*m*z
      10*z 4 - 8*idd^2*jm^2*m*z 4*z 6 - 2*idd^2*jm^2*p^3*z 2*z 6 + 8*idd^2*jm^2*p^2*z 10*z 4 -
      2*idd^2*jm^2*p^2*z 2*z 6 + 8*idd^2*jm^2*p^2*z 4*z 6 + 4*idd^2*jm^2*p*z 10*z 4 + 4*idd^2*jm^2*p*z 4*z
      6 - 4*idd^2*jm^2*z 10*z 4 - 4*idd^2*jm^2*z 4*z 6 + 3*idd^2*jm*m^4*z 4^2 + idd^2*jm*m^3*p*z 2^2 -
      6*idd^2*jm*m^3*p*z 4^2 + idd^2*jm*m^3*p*z 6^2 - 4*idd^2*jm*m^3*z 10*z 4 + idd^2*jm*m^3*z 2^2 -
      4*idd^2*jm*m^3*z 4*z 6 + idd^2*jm*m^3*z 6^2 - idd^2*jm*m^2*p^2*z 2^2 + 3*idd^2*jm*m^2*p^2*z 4^2 -
      2*idd^2*jm*m^2*p^2*z 6^2 + 8*idd^2*jm*m^2*p*z 10*z 4 + idd^2*jm*m^2*p*z 2^2 - 9*idd^2*jm*m^2*p*z 4^2
      + 8*idd^2*jm*m^2*p*z 4*z 6 - 4*idd^2*jm*m^2*z 10*z 4 + 2*idd^2*jm*m^2*z 2^2 - 9*idd^2*jm*m^2*z 4^2 -
      4*idd^2*jm*m^2*z 4*z 6 + 2*idd^2*jm*m^2*z 6^2 + idd^2*jm*m*p^3*z 6^2 - 4*idd^2*jm*m*p^2*z 10*z 4 -
      2*idd^2*jm*m*p^2*z 2^2 + 6*idd^2*jm*m*p^2*z 4^2 - 4*idd^2*jm*m*p^2*z 4*z 6 - 3*idd^2*jm*m*p^2*z 6^2
      + 12*idd^2*jm*m*p*z 10*z 4 - idd^2*jm*m*p*z 2^2 + 12*idd^2*jm*m*p*z 4*z 6 - 3*idd^2*jm*m*p*z 6^2 +
      4*idd^2*jm*m*z 10*z 4 + idd^2*jm*m*z 2^2 - 6*idd^2*jm*m*z 4^2 + 4*idd^2*jm*m*z 4*z 6 + idd^2*jm*m*z
      6^2 + 2*idd^2*jm*p^3*z 6^2 - 8*idd^2*jm*p^2*z 10*z 4 - idd^2*jm*p^2*z 2^2 + 3*idd^2*jm*p^2*z 4^2 -
      8*idd^2*jm*p^2*z 4*z 6 - idd^2*jm*p*z 2^2 + 3*idd^2*jm*p*z 4^2 - 2*idd^2*jm*p*z 6^2 + 4*idd^2*jm*z
      10*z 4 + idd^2*jm*z 2^2 + 4*idd^2*jm*z 4*z 6 + 3*idd^2*m^2*z 4^2 + 3*idd^2*m*z 4^2 - idd^2*z 2^2 +
      2*idd*jm*m^2*z 2*z 4 - 2*idd*jm*m*p*z 2*z 4 - 4*idd*jm*m*p*z 4^2 - 4*idd*jm*m*z 4^2 - 2*idd*jm*p*z
      2*z 4 - 4*idd*jm*p*z 4^2 + idd*jm*z 2^2 - 2*idd*jm*z 2*z 4 - 4*idd*jm*z 4^2 + idd*m*z 4^2 + 2*idd*z
      2*z 4 + idd*z 4^2 + jm*z 2^2 + 2*z 2*z 4 + z 4^2)/4) * h1 +
    (-idd*(4*a*idd*im*jm*p^2*z 3*z 4 + 4*a*idd*im*jm*p*z 3*z 4 - 4*a*idd*jm*m*p*z 3*z 4 - 4*a*idd*jm*m*z
      3*z 4 + 4*a*idd*jm*p^2*z 3*z 4 - 4*a*idd*jm*z 3*z 4 - 4*a*idd*m^2*z 3*z 4 + 8*a*idd*m*p*z 3*z 4 -
      4*a*idd*p^2*z 3*z 4 - 4*a*im*p*z 3*z 6 + 8*a*p*z 3*z 6 + 12*a*z 3*z 6 + 4*idd*im*jm*p^2*z 10*z 4 +
      4*idd*im*jm*p^2*z 4*z 6 + 4*idd*im*jm*p*z 10*z 4 + 4*idd*im*jm*p*z 4*z 6 + idd*im*p^3*z 6^2 +
      idd*im*p^2*z 6^2 - idd*ip*jm^2*m^3*z 2^2 - idd*ip*jm^2*m^2*z 2^2 - idd*ip*jm*m^2*z 2^2 +
      3*idd*ip*m^3*z 4^2 + 3*idd*ip*m^2*z 4^2 - idd*ip*m*z 2^2 - idd*jm^2*m^3*p^2*z 2^2 -
      3*idd*jm^2*m^3*p*z 2^2 - 3*idd*jm^2*m^3*z 2^2 + idd*jm^2*m^2*p^3*z 2^2 + 2*idd*jm^2*m^2*p^2*z 2^2 -
      2*idd*jm^2*m^2*z 2^2 + idd*jm^2*m*p^3*z 2^2 + 3*idd*jm^2*m*p^2*z 2^2 + 3*idd*jm^2*m*p*z 2^2 +
      idd*jm^2*m*z 2^2 - 2*idd*jm*m^3*p*z 2*z 6 - 2*idd*jm*m^3*z 2*z 6 - idd*jm*m^2*p^2*z 2^2 +
      4*idd*jm*m^2*p^2*z 2*z 6 - 3*idd*jm*m^2*p*z 2^2 + 2*idd*jm*m^2*p*z 2*z 6 - 3*idd*jm*m^2*z 2^2 -
      2*idd*jm*m^2*z 2*z 6 + idd*jm*m*p^3*z 2^2 - 2*idd*jm*m*p^3*z 2*z 6 + 3*idd*jm*m*p^2*z 2^2 +
      2*idd*jm*m*p^2*z 2*z 6 - 4*idd*jm*m*p*z 10*z 4 + 3*idd*jm*m*p*z 2^2 + 4*idd*jm*m*p*z 2*z 6 -
      4*idd*jm*m*p*z 4*z 6 - 4*idd*jm*m*z 10*z 4 + idd*jm*m*z 2^2 - 4*idd*jm*m*z 4*z 6 - 2*idd*jm*p^3*z
      2*z 6 + 4*idd*jm*p^2*z 10*z 4 - 2*idd*jm*p^2*z 2*z 6 + 4*idd*jm*p^2*z 4*z 6 - 4*idd*jm*z 10*z 4 -
      4*idd*jm*z 4*z 6 + 3*idd*m^3*z 4^2 + idd*m^2*p*z 2^2 - 2*idd*m^2*p*z 2*z 6 - 6*idd*m^2*p*z 4^2 +
      idd*m^2*p*z 6^2 - 4*idd*m^2*z 10*z 4 + idd*m^2*z 2^2 - 2*idd*m^2*z 2*z 6 - 3*idd*m^2*z 4^2 -
      4*idd*m^2*z 4*z 6 + idd*m^2*z 6^2 - 2*idd*m*p^2*z 2^2 + 4*idd*m*p^2*z 2*z 6 + 3*idd*m*p^2*z 4^2 -
      2*idd*m*p^2*z 6^2 + 8*idd*m*p*z 10*z 4 - 3*idd*m*p*z 2^2 + 4*idd*m*p*z 2*z 6 - 3*idd*m*p*z 4^2 +
      8*idd*m*p*z 4*z 6 - idd*m*p*z 6^2 - 2*idd*m*z 2^2 - 6*idd*m*z 4^2 + idd*m*z 6^2 + idd*p^3*z 2^2 -
      2*idd*p^3*z 2*z 6 + idd*p^3*z 6^2 - 4*idd*p^2*z 10*z 4 + 2*idd*p^2*z 2^2 - 2*idd*p^2*z 2*z 6 +
      3*idd*p^2*z 4^2 - 4*idd*p^2*z 4*z 6 - idd*p^2*z 6^2 + 2*idd*p*z 2^2 + 3*idd*p*z 4^2 - 2*idd*p*z 6^2
      + idd*z 2^2 - 4*im*p*z 10*z 6 - 4*im*p*z 6^2 + 2*ip*m*z 2*z 4 - ip*z 2^2 + jm*m^2*p*z 2^2 + jm*m^2*z
      2^2 - jm*m*p^2*z 2^2 - jm*m*p*z 2^2 + m*p*z 2^2 - 2*m*p*z 2*z 6 - 3*m*p*z 4^2 + m*p*z 6^2 + m*z 2^2
      + 2*m*z 2*z 4 - 2*m*z 2*z 6 - 3*m*z 4^2 + m*z 6^2 - p^2*z 2^2 + 2*p^2*z 2*z 6 - 2*p*z 2^2 - 2*p*z
      2*z 4 + 2*p*z 2*z 6 - 4*p*z 4^2 + 12*p*z 6^2 + 4*z 10*z 6 - 2*z 2^2 - 2*z 2*z 4 - 4*z 4^2 + 16*z
      6^2)/4) * h2 +
    ((-4*a*idd*m*z 3*z 4 + 4*a*idd*p*z 3*z 4 + 12*a*im*z 3*z 6 + 4*a*z 3*z 4 - idd*im*p^2*z 6^2 -
      idd*im*p*z 6^2 + idd*ip*jm*z 2^2 + 3*idd*ip*m^2*z 4^2 + 3*idd*ip*m*z 4^2 - idd*ip*z 2^2 +
      idd*jm*p^2*z 2^2 + 3*idd*jm*p*z 2^2 + 3*idd*jm*z 2^2 + 3*idd*m^2*z 4^2 + idd*m*p*z 2^2 - 2*idd*m*p*z
      2*z 6 - 3*idd*m*p*z 4^2 + idd*m*p*z 6^2 - 4*idd*m*z 10*z 4 + idd*m*z 2^2 - 2*idd*m*z 2*z 6 -
      4*idd*m*z 4*z 6 + idd*m*z 6^2 - idd*p^2*z 2^2 + 2*idd*p^2*z 2*z 6 - idd*p^2*z 6^2 + 4*idd*p*z 10*z 4
      - 2*idd*p*z 2^2 + 2*idd*p*z 2*z 6 - 3*idd*p*z 4^2 + 4*idd*p*z 4*z 6 - 2*idd*z 2^2 - 3*idd*z 4^2 +
      idd*z 6^2 + 4*im*z 10*z 6 + 15*im*z 6^2 + ip*jm*z 2^2 + ip*m*z 4^2 + 2*ip*z 2*z 4 + ip*z 4^2 + jm*z
      2^2 + 4*z 10*z 4 + 2*z 2*z 4 + z 4^2 + 4*z 4*z 6)/4) * h4

end
end Ericksen.AppendixJ.Pencil
