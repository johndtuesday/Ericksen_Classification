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

def f0 (m p a : ℂ) (z : V) : ℂ :=
  -6*a*z 0*z 1 - 2*a*z 2*z 3 - 2*a*z 3*z 4*(m*p + m + p)/(p + 1) - a*z 4*z 7/(p + 1) - a*z 3*z 6*(m*p
    + m + p + 2)/(m*(p + 1)) - a*z 6*z 7*(m + 1)/m - 3*z 0^2 - 5*z 0*z 9 - 4*z 10*z 2 + z 10*z 4/(p + 1)
    - z 11*z 3*(2*m*p + 2*m + 2*p + 1)/(p + 1) - z 11*z 7/(p + 1) - 4*z 2*z 6 + z 3^2/(p + 1) - 2*z 3*z
    7*(m*p + m + p)/(p + 1) + 3*z 4*z 6/(2*(p + 1)) + z 2^2*(8*m*p + 1)/(4*p*(m + 1)) + z 2*z 4/(2*p) +
    z 4^2*(m + p + 1)/(4*p*(p + 1)) - z 10*z 6/(m*(p + 1)) + z 6^2*(4*m*p + 4*m + 4*p - 1)/(4*m*(p + 1))

theorem read_f0 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (forceAt (metric s u) bx qx 0) = f0 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin d.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    f0,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv1 : p⁻¹ = ip
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h1 := mul_inv_cancel₀ d.hp
  rw [inv1] at h1
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    ((-4*a*idd^2*im*jm^2*jp*m^4*z 3*z 6 + 8*a*idd^2*im*jm^2*jp*m^3*p*z 3*z 6 -
      8*a*idd^2*im*jm^2*jp*m^3*z 3*z 6 - 4*a*idd^2*im*jm^2*jp*m^2*p^2*z 3*z 6 +
      16*a*idd^2*im*jm^2*jp*m^2*p*z 3*z 6 - 4*a*idd^2*im*jm^2*jp*m^2*z 3*z 6 -
      8*a*idd^2*im*jm^2*jp*m*p^2*z 3*z 6 + 8*a*idd^2*im*jm^2*jp*m*p*z 3*z 6 - 4*a*idd^2*im*jm^2*jp*p^2*z
      3*z 6 + 4*a*idd^2*jm^2*jp*m^4*z 3*z 4 - 8*a*idd^2*jm^2*jp*m^3*p*z 3*z 4 + 8*a*idd^2*jm^2*jp*m^3*z
      3*z 4 - 4*a*idd^2*jm^2*jp*m^3*z 3*z 6 + 4*a*idd^2*jm^2*jp*m^2*p^2*z 3*z 4 -
      16*a*idd^2*jm^2*jp*m^2*p*z 3*z 4 + 8*a*idd^2*jm^2*jp*m^2*p*z 3*z 6 + 4*a*idd^2*jm^2*jp*m^2*z 3*z 4 -
      8*a*idd^2*jm^2*jp*m^2*z 3*z 6 + 8*a*idd^2*jm^2*jp*m*p^2*z 3*z 4 - 4*a*idd^2*jm^2*jp*m*p^2*z 3*z 6 -
      8*a*idd^2*jm^2*jp*m*p*z 3*z 4 + 16*a*idd^2*jm^2*jp*m*p*z 3*z 6 - 4*a*idd^2*jm^2*jp*m*z 3*z 6 +
      4*a*idd^2*jm^2*jp*p^2*z 3*z 4 - 8*a*idd^2*jm^2*jp*p^2*z 3*z 6 + 8*a*idd^2*jm^2*jp*p*z 3*z 6 +
      4*a*idd^2*jm^2*jp*z 3*z 6 + 4*a*idd^2*jm^2*p*z 3*z 6 - 4*a*idd^2*jm^2*z 3*z 6 + 4*a*idd^2*jm*jp*z
      3*z 6 + 8*a*idd^2*jm*m^3*p*z 3*z 4 - 8*a*idd^2*jm*m^2*p^2*z 3*z 4 + 12*a*idd^2*jm*m^2*p*z 2*z 3 +
      16*a*idd^2*jm*m^2*p*z 3*z 4 + 12*a*idd^2*jm*m^2*z 2*z 3 - 12*a*idd^2*jm*m*p^2*z 2*z 3 -
      16*a*idd^2*jm*m*p^2*z 3*z 4 + 8*a*idd^2*jm*m*p*z 3*z 4 + 12*a*idd^2*jm*m*z 2*z 3 -
      12*a*idd^2*jm*p^2*z 2*z 3 - 8*a*idd^2*jm*p^2*z 3*z 4 - 12*a*idd^2*jm*p*z 2*z 3 + 4*a*idd^2*jm*p*z
      3*z 6 - 4*a*idd^2*jm*z 3*z 6 + 4*a*idd^2*jp*z 3*z 6 - 12*a*idd^2*m^2*z 2*z 3 + 12*a*idd^2*m*p*z 2*z
      3 - 12*a*idd^2*m*z 2*z 3 + 12*a*idd^2*p*z 2*z 3 - 4*a*idd^2*z 3*z 6 - 4*a*idd*jm*jp*m^2*z 3*z 4 +
      4*a*idd*jm*jp*m^2*z 4*z 7 + 4*a*idd*jm*jp*m*p*z 3*z 4 - 4*a*idd*jm*jp*m*p*z 4*z 7 -
      4*a*idd*jm*jp*m*z 3*z 4 + 4*a*idd*jm*jp*m*z 4*z 7 + 4*a*idd*jm*jp*p*z 3*z 4 - 4*a*idd*jm*jp*p*z 4*z
      7 - 4*a*idd*jp*z 3*z 6 - 4*a*idd*m*z 3*z 6 - 4*a*idd*p*z 3*z 6 - 4*a*idd*p*z 6*z 7 - 8*a*idd*z 3*z 6
      - 4*a*idd*z 6*z 7 + 4*a*jp*p*z 3*z 6 + 4*a*jp*z 3*z 6 + 4*a*z 6*z 7 - 4*idd^2*im*jm^2*jp*m^4*z 10*z
      6 - 4*idd^2*im*jm^2*jp*m^4*z 6^2 + 8*idd^2*im*jm^2*jp*m^3*p*z 10*z 6 + 8*idd^2*im*jm^2*jp*m^3*p*z
      6^2 - 8*idd^2*im*jm^2*jp*m^3*z 10*z 6 - 8*idd^2*im*jm^2*jp*m^3*z 6^2 - 4*idd^2*im*jm^2*jp*m^2*p^2*z
      10*z 6 - 4*idd^2*im*jm^2*jp*m^2*p^2*z 6^2 + 16*idd^2*im*jm^2*jp*m^2*p*z 10*z 6 +
      16*idd^2*im*jm^2*jp*m^2*p*z 6^2 - 4*idd^2*im*jm^2*jp*m^2*z 10*z 6 - 4*idd^2*im*jm^2*jp*m^2*z 6^2 -
      8*idd^2*im*jm^2*jp*m*p^2*z 10*z 6 - 8*idd^2*im*jm^2*jp*m*p^2*z 6^2 + 8*idd^2*im*jm^2*jp*m*p*z 10*z 6
      + 8*idd^2*im*jm^2*jp*m*p*z 6^2 - 4*idd^2*im*jm^2*jp*p^2*z 10*z 6 - 4*idd^2*im*jm^2*jp*p^2*z 6^2 +
      4*idd^2*jm^2*jp*m^4*z 10*z 4 + 4*idd^2*jm^2*jp*m^4*z 4*z 6 - 8*idd^2*jm^2*jp*m^3*p*z 10*z 4 -
      8*idd^2*jm^2*jp*m^3*p*z 4*z 6 + 8*idd^2*jm^2*jp*m^3*z 10*z 4 - 4*idd^2*jm^2*jp*m^3*z 10*z 6 +
      8*idd^2*jm^2*jp*m^3*z 4*z 6 - 4*idd^2*jm^2*jp*m^3*z 6^2 + 4*idd^2*jm^2*jp*m^2*p^2*z 10*z 4 +
      4*idd^2*jm^2*jp*m^2*p^2*z 4*z 6 - 16*idd^2*jm^2*jp*m^2*p*z 10*z 4 + 8*idd^2*jm^2*jp*m^2*p*z 10*z 6 -
      16*idd^2*jm^2*jp*m^2*p*z 4*z 6 + 8*idd^2*jm^2*jp*m^2*p*z 6^2 + 4*idd^2*jm^2*jp*m^2*z 10*z 4 -
      8*idd^2*jm^2*jp*m^2*z 10*z 6 + 4*idd^2*jm^2*jp*m^2*z 4*z 6 - 8*idd^2*jm^2*jp*m^2*z 6^2 +
      8*idd^2*jm^2*jp*m*p^2*z 10*z 4 - 4*idd^2*jm^2*jp*m*p^2*z 10*z 6 + 8*idd^2*jm^2*jp*m*p^2*z 4*z 6 -
      4*idd^2*jm^2*jp*m*p^2*z 6^2 - 8*idd^2*jm^2*jp*m*p*z 10*z 4 + 16*idd^2*jm^2*jp*m*p*z 10*z 6 -
      8*idd^2*jm^2*jp*m*p*z 4*z 6 + 16*idd^2*jm^2*jp*m*p*z 6^2 - 4*idd^2*jm^2*jp*m*z 10*z 6 -
      4*idd^2*jm^2*jp*m*z 6^2 + 4*idd^2*jm^2*jp*p^2*z 10*z 4 - 8*idd^2*jm^2*jp*p^2*z 10*z 6 +
      4*idd^2*jm^2*jp*p^2*z 4*z 6 - 8*idd^2*jm^2*jp*p^2*z 6^2 + 8*idd^2*jm^2*jp*p*z 10*z 6 +
      8*idd^2*jm^2*jp*p*z 6^2 + 4*idd^2*jm^2*jp*z 10*z 6 + 4*idd^2*jm^2*jp*z 6^2 + 4*idd^2*jm^2*p*z 10*z 6
      + 4*idd^2*jm^2*p*z 6^2 - 4*idd^2*jm^2*z 10*z 6 - 4*idd^2*jm^2*z 6^2 + 4*idd^2*jm*jp*z 10*z 6 +
      4*idd^2*jm*jp*z 6^2 + 8*idd^2*jm*m^3*p*z 11*z 3 + 8*idd^2*jm*m^3*p*z 3*z 7 - 8*idd^2*jm*m^2*p^2*z
      11*z 3 - 8*idd^2*jm*m^2*p^2*z 3*z 7 + 12*idd^2*jm*m^2*p*z 10*z 2 + 16*idd^2*jm*m^2*p*z 11*z 3 +
      12*idd^2*jm*m^2*p*z 2*z 6 + 16*idd^2*jm*m^2*p*z 3*z 7 + 12*idd^2*jm*m^2*z 10*z 2 + 12*idd^2*jm*m^2*z
      2*z 6 - 12*idd^2*jm*m*p^2*z 10*z 2 - 16*idd^2*jm*m*p^2*z 11*z 3 - 12*idd^2*jm*m*p^2*z 2*z 6 -
      16*idd^2*jm*m*p^2*z 3*z 7 + 8*idd^2*jm*m*p*z 11*z 3 + 8*idd^2*jm*m*p*z 3*z 7 + 12*idd^2*jm*m*z 10*z
      2 + 12*idd^2*jm*m*z 2*z 6 - 12*idd^2*jm*p^2*z 10*z 2 - 8*idd^2*jm*p^2*z 11*z 3 - 12*idd^2*jm*p^2*z
      2*z 6 - 8*idd^2*jm*p^2*z 3*z 7 - 12*idd^2*jm*p*z 10*z 2 + 4*idd^2*jm*p*z 10*z 6 - 12*idd^2*jm*p*z
      2*z 6 + 4*idd^2*jm*p*z 6^2 - 4*idd^2*jm*z 10*z 6 - 4*idd^2*jm*z 6^2 + 4*idd^2*jp*z 10*z 6 +
      4*idd^2*jp*z 6^2 - 12*idd^2*m^2*z 10*z 2 - 12*idd^2*m^2*z 2*z 6 + 12*idd^2*m*p*z 10*z 2 +
      12*idd^2*m*p*z 2*z 6 - 12*idd^2*m*z 10*z 2 - 12*idd^2*m*z 2*z 6 + 12*idd^2*p*z 10*z 2 + 12*idd^2*p*z
      2*z 6 - 4*idd^2*z 10*z 6 - 4*idd^2*z 6^2 + idd*im*jp*m*p^2*z 6^2 + idd*im*jp*p^2*z 6^2 -
      2*idd*ip*jm*m^2*z 2*z 4 + 2*idd*ip*jm*m*p*z 2*z 4 - 2*idd*ip*jm*m*z 2*z 4 + 2*idd*ip*jm*p*z 2*z 4 -
      idd*ip*m^2*z 4^2 + idd*ip*m*p*z 2^2 + idd*ip*m*p*z 4^2 - idd*ip*m*z 4^2 + idd*ip*p*z 2^2 +
      idd*ip*p*z 4^2 - 4*idd*jm*jp*m^2*z 11*z 3 + 4*idd*jm*jp*m^2*z 11*z 7 - 4*idd*jm*jp*m^2*z 3^2 -
      8*idd*jm*jp*m^2*z 3*z 7 - 2*idd*jm*jp*m^2*z 4*z 6 + 4*idd*jm*jp*m*p*z 11*z 3 - 4*idd*jm*jp*m*p*z
      11*z 7 + 4*idd*jm*jp*m*p*z 3^2 + 8*idd*jm*jp*m*p*z 3*z 7 + 2*idd*jm*jp*m*p*z 4*z 6 - 4*idd*jm*jp*m*z
      11*z 3 + 4*idd*jm*jp*m*z 11*z 7 - 4*idd*jm*jp*m*z 3^2 - 8*idd*jm*jp*m*z 3*z 7 - 2*idd*jm*jp*m*z 4*z
      6 + 4*idd*jm*jp*p*z 11*z 3 - 4*idd*jm*jp*p*z 11*z 7 + 4*idd*jm*jp*p*z 3^2 + 8*idd*jm*jp*p*z 3*z 7 +
      2*idd*jm*jp*p*z 4*z 6 + idd*jp*p^2*z 6^2 - 4*idd*jp*z 10*z 6 - 5*idd*jp*z 6^2 - 4*idd*m*z 10*z 6 -
      4*idd*m*z 6^2 + 3*idd*p*z 6^2 - 4*idd*z 10*z 6 - 4*jp*p*z 6^2 - 4*jp*z 6^2)/4) * h0 +
    (-(idd*jm^2*m^2*p*z 2^2 + 2*idd*jm^2*m^2*z 2^2 + idd*jm^2*m*p*z 2^2 + 2*idd*jm^2*m*z 2^2 -
      2*idd*jm*m*z 2*z 4 + idd*jm*z 2^2 - 2*idd*jm*z 2*z 4 - idd*m*z 2^2 - idd*z 2^2 + 2*idd*z 2*z 4 +
      8*jm*m*z 2^2 - jp*m*z 4^2)/4) * h1 +
    (-(4*a*idd^2*im*jm*jp*z 3*z 6 + 4*a*idd^2*im*jm*p*z 3*z 6 - 4*a*idd^2*im*jm*z 3*z 6 +
      4*a*idd^2*im*jp*z 3*z 6 + 4*a*idd^2*im*p*z 3*z 6 - 4*a*idd^2*im*z 3*z 6 - 4*a*idd^2*jm*jp*m^3*z 3*z
      4 + 8*a*idd^2*jm*jp*m^2*p*z 3*z 4 - 4*a*idd^2*jm*jp*m^2*z 3*z 4 + 4*a*idd^2*jm*jp*m^2*z 3*z 6 -
      4*a*idd^2*jm*jp*m*p^2*z 3*z 4 + 8*a*idd^2*jm*jp*m*p*z 3*z 4 - 8*a*idd^2*jm*jp*m*p*z 3*z 6 +
      4*a*idd^2*jm*jp*m*z 3*z 6 - 4*a*idd^2*jm*jp*p^2*z 3*z 4 + 4*a*idd^2*jm*jp*p^2*z 3*z 6 -
      8*a*idd^2*jm*jp*p*z 3*z 6 - 4*a*idd^2*jp*m^2*z 3*z 4 + 8*a*idd^2*jp*m*p*z 3*z 4 + 4*a*idd^2*jp*m*z
      3*z 6 - 4*a*idd^2*jp*p^2*z 3*z 4 - 8*a*idd^2*jp*p*z 3*z 6 + 8*a*idd^2*m^3*z 3*z 4 -
      16*a*idd^2*m^2*p*z 3*z 4 + 8*a*idd^2*m^2*z 3*z 4 + 8*a*idd^2*m*p^2*z 3*z 4 - 12*a*idd^2*m*p*z 2*z 3
      - 16*a*idd^2*m*p*z 3*z 4 - 12*a*idd^2*m*z 2*z 3 + 12*a*idd^2*p^2*z 2*z 3 + 8*a*idd^2*p^2*z 3*z 4 +
      12*a*idd^2*p*z 2*z 3 + 4*a*idd*jp*m*z 3*z 4 - 4*a*idd*jp*m*z 4*z 7 - 4*a*idd*jp*p*z 3*z 4 +
      4*a*idd*jp*p*z 4*z 7 + 4*idd^2*im*jm*jp*z 10*z 6 + 4*idd^2*im*jm*jp*z 6^2 + 4*idd^2*im*jm*p*z 10*z 6
      + 4*idd^2*im*jm*p*z 6^2 - 4*idd^2*im*jm*z 10*z 6 - 4*idd^2*im*jm*z 6^2 + 4*idd^2*im*jp*z 10*z 6 +
      4*idd^2*im*jp*z 6^2 + 4*idd^2*im*p*z 10*z 6 + 4*idd^2*im*p*z 6^2 - 4*idd^2*im*z 10*z 6 -
      4*idd^2*im*z 6^2 - 4*idd^2*jm*jp*m^3*z 10*z 4 - 4*idd^2*jm*jp*m^3*z 4*z 6 + 8*idd^2*jm*jp*m^2*p*z
      10*z 4 + 8*idd^2*jm*jp*m^2*p*z 4*z 6 - 4*idd^2*jm*jp*m^2*z 10*z 4 + 4*idd^2*jm*jp*m^2*z 10*z 6 -
      4*idd^2*jm*jp*m^2*z 4*z 6 + 4*idd^2*jm*jp*m^2*z 6^2 - 4*idd^2*jm*jp*m*p^2*z 10*z 4 -
      4*idd^2*jm*jp*m*p^2*z 4*z 6 + 8*idd^2*jm*jp*m*p*z 10*z 4 - 8*idd^2*jm*jp*m*p*z 10*z 6 +
      8*idd^2*jm*jp*m*p*z 4*z 6 - 8*idd^2*jm*jp*m*p*z 6^2 + 4*idd^2*jm*jp*m*z 10*z 6 + 4*idd^2*jm*jp*m*z
      6^2 - 4*idd^2*jm*jp*p^2*z 10*z 4 + 4*idd^2*jm*jp*p^2*z 10*z 6 - 4*idd^2*jm*jp*p^2*z 4*z 6 +
      4*idd^2*jm*jp*p^2*z 6^2 - 8*idd^2*jm*jp*p*z 10*z 6 - 8*idd^2*jm*jp*p*z 6^2 - 4*idd^2*jp*m^2*z 10*z 4
      - 4*idd^2*jp*m^2*z 4*z 6 + 8*idd^2*jp*m*p*z 10*z 4 + 8*idd^2*jp*m*p*z 4*z 6 + 4*idd^2*jp*m*z 10*z 6
      + 4*idd^2*jp*m*z 6^2 - 4*idd^2*jp*p^2*z 10*z 4 - 4*idd^2*jp*p^2*z 4*z 6 - 8*idd^2*jp*p*z 10*z 6 -
      8*idd^2*jp*p*z 6^2 + 8*idd^2*m^3*z 11*z 3 + 8*idd^2*m^3*z 3*z 7 - 16*idd^2*m^2*p*z 11*z 3 -
      16*idd^2*m^2*p*z 3*z 7 + 8*idd^2*m^2*z 11*z 3 + 8*idd^2*m^2*z 3*z 7 + 8*idd^2*m*p^2*z 11*z 3 +
      8*idd^2*m*p^2*z 3*z 7 - 12*idd^2*m*p*z 10*z 2 - 16*idd^2*m*p*z 11*z 3 - 12*idd^2*m*p*z 2*z 6 -
      16*idd^2*m*p*z 3*z 7 - 12*idd^2*m*z 10*z 2 - 12*idd^2*m*z 2*z 6 + 12*idd^2*p^2*z 10*z 2 +
      8*idd^2*p^2*z 11*z 3 + 12*idd^2*p^2*z 2*z 6 + 8*idd^2*p^2*z 3*z 7 + 12*idd^2*p*z 10*z 2 +
      12*idd^2*p*z 2*z 6 + idd*ip*jm*m*z 2^2 + 2*idd*ip*m*z 2*z 4 + idd*jm*m*p*z 2^2 + 2*idd*jm*m*z 2^2 -
      idd*jp*m^2*z 4^2 + idd*jp*m*p*z 4^2 + idd*jp*m*p*z 6^2 + 4*idd*jp*m*z 11*z 3 - 4*idd*jp*m*z 11*z 7 +
      4*idd*jp*m*z 3^2 + 8*idd*jp*m*z 3*z 7 + 2*idd*jp*m*z 4*z 6 + idd*jp*m*z 6^2 - 4*idd*jp*p*z 11*z 3 +
      4*idd*jp*p*z 11*z 7 - 4*idd*jp*p*z 3^2 - 8*idd*jp*p*z 3*z 7 - 2*idd*jp*p*z 4*z 6 - 8*idd*p*z 2^2 +
      idd*z 2^2 - 2*idd*z 2*z 4 + 8*z 2^2)/4) * h2 +
    ((-4*a*idd^2*im*jm^2*p*z 3*z 6 + 4*a*idd^2*im*jm^2*z 3*z 6 - 4*a*idd^2*im*z 3*z 6 -
      4*a*idd^2*jm^2*p*z 3*z 6 + 4*a*idd^2*jm^2*z 3*z 6 - 4*a*idd^2*jm*p*z 3*z 6 + 4*a*idd^2*jm*z 3*z 6 -
      4*a*idd^2*m*z 3*z 4 + 4*a*idd^2*p*z 3*z 4 + 4*a*idd^2*z 3*z 6 + 4*a*idd*im*z 3*z 6 - 4*a*idd*z 3*z 4
      + 4*a*im*z 3*z 6 + 8*a*m*z 3*z 4 + 8*a*z 3*z 4 + 4*a*z 3*z 6 - 4*idd^2*im*jm^2*p*z 10*z 6 -
      4*idd^2*im*jm^2*p*z 6^2 + 4*idd^2*im*jm^2*z 10*z 6 + 4*idd^2*im*jm^2*z 6^2 - 4*idd^2*im*z 10*z 6 -
      4*idd^2*im*z 6^2 - 4*idd^2*jm^2*p*z 10*z 6 - 4*idd^2*jm^2*p*z 6^2 + 4*idd^2*jm^2*z 10*z 6 +
      4*idd^2*jm^2*z 6^2 - 4*idd^2*jm*p*z 10*z 6 - 4*idd^2*jm*p*z 6^2 + 4*idd^2*jm*z 10*z 6 + 4*idd^2*jm*z
      6^2 - 4*idd^2*m*z 10*z 4 - 4*idd^2*m*z 4*z 6 + 4*idd^2*p*z 10*z 4 + 4*idd^2*p*z 4*z 6 + 4*idd^2*z
      10*z 6 + 4*idd^2*z 6^2 + idd*im*p*z 6^2 + 4*idd*im*z 10*z 6 + 4*idd*im*z 6^2 - idd*m*z 6^2 + idd*p*z
      6^2 - 4*idd*z 10*z 4 - 4*idd*z 4*z 6 - idd*z 6^2 - 4*im*z 6^2 - ip*m*z 4^2 - ip*z 4^2 + 8*m*z 11*z 3
      + 8*m*z 3*z 7 + 8*z 11*z 3 + 8*z 3*z 7 - 4*z 6^2)/4) * h3 +
    ((4*a*idd*im*jp*z 3*z 6 - 4*a*idd*im*z 3*z 6 - 4*a*idd*jp*m*z 3*z 4 - 4*a*idd*jp*z 3*z 4 +
      4*a*idd*jp*z 3*z 6 + 8*a*idd*m^2*z 3*z 4 - 8*a*idd*m*p*z 3*z 4 + 12*a*idd*m*z 2*z 3 + 8*a*idd*m*z
      3*z 4 - 12*a*idd*p*z 2*z 3 - 8*a*idd*p*z 3*z 4 + 4*a*idd*z 3*z 4 - 4*a*im*jp*z 3*z 6 - 4*a*im*z 3*z
      6 - 4*a*im*z 6*z 7 + 8*a*jp*z 3*z 4 - 4*a*jp*z 4*z 7 - 8*a*m*z 3*z 4 - 12*a*z 2*z 3 - 8*a*z 3*z 4 -
      4*a*z 3*z 6 - 4*a*z 6*z 7 + 4*idd*im*jp*z 10*z 6 + 4*idd*im*jp*z 6^2 - 4*idd*im*z 10*z 6 -
      4*idd*im*z 6^2 - 4*idd*jp*m*z 10*z 4 - 4*idd*jp*m*z 4*z 6 - 4*idd*jp*z 10*z 4 + 4*idd*jp*z 10*z 6 -
      4*idd*jp*z 4*z 6 + 4*idd*jp*z 6^2 + 8*idd*m^2*z 11*z 3 + 8*idd*m^2*z 3*z 7 - 8*idd*m*p*z 11*z 3 -
      8*idd*m*p*z 3*z 7 + 12*idd*m*z 10*z 2 + 8*idd*m*z 11*z 3 + 12*idd*m*z 2*z 6 + 8*idd*m*z 3*z 7 -
      12*idd*p*z 10*z 2 - 8*idd*p*z 11*z 3 - 12*idd*p*z 2*z 6 - 8*idd*p*z 3*z 7 + 4*idd*z 10*z 4 + 4*idd*z
      4*z 6 - 4*im*jp*z 10*z 6 - 5*im*jp*z 6^2 + 4*im*z 6^2 + ip*jm*z 2^2 + ip*m*z 4^2 + 2*ip*z 2*z 4 +
      ip*z 4^2 - 8*jm*z 2^2 - jp*m*z 4^2 + 4*jp*z 10*z 4 + 4*jp*z 11*z 3 - 4*jp*z 11*z 7 + 4*jp*z 3^2 +
      8*jp*z 3*z 7 + 6*jp*z 4*z 6 - 8*m*z 11*z 3 - 8*m*z 3*z 7 - 12*z 10*z 2 - 8*z 11*z 3 + 8*z 2^2 - 12*z
      2*z 6 - 8*z 3*z 7 + 4*z 6^2)/4) * h4

def f1 (m p a : ℂ) (z : V) : ℂ :=
  -5*a*p*z 4*z 6/(2*(p + 1)) - a*p*z 7^2/(p + 1) - a*z 1^2 - 3*a*z 2^2/(4*(m + 1)) - 5*a*z 2*z 4/2 -
    7*a*z 4^2*(m + p + 1)/(4*(p + 1)) + 3*a*p*z 6^2/(4*m*(p + 1)) + p*z 10*z 3/(p + 1) - p*z 10*z 7/(p +
    1) - p*z 11*z 6/(p + 1) + p*z 3*z 6/(p + 1) - 2*p*z 6*z 7/(p + 1) - 2*z 0*z 1 - 3*z 1*z 9 - 4*z 11*z
    2 - z 11*z 4*(m + p + 1)/(p + 1) - 3*z 2*z 7 - z 4*z 7*(m + p + 1)/(p + 1)

theorem read_f1 (d : Data s u m p) (a : ℂ) (z : V) (e : Quiet z) :
    quad a z (forceAt (metric s u) bx qx 1) = f1 m p a z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin d.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    f1,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl,
    e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  try generalize inv0 : m⁻¹ = im
  try generalize inv2 : (m+1)⁻¹ = jm
  try generalize inv3 : (p+1)⁻¹ = jp
  try generalize inv4 : (p-m)⁻¹ = idd
  have h0 := mul_inv_cancel₀ d.hm
  rw [inv0] at h0
  have h2 := mul_inv_cancel₀ d.jm
  rw [inv2] at h2
  have h3 := mul_inv_cancel₀ d.jp
  rw [inv3] at h3
  have h4 := mul_inv_cancel₀ d.hd
  rw [inv4] at h4
  linear_combination
    (-idd*(4*a*idd*im*jm^2*jp*m^5*p*z 4*z 6 - 8*a*idd*im*jm^2*jp*m^4*p^2*z 4*z 6 +
      8*a*idd*im*jm^2*jp*m^4*p*z 4*z 6 + 4*a*idd*im*jm^2*jp*m^3*p^3*z 4*z 6 -
      16*a*idd*im*jm^2*jp*m^3*p^2*z 4*z 6 + 4*a*idd*im*jm^2*jp*m^3*p*z 4*z 6 +
      8*a*idd*im*jm^2*jp*m^2*p^3*z 4*z 6 - 8*a*idd*im*jm^2*jp*m^2*p^2*z 4*z 6 + 4*a*idd*im*jm^2*jp*m*p^3*z
      4*z 6 - 12*a*idd*im*m^3*p*z 2*z 4 + 12*a*idd*im*m^2*p^2*z 2*z 4 - 12*a*idd*im*m^2*p*z 2*z 4 +
      12*a*idd*im*m*p^2*z 2*z 4 - 4*a*idd*jm^2*jp*m^5*p*z 4^2 + 8*a*idd*jm^2*jp*m^4*p^2*z 4^2 -
      8*a*idd*jm^2*jp*m^4*p*z 4^2 + 4*a*idd*jm^2*jp*m^4*p*z 4*z 6 - 4*a*idd*jm^2*jp*m^3*p^3*z 4^2 +
      16*a*idd*jm^2*jp*m^3*p^2*z 4^2 - 8*a*idd*jm^2*jp*m^3*p^2*z 4*z 6 - 4*a*idd*jm^2*jp*m^3*p*z 4^2 +
      8*a*idd*jm^2*jp*m^3*p*z 4*z 6 - 8*a*idd*jm^2*jp*m^2*p^3*z 4^2 + 4*a*idd*jm^2*jp*m^2*p^3*z 4*z 6 +
      8*a*idd*jm^2*jp*m^2*p^2*z 4^2 - 16*a*idd*jm^2*jp*m^2*p^2*z 4*z 6 + 4*a*idd*jm^2*jp*m^2*p*z 4*z 6 -
      4*a*idd*jm^2*jp*m*p^3*z 4^2 + 8*a*idd*jm^2*jp*m*p^3*z 4*z 6 - 8*a*idd*jm^2*jp*m*p^2*z 4*z 6 +
      4*a*idd*jm^2*jp*p^3*z 4*z 6 + 12*a*idd*jm*m^3*p*z 2*z 4 + 12*a*idd*jm*m^3*z 2*z 4 -
      12*a*idd*jm*m^2*p^2*z 2*z 4 + 12*a*idd*jm*m^2*z 2*z 4 - 12*a*idd*jm*m*p^2*z 2*z 4 -
      12*a*idd*jm*m*p*z 2*z 4 - 12*a*idd*m^2*p*z 2*z 4 + 12*a*idd*m*p^2*z 2*z 4 - 12*a*idd*m*p*z 2*z 4 +
      12*a*idd*p^2*z 2*z 4 + 3*a*im*jm*jp*m^2*p*z 6^2 - 3*a*im*jm*jp*m*p^2*z 6^2 + 3*a*im*jm*jp*m*p*z 6^2
      - 3*a*im*jm*jp*p^2*z 6^2 - 6*a*jm*jp*m^2*p*z 4*z 6 - 4*a*jm*jp*m^2*p*z 7^2 + 3*a*jm*jp*m*p^2*z 4^2 +
      6*a*jm*jp*m*p^2*z 4*z 6 + 4*a*jm*jp*m*p^2*z 7^2 + 3*a*jm*jp*m*p*z 4^2 - 6*a*jm*jp*m*p*z 4*z 6 +
      3*a*jm*jp*m*p*z 6^2 - 4*a*jm*jp*m*p*z 7^2 + 3*a*jm*jp*p^2*z 4^2 + 6*a*jm*jp*p^2*z 4*z 6 -
      3*a*jm*jp*p^2*z 6^2 + 4*a*jm*jp*p^2*z 7^2 + 3*a*jm*jp*p*z 4^2 + 3*a*jm*jp*p*z 6^2 + 3*a*jm*jp*z 6^2
      + 3*a*jm*p*z 6^2 - 3*a*jm*z 6^2 + 3*a*jp*z 6^2 - 4*a*m^2*z 4^2 + 4*a*m*p*z 4^2 - 4*a*m*z 4^2 +
      3*a*p*z 2^2 + 4*a*p*z 4^2 - 3*a*z 6^2 + 4*idd*im*jm^2*jp*m^5*p*z 11*z 6 + 4*idd*im*jm^2*jp*m^5*p*z
      6*z 7 - 8*idd*im*jm^2*jp*m^4*p^2*z 11*z 6 - 8*idd*im*jm^2*jp*m^4*p^2*z 6*z 7 +
      8*idd*im*jm^2*jp*m^4*p*z 11*z 6 + 8*idd*im*jm^2*jp*m^4*p*z 6*z 7 + 4*idd*im*jm^2*jp*m^3*p^3*z 11*z 6
      + 4*idd*im*jm^2*jp*m^3*p^3*z 6*z 7 - 16*idd*im*jm^2*jp*m^3*p^2*z 11*z 6 -
      16*idd*im*jm^2*jp*m^3*p^2*z 6*z 7 + 4*idd*im*jm^2*jp*m^3*p*z 11*z 6 + 4*idd*im*jm^2*jp*m^3*p*z 6*z 7
      + 8*idd*im*jm^2*jp*m^2*p^3*z 11*z 6 + 8*idd*im*jm^2*jp*m^2*p^3*z 6*z 7 - 8*idd*im*jm^2*jp*m^2*p^2*z
      11*z 6 - 8*idd*im*jm^2*jp*m^2*p^2*z 6*z 7 + 4*idd*im*jm^2*jp*m*p^3*z 11*z 6 +
      4*idd*im*jm^2*jp*m*p^3*z 6*z 7 - 12*idd*im*m^3*p*z 11*z 2 - 12*idd*im*m^3*p*z 2*z 7 +
      12*idd*im*m^2*p^2*z 11*z 2 + 12*idd*im*m^2*p^2*z 2*z 7 - 12*idd*im*m^2*p*z 11*z 2 -
      12*idd*im*m^2*p*z 2*z 7 + 12*idd*im*m*p^2*z 11*z 2 + 12*idd*im*m*p^2*z 2*z 7 - 4*idd*jm^2*jp*m^5*p*z
      11*z 4 - 4*idd*jm^2*jp*m^5*p*z 4*z 7 + 8*idd*jm^2*jp*m^4*p^2*z 11*z 4 + 8*idd*jm^2*jp*m^4*p^2*z 4*z
      7 - 8*idd*jm^2*jp*m^4*p*z 11*z 4 + 4*idd*jm^2*jp*m^4*p*z 11*z 6 - 8*idd*jm^2*jp*m^4*p*z 4*z 7 +
      4*idd*jm^2*jp*m^4*p*z 6*z 7 - 4*idd*jm^2*jp*m^3*p^3*z 11*z 4 - 4*idd*jm^2*jp*m^3*p^3*z 4*z 7 +
      16*idd*jm^2*jp*m^3*p^2*z 11*z 4 - 8*idd*jm^2*jp*m^3*p^2*z 11*z 6 + 16*idd*jm^2*jp*m^3*p^2*z 4*z 7 -
      8*idd*jm^2*jp*m^3*p^2*z 6*z 7 - 4*idd*jm^2*jp*m^3*p*z 11*z 4 + 8*idd*jm^2*jp*m^3*p*z 11*z 6 -
      4*idd*jm^2*jp*m^3*p*z 4*z 7 + 8*idd*jm^2*jp*m^3*p*z 6*z 7 - 8*idd*jm^2*jp*m^2*p^3*z 11*z 4 +
      4*idd*jm^2*jp*m^2*p^3*z 11*z 6 - 8*idd*jm^2*jp*m^2*p^3*z 4*z 7 + 4*idd*jm^2*jp*m^2*p^3*z 6*z 7 +
      8*idd*jm^2*jp*m^2*p^2*z 11*z 4 - 16*idd*jm^2*jp*m^2*p^2*z 11*z 6 + 8*idd*jm^2*jp*m^2*p^2*z 4*z 7 -
      16*idd*jm^2*jp*m^2*p^2*z 6*z 7 + 4*idd*jm^2*jp*m^2*p*z 11*z 6 + 4*idd*jm^2*jp*m^2*p*z 6*z 7 -
      4*idd*jm^2*jp*m*p^3*z 11*z 4 + 8*idd*jm^2*jp*m*p^3*z 11*z 6 - 4*idd*jm^2*jp*m*p^3*z 4*z 7 +
      8*idd*jm^2*jp*m*p^3*z 6*z 7 - 8*idd*jm^2*jp*m*p^2*z 11*z 6 - 8*idd*jm^2*jp*m*p^2*z 6*z 7 +
      4*idd*jm^2*jp*p^3*z 11*z 6 + 4*idd*jm^2*jp*p^3*z 6*z 7 + 12*idd*jm*m^3*p*z 11*z 2 +
      12*idd*jm*m^3*p*z 2*z 7 + 12*idd*jm*m^3*z 11*z 2 + 12*idd*jm*m^3*z 2*z 7 - 12*idd*jm*m^2*p^2*z 11*z
      2 - 12*idd*jm*m^2*p^2*z 2*z 7 + 12*idd*jm*m^2*z 11*z 2 + 12*idd*jm*m^2*z 2*z 7 - 12*idd*jm*m*p^2*z
      11*z 2 - 12*idd*jm*m*p^2*z 2*z 7 - 12*idd*jm*m*p*z 11*z 2 - 12*idd*jm*m*p*z 2*z 7 - 12*idd*m^2*p*z
      11*z 2 - 12*idd*m^2*p*z 2*z 7 + 12*idd*m*p^2*z 11*z 2 + 12*idd*m*p^2*z 2*z 7 - 12*idd*m*p*z 11*z 2 -
      12*idd*m*p*z 2*z 7 + 12*idd*p^2*z 11*z 2 + 12*idd*p^2*z 2*z 7 + 4*jm*jp*m^2*p*z 10*z 3 -
      4*jm*jp*m^2*p*z 10*z 7 + 4*jm*jp*m^2*p*z 3*z 6 - 4*jm*jp*m^2*p*z 6*z 7 - 4*jm*jp*m*p^2*z 10*z 3 +
      4*jm*jp*m*p^2*z 10*z 7 - 4*jm*jp*m*p^2*z 3*z 6 + 4*jm*jp*m*p^2*z 6*z 7 + 4*jm*jp*m*p*z 10*z 3 -
      4*jm*jp*m*p*z 10*z 7 + 4*jm*jp*m*p*z 3*z 6 - 4*jm*jp*m*p*z 6*z 7 - 4*jm*jp*p^2*z 10*z 3 +
      4*jm*jp*p^2*z 10*z 7 - 4*jm*jp*p^2*z 3*z 6 + 4*jm*jp*p^2*z 6*z 7 - 4*m^2*z 11*z 4 - 4*m^2*z 4*z 7 +
      4*m*p*z 11*z 4 + 4*m*p*z 4*z 7 - 4*m*z 11*z 4 - 4*m*z 4*z 7 + 4*p*z 11*z 4 + 4*p*z 4*z 7)/4) * h0 +
    (idd*(4*a*idd*jm*jp*m^4*p*z 4^2 - 8*a*idd*jm*jp*m^3*p^2*z 4^2 + 4*a*idd*jm*jp*m^3*p*z 4^2 -
      4*a*idd*jm*jp*m^3*p*z 4*z 6 + 4*a*idd*jm*jp*m^2*p^3*z 4^2 - 8*a*idd*jm*jp*m^2*p^2*z 4^2 +
      8*a*idd*jm*jp*m^2*p^2*z 4*z 6 - 4*a*idd*jm*jp*m^2*p*z 4*z 6 + 4*a*idd*jm*jp*m*p^3*z 4^2 -
      4*a*idd*jm*jp*m*p^3*z 4*z 6 + 8*a*idd*jm*jp*m*p^2*z 4*z 6 - 4*a*idd*jm*jp*p^3*z 4*z 6 +
      4*a*idd*jp*m^3*p*z 4^2 - 8*a*idd*jp*m^2*p^2*z 4^2 - 4*a*idd*jp*m^2*p*z 4*z 6 + 4*a*idd*jp*m*p^3*z
      4^2 + 8*a*idd*jp*m*p^2*z 4*z 6 - 4*a*idd*jp*p^3*z 4*z 6 - 12*a*idd*m^2*p*z 2*z 4 - 12*a*idd*m^2*z
      2*z 4 + 12*a*idd*m*p^2*z 2*z 4 + 12*a*idd*m*p*z 2*z 4 + 3*a*im*jp*z 6^2 + 3*a*im*p*z 6^2 - 3*a*im*z
      6^2 + 6*a*jp*m*p*z 4*z 6 + 4*a*jp*m*p*z 7^2 - 3*a*jp*p^2*z 4^2 - 6*a*jp*p^2*z 4*z 6 - 4*a*jp*p^2*z
      7^2 - 3*a*jp*p*z 4^2 - 3*a*jp*p*z 6^2 + 3*a*p*z 2^2 + 4*idd*jm*jp*m^4*p*z 11*z 4 +
      4*idd*jm*jp*m^4*p*z 4*z 7 - 8*idd*jm*jp*m^3*p^2*z 11*z 4 - 8*idd*jm*jp*m^3*p^2*z 4*z 7 +
      4*idd*jm*jp*m^3*p*z 11*z 4 - 4*idd*jm*jp*m^3*p*z 11*z 6 + 4*idd*jm*jp*m^3*p*z 4*z 7 -
      4*idd*jm*jp*m^3*p*z 6*z 7 + 4*idd*jm*jp*m^2*p^3*z 11*z 4 + 4*idd*jm*jp*m^2*p^3*z 4*z 7 -
      8*idd*jm*jp*m^2*p^2*z 11*z 4 + 8*idd*jm*jp*m^2*p^2*z 11*z 6 - 8*idd*jm*jp*m^2*p^2*z 4*z 7 +
      8*idd*jm*jp*m^2*p^2*z 6*z 7 - 4*idd*jm*jp*m^2*p*z 11*z 6 - 4*idd*jm*jp*m^2*p*z 6*z 7 +
      4*idd*jm*jp*m*p^3*z 11*z 4 - 4*idd*jm*jp*m*p^3*z 11*z 6 + 4*idd*jm*jp*m*p^3*z 4*z 7 -
      4*idd*jm*jp*m*p^3*z 6*z 7 + 8*idd*jm*jp*m*p^2*z 11*z 6 + 8*idd*jm*jp*m*p^2*z 6*z 7 -
      4*idd*jm*jp*p^3*z 11*z 6 - 4*idd*jm*jp*p^3*z 6*z 7 + 4*idd*jp*m^3*p*z 11*z 4 + 4*idd*jp*m^3*p*z 4*z
      7 - 8*idd*jp*m^2*p^2*z 11*z 4 - 8*idd*jp*m^2*p^2*z 4*z 7 - 4*idd*jp*m^2*p*z 11*z 6 -
      4*idd*jp*m^2*p*z 6*z 7 + 4*idd*jp*m*p^3*z 11*z 4 + 4*idd*jp*m*p^3*z 4*z 7 + 8*idd*jp*m*p^2*z 11*z 6
      + 8*idd*jp*m*p^2*z 6*z 7 - 4*idd*jp*p^3*z 11*z 6 - 4*idd*jp*p^3*z 6*z 7 - 12*idd*m^2*p*z 11*z 2 -
      12*idd*m^2*p*z 2*z 7 - 12*idd*m^2*z 11*z 2 - 12*idd*m^2*z 2*z 7 + 12*idd*m*p^2*z 11*z 2 +
      12*idd*m*p^2*z 2*z 7 + 12*idd*m*p*z 11*z 2 + 12*idd*m*p*z 2*z 7 - 4*jp*m*p*z 10*z 3 + 4*jp*m*p*z
      10*z 7 - 4*jp*m*p*z 3*z 6 + 4*jp*m*p*z 6*z 7 + 4*jp*p^2*z 10*z 3 - 4*jp*p^2*z 10*z 7 + 4*jp*p^2*z
      3*z 6 - 4*jp*p^2*z 6*z 7)/4) * h2 +
    ((4*a*idd^2*m^3*z 4^2 - 8*a*idd^2*m^2*p*z 4^2 + 4*a*idd^2*m^2*z 4^2 - 4*a*idd^2*m^2*z 4*z 6 +
      4*a*idd^2*m*p^2*z 4^2 - 4*a*idd^2*m*p*z 4^2 + 8*a*idd^2*m*p*z 4*z 6 - 4*a*idd^2*m*z 4*z 6 -
      4*a*idd^2*p^2*z 4*z 6 + 4*a*idd^2*p*z 4*z 6 + 3*a*idd*im*jm*p*z 6^2 - 3*a*idd*im*jm*z 6^2 +
      3*a*idd*im*z 6^2 + 3*a*idd*jm*p*z 6^2 - 3*a*idd*jm*z 6^2 + 7*a*idd*m*z 4^2 + 6*a*idd*m*z 4*z 6 +
      4*a*idd*m*z 7^2 - 3*a*idd*p*z 4^2 - 6*a*idd*p*z 4*z 6 - 4*a*idd*p*z 7^2 - 4*a*idd*z 4*z 6 -
      3*a*idd*z 6^2 - 3*a*im*z 6^2 + 7*a*z 4^2 + 10*a*z 4*z 6 + 4*a*z 7^2 + 4*idd^2*m^3*z 11*z 4 +
      4*idd^2*m^3*z 4*z 7 - 8*idd^2*m^2*p*z 11*z 4 - 8*idd^2*m^2*p*z 4*z 7 + 4*idd^2*m^2*z 11*z 4 -
      4*idd^2*m^2*z 11*z 6 + 4*idd^2*m^2*z 4*z 7 - 4*idd^2*m^2*z 6*z 7 + 4*idd^2*m*p^2*z 11*z 4 +
      4*idd^2*m*p^2*z 4*z 7 - 4*idd^2*m*p*z 11*z 4 + 8*idd^2*m*p*z 11*z 6 - 4*idd^2*m*p*z 4*z 7 +
      8*idd^2*m*p*z 6*z 7 - 4*idd^2*m*z 11*z 6 - 4*idd^2*m*z 6*z 7 - 4*idd^2*p^2*z 11*z 6 - 4*idd^2*p^2*z
      6*z 7 + 4*idd^2*p*z 11*z 6 + 4*idd^2*p*z 6*z 7 - 4*idd*m*z 10*z 3 + 4*idd*m*z 10*z 7 + 4*idd*m*z
      11*z 4 - 4*idd*m*z 3*z 6 + 4*idd*m*z 4*z 7 + 4*idd*m*z 6*z 7 + 4*idd*p*z 10*z 3 - 4*idd*p*z 10*z 7 +
      4*idd*p*z 3*z 6 - 4*idd*p*z 6*z 7 - 4*idd*z 11*z 6 - 4*idd*z 6*z 7 - 4*z 10*z 3 + 4*z 10*z 7 + 4*z
      11*z 4 + 4*z 11*z 6 - 4*z 3*z 6 + 4*z 4*z 7 + 8*z 6*z 7)/4) * h3 +
    (-(-4*a*idd*jp*m^2*z 4^2 - 4*a*idd*jp*m*z 4^2 + 4*a*idd*jp*m*z 4*z 6 + 4*a*idd*jp*z 4*z 6 +
      4*a*idd*m^2*z 4^2 - 4*a*idd*m*p*z 4^2 - 12*a*idd*m*z 2*z 4 + 4*a*idd*m*z 4^2 - 4*a*idd*m*z 4*z 6 +
      12*a*idd*p*z 2*z 4 + 4*a*idd*p*z 4*z 6 - 4*a*idd*z 4*z 6 + 3*a*im*jp*z 6^2 - 3*a*im*z 6^2 + 3*a*jm*z
      2^2 + 7*a*jp*m*z 4^2 - 10*a*jp*z 4*z 6 - 4*a*jp*z 7^2 + 12*a*z 2*z 4 + 7*a*z 4^2 + 10*a*z 4*z 6 +
      4*a*z 7^2 - 4*idd*jp*m^2*z 11*z 4 - 4*idd*jp*m^2*z 4*z 7 - 4*idd*jp*m*z 11*z 4 + 4*idd*jp*m*z 11*z 6
      - 4*idd*jp*m*z 4*z 7 + 4*idd*jp*m*z 6*z 7 + 4*idd*jp*z 11*z 6 + 4*idd*jp*z 6*z 7 + 4*idd*m^2*z 11*z
      4 + 4*idd*m^2*z 4*z 7 - 4*idd*m*p*z 11*z 4 - 4*idd*m*p*z 4*z 7 - 12*idd*m*z 11*z 2 + 4*idd*m*z 11*z
      4 - 4*idd*m*z 11*z 6 - 12*idd*m*z 2*z 7 + 4*idd*m*z 4*z 7 - 4*idd*m*z 6*z 7 + 12*idd*p*z 11*z 2 +
      4*idd*p*z 11*z 6 + 12*idd*p*z 2*z 7 + 4*idd*p*z 6*z 7 - 4*idd*z 11*z 6 - 4*idd*z 6*z 7 + 4*jp*m*z
      11*z 4 + 4*jp*m*z 4*z 7 + 4*jp*z 10*z 3 - 4*jp*z 10*z 7 - 4*jp*z 11*z 6 + 4*jp*z 3*z 6 - 8*jp*z 6*z
      7 - 4*z 10*z 3 + 4*z 10*z 7 + 12*z 11*z 2 + 4*z 11*z 4 + 4*z 11*z 6 + 12*z 2*z 7 - 4*z 3*z 6 + 4*z
      4*z 7 + 8*z 6*z 7)/4) * h4

end
end Ericksen.AppendixJ.Pencil
