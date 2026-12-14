import AppendixJ.PencilChart
import AppendixJ.NormalValues

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Section Normal
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def lift2 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 4 - 2*m*z 3 - 4*m*z 7 - 8*m*z 11 - 4*a^2*(m⁻¹)*z 3 - 2*a^2*(m⁻¹)*z 7 - 4*a^2*z 3 - 2*a^2*z 7 -
    2*a*(m⁻¹)*z 6 - 8*a*(m⁻¹)*z 10 - 2*a*z 4 - 2*a*z 6 - 8*a*z 10 - 2*z 3 - 4*z 7 - 8*z 11

theorem read_lift2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 2 = lift2 m p a z := by
  simp only [forceLin]
  unfold lift2
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-4*((p - m)⁻¹)*m^3*a^2*(m⁻¹)*z 3 - 2*((p - m)⁻¹)*m^3*a^2*(m⁻¹)*z 7 + 4*((p - m)⁻¹)*m^3*a^2*((m + 1)⁻¹)*z
    3 + 2*((p - m)⁻¹)*m^3*a^2*((m + 1)⁻¹)*z 7 - 2*((p - m)⁻¹)*m^3*((m + 1)⁻¹)*z 3 - 4*((p -
    m)⁻¹)*m^3*((m + 1)⁻¹)*z 7 - 8*((p - m)⁻¹)*m^2*a^2*(m⁻¹)*z 3 - 4*((p - m)⁻¹)*m^2*a^2*(m⁻¹)*z 7 +
    12*((p - m)⁻¹)*m^2*a^2*((m + 1)⁻¹)*z 3 + 6*((p - m)⁻¹)*m^2*a^2*((m + 1)⁻¹)*z 7 - 4*((p -
    m)⁻¹)*m^2*a^2*z 3 - 2*((p - m)⁻¹)*m^2*a^2*z 7 - 6*((p - m)⁻¹)*m^2*((m + 1)⁻¹)*z 3 - 12*((p -
    m)⁻¹)*m^2*((m + 1)⁻¹)*z 7 + 2*((p - m)⁻¹)*m^2*z 3 + 4*((p - m)⁻¹)*m^2*z 7 - 4*((p -
    m)⁻¹)*m*a^2*(m⁻¹)*z 3 - 2*((p - m)⁻¹)*m*a^2*(m⁻¹)*z 7 + 12*((p - m)⁻¹)*m*a^2*((m + 1)⁻¹)*z 3 + 6*((p
    - m)⁻¹)*m*a^2*((m + 1)⁻¹)*z 7 - 8*((p - m)⁻¹)*m*a^2*z 3 - 4*((p - m)⁻¹)*m*a^2*z 7 - 6*((p -
    m)⁻¹)*m*((m + 1)⁻¹)*z 3 - 12*((p - m)⁻¹)*m*((m + 1)⁻¹)*z 7 + 4*((p - m)⁻¹)*m*z 3 + 8*((p - m)⁻¹)*m*z
    7 + 4*((p - m)⁻¹)*a^2*((m + 1)⁻¹)*z 3 + 2*((p - m)⁻¹)*a^2*((m + 1)⁻¹)*z 7 - 4*((p - m)⁻¹)*a^2*z 3 -
    2*((p - m)⁻¹)*a^2*z 7 - 2*((p - m)⁻¹)*((m + 1)⁻¹)*z 3 - 4*((p - m)⁻¹)*((m + 1)⁻¹)*z 7 + 2*((p -
    m)⁻¹)*z 3 + 4*((p - m)⁻¹)*z 7 - 4*m^2*a^2*(m⁻¹)*z 3 - 2*m^2*a^2*(m⁻¹)*z 7 + 4*m^2*a^2*((m + 1)⁻¹)*z
    3 + 2*m^2*a^2*((m + 1)⁻¹)*z 7 - 2*m^2*((m + 1)⁻¹)*z 3 - 4*m^2*((m + 1)⁻¹)*z 7 - 8*m*a^2*(m⁻¹)*z 3 -
    4*m*a^2*(m⁻¹)*z 7 + 8*m*a^2*((m + 1)⁻¹)*z 3 + 4*m*a^2*((m + 1)⁻¹)*z 7 - 4*m*a^2*z 3 - 2*m*a^2*z 7 -
    2*m*a*z 4 - 4*m*((m + 1)⁻¹)*z 3 - 8*m*((m + 1)⁻¹)*z 7 - 8*m*z 11 - 4*a^2*(m⁻¹)*z 3 - 2*a^2*(m⁻¹)*z 7
    + 4*a^2*((m + 1)⁻¹)*z 3 + 2*a^2*((m + 1)⁻¹)*z 7 - 8*a^2*z 3 - 4*a^2*z 7 - 2*a*z 4 - 2*a*z 6 - 8*a*z
    10 - 2*((m + 1)⁻¹)*z 3 - 4*((m + 1)⁻¹)*z 7 - 8*z 11) * unit0 +
    (4*((p - m)⁻¹)*m^2*a^2*z 3 + 2*((p - m)⁻¹)*m^2*a^2*z 7 - 2*((p - m)⁻¹)*m^2*z 3 - 4*((p - m)⁻¹)*m^2*z 7 +
    8*((p - m)⁻¹)*m*a^2*z 3 + 4*((p - m)⁻¹)*m*a^2*z 7 - 4*((p - m)⁻¹)*m*z 3 - 8*((p - m)⁻¹)*m*z 7 +
    4*((p - m)⁻¹)*a^2*z 3 + 2*((p - m)⁻¹)*a^2*z 7 - 2*((p - m)⁻¹)*z 3 - 4*((p - m)⁻¹)*z 7 + 4*m*a^2*z 3
    + 2*m*a^2*z 7 - 2*m*z 3 - 4*m*z 7 + 4*a^2*z 3 + 2*a^2*z 7 - 2*z 3 - 4*z 7) * unit2 +
    (-4*((p - m)⁻¹)*p*m^3*a^2*(m⁻¹)^2*z 3 - 2*((p - m)⁻¹)*p*m^3*a^2*(m⁻¹)^2*z 7 + 4*((p -
    m)⁻¹)*p*m^3*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 + 2*((p - m)⁻¹)*p*m^3*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*((p -
    m)⁻¹)*p*m^3*(m⁻¹)*((m + 1)⁻¹)*z 3 - 4*((p - m)⁻¹)*p*m^3*(m⁻¹)*((m + 1)⁻¹)*z 7 - 8*((p -
    m)⁻¹)*p*m^2*a^2*(m⁻¹)^2*z 3 - 4*((p - m)⁻¹)*p*m^2*a^2*(m⁻¹)^2*z 7 + 8*((p -
    m)⁻¹)*p*m^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 + 4*((p - m)⁻¹)*p*m^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 4*((p -
    m)⁻¹)*p*m^2*(m⁻¹)*((m + 1)⁻¹)*z 3 - 8*((p - m)⁻¹)*p*m^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 4*((p -
    m)⁻¹)*p*m*a^2*(m⁻¹)^2*z 3 - 2*((p - m)⁻¹)*p*m*a^2*(m⁻¹)^2*z 7 + 4*((p - m)⁻¹)*p*m*a^2*(m⁻¹)*((m +
    1)⁻¹)*z 3 + 2*((p - m)⁻¹)*p*m*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*((p - m)⁻¹)*p*m*(m⁻¹)*((m + 1)⁻¹)*z 3 -
    4*((p - m)⁻¹)*p*m*(m⁻¹)*((m + 1)⁻¹)*z 7 + 4*((p - m)⁻¹)*m^3*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 + 2*((p -
    m)⁻¹)*m^3*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*((p - m)⁻¹)*m^3*(m⁻¹)*((m + 1)⁻¹)*z 3 - 4*((p -
    m)⁻¹)*m^3*(m⁻¹)*((m + 1)⁻¹)*z 7 + 2*((p - m)⁻¹)*m^3*(m⁻¹)*z 3 + 4*((p - m)⁻¹)*m^3*(m⁻¹)*z 7 + 8*((p
    - m)⁻¹)*m^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 + 4*((p - m)⁻¹)*m^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 4*((p -
    m)⁻¹)*m^2*(m⁻¹)*((m + 1)⁻¹)*z 3 - 8*((p - m)⁻¹)*m^2*(m⁻¹)*((m + 1)⁻¹)*z 7 + 4*((p -
    m)⁻¹)*m^2*(m⁻¹)*z 3 + 8*((p - m)⁻¹)*m^2*(m⁻¹)*z 7 + 4*((p - m)⁻¹)*m*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 +
    2*((p - m)⁻¹)*m*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*((p - m)⁻¹)*m*(m⁻¹)*((m + 1)⁻¹)*z 3 - 4*((p -
    m)⁻¹)*m*(m⁻¹)*((m + 1)⁻¹)*z 7 + 2*((p - m)⁻¹)*m*(m⁻¹)*z 3 + 4*((p - m)⁻¹)*m*(m⁻¹)*z 7 -
    4*m^3*a^2*(m⁻¹)^2*z 3 - 2*m^3*a^2*(m⁻¹)^2*z 7 + 4*m^3*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 +
    2*m^3*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*m^3*(m⁻¹)*((m + 1)⁻¹)*z 3 - 4*m^3*(m⁻¹)*((m + 1)⁻¹)*z 7 -
    8*m^2*a^2*(m⁻¹)^2*z 3 - 4*m^2*a^2*(m⁻¹)^2*z 7 + 8*m^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 +
    4*m^2*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*m^2*a*(m⁻¹)*z 4 - 4*m^2*(m⁻¹)*((m + 1)⁻¹)*z 3 - 8*m^2*(m⁻¹)*((m
    + 1)⁻¹)*z 7 - 8*m^2*(m⁻¹)*z 11 - 4*m*a^2*(m⁻¹)^2*z 3 - 2*m*a^2*(m⁻¹)^2*z 7 + 4*m*a^2*(m⁻¹)*((m +
    1)⁻¹)*z 3 + 2*m*a^2*(m⁻¹)*((m + 1)⁻¹)*z 7 - 2*m*a*(m⁻¹)*z 4 - 2*m*a*(m⁻¹)*z 6 - 8*m*a*(m⁻¹)*z 10 -
    2*m*(m⁻¹)*((m + 1)⁻¹)*z 3 - 4*m*(m⁻¹)*((m + 1)⁻¹)*z 7 - 8*m*(m⁻¹)*z 11 - 2*a*(m⁻¹)*z 6 - 8*a*(m⁻¹)*z
    10) * unit4

def lift4 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  4*a^2*(m⁻¹)*z 3 + 2*a^2*(m⁻¹)*z 7 + 2*a*(m⁻¹)*z 6 + 8*a*(m⁻¹)*z 10 + 4*a*z 4 + 4*z 7 + 4*z 11

theorem read_lift4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 4 = lift4 m p a z := by
  simp only [forceLin]
  unfold lift4
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*((p - m)⁻¹)*m*a^2*z 7 + 2*((p - m)⁻¹)*a^2*z 7 + 2*a^2*z 7) * unit0 +
    (-2*((p - m)⁻¹)*m*a^2*z 7 + 4*((p - m)⁻¹)*m*z 7 - 2*((p - m)⁻¹)*a^2*z 7 + 4*((p - m)⁻¹)*z 7 +
    4*a^2*(m⁻¹)*z 3 - 2*a^2*z 7 + 2*a*(m⁻¹)*z 6 + 8*a*(m⁻¹)*z 10 + 4*z 7) * unit2 +
    (4*m*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 + 2*m*a^2*(m⁻¹)*z 7 - 2*m*a^2*((m + 1)⁻¹)*z 7 + 2*m*a*(m⁻¹)*((m + 1)⁻¹)*z
    6 + 8*m*a*(m⁻¹)*((m + 1)⁻¹)*z 10 + 4*m*((m + 1)⁻¹)*z 7 + 4*a^2*(m⁻¹)*((m + 1)⁻¹)*z 3 + 2*a^2*(m⁻¹)*z
    7 - 2*a^2*((m + 1)⁻¹)*z 7 + 2*a*(m⁻¹)*((m + 1)⁻¹)*z 6 + 8*a*(m⁻¹)*((m + 1)⁻¹)*z 10 + 4*((m + 1)⁻¹)*z
    7) * unit4

def lift6 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 4 - 2*m*z 3 - 4*m*z 7 - 8*m*z 11 - 4*a^2*z 3 - 4*a*z 6 - 4*a*z 10

theorem read_lift6 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 6 = lift6 m p a z := by
  simp only [forceLin]
  unfold lift6
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-4*((p - m)⁻¹)*m^2*a^2*z 3 - 4*((p - m)⁻¹)*m*a^2*z 3 - 4*m*a^2*z 3 - 4*a^2*z 3) * unit0 +
    (4*((p - m)⁻¹)*m^2*a^2*z 3 - 2*((p - m)⁻¹)*m^2*z 3 + 4*((p - m)⁻¹)*m*a^2*z 3 - 2*((p - m)⁻¹)*m*z 3 +
    4*m*a^2*z 3 - 2*m*a*z 4 - 2*m*z 3 - 4*m*z 7 - 8*m*z 11) * unit2 +
    (-4*m^2*a^2*(m⁻¹)*z 3 + 4*m^2*a^2*((m + 1)⁻¹)*z 3 - 2*m^2*a*((m + 1)⁻¹)*z 4 - 2*m^2*((m + 1)⁻¹)*z 3 -
    4*m^2*((m + 1)⁻¹)*z 7 - 8*m^2*((m + 1)⁻¹)*z 11 - 4*m*a^2*(m⁻¹)*z 3 + 4*m*a^2*((m + 1)⁻¹)*z 3 -
    2*m*a*((m + 1)⁻¹)*z 4 - 2*m*((m + 1)⁻¹)*z 3 - 4*m*((m + 1)⁻¹)*z 7 - 8*m*((m + 1)⁻¹)*z 11) * unit4

def lift0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -3*a^2*z 1 - 2*a^2*z 5 - 2*a*(m⁻¹)*z 13 - a*z 0 + 3*a*z 8 - 5*a*z 9 - 2*a*z 13 - (p⁻¹)*z 5

theorem read_lift0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 0 = lift0 m p a z := by
  simp only [forceLin]
  unfold lift0
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-2*((p - m)⁻¹)*m^3*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 - 4*((p - m)⁻¹)*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 + 2*((p -
    m)⁻¹)*m^2*a^2*(p⁻¹)*z 5 - ((p - m)⁻¹)*m^2*(p⁻¹)*z 5 - 2*((p - m)⁻¹)*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 +
    2*((p - m)⁻¹)*m*a^2*(p⁻¹)*z 5 - ((p - m)⁻¹)*m*(p⁻¹)*z 5 - 2*p*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 -
    2*p*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 - 2*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 - 4*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 +
    2*m*a^2*(p⁻¹)*z 5 - m*(p⁻¹)*z 5 - 2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 + 2*a^2*(p⁻¹)*z 5 - 2*a*z 13 - (p⁻¹)*z
    5) * unit0 +
    (-2*m*a^2*((m + 1)⁻¹)*z 5 - 2*a^2*((m + 1)⁻¹)*z 5) * unit1 +
    (-2*((p - m)⁻¹)*m^2*a^2*(p⁻¹)*z 5 + ((p - m)⁻¹)*m^2*(p⁻¹)*z 5 - 2*((p - m)⁻¹)*m*a^2*(p⁻¹)*z 5 + ((p -
    m)⁻¹)*m*(p⁻¹)*z 5 - 2*m*a^2*(p⁻¹)*z 5 + m*(p⁻¹)*z 5 - 2*a^2*(p⁻¹)*z 5 - 2*a^2*z 5) * unit2 +
    (-2*p*m^2*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 - 2*p*m*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 -
    2*m^3*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 - 4*m^2*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 +
    2*m^2*a^2*(m⁻¹)*(p⁻¹)*z 5 - m^2*(m⁻¹)*(p⁻¹)*z 5 + m^2*(p⁻¹)*((m + 1)⁻¹)*z 5 -
    2*m*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 + 2*m*a^2*(m⁻¹)*(p⁻¹)*z 5 - 2*m*a*(m⁻¹)*z 13 - m*(m⁻¹)*(p⁻¹)*z 5
    + m*(p⁻¹)*((m + 1)⁻¹)*z 5 - 2*a*(m⁻¹)*z 13) * unit4

def lift1 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 1 - z 0 - 3*z 9

theorem read_lift1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 1 = lift1 m p a z := by
  rfl

def lift8 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*(m⁻¹)*z 13 - a*z 13

theorem read_lift8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 8 = lift8 m p a z := by
  simp only [forceLin]
  unfold lift8
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-a*z 13) * unit0 +
    (-m*a*(m⁻¹)*z 13 - a*(m⁻¹)*z 13) * unit4

end
end Ericksen.AppendixJ.Transverse
