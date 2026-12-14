import AppendixJ.TransCoefficient1
import AppendixJ.TransCoefficient2
import AppendixJ.TransCoefficient3
import AppendixJ.TransCoefficient4
import AppendixJ.QuadForces

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def b1_6 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*m*z 0*z 4 + 2*m*z 1*z 7 - 2*m*z 5*z 7 - 2*z 0*z 6

theorem read_b1_6 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 6) = b1_6 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient20 d, coefficient21 d]
  try simp
  unfold b1_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b1_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -z 0*z 7 - z 1*z 6 + 2*z 7*z 8

theorem read_b1_7 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 7) = b1_7 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b1_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b1_8 (m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  1/4*m*(p⁻¹)*z 4^2 + 3/4*(m⁻¹)*z 6^2 + 1/4*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - (p⁻¹)*z 1*z 5 + 1/2*(p⁻¹)*z 2*z 4 +
    1/4*(p⁻¹)*z 4^2 + 1/4*((m + 1)⁻¹)*z 2^2 - 1/4*z 2^2 - 1/2*z 2*z 6 + 3/4*z 6^2 + z 8^2

theorem read_b1_8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 8) = b1_8 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient22 d, coefficient23 d, coefficient24
    d, coefficient25 d, coefficient26 d]
  try simp
  unfold b1_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b2_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -2*z 2*z 3 - 2*z 2*z 7

theorem read_b2_2 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 2) = b2_2 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b2_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b2_3 (m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  1/4*p*(m⁻¹)*z 6^2 - 1/4*p*((m + 1)⁻¹)*z 2^2 + p*z 0*z 8 + 1/4*p*z 2^2 - 1/2*p*z 2*z 6 + 1/4*p*z 6^2 +
    3/4*m*z 4^2 - 1/4*((m + 1)⁻¹)*z 2^2 + z 0*z 8 + 1/4*z 2^2 - 1/2*z 2*z 6 - z 3^2 - 1/2*z 4*z 6 +
    1/4*z 6^2

theorem read_b2_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 3) = b2_3 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient27 d, coefficient28 d, coefficient29
    d, coefficient30 d, coefficient31 d]
  try simp
  unfold b2_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b2_4 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*(m⁻¹)*z 3*z 6 - 2*z 4*z 7

theorem read_b2_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 4) = b2_4 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient32 d]
  try simp
  unfold b2_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b2_7 (m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  1/4*m*(p⁻¹)*z 4^2 + 3/4*(m⁻¹)*z 6^2 + 1/4*(p⁻¹)*((m + 1)⁻¹)*z 2^2 - (p⁻¹)*z 1*z 5 + 1/2*(p⁻¹)*z 2*z 4 +
    1/4*(p⁻¹)*z 4^2 + 1/4*((m + 1)⁻¹)*z 2^2 - z 1*z 5 + 1/2*z 2*z 4 + 1/4*z 4^2 - 1/2*z 4*z 6 - z 7^2

theorem read_b2_7 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 2 7) = b2_7 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient33 d, coefficient34 d, coefficient35
    d, coefficient36 d, coefficient37 d]
  try simp
  unfold b2_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
