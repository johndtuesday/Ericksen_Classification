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

def b0_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -z 0*z 4 - z 1*z 3 + z 4*z 8 + z 5*z 7

theorem read_b0_7 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 7) = b0_7 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b0_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_8 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  (m⁻¹)*z 3*z 6 + z 0*z 5 + z 2*z 7 + z 3*z 6 + z 5*z 8

theorem read_b0_8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 8) = b0_8 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d]
  try simp
  unfold b0_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b1_0 (m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -1/4*m*((p + 1)⁻¹)*z 4^2 - 1/4*(m⁻¹)*((p + 1)⁻¹)*z 6^2 + 1/4*(m⁻¹)*z 6^2 + 3/4*((m + 1)⁻¹)*z 2^2 - ((p +
    1)⁻¹)*z 3*z 7 + 1/2*((p + 1)⁻¹)*z 4*z 6 - z 0^2 - 3/4*z 2^2 + 1/2*z 2*z 6 + 1/4*z 6^2

theorem read_b1_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 0) = b1_0 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient13 d, coefficient14 d, coefficient15
    d, coefficient16 d, coefficient17 d]
  try simp
  unfold b1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b1_2 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*m*z 0*z 4 + 2*m*z 1*z 7 - 2*m*z 5*z 7 + 2*z 0*z 4 + 2*z 1*z 7 + 2*z 2*z 8 - 2*z 5*z 7

theorem read_b1_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 2) = b1_2 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient18 d, coefficient19 d]
  try simp
  unfold b1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b1_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 0*z 7 + z 1*z 6 + z 3*z 8 + z 5*z 6

theorem read_b1_3 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 3) = b1_3 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def b1_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -2*z 0*z 4 + 2*z 4*z 8

theorem read_b1_4 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 4) = b1_4 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b1_5 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  (m⁻¹)*z 3*z 6 - z 1*z 8 - z 2*z 3 + z 3*z 6 + z 5*z 8

theorem read_b1_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 1 5) = b1_5 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d]
  try simp
  unfold b1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
