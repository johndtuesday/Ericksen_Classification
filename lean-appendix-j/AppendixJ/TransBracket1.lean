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

def b0_0 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  (m⁻¹)*z 3*z 6 + 2*z 0*z 1 + z 0*z 5 - z 1*z 8 + z 3*z 6 + z 5*z 8

theorem read_b0_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 0) = b0_0 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient0 d]
  try simp
  unfold b0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_1 (m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -1/4*m*((p + 1)⁻¹)*z 4^2 - 1/4*(m⁻¹)*((p + 1)⁻¹)*z 6^2 + 1/4*(m⁻¹)*z 6^2 + 3/4*((m + 1)⁻¹)*z 2^2 - ((p +
    1)⁻¹)*z 3*z 7 + 1/2*((p + 1)⁻¹)*z 4*z 6 + z 1^2 + 1/2*z 2*z 4 + z 3*z 7 - 1/4*z 4^2 - 1/2*z 4*z 6

theorem read_b0_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 1) = b0_1 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient1 d, coefficient2 d, coefficient3 d,
    coefficient4 d, coefficient5 d]
  try simp
  unfold b0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_2 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*(m⁻¹)*z 0*z 3 + 2*(m⁻¹)*z 1*z 6 + 2*(m⁻¹)*z 3*z 8 + 2*z 0*z 3 + 2*z 1*z 6 + 2*z 2*z 5 + 2*z 3*z 8

theorem read_b0_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 2) = b0_2 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient6 d]
  try simp
  unfold b0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 0*z 4 + z 1*z 3 + 2*z 3*z 5

theorem read_b0_3 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 3) = b0_3 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_4 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -2*(m⁻¹)*z 0*z 3 - 2*(m⁻¹)*z 1*z 6 - 2*(m⁻¹)*z 3*z 8 + 2*z 1*z 4

theorem read_b0_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 4) = b0_4 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient7 d]
  try simp
  unfold b0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_5 (m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  1/4*p*(m⁻¹)*z 6^2 - 1/4*p*((m + 1)⁻¹)*z 2^2 + p*z 0*z 8 + 1/4*p*z 2^2 - 1/2*p*z 2*z 6 + 1/4*p*z 6^2 +
    3/4*m*z 4^2 - 1/4*((m + 1)⁻¹)*z 2^2 + 1/2*z 2*z 4 + 3/4*z 4^2 + z 5^2

theorem read_b0_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 5) = b0_5 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl, coefficient8 d, coefficient9 d, coefficient10 d,
    coefficient11 d, coefficient12 d]
  try simp
  unfold b0_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def b0_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*z 1*z 6 + 2*z 5*z 6

theorem read_b0_6 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (labelJet (metric s u) bx qx 0 6) = b0_6 m p a z := by
  rw [quad_y]
  dsimp [labelPart,labelIndex,finProdFinEquiv]
  try simp only [smul_eq_mul, show metric s u 0 = s from rfl, show metric s u
    1 = 1 from rfl, show metric s u 2 = u from rfl]
  try simp
  unfold b0_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Transverse
