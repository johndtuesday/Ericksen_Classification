import AppendixJ.ThirdFamily
import AppendixJ.TransGradient1
import AppendixJ.TransGradient2
import AppendixJ.TransGradient3

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def second2_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_0 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 0)) = second2_0 m p a x t b := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv]
  all_goals rfl

def second2_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_1 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 1)) = second2_1 m p a x t b := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv]
  all_goals rfl

def second2_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -4*x*t

theorem get_second2_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 2)) = second2_2 m p a x t b := by
  rw [show (X (2 : Fin 17) : P) = bx 2 by rfl,dir_b,read_b2_2 d]
  simp [b2_2,family]
  unfold second2_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second2_3 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -1/4*p*((m + 1)⁻¹)*x^2 + 1/4*p*x^2 - 1/4*((m + 1)⁻¹)*x^2 + 1/4*x^2 - t^2

theorem get_second2_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 3)) = second2_3 m p a x t b := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,read_b2_3 d]
  simp [b2_3,family]
  unfold second2_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second2_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 4)) = second2_4 m p a x t b := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,read_b2_4 d]
  simp [b2_4,family]
  unfold second2_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second2_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_5 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 5)) = second2_5 m p a x t b := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv]
  all_goals rfl

def second2_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_6 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 6)) = second2_6 m p a x t b := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv]
  all_goals rfl

def second2_7 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/4*((m + 1)⁻¹)*x^2 - t^2

theorem get_second2_7 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 7)) = second2_7 m p a x t b := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,read_b2_7 d]
  simp [b2_7,family]
  unfold second2_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second2_8 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_8 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 8)) = second2_8 m p a x t b := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv]
  all_goals rfl

def second2_9 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 9)) = second2_9 m p a x t b := by
  rw [read_g2_0 d]
  simp [g2_0,family]
  unfold second2_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second2_10 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*p*a*((m + 1)⁻¹)*x^2 - 1/4*p*a*x^2 + 1/4*a*((m + 1)⁻¹)*x^2 - 1/4*a*x^2 + 2*a*t^2

theorem get_second2_10 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 10)) = second2_10 m p a x t b := by
  rw [read_g2_1 d]
  simp [g2_1,family]
  unfold second2_10
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second2_11 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -1/4*(p⁻¹)*((m + 1)⁻¹)*x^2 - 1/4*((m + 1)⁻¹)*x^2 + 2*t^2

theorem get_second2_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 11)) = second2_11 m p a x t b := by
  rw [read_g2_2 d]
  simp [g2_2,family]
  unfold second2_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second2_12 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  p*a*x*t + 1/4*p*((m + 1)⁻¹)*x^2 - 1/4*p*x^2 + a*x*t + 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/2*((m
    + 1)⁻¹)*x^2 - 1/4*x^2

theorem get_second2_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 12)) = second2_12 m p a x t b := by
  rw [read_g2_3 d]
  simp [g2_3,family]
  unfold second2_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second2_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second2_13 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 13)) = second2_13 m p a x t b := by
  rw [read_g2_4 d]
  simp [g2_4,family]
  unfold second2_13
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second2_14 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*p*a*((m + 1)⁻¹)*x^2 - 1/4*p*a*x^2 + 1/4*a*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/2*a*((m + 1)⁻¹)*x^2 -
    1/4*a*x^2 + (p⁻¹)*x*t + x*t

theorem get_second2_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 14)) = second2_14 m p a x t b := by
  rw [read_g2_5 d]
  simp [g2_5,family]
  unfold second2_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
