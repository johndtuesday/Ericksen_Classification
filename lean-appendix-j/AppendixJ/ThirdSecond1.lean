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

def second1_0 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -a^2*b^2 + 3/4*((m + 1)⁻¹)*x^2 - ((p + 1)⁻¹)*t^2 - 3/4*x^2

theorem get_second1_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 0)) = second1_0 m p a x t b := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,read_b1_0 d]
  simp [b1_0,family]
  unfold second1_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second1_1 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 1)) = second1_1 m p a x t b := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,quad_y]
  simp [labelPart,labelIndex,finProdFinEquiv]
  all_goals rfl

def second1_2 (m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t*b - 2*t*b

theorem get_second1_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 2)) = second1_2 m p a x t b := by
  rw [show (X (2 : Fin 17) : P) = bx 2 by rfl,dir_b,read_b1_2 d]
  simp [b1_2,family]
  unfold second1_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_3 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -a*t*b

theorem get_second1_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 3)) = second1_3 m p a x t b := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,read_b1_3 d]
  simp [b1_3,family]
  unfold second1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second1_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 4)) = second1_4 m p a x t b := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,read_b1_4 d]
  simp [b1_4,family]
  unfold second1_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second1_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -x*t

theorem get_second1_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 5)) = second1_5 m p a x t b := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,read_b1_5 d]
  simp [b1_5,family]
  unfold second1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_6 (m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t*b

theorem get_second1_6 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 6)) = second1_6 m p a x t b := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,read_b1_6 d]
  simp [b1_6,family]
  unfold second1_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_7 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  a*t*b

theorem get_second1_7 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 7)) = second1_7 m p a x t b := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,read_b1_7 d]
  simp [b1_7,family]
  unfold second1_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_8 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  1/4*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/4*((m + 1)⁻¹)*x^2 - 1/4*x^2

theorem get_second1_8 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 8)) = second1_8 m p a x t b := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,read_b1_8 d]
  simp [b1_8,family]
  unfold second1_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  a^2*b^2 + 2*a*x*t + 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2 - 2*((m + 1)⁻¹)*x^2 + 3*((p + 1)⁻¹)*t^2 + 2*x^2

theorem get_second1_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 9)) = second1_9 m p a x t b := by
  rw [read_g1_0 d]
  simp [g1_0,family]
  unfold second1_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_10 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*m*t*b + 2*a^2*t*b

theorem get_second1_10 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 10)) = second1_10 m p a x t b := by
  rw [read_g1_1 d]
  simp [g1_1,family]
  unfold second1_10
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_11 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*t*b

theorem get_second1_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 11)) = second1_11 m p a x t b := by
  rw [read_g1_2 d]
  simp [g1_2,family]
  unfold second1_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_12 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second1_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 12)) = second1_12 m p a x t b := by
  rw [read_g1_3 d]
  simp [g1_3,family]
  unfold second1_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second1_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second1_13 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 13)) = second1_13 m p a x t b := by
  rw [read_g1_4 d]
  simp [g1_4,family]
  unfold second1_13
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second1_14 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second1_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 14)) = second1_14 m p a x t b := by
  rw [read_g1_5 d]
  simp [g1_5,family]
  unfold second1_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

end
end Ericksen.AppendixJ.Third
