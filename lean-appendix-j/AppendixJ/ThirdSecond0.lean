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

def second0_0 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (_t : ℂ) (b : ℂ) : ℂ :=
  2*a*b^2

theorem get_second0_0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 0)) = second0_0 m p a x t b := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,read_b0_0 d]
  simp [b0_0,family]
  unfold second0_0
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_1 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  3/4*((m + 1)⁻¹)*x^2 - ((p + 1)⁻¹)*t^2 + t^2 + b^2

theorem get_second0_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 1)) = second0_1 m p a x t b := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,read_b0_1 d]
  simp [b0_1,family]
  unfold second0_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_2 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*a*(m⁻¹)*t*b - 2*a*t*b

theorem get_second0_2 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 2)) = second0_2 m p a x t b := by
  rw [show (X (2 : Fin 17) : P) = bx 2 by rfl,dir_b,read_b0_2 d]
  simp [b0_2,family]
  unfold second0_2
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -t*b

theorem get_second0_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 3)) = second0_3 m p a x t b := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,read_b0_3 d]
  simp [b0_3,family]
  unfold second0_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_4 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*(m⁻¹)*t*b

theorem get_second0_4 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 4)) = second0_4 m p a x t b := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,read_b0_4 d]
  simp [b0_4,family]
  unfold second0_4
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_5 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  -1/4*p*((m + 1)⁻¹)*x^2 + 1/4*p*x^2 - 1/4*((m + 1)⁻¹)*x^2

theorem get_second0_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 5)) = second0_5 m p a x t b := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,read_b0_5 d]
  simp [b0_5,family]
  unfold second0_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_6 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 6)) = second0_6 m p a x t b := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,read_b0_6 d]
  simp [b0_6,family]
  unfold second0_6
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second0_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  t*b

theorem get_second0_7 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 7)) = second0_7 m p a x t b := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,read_b0_7 d]
  simp [b0_7,family]
  unfold second0_7
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_8 (_m : ℂ) (_p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  x*t

theorem get_second0_8 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 8)) = second0_8 m p a x t b := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,read_b0_8 d]
  simp [b0_8,family]
  unfold second0_8
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second0_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  3/4*a*((m + 1)⁻¹)*x^2 - a*((p + 1)⁻¹)*t^2 + a*t^2 - 3*a*b^2 - x*t

theorem get_second0_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 9)) = second0_9 m p a x t b := by
  rw [read_g0_0 d]
  simp [g0_0,family]
  unfold second0_9
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_10 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*t*b

theorem get_second0_10 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 10)) = second0_10 m p a x t b := by
  rw [read_g0_1 d]
  simp [g0_1,family]
  unfold second0_10
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_11 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 11)) = second0_11 m p a x t b := by
  rw [read_g0_2 d]
  simp [g0_2,family]
  unfold second0_11
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second0_12 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 12)) = second0_12 m p a x t b := by
  rw [read_g0_3 d]
  simp [g0_3,family]
  unfold second0_12
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def second0_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_13 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 13)) = second0_13 m p a x t b := by
  rw [read_g0_4 d]
  simp [g0_4,family]
  unfold second0_13
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def second0_14 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 14)) = second0_14 m p a x t b := by
  rw [read_g0_5 d]
  simp [g0_5,family]
  unfold second0_14
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

end
end Ericksen.AppendixJ.Third
