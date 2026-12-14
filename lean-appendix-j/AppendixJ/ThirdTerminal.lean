import AppendixJ.ThirdEnd1
import AppendixJ.ThirdEnd2
import AppendixJ.ThirdQEnd1
import AppendixJ.TransTerminal1
import AppendixJ.TransTerminal2

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def second0_15 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 15)) = second0_15 m p a x t b := by
  rw [show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_t,read_n0_0 d]
  simp [n0_0,family]
  unfold second0_15
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def third0_15 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -11/2*a*((m + 1)⁻¹)*x^2*t + 2*a*((p + 1)⁻¹)*t^3 - 2*a*t^3 - 6*a*t*b^2 - 1/4*(p⁻¹)*((m +
    1)⁻¹)*x^3 - 1/4*((m + 1)⁻¹)*x^3 + 6*x*t^2

theorem get_third0_15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 15)) = third0_15 m p a x t b := by
  rw [show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_t,get_cN0_0 d]
  rfl

def second0_16 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second0_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 0 (X 16)) = second0_16 m p a x t b := by
  rw [show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_t,read_n0_1 d]
  simp [n0_1,family]
  unfold second0_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def third0_16 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -4*p*a*((m + 1)⁻¹)*x^2*t + 4*p*a*x^2*t - p*((m + 1)⁻¹)^2*x^3 + 2*p*((m + 1)⁻¹)*x^3 - p*x^3
    - 4*a*((m + 1)⁻¹)*x^2*t + 4*a*x^2*t - (p⁻¹)*((m + 1)⁻¹)^2*x^3 + (p⁻¹)*((m + 1)⁻¹)*x^3 -
    2*((m + 1)⁻¹)^2*x^3 + 3*((m + 1)⁻¹)*x^3 - x^3

theorem get_third0_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 16)) = third0_16 m p a x t b := by
  rw [show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_t,get_cN0_1 d]
  rfl

def second1_15 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t*b - 10*a^2*t*b

theorem get_second1_15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 15)) = second1_15 m p a x t b := by
  rw [show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_t,read_n1_0 d]
  simp [n1_0,family]
  unfold second1_15
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def third1_15 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  4*m*t*b^2 + 14*a^2*t*b^2 + 1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^3 + 1/2*a*((m + 1)⁻¹)*x^3 - 13*a*x*t^2 - 3/2*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 2*(p⁻¹)*x^2*t - 5*((m + 1)⁻¹)*x^2*t - 6*((p +
    1)⁻¹)*t^3 + 7*x^2*t

theorem get_third1_15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 15)) = third1_15 m p a x t b := by
  rw [show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_t,get_cN1_0 d]
  rfl

def second1_16 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_second1_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 1 (X 16)) = second1_16 m p a x t b := by
  rw [show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_t,read_n1_1 d]
  simp [n1_1,family]
  unfold second1_16
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def third1_16 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  p*a*((m + 1)⁻¹)^2*x^3 - 2*p*a*((m + 1)⁻¹)*x^3 + p*a*x^3 + a*(p⁻¹)*((m + 1)⁻¹)^2*x^3 -
    a*(p⁻¹)*((m + 1)⁻¹)*x^3 + 2*a*((m + 1)⁻¹)^2*x^3 - 3*a*((m + 1)⁻¹)*x^3 + a*x^3 + 4*(p⁻¹)*((m
    + 1)⁻¹)*x^2*t - 4*(p⁻¹)*x^2*t + 4*((m + 1)⁻¹)*x^2*t - 4*x^2*t

theorem get_third1_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 16)) = third1_16 m p a x t b := by
  rw [show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_t,get_cN1_1 d]
  rfl

def second2_15 (m p a x t _b : ℂ) :=
  1/2*a*(p⁻¹)*((m + 1)⁻¹)*x^2 + 1/2*a*((m + 1)⁻¹)*x^2 - 6*a*t^2 - (p⁻¹)*x*t - x*t

theorem get_second2_15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 15)) = second2_15 m p a x t b := by
  rw [show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_t,get_qN2_0 d]
  rfl

def third2_15 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - a*((m + 1)⁻¹)*x^2*b - 10*a*t^2*b + 3*(p⁻¹)*x*t*b + 3*x*t*b

theorem get_third2_15 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 15)) = third2_15 m p a x t b := by
  rw [show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_t,get_cN2_0 d]
  rfl

def second2_16 (m p a x t _b : ℂ) :=
  4*p*a^2*((m + 1)⁻¹)*x*t - 4*p*a^2*x*t + 4*a^2*((m + 1)⁻¹)*x*t - 4*a^2*x*t - 4*(p⁻¹)*((m
    + 1)⁻¹)*x*t + 4*(p⁻¹)*x*t - 4*((m + 1)⁻¹)*x*t + 4*x*t

theorem get_second2_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (spatial (metric s u) 2 (X 16)) = second2_16 m p a x t b := by
  rw [show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_t,get_qN2_1 d]
  rfl

def third2_16 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -12*p*a^2*((m + 1)⁻¹)*x*t*b + 12*p*a^2*x*t*b - 12*a^2*((m + 1)⁻¹)*x*t*b + 12*a^2*x*t*b - 4*a*((m + 1)⁻¹)*t^2*b + 4*a*t^2*b + 12*(p⁻¹)*((m + 1)⁻¹)*x*t*b - 12*(p⁻¹)*x*t*b + 12*((m + 1)⁻¹)*x*t*b - 12*x*t*b

theorem get_third2_16 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 16)) = third2_16 m p a x t b := by
  rw [show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_t,get_cN2_1 d]
  rfl

end
end Ericksen.AppendixJ.Third
