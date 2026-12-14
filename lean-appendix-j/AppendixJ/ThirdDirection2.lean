import AppendixJ.ThirdGradient1
import AppendixJ.ThirdGradient2
import AppendixJ.ThirdGradient3

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def third2_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_0 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 0)) = third2_0 m p a x t b := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,bracket]
  all_goals rfl

def third2_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_1 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 1)) = third2_1 m p a x t b := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,bracket]
  all_goals rfl

def third2_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_2 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 2)) = third2_2 m p a x t b := by
  rw [show (X (2 : Fin 17) : P) = bx 2 by rfl,dir_b,bracket]
  all_goals rfl

def third2_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_3 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 3)) = third2_3 m p a x t b := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,bracket]
  all_goals rfl

def third2_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_4 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 4)) = third2_4 m p a x t b := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,bracket]
  all_goals rfl

def third2_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_5 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 5)) = third2_5 m p a x t b := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,bracket]
  all_goals rfl

def third2_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_6 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 6)) = third2_6 m p a x t b := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,bracket]
  all_goals rfl

def third2_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_7 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 7)) = third2_7 m p a x t b := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,bracket]
  all_goals rfl

def third2_8 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_8 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 8)) = third2_8 m p a x t b := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,bracket]
  all_goals rfl

def third2_9 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 9)) = third2_9 m p a x t b := by
  rw [show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_q,get_cG2_0 d]
  rfl

def third2_10 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*a*((m + 1)⁻¹)*x^2*b + 1/4*p*a*x^2*b - 1/4*a*((m + 1)⁻¹)*x^2*b + 1/4*a*x^2*b +
    4*a*t^2*b

theorem get_third2_10 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 10)) = third2_10 m p a x t b := by
  rw [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q,get_cG2_1 d]
  rfl

def third2_11 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*b + 1/4*((m + 1)⁻¹)*x^2*b + 2*t^2*b

theorem get_third2_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 11)) = third2_11 m p a x t b := by
  rw [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q,get_cG2_2 d]
  rfl

def third2_12 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*p*a*x*t*b - 1/4*p*((m + 1)⁻¹)*x^2*b + 1/4*p*x^2*b - 2*a*x*t*b - 1/4*(p⁻¹)*((m +
    1)⁻¹)*x^2*b - 1/2*((m + 1)⁻¹)*x^2*b + 1/4*x^2*b

theorem get_third2_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 12)) = third2_12 m p a x t b := by
  rw [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q,get_cG2_3 d]
  rfl

def third2_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third2_13 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 13)) = third2_13 m p a x t b := by
  rw [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,get_cG2_4 d]
  rfl

def third2_14 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*a*((m + 1)⁻¹)*x^2*b + 1/4*p*a*x^2*b - 1/4*a*(p⁻¹)*((m + 1)⁻¹)*x^2*b - 1/2*a*((m +
    1)⁻¹)*x^2*b + 1/4*a*x^2*b + 2*a*t^2*b - 2*(p⁻¹)*x*t*b - 2*x*t*b

theorem get_third2_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 2 (X 14)) = third2_14 m p a x t b := by
  rw [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q,get_cG2_5 d]
  rfl

end
end Ericksen.AppendixJ.Third
