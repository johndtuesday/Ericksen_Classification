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

def third1_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_0 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 0)) = third1_0 m p a x t b := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,bracket]
  all_goals rfl

def third1_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_1 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 1)) = third1_1 m p a x t b := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,bracket]
  all_goals rfl

def third1_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_2 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 2)) = third1_2 m p a x t b := by
  rw [show (X (2 : Fin 17) : P) = bx 2 by rfl,dir_b,bracket]
  all_goals rfl

def third1_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_3 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 3)) = third1_3 m p a x t b := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,bracket]
  all_goals rfl

def third1_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_4 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 4)) = third1_4 m p a x t b := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,bracket]
  all_goals rfl

def third1_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_5 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 5)) = third1_5 m p a x t b := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,bracket]
  all_goals rfl

def third1_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_6 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 6)) = third1_6 m p a x t b := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,bracket]
  all_goals rfl

def third1_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_7 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 7)) = third1_7 m p a x t b := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,bracket]
  all_goals rfl

def third1_8 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_8 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 8)) = third1_8 m p a x t b := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,bracket]
  all_goals rfl

def third1_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t^2*b + 3*a^2*b^3 + 2*a*x*t*b - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*b + 2*((m + 1)⁻¹)*x^2*b - 3*((p + 1)⁻¹)*t^2*b - 2*x^2*b - 2*t^2*b

theorem get_third1_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 9)) = third1_9 m p a x t b := by
  rw [show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_q,get_cG1_0 d]
  rfl

def third1_10 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -2*m*t*b^2 - 3*a^2*t*b^2 - 1/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t - ((m + 1)⁻¹)*x^2*t + ((p +
    1)⁻¹)*t^3 + x^2*t

theorem get_third1_10 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 10)) = third1_10 m p a x t b := by
  rw [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q,get_cG1_1 d]
  rfl

def third1_11 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third1_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 11)) = third1_11 m p a x t b := by
  rw [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q,get_cG1_2 d]
  rfl

def third1_12 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*p*((m + 1)⁻¹)*x^3 - 1/4*p*x^3 + 1/4*((m + 1)⁻¹)*x^3 - 1/4*x^3 + 4*x*t^2

theorem get_third1_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 12)) = third1_12 m p a x t b := by
  rw [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q,get_cG1_3 d]
  rfl

def third1_13 (m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  8*m*t^2*b

theorem get_third1_13 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 13)) = third1_13 m p a x t b := by
  rw [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,get_cG1_4 d]
  rfl

def third1_14 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -7/4*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 7/4*((m + 1)⁻¹)*x^2*t + 7/4*x^2*t

theorem get_third1_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 1 (X 14)) = third1_14 m p a x t b := by
  rw [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q,get_cG1_5 d]
  rfl

end
end Ericksen.AppendixJ.Third
