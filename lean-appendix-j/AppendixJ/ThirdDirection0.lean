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

def third0_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_0 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 0)) = third0_0 m p a x t b := by
  rw [show (X (0 : Fin 17) : P) = bx 0 by rfl,dir_b,bracket]
  all_goals rfl

def third0_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_1 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 1)) = third0_1 m p a x t b := by
  rw [show (X (1 : Fin 17) : P) = bx 1 by rfl,dir_b,bracket]
  all_goals rfl

def third0_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_2 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 2)) = third0_2 m p a x t b := by
  rw [show (X (2 : Fin 17) : P) = bx 2 by rfl,dir_b,bracket]
  all_goals rfl

def third0_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_3 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 3)) = third0_3 m p a x t b := by
  rw [show (X (3 : Fin 17) : P) = bx 3 by rfl,dir_b,bracket]
  all_goals rfl

def third0_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_4 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 4)) = third0_4 m p a x t b := by
  rw [show (X (4 : Fin 17) : P) = bx 4 by rfl,dir_b,bracket]
  all_goals rfl

def third0_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_5 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 5)) = third0_5 m p a x t b := by
  rw [show (X (5 : Fin 17) : P) = bx 5 by rfl,dir_b,bracket]
  all_goals rfl

def third0_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_6 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 6)) = third0_6 m p a x t b := by
  rw [show (X (6 : Fin 17) : P) = bx 6 by rfl,dir_b,bracket]
  all_goals rfl

def third0_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_7 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 7)) = third0_7 m p a x t b := by
  rw [show (X (7 : Fin 17) : P) = bx 7 by rfl,dir_b,bracket]
  all_goals rfl

def third0_8 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_third0_8 (_d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 8)) = third0_8 m p a x t b := by
  rw [show (X (8 : Fin 17) : P) = bx 8 by rfl,dir_b,bracket]
  all_goals rfl

def third0_9 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -3/4*a*((m + 1)⁻¹)*x^2*b + a*((p + 1)⁻¹)*t^2*b - a*t^2*b - a*b^3 - 3*x*t*b

theorem get_third0_9 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 9)) = third0_9 m p a x t b := by
  rw [show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_q,get_cG0_0 d]
  rfl

def third0_10 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*t*b^2

theorem get_third0_10 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 10)) = third0_10 m p a x t b := by
  rw [show (X (10 : Fin 17) : P) = qx 1 by rfl,dir_q,get_cG0_1 d]
  rfl

def third0_11 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -1/4*p*((m + 1)⁻¹)*x^2*t + 1/4*p*x^2*t - 5*((m + 1)⁻¹)*x^2*t + ((p + 1)⁻¹)*t^3 - t^3 + t*b^2

theorem get_third0_11 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 11)) = third0_11 m p a x t b := by
  rw [show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_q,get_cG0_2 d]
  rfl

def third0_12 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  7/4*p*((m + 1)⁻¹)*x^2*t - 7/4*p*x^2*t + 7/4*((m + 1)⁻¹)*x^2*t

theorem get_third0_12 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 12)) = third0_12 m p a x t b := by
  rw [show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_q,get_cG0_3 d]
  rfl

def third0_13 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -4*a*t^2*b

theorem get_third0_13 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 13)) = third0_13 m p a x t b := by
  rw [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,get_cG0_4 d]
  rfl

def third0_14 (m : ℂ) (p : ℂ) (_a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  1/4*(p⁻¹)*((m + 1)⁻¹)*x^3 + 1/4*((m + 1)⁻¹)*x^3 - 4*x*t^2

theorem get_third0_14 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (spatial (metric s u) 0 (X 14)) = third0_14 m p a x t b := by
  rw [show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_q,get_cG0_5 d]
  rfl

end
end Ericksen.AppendixJ.Third
