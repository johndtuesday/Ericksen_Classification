import AppendixJ.QuadAxis
import AppendixJ.QuadMiddle

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
def pr (z : V) : F := ![z 3,z 4,z 6,z 7,z 10,z 11,z 15]
def on0 (a m : ℂ) (x : F) : F :=
  ![a*x 1+x 5, x 1-2*(a*x 0+x 4+x 2)/m, x 2, -a*x 1-x 5-x 0-x 3,
    -a^2*x 1+2*a*x 5+a*x 0+x 6, -a*x 1+x 0, 2*a^2*x 1-a*x 5-2*a*x 0+x 4]
def on1 (a m : ℂ) (x : F) : F :=
  ![a*x 0+a*x 3+x 4+x 2,-a*x 1,2*a*m*x 1-a*x 2+2*m*(x 5+x 3),-x 4-x 2,
    -2*a^2*x 0-2*a*m*x 1-2*a*x 4-a*x 2-2*m*x 5-x 3*(a^2+2*m),
    2*a*x 5-a*x 3+x 6+x 2,2*a^2*x 0+3*a*x 4-4*a*x 6+2*a*m*x 1-
      x 5*(9*a^2-2*m)+2*x 3*(a^2+m)]
def basic (m : ℂ) (x : F) :=
  -4*m*x 5*x 3+4*m*x 1*x 4-4*m*x 3^2+4*x 2^2
def act (r n : ℂ) (D : (F) → (F)) (q : (F) → ℂ) (x : F) :=
  r*n*q x + (q (x+D x)-q x-q (D x))
def start (a m Y K l t : ℂ) : F :=
  ![-((a^2)⁻¹*(a*Y+a*(3*a*l+t)+m*(K+l))),0,Y,K,3*a*l+t,l,t]
def target (a m Y K l t : ℂ) (i : Fin 5) :=
  multiples a i * block (m/a^2) (Y^2) (m/a*Y*(K+l)) (m*(K+l)^2)
    (m*((K+l)*l)) (m/a*((K+l)*t)) i
def mid (a m : ℂ) (x : F) :=
  -4*a^2*m*x 1^2+12*a*m*x 5*x 1+4*a*m*x 0*x 1+12*a*m*x 1*x 3-
    8*a*x 4*x 0+16*m*x 4*x 1+4*m*x 5^2+4*m*x 5*x 0+4*m*x 6*x 1+4*m*x 0*x 3-
    4*m*x 3^2-8*x 4^2-8*x 4*x 2+20*x 2^2
def part5 (a m : ℂ) (x : F) :=
  a*m*x 1^2-2*a*x 0^2-x 0*(2*x 4+x 2)+x 1*(a*x 2-m*x 5-m*x 3)+x 2*x 5
def part8 (a m : ℂ) (x : F) :=
  -2*a*m*x 1*x 3-2*m*x 5*x 3-2*m*x 3^2-
    x 0*(2*a*m*x 1+a*x 2+2*m*x 5+2*m*x 3)-x 2*(a*x 3+2*x 4)
def other (a m : ℂ) (x : F) :=
  -2*a*part5 a m x+2*part8 a m x-
    2*(act 1 3 (on0 a m) (part8 a m) x+2*a*part5 a m x+
       act (-a) 3 (on1 a m) (part5 a m) x-2*part8 a m x)

variable {s u a : ℂ} {z w : V}

theorem Quiet.add (e : Quiet z) (h : Quiet w) : Quiet (z+w) := by
  constructor <;> simp [e.x5,e.x8,e.x12,e.x13,e.x14,e.x16,h.x5,h.x8,h.x12,h.x13,h.x14,h.x16]

theorem pr_add (z w : V) : pr (z+w) = pr z + pr w := by
  funext i
  fin_cases i <;> rfl

theorem at_start (y : F) :
    pr (direction s u a y) = start a (gap s u) (y 1) (y 2) (y 4) (y 6) := rfl

theorem on_cut {y : F} (h : y 5 = 0) : Quiet (direction s u a y) := by
  constructor <;> simp [direction,Pivot.linear,h]

end
end Ericksen.AppendixJ.Quadratic
