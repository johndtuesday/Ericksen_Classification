import AppendixJ.QuadVariation

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable (s u a : ℂ) (z : V)

theorem quad_b (i) : quad a z (bx i) = 0 := quad_X _ _ _
theorem quad_q (i) : quad a z (qx i) = 0 := quad_X _ _ _

theorem quad_y (i k) : quad a z (labelJet (metric s u) bx qx i k) =
    labelPart (metric s u) (fun j => z (Fin.castAdd 2 (Fin.castAdd 6 j))) (labelIndex i k) := by
  rw [labelJet,map_add,labelSymbol_linear,show quad a z ∘ qx = 0 from funext (quad_q a z)]
  generalize labelIndex i k = j
  fin_cases j <;> simp [labelPart,labelSymbol,quad_mul,quad_b,var_b]

def qa (a m h : ℂ) (z : V) :=
  -4*a*m*z 4^2 + 4*a*z 3^2 + 4/h*z 12*z 2 + 4*z 10*z 3 - 2*z 13*z 5 -
    4*z 6*(z 11+z 12)
def qb (m h : ℂ) (z : V) :=
  -4*m*z 11*z 7 - 4/h*z 14*z 2 + 4*m*z 4*(z 10-z 14) -
    4*m*z 7^2 - 2*z 13*z 8 + 4*z 6^2
def q5 (a m h : ℂ) (z : V) :=
  a*h*m*z 4^2 - 2*a*h*z 3^2 - 2*z 12*z 2 - h*z 1*z 13 - h/2*z 13*z 5 -
    h*z 3*(2*z 10+z 6)+h*z 4*(a*z 6-m*z 11-m*z 7)+h*z 6*(z 11+z 12)
def q8 (a m h : ℂ) (z : V) :=
  -2*a*h*m*z 4*z 7 - 2*h*m*z 11*z 7 - 2*z 14*z 2 - 2*h*m*z 7^2 - h*z 0*z 13 +
    h/2*z 13*z 8 - h*z 3*(2*a*m*z 4+a*z 6+2*m*z 11+2*m*z 7) -
    h*z 6*(a*z 7+2*z 10)

/-- Two combinations whose differentials vanish in the ambient space. -/
def seedA (s u : ℂ) : P :=
  forceAt (metric s u) bx qx 15 + (-2/Pivot.scale s u : ℂ) • forceAt (metric s u) bx qx 5
def seedB (s u : ℂ) : P :=
  forceAt (metric s u) bx qx 24 + (2/Pivot.scale s u : ℂ) • forceAt (metric s u) bx qx 8 +
    (2/(Pivot.scale s u-1) : ℂ) • forceAt (metric s u) bx qx 16

end
end Ericksen.AppendixJ.Quadratic
