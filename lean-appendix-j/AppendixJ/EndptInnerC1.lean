import AppendixJ.EndptParameters
import AppendixJ.EndptSeeds

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

/-- First differentiation at zero mixing, before imposing the plane. -/
def innerC1 (s _u h : ℂ) (y : V) :=
    (4*(h - 1)/s)*y 2*y 12 +
    (-8*h/(h - 1)^2)*y 4*y 7 +
    (-8*h/(h - 1)^2)*y 4*y 11 +
    (4*h/s)*y 4*y 12 +
    (2*h*(h - 1)/s)*y 5*y 13 +
    (20*h/(h - 1))*y 6*y 7 +
    (20*h/(h - 1))*y 6*y 11 +
    (8*h/(h - 1))*y 7*y 10 +
    (-16*h/(h - 1))*y 7*y 14 +
    (-4*h/(h - 1))*y 7*y 15 +
    (4*h/(h - 1))*y 10*y 11 +
    (-12*h/(h - 1))*y 11*y 14

theorem reduceC1 {s u : ℂ} (spec : Angle.Simple s u) :
    Quadratic.next s u 0 1 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z) = innerC1 s u (Pivot.scale s u) := by
  obtain ⟨good,ue⟩ := parameters spec
  funext y
  simp only [Quadratic.next,polar,qa,qb,speed_eq spec,gap_height spec]
  simp [rate,speed,Minus.tail20,innerC1]
  generalize Pivot.scale s u = h at good ue ⊢
  simp only [ue,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  endpt_ring good y

end
end Ericksen.AppendixJ.Ends
