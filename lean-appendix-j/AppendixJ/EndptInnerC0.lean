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
def innerC0 (_s _u h : ℂ) (y : V) :=
    (-2*h)*y 2*y 16 +
    (4*h/(h - 1))*y 3*y 7 +
    (4*h/(h - 1))*y 3*y 11 +
    (16*h/(h - 1))*y 4*y 10 +
    (-12*h/(h - 1))*y 4*y 14 +
    (4*h/(h - 1))*y 4*y 15 +
    (20*h)*y 6^2 +
    (-8*h)*y 6*y 10 +
    (-4*h/(h - 1))*y 7^2 +
    (-4*h)*y 8*y 13 +
    (-8*h)*y 10^2 +
    (4*h/(h - 1))*y 11^2 +
    (-h^2)*y 13^2

theorem reduceC0 {s u : ℂ} (spec : Angle.Simple s u) :
    Quadratic.next s u 0 0 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z) = innerC0 s u (Pivot.scale s u) := by
  obtain ⟨good,ue⟩ := parameters spec
  funext y
  simp only [Quadratic.next,polar,qa,qb,speed_eq spec,gap_height spec]
  simp [rate,speed,Minus.tail20,innerC0]
  generalize Pivot.scale s u = h at good ue ⊢
  simp only [ue,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  endpt_ring good y

end
end Ericksen.AppendixJ.Ends
